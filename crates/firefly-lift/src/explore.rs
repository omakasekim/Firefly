//! Finds the code of one function and what is needed to lift it exactly.
//!
//! Blocks are run over what is known about registers, flags and the stack until nothing changes. That gives the
//! targets of jump tables and of `push x; ret`, shows that `ret` really returns and that a jump out of the function
//! is a tail call. What is known is always a superset of what can happen, so a wrong target cannot be missed; where
//! it says too little the function is refused.
//!
//! Values are expressions over symbols. A symbol is a temporary with a number of its own and stands for one unknown
//! value: a register at the entry, a result of a load, what several paths bring to a block.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use firefly_ir::{Abi, BinOp, CmpOp, Expr, Flag, Loc, RSP, Stmt, Term, UnOp, Width};
use iced_x86::{Decoder, DecoderOptions, EncodingKind, FlowControl, Instruction, MandatoryPrefix, Mnemonic, OpKind};

use crate::callee::{self, Callee, plain};
use crate::image::{Arch, How, Image, Kind};
use crate::insn::{self, Ctx, End, To};
use crate::value::{self, Base, Val, full, top};
use crate::{CallSite, Hole, Limits, Refusal};

/// The first part of the instruction at an address, or a later one, is the start of a node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Key {
    At(u64, usize),
    /// Calls the function at the address and returns what it returns.
    Tail(u64),
    /// After a call that does not come back.
    Gone,
    /// A place that is not modelled.
    Hole(u64),
}

/// How a node ends, in terms of other nodes.
#[derive(Clone, Debug)]
pub(crate) enum Out {
    Goto(Key),
    If(Expr, Key, Key),
    /// Where it goes for each value, and for any other one. None if there is no other.
    Switch(Expr, Vec<(u64, Key)>, Option<Key>),
    Call(Expr, Key),
    /// A jump that leaves the function for an address that is computed.
    Tail(Expr),
    Ret(Expr),
    Trap(u8),
    Hole,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    /// The first thing that is not modelled refuses the function.
    Strict,
    /// It becomes the end of the path.
    Holes,
    /// Goes on behind it: for the listing, not for a proof.
    View,
}

#[derive(Clone, Debug, PartialEq)]
enum Cell {
    Is(Expr),
    /// It has no expression any more: its symbol stands for a newer value.
    Within(Val),
}

/// A slot of the stack: how many bytes and what is in them.
type Slot = (u8, Cell);

#[derive(Clone, Debug, PartialEq, Default)]
pub(crate) struct State {
    cells: BTreeMap<Loc, Cell>,
    slots: BTreeMap<(Base, i64), Slot>,
    syms: BTreeMap<u32, Val>,
    facts: Vec<(Expr, Val)>,
    df: Option<bool>,
}

/// A point of the program that makes symbols.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Point {
    Entry(Loc),
    Return,
    /// The n-th new value of a part of an instruction.
    At(u64, usize, u32),
    Load(Place),
    /// What a call gave back.
    Result(u64),
    Meet(Key, Loc),
    MeetSlot(Key, Base, i64),
}

/// A load in the program: the instruction, its part, the statement in it, the load in that.
type Place = (u64, usize, usize, u32);

/// What a load from tables in the file gives: for each value of the selector the value that is loaded.
#[derive(Clone, Debug)]
struct Table {
    /// What the selector is before the statement with the load, in the words of the program.
    selector: Expr,
    /// The temporary that keeps it, if a jump needs it.
    temp: Loc,
    /// The load whose selector this one goes on with.
    after: Option<Place>,
    rows: Vec<(u64, u64)>,
}

/// The same for a load of which nobody knows how far the selector goes, or where some rows are none.
#[derive(Clone, Debug)]
struct Open {
    place: Place,
    bytes: u8,
    selector: Expr,
    /// The address, with [`INDEX`] for the selector and nothing else in it that is not known.
    addr: Expr,
    /// What is known about the selector, and about so many of its lowest bits.
    values: Val,
    parts: Vec<(Width, Val)>,
}

/// The symbol for the selector in [`Open::addr`]. No other one has this number.
const INDEX: u32 = 0;

/// A table of jumps: the address of the first row that is used, and where the one for the index 0 is. By the second one
/// sees that two jumps go through the same table, of which one leaves out some rows.
type Rows = (u64, u64);

/// What was read of a table whose end is not known: the target for each index, and why there are no more.
struct Found {
    table: Open,
    rows: Vec<(u64, u64)>,
    why: &'static str,
}

/// The load that a value follows from.
struct Origin {
    place: Place,
    temp: Loc,
}

pub(crate) struct Node {
    pub stmts: Vec<Stmt>,
    pub out: Out,
    pub insns: Vec<Instruction>,
}

pub(crate) struct Explorer<'a> {
    pub(crate) img: &'a Image,
    entry: u64,
    limits: &'a Limits,
    mode: Mode,
    pub want_af: bool,
    /// An instruction asked for the auxiliary carry flag, which was not kept.
    pub needs_af: bool,
    ids: HashMap<Point, u32>,
    /// The address a symbol was loaded from.
    from: HashMap<u32, Expr>,
    /// Symbols for what was loaded from the function's own frame without knowing what is there.
    lost: BTreeSet<u32>,
    /// For loads from the file: how they follow from an index.
    rows: HashMap<u32, (Place, Table)>,
    results: BTreeSet<u32>,
    /// What is in the registers at the entry.
    given: BTreeSet<u32>,
    /// Symbols for what several paths bring, which on every one of them is the address of a function.
    pointers: BTreeSet<u32>,
    /// One of them is none any more, since another path has come.
    dropped: bool,
    temps: HashMap<(Place, Width), Loc>,
    /// The loads whose selectors a jump needs.
    kept: BTreeSet<Place>,
    /// The same for tables whose end is not known, with the selectors and their temporaries.
    held: BTreeMap<Place, Vec<(Expr, Loc)>>,
    /// Counts what is new in these two: then the nodes have to be written again.
    pub news: usize,
    /// Loads of the node that is walked. Not those of other nodes: when they change, nobody would come back to the jump.
    open: HashMap<u32, Open>,
    /// Whether tables are read whose end is not known.
    read_on: bool,
    /// Those that were read, and what is behind their last rows.
    read: BTreeMap<Rows, u64>,
    /// Whether a table was looked at in this way, also before the exploration began anew.
    pub has_read: bool,
    /// All tables that jumps go through.
    begins: BTreeSet<Rows>,
    /// Where functions start as the file has it. Unlike `known` this does not change, and so what a table was taken for
    /// does not either.
    starts: Option<BTreeSet<u64>>,
    /// For such a start: the instructions that one finds from there on, and where that has to be continued.
    sweeps: HashMap<u64, (BTreeSet<u64>, u64)>,
    /// For a symbol that is `rsp` rounded down: the lowest and highest distance from the `rsp` of the entry.
    aligned: BTreeMap<u32, Option<(i64, i64)>>,
    lifted: HashMap<(u64, Option<bool>), Result<insn::Lifted, String>>,
    decoded: HashMap<u64, Result<Instruction, String>>,
    pub(crate) callees: HashMap<u64, Callee>,
    /// Functions whose code was looked through for a way back, and whether there is one.
    pub(crate) backs: HashMap<u64, bool>,
    tmp: u32,
    pub ins: BTreeMap<Key, State>,
    /// How large all of these states are together.
    entries: usize,
    visits: HashMap<Key, u32>,
    leaders: BTreeSet<u64>,
    owner: HashMap<u64, Key>,
    todo: BTreeSet<Key>,
    steps: usize,
    /// Starts of other functions.
    known: BTreeSet<u64>,
    /// One of them turned out to be a part of this function after a jump to it was taken for a call.
    again: bool,
    /// Starts of functions in the tables of the file.
    bounds: BTreeSet<u64>,
    pub holes: BTreeMap<u64, Hole>,
    pub used: Used,
}

/// What the result relies on.
#[derive(Default)]
pub(crate) struct Used {
    pub constants: bool,
    pub calls: BTreeMap<u64, CallSite>,
    pub tables: BTreeMap<u64, Vec<u64>>,
    pub system_flags: bool,
    pub direction: bool,
    /// A write to the memory of the file, which was taken to be no write to the stack.
    pub apart: bool,
    /// A place where the function stops with an exception.
    pub traps: bool,
    /// Stack probes about which something is assumed: what they are called, and whether their code is known.
    pub probes: BTreeSet<(String, bool)>,
    pub gone: BTreeSet<String>,
    pub tail: BTreeSet<u64>,
}

/// Whether a distance from the stack pointer is one that a program can have. Only for such ones the slots are kept
/// apart by their numbers: further away they come around to the other side of the address space.
fn is_near(off: u64) -> bool {
    (off as i64).unsigned_abs() < 1 << 47
}

fn sym(id: u32, w: Width) -> Expr {
    Expr::Loc(Loc::Tmp(id, w))
}

fn size(e: &Expr) -> usize {
    let mut n = 0;
    e.visit(&mut |_| n += 1);
    n
}

/// The value of an expression in which only [`INDEX`] is not known, for one value of that.
fn with_index(e: &Expr, k: u64) -> Option<u64> {
    let mut w = None;
    e.visit(&mut |x| {
        if let Expr::Loc(Loc::Tmp(INDEX, n)) = x {
            w = Some(*n);
        }
    });
    State::default().eval(&replace(e, &sym(INDEX, w?), k)).single()
}

/// The expression whose lowest bits this one is made of, and how many of them are the same.
fn lowest(e: &Expr) -> (&Expr, Width) {
    match e {
        Expr::Zext(_, a) | Expr::Sext(_, a) => lowest(a),
        Expr::Extract(hi, 0, a) => {
            let (a, n) = lowest(a);
            (a, n.min(hi + 1))
        }
        _ => (e, e.width().unwrap_or(0)),
    }
}

/// A kept index as a switch asks for it: with 64 bits.
fn index(temp: Loc) -> Expr {
    if temp.width() < 64 { Expr::zext(64, Expr::Loc(temp)) } else { Expr::Loc(temp) }
}

/// What in an address may be the index: what is multiplied, or else each register that is added.
fn indices(program: &Expr) -> Vec<Expr> {
    let mut out = Vec::new();
    program.visit(&mut |e| {
        if let Expr::Bin(BinOp::Shl | BinOp::Mul, x, k) = e
            && matches!(**k, Expr::Const(..))
        {
            out.push((**x).clone());
        }
    });
    program.visit(&mut |e| {
        if let Expr::Bin(BinOp::Add, x, y) = e {
            out.extend([x, y].into_iter().filter(|x| matches!(***x, Expr::Loc(_))).map(|x| (**x).clone()));
        }
    });
    out
}

fn mentions(e: &Expr, id: u32) -> bool {
    let mut found = false;
    e.visit(&mut |x| found |= matches!(x, Expr::Loc(Loc::Tmp(n, _)) if *n == id));
    found
}

fn symbols(e: &Expr, out: &mut BTreeSet<u32>) {
    e.visit(&mut |x| {
        if let Expr::Loc(Loc::Tmp(n, _)) = x {
            out.insert(*n);
        }
    });
}

impl State {
    fn eval(&self, e: &Expr) -> Val {
        let w = e.width().unwrap_or(128);
        if w > 64 {
            return Val::Any;
        }
        let v = match e {
            Expr::Const(_, v) => Val::one(*v as u64),
            Expr::Loc(Loc::Tmp(n, _)) => self.syms.get(n).cloned().unwrap_or(top(w)),
            Expr::Loc(_) | Expr::Load(..) => top(w),
            Expr::Un(UnOp::Not, a) => self.eval(a).not(w),
            Expr::Un(UnOp::Neg, a) => self.eval(a).neg(w),
            Expr::Bin(op, a, b) => Val::bin(*op, w, &self.eval(a), &self.eval(b)),
            Expr::Cmp(op, a, b) => {
                if a == b {
                    Val::one(matches!(op, CmpOp::Eq | CmpOp::Ule | CmpOp::Sle).into())
                } else {
                    Val::cmp(*op, a.width().unwrap_or(128), &self.eval(a), &self.eval(b))
                }
            }
            Expr::Ite(c, a, b) => match self.eval(c).single() {
                Some(1) => self.eval(a),
                Some(_) => self.eval(b),
                None => self.eval(a).join(&self.eval(b)),
            },
            Expr::Zext(_, a) => self.eval(a).zext(),
            Expr::Sext(_, a) => self.eval(a).sext(a.width().unwrap_or(64), w),
            Expr::Extract(hi, lo, a) => {
                let n = a.width().unwrap_or(128);
                self.eval(a).extract(*hi, *lo, n)
            }
            Expr::Concat(a, b) => self.eval(a).concat(&self.eval(b), b.width().unwrap_or(64), w),
        };
        match self.facts.iter().find(|f| f.0 == *e) {
            Some((_, f)) => v.meet(f).unwrap_or(v),
            None => v,
        }
    }

    /// How large this is.
    fn entries(&self) -> usize {
        self.cells.len() + self.slots.len() + self.syms.len() + self.facts.len()
    }

    fn cell(&self, c: &Cell) -> Val {
        match c {
            Cell::Is(e) => self.eval(e),
            Cell::Within(v) => v.clone(),
        }
    }

    /// The only symbol in an expression whose value is not known.
    fn unknown(&self, e: &Expr) -> Option<(u32, Width)> {
        let mut found = BTreeSet::new();
        e.visit(&mut |x| {
            if let Expr::Loc(Loc::Tmp(n, w)) = x
                && self.syms.get(n).and_then(Val::single).is_none()
            {
                found.insert((*n, *w));
            }
        });
        if found.len() == 1 { found.pop_first() } else { None }
    }

    fn reg(&self, r: u8) -> Val {
        self.cells.get(&Loc::Reg(r)).map_or(Val::Any, |c| self.cell(c))
    }

    /// Before a symbol gets a new meaning: whatever is written with it keeps only what is known about it.
    fn retire(&mut self, id: u32, stale: impl Fn(&Val) -> bool) {
        let used = |c: &Cell| matches!(c, Cell::Is(e) if mentions(e, id));
        let hit = self.cells.values().any(used)
            || self.slots.values().any(|s| used(&s.1))
            || self.facts.iter().any(|f| mentions(&f.0, id));
        if hit {
            let old = self.clone();
            let fix = |c: &mut Cell| {
                if matches!(c, Cell::Is(e) if mentions(e, id)) {
                    *c = Cell::Within(old.cell(c));
                }
            };
            self.cells.values_mut().for_each(fix);
            self.slots.values_mut().for_each(|s| fix(&mut s.1));
            self.facts.retain(|f| !mentions(&f.0, id));
        }
        self.syms.remove(&id);
        // The same for a base that is measured from it.
        let fix = |c: &mut Cell| {
            if matches!(c, Cell::Within(v) if stale(v)) {
                *c = Cell::Within(Val::Any);
            }
        };
        self.cells.values_mut().for_each(fix);
        self.slots.values_mut().for_each(|s| fix(&mut s.1));
        self.syms.retain(|_, v| !stale(v));
    }

    /// Learns that an expression has one of these values.
    fn learn(&mut self, e: &Expr, v: &Val) {
        match e {
            Expr::Const(..) => {}
            Expr::Loc(Loc::Tmp(n, w)) => {
                let old = self.syms.get(n).cloned().unwrap_or(top(*w));
                if let Some(new) = old.meet(v) {
                    self.syms.insert(*n, new);
                }
            }
            _ => match self.facts.iter().position(|f| f.0 == *e) {
                Some(k) => {
                    if let Some(new) = self.facts[k].1.meet(v) {
                        self.facts[k].1 = new;
                    }
                }
                None => {
                    // The newest are the ones that are asked for again.
                    if self.facts.len() >= 32 {
                        self.facts.remove(0);
                    }
                    self.facts.push((e.clone(), v.clone()));
                }
            },
        }
    }

    /// From what is known about an expression to what that says about the symbol in it.
    fn inner(&self, mut e: Expr, mut v: Val) -> (Expr, Val) {
        loop {
            let w = e.width().unwrap_or(64);
            let (next, val) = match &e {
                Expr::Bin(op @ (BinOp::Add | BinOp::Xor), x, k) => {
                    let Expr::Const(_, k) = **k else { return (e, v) };
                    let back = if *op == BinOp::Add { k.wrapping_neg() } else { k };
                    let k = Expr::int(w, back);
                    let val = Val::bin(*op, w, &v, &self.eval(&k));
                    // A range that wraps around says nothing any more.
                    if val == top(w) {
                        return (e, v);
                    }
                    ((**x).clone(), val)
                }
                Expr::Zext(_, x) if !matches!(v, Val::Base(..)) => {
                    let m = full(x.width().unwrap_or(64));
                    match v.meet(&Val::Range(0, m)) {
                        Some(val) => ((**x).clone(), val),
                        None => return (e, v),
                    }
                }
                Expr::Extract(hi, 0, x) if x.width().is_ok_and(|w| w <= 64) => {
                    let inner = self.eval(x);
                    if matches!(inner, Val::Base(..)) || inner.bounds().1 > full(hi + 1) {
                        return (e, v);
                    }
                    ((**x).clone(), v)
                }
                _ => return (e, v),
            };
            (e, v) = (next, val);
        }
    }

    /// What follows when a condition is true or false.
    fn follows(&self, q: &Expr, truth: bool) -> Vec<(Expr, Val)> {
        match q {
            Expr::Un(UnOp::Not, a) => self.follows(a, !truth),
            Expr::Bin(op @ (BinOp::Or | BinOp::And), a, b) => {
                let (mut x, y) = (self.follows(a, truth), self.follows(b, truth));
                if (*op == BinOp::And) == truth {
                    x.extend(y);
                    return x;
                }
                // One of the two holds: the other one if this one cannot.
                let never = |facts: &[(Expr, Val)]| facts.iter().any(|(e, v)| self.eval(e).meet(v).is_none());
                if never(&x) {
                    return y;
                }
                if never(&y) {
                    return x;
                }
                x.iter().filter_map(|(e, v)| y.iter().find(|f| f.0 == *e).map(|f| (e.clone(), v.join(&f.1)))).collect()
            }
            Expr::Cmp(op, a, b) => {
                let w = a.width().unwrap_or(128);
                if w > 64 {
                    return vec![];
                }
                // How the zero flag asks whether two values are the same.
                let mut same = match (op, &**a, &**b) {
                    (CmpOp::Eq | CmpOp::Ne, Expr::Bin(BinOp::Sub | BinOp::Xor, x, y), Expr::Const(_, 0))
                        if !matches!(**y, Expr::Const(..)) =>
                    {
                        self.follows(&Expr::cmp(*op, (**x).clone(), (**y).clone()), truth)
                    }
                    _ => vec![],
                };
                let (op, a, b) = match (op, truth) {
                    (_, true) => (*op, a, b),
                    (CmpOp::Eq, _) => (CmpOp::Ne, a, b),
                    (CmpOp::Ne, _) => (CmpOp::Eq, a, b),
                    (CmpOp::Ult, _) => (CmpOp::Ule, b, a),
                    (CmpOp::Ule, _) => (CmpOp::Ult, b, a),
                    (CmpOp::Slt, _) => (CmpOp::Sle, b, a),
                    (CmpOp::Sle, _) => (CmpOp::Slt, b, a),
                };
                let (x, y) = (self.eval(a), self.eval(b));
                let ((al, ah), (_, bh)) = (x.bounds(), y.bounds());
                let half = full(w) >> 1;
                let op = match op {
                    // Between numbers that are not negative it is the same.
                    CmpOp::Slt if ah <= half && bh <= half => CmpOp::Ult,
                    CmpOp::Sle if ah <= half && bh <= half => CmpOp::Ule,
                    o => o,
                };
                let mut out = Vec::new();
                match op {
                    CmpOp::Eq => out.extend([(a, y.clone()), (b, x.clone())]),
                    CmpOp::Ne => {
                        for (e, v, k) in [(a, &x, y.single()), (b, &y, x.single())] {
                            if let (Some(l), Some(k)) = (v.list(), k) {
                                let l: Vec<u64> = l.into_iter().filter(|v| *v != k).collect();
                                if !l.is_empty() {
                                    out.push((e, Val::Set(l)));
                                }
                            }
                        }
                    }
                    CmpOp::Ult if bh > 0 && al < full(w) => {
                        out.extend([(a, Val::range(0, bh - 1)), (b, Val::range(al + 1, full(w)))]);
                    }
                    CmpOp::Ule => out.extend([(a, Val::range(0, bh)), (b, Val::range(al, full(w)))]),
                    _ => {}
                }
                let told = out.into_iter().filter(|(_, v)| !matches!(v, Val::Any | Val::Saved(_)));
                same.extend(told.map(|(e, v)| self.inner((**e).clone(), v)));
                same
            }
            _ => vec![(q.clone(), Val::one(truth.into()))],
        }
    }

    /// The comparisons in a condition that are decided when it is.
    fn decided<'e>(q: &'e Expr, truth: bool, out: &mut Vec<(&'e Expr, bool)>) {
        match q {
            Expr::Un(UnOp::Not, a) => State::decided(a, !truth, out),
            Expr::Bin(op @ (BinOp::Or | BinOp::And), a, b) if (*op == BinOp::And) == truth => {
                State::decided(a, truth, out);
                State::decided(b, truth, out);
            }
            _ => out.push((q, truth)),
        }
    }

    fn assume(&self, q: &Expr, truth: bool) -> State {
        let mut s = self.clone();
        // The condition itself: it may be asked again.
        let mut same = Vec::new();
        State::decided(q, truth, &mut same);
        for (e, v) in same {
            s.learn(e, &Val::one(v.into()));
        }
        for (e, v) in self.follows(q, truth) {
            if !matches!(e, Expr::Const(..)) {
                s.learn(&e, &v);
            }
        }
        s
    }
}

/// Runs the statements of one part of an instruction over a state.
struct Run<'a, 'b> {
    x: &'b mut Explorer<'a>,
    s: State,
    at: u64,
    part: usize,
    n: u32,
    /// The statement and how many loads it had so far.
    stmt: usize,
    loads: u32,
}

impl Run<'_, '_> {
    fn id(&mut self) -> u32 {
        self.n += 1;
        self.x.id(Point::At(self.at, self.part, self.n))
    }

    /// A new value about which so much is known.
    fn fresh(&mut self, w: Width, v: Val) -> Expr {
        let id = self.id();
        self.renew(id, w, v)
    }

    fn renew(&mut self, id: u32, w: Width, v: Val) -> Expr {
        let old = Base::Aligned(id);
        self.s.retire(id, |v| matches!(v, Val::Base(b, _) if *b == old));
        self.s.slots.retain(|k, _| k.0 != old);
        self.s.syms.insert(id, v);
        self.x.from.remove(&id);
        self.x.lost.remove(&id);
        sym(id, w)
    }

    /// An expression of the program over symbols.
    fn read(&mut self, e: &Expr) -> Expr {
        let w = e.width().unwrap_or(64);
        match e {
            Expr::Const(..) => e.clone(),
            Expr::Loc(l) => match self.s.cells.get(l).cloned() {
                Some(Cell::Is(e)) => e,
                old => {
                    let v = match old {
                        Some(Cell::Within(v)) => v,
                        _ => top(w),
                    };
                    let e = self.fresh(w, v);
                    // The same location read again is the same value.
                    self.s.cells.insert(*l, Cell::Is(e.clone()));
                    e
                }
            },
            Expr::Load(n, a) => {
                let program = a;
                let a = self.read(a);
                let place = (self.at, self.part, self.stmt, self.loads);
                self.loads += 1;
                self.load(*n, a, place, program)
            }
            Expr::Un(op, a) => {
                let a = self.read(a);
                if let Expr::Const(w, v) = a {
                    return Expr::int(w, firefly_ir::eval::un(*op, w, v));
                }
                Expr::un(*op, a)
            }
            Expr::Bin(op, a, b) => {
                let (a, b) = (self.read(a), self.read(b));
                if let (BinOp::And, Expr::Const(64, m)) = (op, &b)
                    && let Some(e) = self.align(&a, *m as u64)
                {
                    return e;
                }
                value::bin(*op, a, b)
            }
            Expr::Cmp(op, a, b) => Expr::cmp(*op, self.read(a), self.read(b)),
            Expr::Ite(c, a, b) => {
                let (c, a, b) = (self.read(c), self.read(a), self.read(b));
                match self.s.eval(&c).single() {
                    Some(1) => a,
                    Some(_) => b,
                    None => Expr::ite(c, a, b),
                }
            }
            Expr::Zext(w, a) => value::zext(*w, self.read(a)),
            Expr::Sext(w, a) => value::sext(*w, self.read(a)),
            Expr::Extract(hi, lo, a) => value::extract(*hi, *lo, self.read(a)),
            Expr::Concat(a, b) => value::concat(self.read(a), self.read(b)),
        }
    }

    /// `rsp & -16`: a new base a few bytes below the old one.
    fn align(&mut self, a: &Expr, m: u64) -> Option<Expr> {
        let step = m.wrapping_neg();
        let Val::Base(b, off) = self.s.eval(a) else { return None };
        if !b.is_stack() || !step.is_power_of_two() || step > 1 << 20 {
            return None;
        }
        let (lo, hi) = self.x.place(b, off as i64)?;
        let e = self.fresh(64, Val::Any);
        let Expr::Loc(Loc::Tmp(id, _)) = e else { return None };
        let new = (lo.checked_sub(step as i64 - 1)?, hi);
        let range = self.x.aligned.entry(id).or_insert(Some(new));
        // Another distance the next time around: such a stack is not followed, from now on.
        if *range != Some(new) {
            *range = None;
        }
        if range.is_some() {
            self.s.syms.insert(id, Val::Base(Base::Aligned(id), 0));
        }
        Some(e)
    }

    /// An expression of the program over symbols, without making new ones.
    fn peek(&self, e: &Expr) -> Option<Expr> {
        Some(match e {
            Expr::Const(..) => e.clone(),
            Expr::Loc(l) => match self.s.cells.get(l) {
                Some(Cell::Is(e)) => e.clone(),
                _ => return None,
            },
            Expr::Un(op, a) => Expr::un(*op, self.peek(a)?),
            Expr::Bin(op, a, b) => value::bin(*op, self.peek(a)?, self.peek(b)?),
            Expr::Zext(w, a) => value::zext(*w, self.peek(a)?),
            Expr::Sext(w, a) => value::sext(*w, self.peek(a)?),
            Expr::Extract(hi, lo, a) => value::extract(*hi, *lo, self.peek(a)?),
            Expr::Concat(a, b) => value::concat(self.peek(a)?, self.peek(b)?),
            Expr::Load(..) | Expr::Cmp(..) | Expr::Ite(..) => return None,
        })
    }

    /// Writes the values of loads from a fixed place in read-only memory into an expression.
    fn fold(&mut self, e: &Expr) -> Expr {
        match e {
            Expr::Const(..) | Expr::Loc(_) => e.clone(),
            Expr::Load(n, a) => {
                let a = self.fold(a);
                if let Some(at) = self.peek(&a).and_then(|a| self.s.eval(&a).single())
                    && let Some(b) = self.x.img.constant(at, (*n).into())
                {
                    self.x.used.constants = true;
                    return Expr::int(n * 8, b.iter().rev().fold(0, |v, b| v << 8 | u128::from(*b)));
                }
                Expr::load(*n, a)
            }
            Expr::Un(op, a) => Expr::un(*op, self.fold(a)),
            Expr::Bin(op, a, b) => Expr::bin(*op, self.fold(a), self.fold(b)),
            Expr::Cmp(op, a, b) => Expr::cmp(*op, self.fold(a), self.fold(b)),
            Expr::Ite(c, a, b) => Expr::ite(self.fold(c), self.fold(a), self.fold(b)),
            Expr::Zext(w, a) => Expr::zext(*w, self.fold(a)),
            Expr::Sext(w, a) => Expr::sext(*w, self.fold(a)),
            Expr::Extract(hi, lo, a) => Expr::extract(*hi, *lo, self.fold(a)),
            Expr::Concat(a, b) => Expr::concat(self.fold(a), self.fold(b)),
        }
    }

    fn fold_stmt(&mut self, s: &Stmt) -> Stmt {
        match s {
            Stmt::Set(l, e) => Stmt::Set(*l, self.fold(e)),
            Stmt::Store { bytes, addr, value } => {
                Stmt::Store { bytes: *bytes, addr: self.fold(addr), value: self.fold(value) }
            }
            Stmt::Havoc(_) => s.clone(),
        }
    }

    /// How the value at `a`, which is read from tables in the file, follows from one value of the program: the index,
    /// or what an earlier load followed from, or else the address.
    fn table(&mut self, place: Place, n: u8, a: &Expr, program: &Expr) -> Option<Table> {
        let img = self.x.img;
        let content = |at: u64| {
            let b = img.constant(at, n.into())?;
            Some(b.iter().rev().fold(0, |v, b| v << 8 | u64::from(*b)))
        };
        if let Some((from, rows)) = self.x.rows_of(&self.s, a) {
            let rows = rows.into_iter().map(|(k, at)| Some((k, content(at)?))).collect::<Option<_>>()?;
            let selector = Expr::Loc(from.temp);
            let after = Some(from.place);
            return Some(Table { temp: self.x.temp(place, &selector), selector, after, rows });
        }
        let choices = indices(program).into_iter().chain([program.clone()]);
        let (selector, rows) = choices.into_iter().find_map(|selector| {
            let x = self.peek(&selector)?;
            let rows = self.s.eval(&x).list()?.into_iter().map(|k| {
                let at = self.s.eval(&replace(a, &x, k)).single()?;
                Some((k, content(at)?))
            });
            Some((selector, rows.collect::<Option<_>>()?))
        })?;
        Some(Table { temp: self.x.temp(place, &selector), selector, after: None, rows })
    }

    /// What it takes to read a table on: the rows lie one behind the other at a fixed place in read-only memory.
    fn open(&self, place: Place, n: u8, a: &Expr, program: &Expr) -> Option<Open> {
        indices(program).into_iter().find_map(|selector| {
            let index = self.peek(&selector)?;
            let w = index.width().ok()?;
            if matches!(index, Expr::Const(..)) {
                return None;
            }
            let mut addr = swap(a, &index, &sym(INDEX, w));
            let mut ids = BTreeSet::new();
            addr.visit(&mut |x| {
                if let Expr::Loc(Loc::Tmp(n, w)) = x {
                    ids.insert((*n, *w));
                }
            });
            if !ids.remove(&(INDEX, w)) {
                return None;
            }
            for (id, w) in ids {
                addr = replace(&addr, &sym(id, w), self.s.syms.get(&id)?.single()?);
            }
            let values = self.s.eval(&index);
            let first = values.bounds().0;
            let at = with_index(&addr, first)?;
            if with_index(&addr, first.wrapping_add(1))? != at.wrapping_add(n.into()) {
                return None;
            }
            self.x.img.constant(at, n.into())?;
            // `cmp al, 6` tells something about an index in rax.
            let (whole, bits) = lowest(&index);
            let parts = self.s.facts.iter().filter_map(|(e, v)| match e {
                Expr::Extract(hi, 0, x) if **x == *whole && *hi < bits => Some((hi + 1, v.clone())),
                _ => None,
            });
            Some(Open { place, bytes: n, selector, addr, values, parts: parts.collect() })
        })
    }

    fn load(&mut self, n: u8, a: Expr, place: Place, program: &Expr) -> Expr {
        let w = n * 8;
        let at = self.s.eval(&a);
        if let Val::Base(b, off) = at
            && b.is_stack()
            && is_near(off)
        {
            let off = off as i64;
            match self.inside(b, off, n) {
                Some((skip, _, Cell::Is(e))) => return value::extract(skip * 8 + w - 1, skip * 8, e),
                Some((skip, k, Cell::Within(v))) => {
                    let v = v.extract(skip * 8 + w - 1, skip * 8, k * 8);
                    return self.fresh(w, v);
                }
                None => {}
            }
            if let Some(e) = self.gather(b, off, n).filter(|e| size(e) <= 60) {
                return e;
            }
            let e = self.fresh(w, top(w));
            // Behind the return address, and the 32 bytes that Windows has there, are what the caller hands over.
            let given = 8 + i64::from(self.x.img.abi.home());
            let own = self.x.place(b, off).is_none_or(|(low, _)| low < given);
            if let (true, Expr::Loc(Loc::Tmp(id, _))) = (own, &e) {
                self.x.lost.insert(*id);
            }
            self.origin(&e, a);
            // Reading it again gives the same.
            if !self.s.slots.range((b, off.saturating_sub(15))..(b, off.saturating_add(n.into()))).any(|_| true) {
                self.slot(b, off, n, Cell::Is(e.clone()));
            }
            return e;
        }
        let mut v = top(w);
        let mut table = None;
        if n <= 8
            && let Some(list) = at.list()
        {
            let read = |a: &u64| {
                let b = self.x.img.constant(*a, n.into())?;
                Some(b.iter().rev().fold(0, |v, b| v << 8 | u64::from(*b)))
            };
            if let Some(all) = list.iter().map(read).collect::<Option<Vec<u64>>>() {
                v = all.iter().map(|v| Val::one(*v)).reduce(|a, b| a.join(&b)).unwrap_or(v);
                self.x.used.constants = true;
                table = self.table(place, n, &a, program);
            }
        }
        let id = self.x.id(Point::Load(place));
        match table {
            Some(t) => self.x.rows.insert(id, (place, t)),
            None => self.x.rows.remove(&id),
        };
        let open = if self.x.read_on && matches!(n, 4 | 8) { self.open(place, n, &a, program) } else { None };
        match open {
            Some(o) => self.x.open.insert(id, o),
            None => self.x.open.remove(&id),
        };
        let e = self.renew(id, w, v);
        // So far from the stack pointer that the slots are not followed.
        if matches!(&at, Val::Base(b, _) if b.is_stack()) {
            self.x.lost.insert(id);
        }
        self.origin(&e, a);
        e
    }

    /// The slot that has all of these bytes, because it was written as a whole: where in it they begin, its size, and
    /// what is in it.
    fn inside(&self, b: Base, off: i64, n: u8) -> Option<(u8, u8, Cell)> {
        let end = i128::from(off) + i128::from(n);
        let mut near = self.s.slots.range((b, off.saturating_sub(15))..=(b, off));
        let ((_, o), (k, c)) = near.find(|((_, o), (k, _))| i128::from(*o) + i128::from(*k) >= end)?;
        Some(((off - o) as u8, *k, c.clone()))
    }

    /// Bytes of the stack that lie in several slots, if all of them are known.
    fn gather(&self, b: Base, off: i64, n: u8) -> Option<Expr> {
        if n > 8 {
            return None;
        }
        let (mut at, end) = (off, off + i64::from(n));
        let mut out = None;
        while at < end {
            // No two of them overlap, so it is the last one that begins there or before.
            let ((_, from), (k, c)) = self.s.slots.range((b, at - 15)..=(b, at)).next_back()?;
            let to = end.min(from + i64::from(*k));
            let Cell::Is(e) = c else { return None };
            if to <= at {
                return None;
            }
            let part = value::extract((to - from) as u8 * 8 - 1, (at - from) as u8 * 8, e.clone());
            out = Some(match out {
                Some(low) => value::concat(part, low),
                None => part,
            });
            at = to;
        }
        out
    }

    fn origin(&mut self, e: &Expr, a: Expr) {
        if let Expr::Loc(Loc::Tmp(id, _)) = e {
            self.x.from.insert(*id, a);
        }
    }

    fn slot(&mut self, b: Base, off: i64, n: u8, c: Cell) {
        if self.s.slots.len() < 4096 {
            self.s.slots.insert((b, off), (n, c));
        }
    }

    /// The register that is saved in a slot, or the return address.
    fn saved(&self, s: &Slot) -> Option<Base> {
        let b = match self.s.cell(&s.1) {
            Val::Base(b, 0) | Val::Saved(b) if s.0 == 8 => b,
            _ => return None,
        };
        let kept = match b {
            Base::Return => true,
            Base::Entry(r) => r != RSP && self.x.img.abi.preserved().contains(&r),
            Base::Aligned(_) => false,
        };
        kept.then_some(b)
    }

    /// What is left of the stack when the program writes to an unknown address or calls a function. That this does
    /// not hit the saved registers and the return address is an assumption that the result names. It is only good
    /// for telling where a function ends: from [`Val::Saved`] nothing else follows.
    fn forget(&mut self) {
        let old = std::mem::take(&mut self.s.slots);
        let kept = old.into_iter().filter_map(|(k, s)| Some((k, (8, Cell::Within(Val::Saved(self.saved(&s)?))))));
        self.s.slots = kept.collect();
    }

    fn store(&mut self, n: u8, a: &Expr, v: Cell) {
        match self.s.eval(a) {
            Val::Base(b, off) if b.is_stack() && is_near(off) => {
                let off = off as i64;
                // What is there already. Compilers write `lock or dword [rsp], 0` where they need a fence, often over
                // the return address.
                if let (Cell::Is(new), Some((skip, _, Cell::Is(old)))) = (&v, self.inside(b, off, n))
                    && value::extract((skip + n) * 8 - 1, skip * 8, old) == *new
                {
                    return;
                }
                let new = self.x.place(b, off);
                let end = off + i64::from(n);
                let mut rest = Vec::new();
                let x = &self.x;
                self.s.slots.retain(|(c, o), (k, old)| {
                    if *c == b {
                        let (from, to) = (*o, *o + i64::from(*k));
                        if to <= off || end <= from {
                            return true;
                        }
                        // The bytes before it and behind it stay.
                        if let Cell::Is(e) = old {
                            for (a, z) in [(from, off), (end, to)].into_iter().filter(|(a, z)| a < z) {
                                let part = value::extract((z - from) as u8 * 8 - 1, (a - from) as u8 * 8, e.clone());
                                rest.push((a, (z - a) as u8, Cell::Is(part)));
                            }
                        }
                        return false;
                    }
                    match (new, x.place(*c, *o)) {
                        (Some((lo, hi)), Some((l, h))) => {
                            i128::from(h) + i128::from(*k) <= i128::from(lo)
                                || i128::from(hi) + i128::from(n) <= i128::from(l)
                        }
                        _ => false,
                    }
                });
                rest.into_iter().for_each(|(o, k, c)| self.slot(b, o, k, c));
                self.slot(b, off, n, v);
            }
            // The file's own memory is not the stack. That is an assumption, too.
            Val::Set(v) if v.iter().all(|a| self.x.img.holds(*a, n)) => self.x.used.apart = true,
            _ => self.forget(),
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        self.x.steps += 1;
        match s {
            // Vector registers are not followed. What is loaded into them does not matter.
            Stmt::Set(l @ Loc::Xmm(_), _) | Stmt::Havoc(l @ Loc::Xmm(_)) => {
                self.s.cells.remove(l);
            }
            Stmt::Set(l, e) => {
                if l.width() > 64 && size(e) > 200 {
                    self.s.cells.remove(l);
                    return;
                }
                let v = self.read(e);
                let v = if size(&v) > 60 {
                    let known = self.s.eval(&v);
                    self.fresh(l.width(), known)
                } else {
                    v
                };
                self.s.cells.insert(*l, Cell::Is(v));
            }
            Stmt::Store { bytes, addr, value } => {
                let a = self.read(addr);
                let v = if *bytes <= 8 { Cell::Is(self.read(value)) } else { Cell::Within(Val::Any) };
                let v = match v {
                    Cell::Is(e) if size(&e) > 60 => Cell::Within(self.s.eval(&e)),
                    v => v,
                };
                self.store(*bytes, &a, v);
            }
            Stmt::Havoc(l) => {
                self.s.cells.remove(l);
            }
        }
    }

    /// What a call leaves: the convention of the platform.
    fn after_call(&mut self) {
        let keep = self.x.img.abi.preserved();
        self.s.cells.retain(|l, _| matches!(l, Loc::Reg(r) if keep.contains(r)) || matches!(l, Loc::Base(_)));
        self.forget();
        // Below the stack pointer the callee has its own frame, and some bytes from there on may be its own, too.
        if let Val::Base(b, off) = self.s.reg(RSP)
            && b.is_stack()
        {
            let off = off as i64;
            let top = self.x.place(b, off);
            let own = i128::from(self.x.img.abi.home());
            let x = &self.x;
            self.s.slots.retain(|(c, o), _| {
                if *c == b {
                    return i128::from(*o) >= i128::from(off) + own;
                }
                match (top, x.place(*c, *o)) {
                    (Some((_, hi)), Some((lo, _))) => i128::from(lo) >= i128::from(hi) + own,
                    _ => false,
                }
            });
        }
        let id = self.x.id(Point::Result(self.at));
        let e = self.renew(id, 64, Val::Any);
        self.x.results.insert(id);
        self.s.cells.insert(Loc::Reg(0), Cell::Is(e));
    }
}

/// The number of the "statement" that ends a part.
const END: usize = usize::MAX;

const TWICE: &str = "a call of a function that may return twice";
const ON_STACK: &str = "runs code that lies on the stack";

fn on_stack(v: &Val) -> bool {
    matches!(v, Val::Base(b, _) if b.is_stack())
}

/// What a thunk of the kind `call; mov [rsp], r; ret` leaves below the stack pointer.
fn left_below(r: u8) -> Stmt {
    let below = Expr::bin(BinOp::Sub, Expr::reg(RSP), Expr::int(64, 8));
    Stmt::Store { bytes: 8, addr: below, value: Expr::reg(r) }
}

/// An expression with a number in place of one that occurs in it.
fn replace(e: &Expr, old: &Expr, new: u64) -> Expr {
    swap(e, old, &Expr::int(old.width().unwrap_or(64), new.into()))
}

/// An expression with another one of the same width in place of one that occurs in it.
fn swap(e: &Expr, old: &Expr, new: &Expr) -> Expr {
    if e == old {
        return new.clone();
    }
    let f = |e: &Expr| swap(e, old, new);
    match e {
        Expr::Const(..) | Expr::Loc(_) => e.clone(),
        Expr::Load(n, a) => Expr::load(*n, f(a)),
        Expr::Un(op, a) => Expr::un(*op, f(a)),
        Expr::Bin(op, a, b) => Expr::bin(*op, f(a), f(b)),
        Expr::Cmp(op, a, b) => Expr::cmp(*op, f(a), f(b)),
        Expr::Ite(c, a, b) => Expr::ite(f(c), f(a), f(b)),
        Expr::Zext(w, a) => Expr::zext(*w, f(a)),
        Expr::Sext(w, a) => Expr::sext(*w, f(a)),
        Expr::Extract(hi, lo, a) => Expr::extract(*hi, *lo, f(a)),
        Expr::Concat(a, b) => Expr::concat(f(a), f(b)),
    }
}

type Res<T> = Result<T, Refusal>;

/// Where control goes from a node, and with which state. A table leads to many places with the same one.
type Outs = Vec<(Key, Rc<State>)>;

/// So many entries may all states of a function have together, each of about 250 bytes. Of 13,000 functions of real
/// programs none came to a seventh of it.
const ENTRIES: usize = 1_000_000;

impl<'a> Explorer<'a> {
    pub fn new(
        img: &'a Image,
        entry: u64,
        limits: &'a Limits,
        mode: Mode,
        want_af: bool,
        read_on: bool,
    ) -> Explorer<'a> {
        let known = img.starts.iter().filter(|s| s.2 != How::Unwind && s.2 != How::Init).map(|s| s.0);
        let known = known.chain(img.stubs.keys().copied()).filter(|a| *a != entry).collect();
        let bounds = img.starts.iter().filter(|s| matches!(s.2, How::Symbol | How::Export | How::Unwind)).map(|s| s.0);
        Explorer {
            bounds: bounds.collect(),
            img,
            entry,
            limits,
            mode,
            want_af,
            needs_af: false,
            ids: HashMap::new(),
            from: HashMap::new(),
            lost: BTreeSet::new(),
            rows: HashMap::new(),
            results: BTreeSet::new(),
            given: BTreeSet::new(),
            pointers: BTreeSet::new(),
            dropped: false,
            temps: HashMap::new(),
            kept: BTreeSet::new(),
            held: BTreeMap::new(),
            news: 0,
            open: HashMap::new(),
            read_on,
            read: BTreeMap::new(),
            has_read: false,
            begins: BTreeSet::new(),
            starts: None,
            sweeps: HashMap::new(),
            aligned: BTreeMap::new(),
            lifted: HashMap::new(),
            decoded: HashMap::new(),
            callees: HashMap::new(),
            backs: HashMap::new(),
            tmp: 0,
            ins: BTreeMap::new(),
            entries: 0,
            visits: HashMap::new(),
            leaders: BTreeSet::new(),
            owner: HashMap::new(),
            todo: BTreeSet::new(),
            steps: 0,
            known,
            again: false,
            holes: BTreeMap::new(),
            used: Used::default(),
        }
    }

    fn id(&mut self, p: Point) -> u32 {
        let n = self.ids.len() as u32 + 1;
        *self.ids.entry(p).or_insert(n)
    }

    /// How a value follows from the selector of a load that it is computed from, if from nothing else.
    fn rows_of(&self, s: &State, e: &Expr) -> Option<(Origin, Vec<(u64, u64)>)> {
        let (id, w) = s.unknown(e)?;
        let (place, table) = self.rows.get(&id)?;
        let rows = table.rows.iter().map(|(k, v)| Some((*k, s.eval(&replace(e, &sym(id, w), *v)).single()?)));
        Some((Origin { place: *place, temp: table.temp }, rows.collect::<Option<_>>()?))
    }

    fn temp(&mut self, p: Place, selector: &Expr) -> Loc {
        let w = selector.width().unwrap_or(64);
        let next = self.tmp + 1;
        let l = *self.temps.entry((p, w)).or_insert(Loc::Tmp(next, w));
        if l == Loc::Tmp(next, w) {
            self.tmp = next;
        }
        l
    }

    /// Asks for the selector of a load, and of the loads that it follows from in turn.
    fn keep(&mut self, mut p: Place) {
        while self.kept.insert(p) {
            self.news += 1;
            let id = self.id(Point::Load(p));
            match self.rows.get(&id).and_then(|r| r.1.after) {
                Some(q) => p = q,
                None => break,
            }
        }
    }

    /// The statements that keep the selectors of the loads in a statement.
    fn keepers(&mut self, at: u64, part: usize, stmt: usize) -> Vec<Stmt> {
        let places: Vec<Place> = self.kept.range((at, part, stmt, 0)..=(at, part, stmt, u32::MAX)).copied().collect();
        let of = |p: Place| {
            let id = self.id(Point::Load(p));
            self.rows.get(&id).map(|(_, t)| Stmt::Set(t.temp, t.selector.clone()))
        };
        let mut out: Vec<Stmt> = places.into_iter().filter_map(of).collect();
        let held = self.held.range((at, part, stmt, 0)..=(at, part, stmt, u32::MAX)).flat_map(|h| h.1);
        out.extend(held.map(|(selector, temp)| Stmt::Set(*temp, selector.clone())));
        out
    }

    /// Asks for the selector of a table whose end is not known.
    fn hold(&mut self, o: &Open) -> Loc {
        let held = self.held.entry(o.place).or_default();
        if let Some((_, temp)) = held.iter().find(|h| h.0 == o.selector) {
            return *temp;
        }
        self.tmp += 1;
        let temp = Loc::Tmp(self.tmp, o.selector.width().unwrap_or(64));
        held.push((o.selector.clone(), temp));
        self.news += 1;
        temp
    }

    /// Where the function begins that an address lies in, as far as the tables of the file tell.
    fn start_of(&mut self, at: u64) -> Option<u64> {
        let (img, entry) = (self.img, self.entry);
        let starts = self.starts.get_or_insert_with(|| {
            img.starts.iter().map(|s| s.0).chain(img.stubs.keys().copied()).chain([entry]).collect()
        });
        starts.range(..=at).next_back().copied()
    }

    /// Whether a jump from `from` to `to` stays in the function, and there is an instruction. Not for its start: a table
    /// with that is rather one of functions.
    fn is_inside(&mut self, from: u64, to: u64) -> bool {
        let own = self.start_of(to);
        own.is_some_and(|a| a < to)
            && (own == Some(self.entry) || own == self.start_of(from))
            && self.img.is_code(to)
            && self.decode(to).is_ok()
    }

    /// Whether one comes to an address if one reads its function from the start, one instruction behind the other. If not,
    /// it is in the middle of an instruction, and compilers make no jump to such a place.
    fn is_in_step(&mut self, at: u64) -> bool {
        self.has_read = true;
        let Some(start) = self.start_of(at) else { return true };
        let (mut seen, mut next) = self.sweeps.remove(&start).unwrap_or((BTreeSet::new(), start));
        while next <= at && seen.len() < 100_000 {
            self.steps += 1;
            seen.insert(next);
            let Some(n) = next.checked_add(length(self.img, next)) else { break };
            next = n;
        }
        // So far away that nobody knows.
        let yes = next <= at || seen.contains(&at);
        self.sweeps.insert(start, (seen, next));
        yes
    }

    /// Whether a table has fewer rows than the index has values, as far as the code shows: one of them leads into the
    /// middle of an instruction of another function. The index of a `match` in Rust is often a byte from memory, and only
    /// its type says that it is never more than 4. Not if everything has to be modelled: then each value has its place.
    fn goes_beyond(&mut self, at: u64, targets: &[u64]) -> bool {
        if !self.read_on || !self.limits.holes || targets.len() < 2 {
            return false;
        }
        let here = [Some(self.entry), self.start_of(at)];
        targets.iter().any(|a| !here.contains(&self.start_of(*a)) && !self.is_in_step(*a))
    }

    /// Notes where a table begins. Another one that was read to an unknown end may have gone on into it.
    fn begin(&mut self, t: Rows) {
        let into = |(r, end): (&Rows, &u64)| r.1 != t.1 && *end > t.0;
        if self.begins.insert(t) && self.read.range(..(t.0, 0)).any(into) {
            self.again = true;
        }
    }

    /// The rows of the table that a jump goes through, for as long as they lead on in this function, if the range of its
    /// index is not known: the target for each index, and where that came to its end. What was read is what the processor
    /// does with these, so a row too many makes nothing wrong, nor does one too few: any other index goes to a place that
    /// is not modelled.
    fn rows_until(&mut self, at: u64, s: &State, to: &Expr) -> Option<Found> {
        let (id, w) = s.unknown(to)?;
        let o = self.open.get(&id)?.clone();
        let bytes = u64::from(o.bytes);
        let base = with_index(&o.addr, 0)?;
        let (low, high) = o.values.bounds();
        let few = o.values.list();
        let many = (low..=high).take(value::MANY).filter(|k| o.values.has(*k));
        let all: Vec<u64> = few.unwrap_or_else(|| many.collect());
        let mut rows: Vec<(u64, u64)> = Vec::new();
        let (mut first, mut end) = (0, 0);
        let mut why = "which is the most that are read";
        // In code that is made to confuse, this may be false of the jump itself. Then it says nothing about the rows.
        let step = self.is_in_step(at);
        for k in all {
            self.steps += 1;
            if !o.parts.iter().all(|(n, v)| v.has(k & full(*n))) {
                if rows.is_empty() {
                    continue;
                }
                why = "as many as a check of a part of the index lets through";
                break;
            }
            let from = with_index(&o.addr, k)?;
            if let Some((k0, _)) = rows.first() {
                if (k - k0).checked_mul(bytes).and_then(|d| d.checked_add(first)) != Some(from) {
                    why = "as many as lie one behind the other";
                    break;
                }
                // Rows for an index that is never there were left out, so another table may also begin between two.
                let other = self.begins.range((end, 0)..=(from, u64::MAX)).any(|r| r.1 != base);
                if other || self.img.begins.range(end..=from).next().is_some() {
                    why = "up to the start of another table";
                    break;
                }
                if self.img.is_table(first) && !self.img.is_table(from) {
                    why = "up to the end that the file gives for it";
                    break;
                }
            }
            let row = self.img.constant(from, o.bytes.into());
            let value = row.map(|b| b.iter().rev().fold(0, |v, b| v << 8 | u64::from(*b)));
            let target = value.and_then(|v| s.eval(&replace(to, &sym(id, w), v)).single());
            let next = from.checked_add(bytes);
            let mut is_good = |t: &u64| self.is_inside(at, *t) && (!step || self.is_in_step(*t));
            let (Some(target), Some(next)) = (target.filter(&mut is_good), next) else {
                why = "up to one that does not lead to an instruction of this function";
                break;
            };
            if rows.is_empty() {
                first = from;
            }
            end = next;
            rows.push((k, target));
        }
        if rows.len() < 2 {
            return None;
        }
        self.used.constants = true;
        let known = self.read.entry((first, base)).or_insert(end);
        *known = end.max(*known);
        self.begin((first, base));
        Some(Found { table: o, rows, why })
    }

    /// The lowest and the highest distance of a place on the stack from the `rsp` of the entry.
    fn place(&self, b: Base, off: i64) -> Option<(i64, i64)> {
        match b {
            Base::Entry(RSP) => Some((off, off)),
            Base::Aligned(n) => {
                let (lo, hi) = (*self.aligned.get(&n)?)?;
                Some((lo.checked_add(off)?, hi.checked_add(off)?))
            }
            _ => None,
        }
    }

    fn refuse<T>(&mut self, at: u64, reason: impl Into<String>) -> Res<T> {
        let instruction = match self.decoded.get(&at) {
            Some(Ok(i)) => crate::print(i),
            _ => String::new(),
        };
        Err(Refusal { addr: at, instruction, reason: reason.into() })
    }

    /// A place that is not modelled. In strict mode that is the end.
    fn hole(&mut self, at: u64, reason: impl Into<String>) -> Res<Key> {
        match self.refuse::<()>(at, reason) {
            Err(r) if self.mode != Mode::Strict => {
                if self.holes.len() < 10_000 {
                    self.holes.entry(at).or_insert(Hole { addr: at, instruction: r.instruction, reason: r.reason });
                }
                Ok(Key::Hole(at))
            }
            Err(e) => Err(e),
            Ok(()) => Ok(Key::Hole(at)),
        }
    }

    pub(crate) fn decode(&mut self, at: u64) -> Result<Instruction, String> {
        if let Some(r) = self.decoded.get(&at) {
            return r.clone();
        }
        let r = decode(self.img, at);
        self.decoded.insert(at, r.clone());
        r
    }

    fn start(&mut self) -> State {
        let mut s = State { df: Some(false), ..State::default() };
        for r in 0..16 {
            let id = self.id(Point::Entry(Loc::Reg(r)));
            self.given.insert(id);
            // Only of these it matters whether they are as at the entry. Of the others something else can be learned.
            if r == RSP || self.img.abi.preserved().contains(&r) {
                s.syms.insert(id, Val::Base(Base::Entry(r), 0));
            }
            s.cells.insert(Loc::Reg(r), Cell::Is(sym(id, 64)));
        }
        let id = self.id(Point::Return);
        s.syms.insert(id, Val::Base(Base::Return, 0));
        s.slots.insert((Base::Entry(RSP), 0), (8, Cell::Is(sym(id, 64))));
        s
    }

    /// Explores everything that can be reached. After that [`Explorer::node`] tells the final form of each node.
    pub fn run(&mut self) -> Res<()> {
        let entry = self.entry;
        if self.img.arch != Arch::X86_64 {
            return self.refuse(entry, "only x86-64 code is lifted");
        }
        if self.img.kind == Kind::Object {
            return self.refuse(entry, "an object file: link it first");
        }
        if self.img.is_go() {
            return self.refuse(entry, "a Go program: its functions have a calling convention of their own");
        }
        if !self.img.is_code(entry) {
            return self.refuse(entry, "there is no code at this address");
        }
        let mut end = self.explore();
        // What was wrong at first may have been too much for the limits.
        while std::mem::take(&mut self.again) && (end.is_ok() || self.has_read) {
            // Every time there is one start less that is taken for another function, or one more that ends a table.
            self.ins.clear();
            self.entries = 0;
            self.visits.clear();
            self.leaders.clear();
            self.owner.clear();
            self.todo.clear();
            self.aligned.clear();
            self.from.clear();
            self.lost.clear();
            self.rows.clear();
            self.results.clear();
            self.pointers.clear();
            self.kept.clear();
            self.held.clear();
            self.read.clear();
            end = self.explore();
        }
        end
    }

    /// Whether a node was explored, so that what is known there is true of every path to it.
    pub fn knows(&self, key: &Key) -> bool {
        self.ins.contains_key(key)
    }

    fn explore(&mut self) -> Res<()> {
        let entry = self.entry;
        let first = self.start();
        self.leaders.insert(entry);
        self.arrive(Key::At(entry, 0), first.into());
        while let Some(key) = self.todo.pop_first() {
            if self.ins.len() > self.limits.blocks {
                return self.refuse(entry, format!("more than {} blocks", self.limits.blocks));
            }
            if self.is_tired() {
                return self.refuse(entry, "too much work for the limits");
            }
            if self.entries > ENTRIES {
                return self.refuse(entry, "too many values to remember for the limits");
            }
            let (_, outs) = self.walk(key)?;
            for (to, s) in outs {
                self.arrive(to, s);
            }
        }
        Ok(())
    }

    /// Counts one step. Tells whether there were more than the limits allow.
    pub(crate) fn is_tired(&mut self) -> bool {
        self.steps += 1;
        self.steps > self.limits.steps
    }

    /// Brings a state to a node and marks the node if it learns something new.
    fn arrive(&mut self, to: Key, s: Rc<State>) {
        if let Key::Hole(_) | Key::Gone | Key::Tail(_) = to {
            self.ins.entry(to).or_default();
            return;
        }
        // A small node that has much to remember is work, too.
        self.steps += s.entries() / 4;
        let mut s = Rc::unwrap_or_clone(s);
        // Temporaries do not outlive their instruction, but for the parts of the same one.
        if let Key::At(_, 0) = to {
            s.cells.retain(|l, _| !matches!(l, Loc::Tmp(..)) || *l == insn::AF);
        }
        let Some(old) = self.ins.get(&to).cloned() else {
            clean(&mut s);
            self.enter(to, s);
            return;
        };
        let visits = self.visits.entry(to).or_insert(0);
        *visits += 1;
        let wide = *visits > 12;
        let new = self.join(to, &old, &s, wide);
        if std::mem::take(&mut self.dropped) || new != old {
            self.enter(to, new);
        }
    }

    /// Sets what is known at a node, which has to be walked again then.
    fn enter(&mut self, to: Key, s: State) {
        self.entries += s.entries();
        self.entries -= self.ins.insert(to, s).map_or(0, |old| old.entries());
        self.todo.insert(to);
    }

    fn join(&mut self, at: Key, a: &State, b: &State, wide: bool) -> State {
        let mut out = State { df: if a.df == b.df { a.df } else { None }, ..State::default() };
        let mut made = BTreeSet::new();
        let mut one = |x: &Cell, y: &Cell, id: u32, w: Width, syms: &mut BTreeMap<u32, Val>| {
            let same = match (x, y) {
                (Cell::Is(e), Cell::Is(f)) => e == f && (!mentions(e, id) || *e == sym(id, w)),
                _ => false,
            };
            if same && !matches!(x, Cell::Is(Expr::Loc(Loc::Tmp(n, _))) if *n == id) {
                return x.clone();
            }
            let (p, q) = (a.cell(x), b.cell(y));
            let v = p.join(&q);
            syms.insert(id, if wide && v != p { v.widen(w) } else { v });
            made.insert(id);
            Cell::Is(sym(id, w))
        };
        for (l, x) in &a.cells {
            if let Some(y) = b.cells.get(l) {
                let id = self.id(Point::Meet(at, *l));
                self.meet_pointers(id, [x, y]);
                out.cells.insert(*l, one(x, y, id, l.width(), &mut out.syms));
            }
        }
        for (k, x) in &a.slots {
            if let Some(y) = b.slots.get(k).filter(|y| y.0 == x.0) {
                let id = self.id(Point::MeetSlot(at, k.0, k.1));
                self.meet_pointers(id, [&x.1, &y.1]);
                out.slots.insert(*k, (x.0, one(&x.1, &y.1, id, x.0 * 8, &mut out.syms)));
            }
        }
        // Kept expressions must not use a symbol that has a new meaning here, but for the one a place has itself.
        let mut used = BTreeSet::new();
        let mut check = |c: &mut Cell, id: u32| {
            let Cell::Is(e) = c else { return };
            let mut own = BTreeSet::new();
            symbols(e, &mut own);
            let itself = matches!(e, Expr::Loc(Loc::Tmp(n, _)) if *n == id);
            if !itself && !own.is_disjoint(&made) {
                let v = a.eval(e).join(&b.eval(e));
                *c = Cell::Within(if wide { v.widen(e.width().unwrap_or(64)) } else { v });
            } else {
                used.extend(own);
            }
        };
        for (l, c) in &mut out.cells {
            check(c, self.id(Point::Meet(at, *l)));
        }
        for (k, c) in &mut out.slots {
            check(&mut c.1, self.id(Point::MeetSlot(at, k.0, k.1)));
        }
        for n in used.difference(&made) {
            let get = |s: &State| s.syms.get(n).cloned();
            if let (Some(p), Some(q)) = (get(a), get(b)) {
                let v = p.join(&q);
                out.syms.insert(*n, if wide && v != p { v.widen(64) } else { v });
            }
        }
        for (e, v) in &a.facts {
            let mut own = BTreeSet::new();
            symbols(e, &mut own);
            if own.is_subset(&used)
                && own.is_disjoint(&made)
                && let Some((_, u)) = b.facts.iter().find(|f| f.0 == *e)
            {
                let j = v.join(u);
                if !wide || j == *v {
                    out.facts.push((e.clone(), j));
                }
            }
        }
        // A check of a part of a register says more than what is left of it in the whole: of `cmp al, 6` that would only be
        // which bits are zero.
        let checked = |s: &State, c: &Cell| match c {
            Cell::Is(Expr::Concat(..)) => true,
            Cell::Is(e) => s.facts.iter().any(|f| matches!(&f.0, Expr::Extract(_, 0, x) if **x == *e)),
            Cell::Within(_) => false,
        };
        for l in (0..16).map(Loc::Reg) {
            let (Some(x), Some(y), Some(Cell::Is(whole))) = (a.cells.get(&l), b.cells.get(&l), out.cells.get(&l))
            else {
                continue;
            };
            let whole = whole.clone();
            let new = matches!(whole, Expr::Loc(Loc::Tmp(n, _)) if made.contains(&n));
            if !new || !(checked(a, x) || checked(b, y)) {
                continue;
            }
            for n in [8, 16, 32] {
                let low = |s: &State, c: &Cell| match c {
                    Cell::Is(e) => s.eval(&value::extract(n - 1, 0, e.clone())),
                    Cell::Within(v) => v.extract(n - 1, 0, 64),
                };
                let old = low(a, x);
                let v = old.join(&low(b, y));
                let part = value::extract(n - 1, 0, whole.clone());
                if (!wide || v == old) && v.is_less(&out.eval(&part)) && out.facts.len() < 32 {
                    out.facts.push((part, v));
                }
            }
        }
        clean(&mut out);
        out
    }

    /// Whether a jump out of the function is a tail call here: the stack and the saved registers are as they were
    /// at the entry, and the return address is on top.
    fn balanced(&self, s: &State) -> bool {
        let slot = s.slots.get(&(Base::Entry(RSP), 0));
        s.reg(RSP) == Val::Base(Base::Entry(RSP), 0)
            && slot.is_some_and(|c| c.0 == 8 && s.cell(&c.1).stands_for(Base::Return))
            && self.img.abi.preserved().iter().all(|r| s.reg(*r).stands_for(Base::Entry(*r)))
            && s.df == Some(false)
    }

    /// The code goes on here without a jump: so no other function begins, whatever a table of the file says.
    fn falls_into(&mut self, at: u64) {
        if self.known.remove(&at) && self.ins.contains_key(&Key::Tail(at)) {
            self.again = true;
        }
    }

    /// The node for an address that control goes to from `from`.
    fn go(&mut self, from: u64, to: u64, s: &State) -> Res<Key> {
        if self.decode(from).is_ok_and(|i| i.next_ip() == to) {
            self.falls_into(to);
        }
        if self.known.contains(&to)
            && !self.img.name_at(to).is_some_and(|n| n.contains(".cold"))
            && self.balanced(s)
            && matches!(self.callee(to), Callee::Function | Callee::Probe(_))
        {
            if self.is_twice_at(to) {
                return self.hole(from, TWICE);
            }
            self.used.tail.insert(to);
            return Ok(Key::Tail(to));
        }
        if !self.img.is_code(to) {
            return self.hole(from, format!("goes to {to:#x}, where there is no code"));
        }
        if self.leaders.insert(to) {
            // Into the middle of a block: that ends here from now on.
            if let Some(b) = self.owner.get(&to).copied() {
                self.todo.insert(b);
            }
        }
        Ok(Key::At(to, 0))
    }

    /// The final form of a node.
    pub fn node(&mut self, key: Key) -> Res<Node> {
        self.walk(key).map(|r| r.0)
    }

    /// Runs a node from its state. Gives its statements, its end, and the states its successors get.
    fn walk(&mut self, key: Key) -> Res<(Node, Outs)> {
        let mut node = Node { stmts: vec![], out: Out::Trap(0), insns: vec![] };
        let (mut at, mut part) = match key {
            Key::At(a, p) => (a, p),
            Key::Hole(_) => {
                node.out = Out::Hole;
                return Ok((node, vec![]));
            }
            // These have no state; the caller writes them out.
            Key::Tail(_) | Key::Gone => return Ok((node, vec![])),
        };
        let leader = at;
        self.open.clear();
        let mut s = self.ins.get(&key).cloned().unwrap_or_default();
        loop {
            self.steps += 1;
            if node.insns.len() > self.limits.insns || self.owner.len() > self.limits.insns {
                return self.refuse(at, format!("more than {} instructions", self.limits.insns));
            }
            if part == 0 {
                if at != leader {
                    let owned = self.owner.get(&at).copied().filter(|b| *b != key && *b != Key::At(at, 0));
                    if self.leaders.contains(&at) || owned.is_some() {
                        // Another block goes on here.
                        if self.leaders.insert(at) {
                            self.todo.extend(owned);
                        }
                        let to = Key::At(at, 0);
                        node.out = Out::Goto(to);
                        return Ok((node, vec![(to, s.into())]));
                    }
                }
                self.owner.insert(at, key);
            }
            let i = match self.decode(at) {
                Ok(i) => i,
                Err(e) => {
                    let to = self.hole(at, e)?;
                    node.out = Out::Goto(to);
                    return Ok((node, vec![(to, s.into())]));
                }
            };
            if part == 0 {
                node.insns.push(i);
            }
            let lifted = match self.lift(&i, &s) {
                Ok(l) => l,
                Err(e) => {
                    let to = self.hole(at, e)?;
                    let through =
                        matches!(i.flow_control(), FlowControl::Next | FlowControl::Call | FlowControl::Interrupt);
                    if self.mode != Mode::View || !through {
                        node.out = Out::Goto(to);
                        return Ok((node, vec![(to, s.into())]));
                    }
                    // For the listing: anything may have changed but the stack pointer.
                    s.cells.retain(|l, _| *l == Loc::Reg(RSP));
                    (at, part) = (i.next_ip(), 0);
                    if !self.img.is_code(at) {
                        node.out = Out::Goto(to);
                        return Ok((node, vec![(to, s.into())]));
                    }
                    continue;
                }
            };
            let Some(p) = lifted.parts.get(part) else {
                return self.refuse(at, "an inner error: a part that does not exist");
            };
            let mut run = Run { x: self, s, at, part, n: 0, stmt: 0, loads: 0 };
            for (n, st) in p.stmts.iter().enumerate() {
                let st = run.fold_stmt(st);
                node.stmts.extend(run.x.keepers(at, part, n));
                (run.stmt, run.loads) = (n, 0);
                run.stmt(&st);
                node.stmts.push(st);
            }
            let end = match &p.end {
                End::If(q, a, b) => End::If(run.fold(q), *a, *b),
                End::Jump(e) => End::Jump(run.fold(e)),
                End::Ret(e) => End::Ret(run.fold(e)),
                End::Call(e) => End::Call(run.fold(e)),
                e => e.clone(),
            };
            s = run.s;
            if let Some(d) = lifted.df {
                s.df = Some(d);
            }
            match &end {
                End::Goto(To::At(next)) if *next == i.next_ip() && self.img.is_code(*next) => {
                    self.falls_into(*next);
                    (at, part) = (*next, 0);
                }
                end => {
                    let outs = self.end(&mut node, end, &i, part, s)?;
                    return Ok((node, outs));
                }
            }
        }
    }

    fn lift(&mut self, i: &Instruction, s: &State) -> Result<insn::Lifted, String> {
        let at = i.ip();
        let l = match self.lifted.get(&(at, s.df)) {
            Some(l) => l.clone(),
            None => {
                let l = insn::lift(i, Ctx { df: s.df, af: self.want_af }, &mut self.tmp);
                self.lifted.insert((at, s.df), l.clone());
                l
            }
        }?;
        if i.is_string_instruction() || i.mnemonic() == Mnemonic::Pushfq {
            self.used.direction = true;
        }
        if l.reads_af {
            self.needs_af = true;
        }
        if !l.needs.is_empty() || i.mnemonic() == Mnemonic::Pushfq {
            self.used.system_flags = true;
        }
        for n in &l.needs {
            let mut run = Run { x: self, s: s.clone(), at, part: usize::MAX, n: 0, stmt: 0, loads: 0 };
            let q = run.read(&n.cond);
            if run.s.eval(&q).single() != Some(1) {
                return Err(n.what.into());
            }
        }
        Ok(l)
    }

    fn end(&mut self, node: &mut Node, end: &End, i: &Instruction, part: usize, s: State) -> Res<Outs> {
        let at = i.ip();
        let to_key = |x: &mut Self, t: &To, s: &State| match t {
            To::Part(p) => Ok(Key::At(at, *p)),
            To::At(a) => x.go(at, *a, s),
        };
        if let End::Goto(To::At(a)) = end
            && i.flow_control() == FlowControl::UnconditionalBranch
            && self.known.contains(a)
            && let Callee::Thunk { to, leaves } = self.callee(*a)
        {
            // The code there only goes on to where a register says.
            let mut run = Run { x: self, s, at, part, n: 1 << 18, stmt: END - 2, loads: 0 };
            if leaves {
                let st = left_below(to);
                run.stmt(&st);
                node.stmts.push(st);
            }
            let s = run.s;
            return self.jump(node, &Expr::reg(to), i, part, s, false);
        }
        match end {
            End::Trap(n) => {
                self.used.traps = true;
                node.out = Out::Trap(*n);
                Ok(vec![])
            }
            End::Goto(t) => {
                let to = to_key(self, t, &s)?;
                node.out = Out::Goto(to);
                Ok(vec![(to, s.into())])
            }
            End::If(q, a, b) => {
                let mut run = Run { x: self, s, at, part, n: 1 << 16, stmt: END, loads: 0 };
                let c = run.read(q);
                let s = run.s;
                if let Some(v) = s.eval(&c).single() {
                    // Written down also when it is clear here: it may not be after a meeting with another path.
                    let s = s.assume(&c, v == 1);
                    let to = to_key(self, if v == 1 { a } else { b }, &s)?;
                    node.out = Out::Goto(to);
                    return Ok(vec![(to, s.into())]);
                }
                let (yes, no) = (s.assume(&c, true), s.assume(&c, false));
                let (a, b) = (to_key(self, a, &yes)?, to_key(self, b, &no)?);
                node.out = if a == b { Out::Goto(a) } else { Out::If(q.clone(), a, b) };
                Ok(vec![(a, yes.into()), (b, no.into())])
            }
            End::Jump(e) | End::Ret(e) => self.jump(node, e, i, part, s, matches!(end, End::Ret(_))),
            End::Call(e) => self.call(node, e, i, part, s),
        }
    }

    fn jump(&mut self, node: &mut Node, e: &Expr, i: &Instruction, part: usize, s: State, ret: bool) -> Res<Outs> {
        let at = i.ip();
        let mut run = Run { x: self, s, at, part, n: 1 << 16, stmt: END, loads: 0 };
        let to = run.read(e);
        let s = run.s;
        let v = s.eval(&to);
        if v.stands_for(Base::Return) {
            node.out = Out::Ret(e.clone());
            return Ok(vec![]);
        }
        if on_stack(&v) {
            return self.unmodelled(node, at, ON_STACK, s);
        }
        let exact = v.list().filter(|l| l.iter().all(|a| self.img.is_code(*a)));
        if exact.as_ref().is_none_or(|l| self.goes_beyond(at, l))
            && let Some(Found { table, rows, why }) = self.rows_until(at, &s, &to)
        {
            let mut reason = String::from(match table.values.list() {
                Some(_) => "jumps through a table, and the index may go beyond its end",
                None => "jumps through a table, and the range of the index is not known",
            });
            // Without holes it ends here, and there may be more rows than were seen up to now.
            if self.mode != Mode::Strict {
                let n = rows.len();
                reason +=
                    &format!(": {n} rows were read from the table itself, {why}; any other index is not modelled");
            }
            let other = self.hole(at, reason)?;
            let mut keys = BTreeMap::new();
            for (_, a) in &rows {
                if !keys.contains_key(a) {
                    keys.insert(*a, self.go(at, *a, &s)?);
                }
            }
            let temp = self.hold(&table);
            node.stmts.extend(self.keepers(at, part, END));
            let cases = rows.iter().filter_map(|(k, a)| Some((*k, *keys.get(a)?))).collect();
            node.out = Out::Switch(index(temp), cases, Some(other));
            self.used.tables.insert(at, keys.keys().copied().collect());
            let s = Rc::new(s);
            return Ok(keys.into_values().chain([other]).map(|k| (k, s.clone())).collect());
        }
        if let Some(list) = exact {
            let mut cases = Vec::new();
            for a in &list {
                cases.push((*a, self.go(at, *a, &s)?));
            }
            if list.len() > 1 {
                self.used.tables.insert(at, list);
                let table = s.unknown(&to).and_then(|(id, _)| self.open.get(&id));
                let row = |k| with_index(&table?.addr, k);
                if let (Some(first), Some(base)) = (table.and_then(|o| row(o.values.bounds().0)), row(0)) {
                    self.begin((first, base));
                }
            }
            let shared = Rc::new(s.clone());
            let outs = cases.iter().map(|c| (c.1, shared.clone())).collect();
            node.out = match cases[..] {
                [(_, k)] => Out::Goto(k),
                _ => match self.rows_of(&s, &to) {
                    // The index says more than the address: without the file one sees where a known one leads.
                    Some((from, rows)) if rows.iter().all(|r| cases.iter().any(|c| c.0 == r.1)) => {
                        self.keep(from.place);
                        node.stmts.extend(self.keepers(at, part, END));
                        let key = |a: u64| cases.iter().find(|c| c.0 == a).map(|c| c.1);
                        let of = rows.iter().filter_map(|(k, a)| Some((*k, key(*a)?))).collect();
                        Out::Switch(index(from.temp), of, None)
                    }
                    _ => Out::Switch(e.clone(), cases, None),
                },
            };
            return Ok(outs);
        }
        let name = self.name_of_slot(i);
        if name.as_ref().is_some_and(|n| callee::is_twice(n)) {
            let k = self.hole(at, TWICE)?;
            node.out = Out::Goto(k);
            return Ok(vec![(k, s.into())]);
        }
        if name.is_some() || self.is_function(&to) {
            if let Some(back) = self.pushed(&s) {
                return self.call_by_hand(
                    node,
                    e,
                    CallSite { addr: at, target: None, name, tail: false },
                    part,
                    s,
                    back,
                );
            }
            // Also for `push rax; ret`, which is the same.
            if self.balanced(&s) {
                self.used.calls.insert(at, CallSite { addr: at, target: None, name, tail: true });
                node.out = Out::Tail(e.clone());
                return Ok(vec![]);
            }
        }
        let k = self.hole(
            at,
            if ret {
                "returns to an address that is computed: neither the return address nor a known target"
            } else {
                "jumps to an address that is computed, and its targets could not be found"
            },
        )?;
        node.out = Out::Goto(k);
        Ok(vec![(k, s.into())])
    }

    /// The import that a jump or call through a slot goes to.
    pub(crate) fn name_of_slot(&self, i: &Instruction) -> Option<String> {
        if i.op0_kind() == OpKind::Memory && i.is_ip_rel_memory_operand() {
            return self.img.import_at_slot(i.memory_displacement64()).map(|n| plain(n).to_string());
        }
        None
    }

    /// Whether an address that is not known is that of another function, as far as one can see. One from a table of the
    /// file may lead back into this one, and so may what lay in its own frame and is not known any more: often that is
    /// the address of the next lines after some arithmetic.
    fn is_function(&self, e: &Expr) -> bool {
        self.is_pointer(e) && !self.is_lost(e) && !self.near_table(e, 4)
    }

    /// A value as it was loaded or handed over, not one that was calculated. Also one of several, and the start of a
    /// function in the tables of the file beside them.
    fn is_pointer(&self, e: &Expr) -> bool {
        match e {
            Expr::Loc(Loc::Tmp(id, _)) => {
                let known = [&self.given, &self.results, &self.pointers];
                self.from.contains_key(id) || known.iter().any(|k| k.contains(id))
            }
            Expr::Ite(_, a, b) => self.is_pointer(a) && self.is_pointer(b),
            Expr::Const(64, v) => self.bounds.contains(&(*v as u64)) || self.known.contains(&(*v as u64)),
            _ => false,
        }
    }

    /// Whether a value was loaded from the function's own frame without knowing what is there.
    fn is_lost(&self, e: &Expr) -> bool {
        let mut ids = BTreeSet::new();
        symbols(e, &mut ids);
        !ids.is_disjoint(&self.lost)
    }

    /// Notes whether a symbol for what two paths bring is the address of a function on both. Once it is none it stays
    /// so, because then the older side is the symbol itself.
    fn meet_pointers(&mut self, id: u32, sides: [&Cell; 2]) {
        let is = |c: &&Cell| match c {
            Cell::Is(e) => self.is_function(e),
            Cell::Within(_) => false,
        };
        if sides.iter().all(is) {
            self.pointers.insert(id);
        } else {
            self.dropped |= self.pointers.remove(&id);
        }
    }

    /// Whether a value comes from a table in the file: then it may lead back into the function.
    fn near_table(&self, e: &Expr, deep: usize) -> bool {
        let mut ids = BTreeSet::new();
        symbols(e, &mut ids);
        ids.iter().filter_map(|n| self.from.get(n)).any(|a| {
            let mut file = false;
            let mut index = false;
            a.visit(&mut |x| match x {
                // Smaller ones are offsets in an object, also where a file is linked for address 0.
                Expr::Const(64, v) => file |= *v >= 0x1000 && self.img.segment_at(*v as u64).is_some(),
                Expr::Bin(BinOp::Mul | BinOp::Shl, ..) => index = true,
                _ => {}
            });
            (file && !matches!(a, Expr::Const(..))) || index || (deep > 0 && self.near_table(a, deep - 1))
        })
    }

    /// The address in the code that lies on top of the stack, if one was put there: a function that is jumped to
    /// returns to it.
    fn pushed(&self, s: &State) -> Option<u64> {
        let Val::Base(b, off) = s.reg(RSP) else { return None };
        let slot = s.slots.get(&(b, off as i64)).filter(|c| b.is_stack() && c.0 == 8)?;
        s.cell(&slot.1).single().filter(|a| s.df == Some(false) && self.img.is_code(*a))
    }

    /// `push back; jmp rax`: the return address is off the stack at a call of the language.
    fn call_by_hand(
        &mut self,
        node: &mut Node,
        e: &Expr,
        site: CallSite,
        part: usize,
        s: State,
        back: u64,
    ) -> Res<Outs> {
        let at = site.addr;
        self.tmp += 1;
        let to = Loc::Tmp(self.tmp, 64);
        let pop = Expr::bin(BinOp::Add, Expr::reg(RSP), Expr::int(64, 8));
        let stmts = [Stmt::Set(to, e.clone()), Stmt::Set(Loc::Reg(RSP), pop)];
        let gone = site.name.clone().filter(|n| callee::is_gone(n));
        let mut run = Run { x: self, s, at, part, n: 1 << 17, stmt: END - 1, loads: 0 };
        stmts.iter().for_each(|p| run.stmt(p));
        run.after_call();
        let s = run.s;
        node.stmts.extend(stmts);
        self.used.calls.insert(at, site);
        let k = match gone {
            Some(n) => {
                self.used.gone.insert(n);
                Key::Gone
            }
            None => self.go(at, back, &s)?,
        };
        node.out = Out::Call(Expr::Loc(to), k);
        Ok(vec![(k, s.into())])
    }

    /// What is called at an address, or None if there is no code.
    fn kind_of(&mut self, target: Option<u64>, next: u64) -> Option<Callee> {
        match target {
            Some(t) if t == next => Some(Callee::Jump),
            Some(t) if self.img.is_code(t) => Some(self.callee(t)),
            Some(_) if self.img.kind != Kind::Raw => None,
            _ => Some(Callee::Function),
        }
    }

    fn call(&mut self, node: &mut Node, e: &Expr, i: &Instruction, part: usize, s: State) -> Res<Outs> {
        let at = i.ip();
        let next = i.next_ip();
        let mut run = Run { x: self, s, at, part, n: 1 << 16, stmt: END, loads: 0 };
        let to = run.read(e);
        let s = run.s;
        if on_stack(&s.eval(&to)) {
            return self.unmodelled(node, at, ON_STACK, s);
        }
        let mut target = s.eval(&to).single();
        let import = self.name_of_slot(i).or_else(|| self.import_at(target?));
        let mut callee = e.clone();
        let mut left = None;
        let mut kind = match &import {
            Some(n) if callee::is_imported_probe(n) => Some(Callee::Probe(&callee::IMPORTED)),
            _ => self.kind_of(target, next),
        };
        // Through one thunk or two to the function that is meant.
        for _ in 0..4 {
            let Some(Callee::Thunk { to, leaves }) = kind else { break };
            if on_stack(&s.reg(to)) {
                return self.unmodelled(node, at, ON_STACK, s);
            }
            left = if leaves { Some(to) } else { left };
            (callee, target) = (Expr::reg(to), s.reg(to).single());
            kind = self.kind_of(target, next);
        }
        let own = target.and_then(|t| self.img.name_at(t)).map(|n| plain(n).to_string());
        let twice = [&own, &import].into_iter().flatten().any(|n| callee::is_twice(n))
            || target.is_some_and(|t| self.is_twice_at(t));
        let name = own.or(import);
        match kind {
            None => {
                let why = format!("calls {:#x}, where there is no code", target.unwrap_or(0));
                return self.unmodelled(node, at, &why, s);
            }
            Some(Callee::Thunk { .. }) => return self.unmodelled(node, at, "a call through a chain of thunks", s),
            Some(Callee::Probe(p)) => {
                let name = name.unwrap_or_else(|| format!("sub_{:x}", target.unwrap_or(0)));
                return self.probe(node, p, name, i, part, s);
            }
            Some(Callee::Jump) => {
                // Not a call: the pushed address is data or changes where `ret` goes.
                let slot = Expr::bin(BinOp::Sub, Expr::reg(RSP), Expr::int(64, 8));
                let mut push = vec![
                    Stmt::Store { bytes: 8, addr: slot.clone(), value: Expr::int(64, next.into()) },
                    Stmt::Set(Loc::Reg(RSP), slot),
                ];
                push.extend(left.map(left_below));
                let mut run = Run { x: self, s, at, part, n: 1 << 17, stmt: END - 1, loads: 0 };
                push.iter().for_each(|p| run.stmt(p));
                let s = run.s;
                node.stmts.extend(push);
                let k = self.go(at, target.unwrap_or(next), &s)?;
                node.out = Out::Goto(k);
                return Ok(vec![(k, s.into())]);
            }
            Some(Callee::Function) => {}
        }
        if twice {
            let k = self.hole(at, TWICE)?;
            // The listing goes on behind it.
            if self.mode != Mode::View {
                node.out = Out::Goto(k);
                return Ok(vec![(k, s.into())]);
            }
        }
        if s.df != Some(false) {
            return self.unmodelled(node, at, "a call while the direction flag may be set", s);
        }
        self.used.calls.insert(at, CallSite { addr: at, target, name: name.clone(), tail: false });
        if self.is_over(i, target, 8) {
            let who = name_or(&self.used.calls[&at]);
            let who = match self.gone_name(i, target) {
                Some(n) if n == who => n,
                Some(n) => format!("{who} (goes on to {n})"),
                // The compiler put nothing there because the callee does not return.
                None => {
                    let what = self.ends_behind(next).unwrap_or("nothing lies");
                    format!("{who} ({what} behind the call at {at:#x})")
                }
            };
            self.used.gone.insert(who);
            node.out = Out::Call(callee, Key::Gone);
            return Ok(vec![(Key::Gone, s.into())]);
        }
        let mut run = Run { x: self, s, at, part, n: 1 << 17, stmt: END - 1, loads: 0 };
        run.after_call();
        let s = run.s;
        let k = if self.img.is_code(next) {
            // Not `go`: the code behind a call is this function's.
            self.falls_into(next);
            if self.leaders.insert(next)
                && let Some(b) = self.owner.get(&next).copied()
            {
                self.todo.insert(b);
            }
            Key::At(next, 0)
        } else {
            self.hole(at, "the code ends behind this call")?
        };
        node.out = Out::Call(callee, k);
        Ok(vec![(k, s.into())])
    }

    /// A stack probe changes nothing that a function computes, so its call is left out. It goes over some bytes below
    /// the stack pointer all the same, and nobody knows the flags afterwards.
    fn probe(
        &mut self,
        node: &mut Node,
        p: &'static callee::Probe,
        name: String,
        i: &Instruction,
        part: usize,
        s: State,
    ) -> Res<Outs> {
        let (at, next) = (i.ip(), i.next_ip());
        if p.writes {
            self.used.probes.insert((name, p.saves.is_some()));
        }
        let mut stmts = Vec::new();
        let left: Vec<Option<Expr>> = match p.saves {
            Some(regs) => std::iter::once(Expr::int(64, next.into()))
                .chain(regs.iter().map(|r| Expr::reg(*r)))
                .map(Some)
                .collect(),
            None => vec![None; 3],
        };
        for (n, value) in left.into_iter().enumerate() {
            let value = value.unwrap_or_else(|| {
                self.tmp += 1;
                stmts.push(Stmt::Havoc(Loc::Tmp(self.tmp, 64)));
                Expr::Loc(Loc::Tmp(self.tmp, 64))
            });
            let addr = Expr::bin(BinOp::Sub, Expr::reg(RSP), Expr::int(64, 8 * (n as u128 + 1)));
            stmts.push(Stmt::Store { bytes: 8, addr, value });
        }
        stmts.extend(p.changes.iter().map(|r| Stmt::Havoc(Loc::Reg(*r))));
        stmts.extend(Flag::ALL.map(|f| Stmt::Havoc(Loc::Flag(f))));
        if self.want_af {
            stmts.push(Stmt::Havoc(insn::AF));
        }
        let mut run = Run { x: self, s, at, part, n: 1 << 17, stmt: END - 1, loads: 0 };
        stmts.iter().for_each(|p| run.stmt(p));
        let s = run.s;
        node.stmts.extend(stmts);
        let k = self.go(at, next, &s)?;
        node.out = Out::Goto(k);
        Ok(vec![(k, s.into())])
    }

    /// What else begins here, perhaps after some padding, if the file says so.
    pub(crate) fn ends_behind(&mut self, mut at: u64) -> Option<&'static str> {
        for _ in 0..16 {
            if at != self.entry && self.bounds.contains(&at) {
                return Some("another function begins");
            }
            if self.img.is_table(at) {
                return Some("a table begins");
            }
            match self.decode(at) {
                Ok(i) if i.mnemonic() == Mnemonic::Nop => at = i.next_ip(),
                _ => return None,
            }
        }
        None
    }

    fn unmodelled(&mut self, node: &mut Node, at: u64, why: &str, s: State) -> Res<Outs> {
        let k = self.hole(at, why)?;
        node.out = Out::Goto(k);
        Ok(vec![(k, s.into())])
    }

    pub fn insn_count(&self) -> usize {
        self.owner.len()
    }
}

fn name_or(c: &CallSite) -> String {
    match (&c.name, c.target) {
        (Some(n), _) => n.clone(),
        (None, Some(t)) => format!("sub_{t:x}"),
        (None, None) => format!("the one called at {:#x}", c.addr),
    }
}

/// Forgets symbols that nothing uses.
fn clean(s: &mut State) {
    let mut used = BTreeSet::new();
    for c in s.cells.values().chain(s.slots.values().map(|s| &s.1)) {
        if let Cell::Is(e) = c {
            symbols(e, &mut used);
        }
    }
    s.facts.retain(|f| {
        let mut own = BTreeSet::new();
        symbols(&f.0, &mut own);
        own.is_subset(&used)
    });
    s.syms.retain(|n, _| used.contains(n));
}

/// Refuses prefixes that contradict each other or are at the wrong place: processors, emulators and disassemblers do
/// different things with them.
fn prefixes(bytes: &[u8], i: &Instruction) -> Result<(), String> {
    let n =
        bytes.iter().take_while(|b| matches!(b, 0x26 | 0x2e | 0x36 | 0x3e | 0x64..=0x67 | 0xf0 | 0xf2 | 0xf3)).count();
    let (before, rest) = bytes.split_at(n);
    let has = |p: u8| before.contains(&p);
    let rex = rest.first().copied().filter(|b| b & 0xf0 == 0x40);
    let code = if rex.is_some() { rest.get(1..).unwrap_or(&[]) } else { rest };
    let size = has(0x66);
    let rep = has(0xf2) || has(0xf3);
    let differs = |what: &str| Err(format!("{what}, on which processors and emulators differ"));
    if rex.is_some()
        && matches!(code.first(), Some(0x26 | 0x2e | 0x36 | 0x3e | 0x40..=0x4f | 0x64..=0x67 | 0xf0 | 0xf2 | 0xf3))
    {
        return differs("a REX prefix in front of another prefix");
    }
    if i.encoding() != EncodingKind::Legacy && (rex.is_some() || size || rep || has(0xf0)) {
        return differs("a prefix in front of a VEX prefix");
    }
    if has(0xf2) && has(0xf3) {
        return differs("both repeat prefixes");
    }
    let wanted = matches!(i.code().op_code().mandatory_prefix(), MandatoryPrefix::PF2 | MandatoryPrefix::PF3)
        || i.is_string_instruction()
        || i.mnemonic() == Mnemonic::Pause;
    // `rep ret` for old branch predictors, and the prefixes of bounds checks before jumps and calls.
    let branch = matches!(
        i.flow_control(),
        FlowControl::Return
            | FlowControl::ConditionalBranch
            | FlowControl::UnconditionalBranch
            | FlowControl::Call
            | FlowControl::IndirectBranch
            | FlowControl::IndirectCall
    );
    if rep && !wanted && !branch {
        return differs("a repeat prefix without a meaning here");
    }
    let counts = matches!(i.mnemonic(), Mnemonic::Popcnt | Mnemonic::Tzcnt | Mnemonic::Lzcnt);
    if size && rep && code.first() == Some(&0x0f) && !(counts && rex.is_none_or(|r| r & 8 == 0)) {
        return differs("an operand size prefix together with a repeat prefix");
    }
    // `f3 41 90` does nothing on processors of Intel, and exchanges eax and r8d on those of AMD.
    if i.mnemonic() == Mnemonic::Pause && rex.is_some_and(|r| r & 1 != 0) {
        return differs("a pause with a REX.B prefix");
    }
    // Newer processors ignore it, and to an Intel Core i7-8700B it is no instruction.
    if i.mnemonic() == Mnemonic::Movbe && size && rex.is_some_and(|r| r & 8 != 0) {
        return differs("a movbe of 64 bits with an operand size prefix");
    }
    // Intel ignores it, AMD takes 16-bit targets.
    if i.flow_control() != FlowControl::Next && size && rex.is_none_or(|r| r & 8 == 0) {
        return differs("a jump with an operand size prefix");
    }
    Ok(())
}

/// Decodes the instruction at an address, from bytes that are all known.
pub(crate) fn decode(img: &Image, at: u64) -> Result<Instruction, String> {
    let mut buf = [0u8; 15];
    // Fewer than 15 bytes may be left.
    let mut n = 0;
    for len in (1..=15).rev() {
        if at.checked_add(len as u64 - 1).is_some_and(|e| img.is_code(e)) && img.read(at, &mut buf[..len]).is_some() {
            n = len;
            break;
        }
    }
    if n == 0 {
        return Err("no code that can be read".into());
    }
    let i = Decoder::with_ip(64, &buf[..n], at, DecoderOptions::NONE).decode();
    if i.is_invalid() {
        return Err("not an instruction".into());
    }
    prefixes(&buf[..n], &i)?;
    Ok(i)
}

/// How many bytes the instruction at an address has, or one if there is none.
fn length(img: &Image, at: u64) -> u64 {
    let mut buf = [0u8; 15];
    for len in (1..=15).rev() {
        if img.read(at, &mut buf[..len]).is_some() {
            let i = Decoder::with_ip(64, &buf[..len], at, DecoderOptions::NONE).decode();
            return if i.is_invalid() { 1 } else { i.len() as u64 };
        }
    }
    1
}

pub(crate) fn term(t: &Out, number: impl Fn(&Key) -> usize, stray: usize) -> Term {
    match t {
        Out::Goto(k) => Term::Goto(number(k)),
        Out::If(q, a, b) => Term::If(q.clone(), number(a), number(b)),
        Out::Switch(e, cases, other) => {
            let cases = cases.iter().map(|(v, k)| (*v, number(k))).collect();
            Term::Switch(e.clone(), cases, other.as_ref().map_or(stray, number))
        }
        Out::Call(e, k) => Term::Call(e.clone(), number(k)),
        Out::Ret(e) => Term::Ret(e.clone()),
        Out::Trap(n) => Term::Trap(*n),
        Out::Tail(_) | Out::Hole => Term::Trap(crate::TRAP_HOLE),
    }
}

pub(crate) fn abi_name(a: Abi) -> &'static str {
    match a {
        Abi::SysV => "the System V calling convention",
        Abi::Windows => "the Windows x64 calling convention",
    }
}
