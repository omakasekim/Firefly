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

use firefly_ir::{Abi, BinOp, CmpOp, Expr, Loc, RSP, Stmt, Term, UnOp, Width};
use iced_x86::{
    Decoder, DecoderOptions, EncodingKind, FlowControl, Instruction, MandatoryPrefix, Mnemonic, OpKind, Register,
};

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
    Switch(Expr, Vec<(u64, Key)>),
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
    img: &'a Image,
    entry: u64,
    limits: &'a Limits,
    mode: Mode,
    pub want_af: bool,
    /// An instruction asked for the auxiliary carry flag, which was not kept.
    pub needs_af: bool,
    ids: HashMap<Point, u32>,
    /// The address a symbol was loaded from.
    from: HashMap<u32, Expr>,
    /// For loads from the file: how they follow from an index.
    rows: HashMap<u32, (Place, Table)>,
    results: BTreeSet<u32>,
    temps: HashMap<(Place, Width), Loc>,
    /// The loads whose selectors a jump needs. When there are new ones the nodes have to be written again.
    pub kept: BTreeSet<Place>,
    /// For a symbol that is `rsp` rounded down: the lowest and highest distance from the `rsp` of the entry.
    aligned: BTreeMap<u32, Option<(i64, i64)>>,
    lifted: HashMap<(u64, Option<bool>), Result<insn::Lifted, String>>,
    decoded: HashMap<u64, Result<Instruction, String>>,
    tmp: u32,
    pub ins: BTreeMap<Key, State>,
    visits: HashMap<Key, u32>,
    leaders: BTreeSet<u64>,
    owner: HashMap<u64, Key>,
    todo: BTreeSet<Key>,
    steps: usize,
    known: BTreeSet<u64>,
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
    pub probe: bool,
    pub gone: BTreeSet<String>,
    pub tail: BTreeSet<u64>,
}

fn sym(id: u32, w: Width) -> Expr {
    Expr::Loc(Loc::Tmp(id, w))
}

fn size(e: &Expr) -> usize {
    let mut n = 0;
    e.visit(&mut |_| n += 1);
    n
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

    fn cell(&self, c: &Cell) -> Val {
        match c {
            Cell::Is(e) => self.eval(e),
            Cell::Within(v) => v.clone(),
        }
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
                Expr::Zext(_, x) => {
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
                // One of the two holds.
                x.iter().filter_map(|(e, v)| y.iter().find(|f| f.0 == *e).map(|f| (e.clone(), v.join(&f.1)))).collect()
            }
            Expr::Cmp(op, a, b) => {
                let w = a.width().unwrap_or(128);
                if w > 64 {
                    return vec![];
                }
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
                out.into_iter()
                    .filter(|(_, v)| !matches!(v, Val::Any | Val::Base(..)))
                    .map(|(e, v)| self.inner((**e).clone(), v))
                    .collect()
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
        let mut choices = Vec::new();
        program.visit(&mut |e| {
            if let Expr::Bin(BinOp::Shl | BinOp::Mul, x, k) = e
                && matches!(**k, Expr::Const(..))
            {
                choices.push((**x).clone());
            }
        });
        program.visit(&mut |e| {
            if let Expr::Bin(BinOp::Add, x, y) = e {
                choices.extend([x, y].into_iter().filter(|x| matches!(***x, Expr::Loc(_))).map(|x| (**x).clone()));
            }
        });
        choices.push(program.clone());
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

    fn load(&mut self, n: u8, a: Expr, place: Place, program: &Expr) -> Expr {
        let w = n * 8;
        let at = self.s.eval(&a);
        if let Val::Base(b, off) = at
            && b.is_stack()
        {
            let off = off as i64;
            // Inside a slot that was written as a whole.
            let found = self
                .s
                .slots
                .range((b, off.saturating_sub(15))..=(b, off))
                .find(|((_, o), (k, _))| i128::from(*o) + i128::from(*k) >= i128::from(off) + i128::from(n))
                .map(|((_, o), (k, c))| ((off - o) as u8, *k, c.clone()));
            match found {
                Some((skip, _, Cell::Is(e))) => return value::extract(skip * 8 + w - 1, skip * 8, e),
                Some((skip, k, Cell::Within(v))) => {
                    let v = v.extract(skip * 8 + w - 1, skip * 8, k * 8);
                    return self.fresh(w, v);
                }
                None => {}
            }
            let e = self.fresh(w, top(w));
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
        let e = self.renew(id, w, v);
        self.origin(&e, a);
        e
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

    /// Whether a slot keeps its value when the program writes to an unknown address or calls a function: saved
    /// registers and the return address. This is an assumption that the result names.
    fn is_protected(&self, s: &Slot) -> bool {
        match self.s.cell(&s.1) {
            Val::Base(Base::Return, 0) => s.0 == 8,
            Val::Base(Base::Entry(r), 0) => s.0 == 8 && r != RSP && self.x.img.abi.preserved().contains(&r),
            _ => false,
        }
    }

    fn forget(&mut self) {
        let keep: Vec<bool> = self.s.slots.values().map(|s| self.is_protected(s)).collect();
        let mut it = keep.into_iter();
        self.s.slots.retain(|_, _| it.next().unwrap_or(false));
    }

    fn store(&mut self, n: u8, a: &Expr, v: Cell) {
        match self.s.eval(a) {
            Val::Base(b, off) if b.is_stack() => {
                let off = off as i64;
                let new = self.x.place(b, off);
                let x = &self.x;
                self.s.slots.retain(|(c, o), (k, _)| {
                    if *c == b {
                        return i128::from(*o) + i128::from(*k) <= i128::from(off)
                            || i128::from(off) + i128::from(n) <= i128::from(*o);
                    }
                    match (new, x.place(*c, *o)) {
                        (Some((lo, hi)), Some((l, h))) => {
                            i128::from(h) + i128::from(*k) <= i128::from(lo)
                                || i128::from(hi) + i128::from(n) <= i128::from(l)
                        }
                        _ => false,
                    }
                });
                self.slot(b, off, n, v);
            }
            // The file's own memory is not the stack.
            Val::Set(v) if v.iter().all(|a| self.x.img.segment_at(*a).is_some()) => {}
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
        // Below the stack pointer the callee has its own frame.
        if let Val::Base(b, off) = self.s.reg(RSP)
            && b.is_stack()
        {
            let top = self.x.place(b, off as i64);
            let x = &self.x;
            self.s.slots.retain(|(c, o), _| match (top, x.place(*c, *o)) {
                (Some((_, hi)), Some((lo, _))) => lo >= hi,
                _ => false,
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

/// An expression with a number in place of one that occurs in it.
fn replace(e: &Expr, old: &Expr, new: u64) -> Expr {
    if e == old {
        return Expr::int(e.width().unwrap_or(64), new.into());
    }
    let f = |e: &Expr| replace(e, old, new);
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

/// Functions that do not come back. Of an import by ordinal the name is not known, and then the code behind the call
/// is followed, which is never wrong.
const GONE: [&str; 26] = [
    "abort",
    "exit",
    "_exit",
    "_Exit",
    "quick_exit",
    "__stack_chk_fail",
    "__stack_chk_fail_local",
    "__assert_fail",
    "__assert_rtn",
    "__assert",
    "__fortify_fail",
    "__chk_fail",
    "__cxa_throw",
    "__cxa_rethrow",
    "__cxa_bad_cast",
    "_ZSt9terminatev",
    "_Unwind_Resume",
    "longjmp",
    "_longjmp",
    "siglongjmp",
    "pthread_exit",
    "ExitProcess",
    "ExitThread",
    "FatalExit",
    "RtlFailFast",
    "__report_gsfailure",
];

/// Only touches the pages of a large frame and keeps all registers.
const PROBES: [&str; 5] = ["__chkstk", "___chkstk", "___chkstk_ms", "__chkstk_ms", "__chkstk_darwin"];

fn plain(name: &str) -> &str {
    name.split('@').next().unwrap_or(name)
}

impl<'a> Explorer<'a> {
    pub fn new(img: &'a Image, entry: u64, limits: &'a Limits, mode: Mode, want_af: bool) -> Explorer<'a> {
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
            rows: HashMap::new(),
            results: BTreeSet::new(),
            temps: HashMap::new(),
            kept: BTreeSet::new(),
            aligned: BTreeMap::new(),
            lifted: HashMap::new(),
            decoded: HashMap::new(),
            tmp: 0,
            ins: BTreeMap::new(),
            visits: HashMap::new(),
            leaders: BTreeSet::new(),
            owner: HashMap::new(),
            todo: BTreeSet::new(),
            steps: 0,
            known,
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
        let mut ids = BTreeSet::new();
        symbols(e, &mut ids);
        let mut open = ids.into_iter().filter(|n| s.syms.get(n).and_then(Val::single).is_none());
        let (Some(id), None) = (open.next(), open.next()) else { return None };
        let (place, table) = self.rows.get(&id)?;
        let mut w = 64;
        e.visit(&mut |x| {
            if let Expr::Loc(Loc::Tmp(n, k)) = x
                && *n == id
            {
                w = *k;
            }
        });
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
        places.into_iter().filter_map(of).collect()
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

    fn decode(&mut self, at: u64) -> Result<Instruction, String> {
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
            s.syms.insert(id, Val::Base(Base::Entry(r), 0));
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
        let first = self.start();
        self.leaders.insert(entry);
        self.arrive(Key::At(entry, 0), first);
        while let Some(key) = self.todo.pop_first() {
            if self.ins.len() > self.limits.blocks {
                return self.refuse(entry, format!("more than {} blocks", self.limits.blocks));
            }
            if self.steps > self.limits.steps {
                return self.refuse(entry, "too much work for the limits");
            }
            let (_, outs) = self.walk(key)?;
            for (to, s) in outs {
                self.arrive(to, s);
            }
        }
        Ok(())
    }

    /// Brings a state to a node and marks the node if it learns something new.
    fn arrive(&mut self, to: Key, mut s: State) {
        if let Key::Hole(_) | Key::Gone | Key::Tail(_) = to {
            self.ins.entry(to).or_default();
            return;
        }
        // Temporaries do not outlive their instruction, but for the parts of the same one.
        if let Key::At(_, 0) = to {
            s.cells.retain(|l, _| !matches!(l, Loc::Tmp(..)) || *l == insn::AF);
        }
        let Some(old) = self.ins.get(&to).cloned() else {
            clean(&mut s);
            self.ins.insert(to, s);
            self.todo.insert(to);
            return;
        };
        let visits = self.visits.entry(to).or_insert(0);
        *visits += 1;
        let wide = *visits > 12;
        let new = self.join(to, &old, &s, wide);
        if new != old {
            self.ins.insert(to, new);
            self.todo.insert(to);
        }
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
                out.cells.insert(*l, one(x, y, id, l.width(), &mut out.syms));
            }
        }
        for (k, x) in &a.slots {
            if let Some(y) = b.slots.get(k).filter(|y| y.0 == x.0) {
                let id = self.id(Point::MeetSlot(at, k.0, k.1));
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
        clean(&mut out);
        out
    }

    /// Whether a jump out of the function is a tail call here: the stack and the saved registers are as they were
    /// at the entry, and the return address is on top.
    fn balanced(&self, s: &State) -> bool {
        let slot = s.slots.get(&(Base::Entry(RSP), 0));
        s.reg(RSP) == Val::Base(Base::Entry(RSP), 0)
            && slot.is_some_and(|c| c.0 == 8 && s.cell(&c.1) == Val::Base(Base::Return, 0))
            && self.img.abi.preserved().iter().all(|r| s.reg(*r) == Val::Base(Base::Entry(*r), 0))
            && s.df == Some(false)
    }

    /// The node for an address that control goes to from `from`.
    fn go(&mut self, from: u64, to: u64, s: &State) -> Res<Key> {
        if self.known.contains(&to) && !self.img.name_at(to).is_some_and(|n| n.contains(".cold")) && self.balanced(s) {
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
    fn walk(&mut self, key: Key) -> Res<(Node, Vec<(Key, State)>)> {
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
                        return Ok((node, vec![(to, s)]));
                    }
                }
                self.owner.insert(at, key);
            }
            let i = match self.decode(at) {
                Ok(i) => i,
                Err(e) => {
                    let to = self.hole(at, e)?;
                    node.out = Out::Goto(to);
                    return Ok((node, vec![(to, s)]));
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
                        return Ok((node, vec![(to, s)]));
                    }
                    // For the listing: anything may have changed but the stack pointer.
                    s.cells.retain(|l, _| *l == Loc::Reg(RSP));
                    (at, part) = (i.next_ip(), 0);
                    if !self.img.is_code(at) {
                        node.out = Out::Goto(to);
                        return Ok((node, vec![(to, s)]));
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
        if i.is_string_instruction() {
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

    fn end(&mut self, node: &mut Node, end: &End, i: &Instruction, part: usize, s: State) -> Res<Vec<(Key, State)>> {
        let at = i.ip();
        let to_key = |x: &mut Self, t: &To, s: &State| match t {
            To::Part(p) => Ok(Key::At(at, *p)),
            To::At(a) => x.go(at, *a, s),
        };
        match end {
            End::Trap(n) => {
                node.out = Out::Trap(*n);
                Ok(vec![])
            }
            End::Goto(t) => {
                let to = to_key(self, t, &s)?;
                node.out = Out::Goto(to);
                Ok(vec![(to, s)])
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
                    return Ok(vec![(to, s)]);
                }
                let (yes, no) = (s.assume(&c, true), s.assume(&c, false));
                let (a, b) = (to_key(self, a, &yes)?, to_key(self, b, &no)?);
                node.out = if a == b { Out::Goto(a) } else { Out::If(q.clone(), a, b) };
                Ok(vec![(a, yes), (b, no)])
            }
            End::Jump(e) | End::Ret(e) => self.jump(node, e, i, part, s, matches!(end, End::Ret(_))),
            End::Call(e) => self.call(node, e, i, part, s),
        }
    }

    fn jump(
        &mut self,
        node: &mut Node,
        e: &Expr,
        i: &Instruction,
        part: usize,
        s: State,
        ret: bool,
    ) -> Res<Vec<(Key, State)>> {
        let at = i.ip();
        let mut run = Run { x: self, s, at, part, n: 1 << 16, stmt: END, loads: 0 };
        let to = run.read(e);
        let s = run.s;
        let v = s.eval(&to);
        if v == Val::Base(Base::Return, 0) {
            node.out = Out::Ret(e.clone());
            return Ok(vec![]);
        }
        if let Some(list) = v.list().filter(|l| l.iter().all(|a| self.img.is_code(*a))) {
            let mut cases = Vec::new();
            for a in &list {
                cases.push((*a, self.go(at, *a, &s)?));
            }
            if list.len() > 1 {
                self.used.tables.insert(at, list);
            }
            let outs = cases.iter().map(|c| (c.1, s.clone())).collect();
            node.out = match cases[..] {
                [(_, k)] => Out::Goto(k),
                _ => match self.rows_of(&s, &to) {
                    // The index says more than the address: without the file one sees where a known one leads.
                    Some((from, rows)) if rows.iter().all(|r| cases.iter().any(|c| c.0 == r.1)) => {
                        self.keep(from.place);
                        node.stmts.extend(self.keepers(at, part, END));
                        let key = |a: u64| cases.iter().find(|c| c.0 == a).map(|c| c.1);
                        let of = rows.iter().filter_map(|(k, a)| Some((*k, key(*a)?))).collect();
                        Out::Switch(Expr::Loc(from.temp), of)
                    }
                    _ => Out::Switch(e.clone(), cases),
                },
            };
            return Ok(outs);
        }
        let known = self.name_of_slot(i).is_some();
        if !ret && self.balanced(&s) && (known || self.is_pointer(&to)) && (known || !self.near_table(&to, 4)) {
            self.used.calls.insert(at, CallSite { addr: at, target: None, name: self.name_of_slot(i), tail: true });
            node.out = Out::Tail(e.clone());
            return Ok(vec![]);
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
        Ok(vec![(k, s)])
    }

    /// The import that a jump or call through a slot goes to.
    fn name_of_slot(&self, i: &Instruction) -> Option<String> {
        if i.op0_kind() == OpKind::Memory && i.is_ip_rel_memory_operand() {
            return self.img.import_at_slot(i.memory_displacement64()).map(|n| plain(n).to_string());
        }
        None
    }

    /// A value as it was loaded or handed over, not one that was calculated.
    fn is_pointer(&self, e: &Expr) -> bool {
        let Expr::Loc(Loc::Tmp(id, _)) = e else { return false };
        let entry = |r| self.ids.get(&Point::Entry(Loc::Reg(r))) == Some(id);
        self.from.contains_key(id) || self.results.contains(id) || (0..16).any(entry)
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

    fn call(&mut self, node: &mut Node, e: &Expr, i: &Instruction, part: usize, s: State) -> Res<Vec<(Key, State)>> {
        let at = i.ip();
        let next = i.next_ip();
        let mut run = Run { x: self, s, at, part, n: 1 << 16, stmt: END, loads: 0 };
        let to = run.read(e);
        let s = run.s;
        let target = s.eval(&to).single();
        let mut callee = e.clone();
        let mut name = self.name_of_slot(i);
        if let Some(t) = target {
            name = name.or_else(|| self.img.name_at(t).map(|n| plain(n).to_string()));
            let bare = name.as_deref().unwrap_or("");
            if PROBES.contains(&bare) {
                self.used.probe = true;
                let k = self.go(at, next, &s)?;
                node.out = Out::Goto(k);
                return Ok(vec![(k, s)]);
            }
            if let Some(r) = bare.strip_prefix("__x86_indirect_thunk_").or(bare.strip_prefix("__llvm_retpoline_")) {
                match firefly_ir::REGS.iter().position(|x| *x == r) {
                    Some(r) => callee = Expr::reg(r as u8),
                    None => return self.unmodelled(node, at, "a call through an unknown thunk", s),
                }
            } else if t == next || (self.img.is_code(t) && self.drops_return(t)) {
                // Not a call: the pushed address is data or changes where `ret` goes.
                let slot = Expr::bin(BinOp::Sub, Expr::reg(RSP), Expr::int(64, 8));
                let push = [
                    Stmt::Store { bytes: 8, addr: slot.clone(), value: Expr::int(64, next.into()) },
                    Stmt::Set(Loc::Reg(RSP), slot),
                ];
                let mut run = Run { x: self, s, at, part, n: 1 << 17, stmt: END - 1, loads: 0 };
                push.iter().for_each(|p| run.stmt(p));
                let s = run.s;
                node.stmts.extend(push);
                let k = self.go(at, t, &s)?;
                node.out = Out::Goto(k);
                return Ok(vec![(k, s)]);
            } else if !self.img.is_code(t) && self.img.kind != Kind::Raw {
                return self.unmodelled(node, at, &format!("calls {t:#x}, where there is no code"), s);
            }
        }
        if s.df != Some(false) {
            return self.unmodelled(node, at, "a call while the direction flag may be set", s);
        }
        self.used.calls.insert(at, CallSite { addr: at, target, name: name.clone(), tail: false });
        if let Some(n) = name.filter(|n| GONE.contains(&n.as_str())) {
            self.used.gone.insert(n);
            node.out = Out::Call(callee, Key::Gone);
            return Ok(vec![(Key::Gone, s)]);
        }
        if self.ends_behind(next) {
            // The compiler put nothing there because the callee does not return.
            let who = name_or(&self.used.calls[&at]);
            self.used.gone.insert(format!("{who} (another function begins behind the call at {at:#x})"));
            node.out = Out::Call(callee, Key::Gone);
            return Ok(vec![(Key::Gone, s)]);
        }
        let mut run = Run { x: self, s, at, part, n: 1 << 17, stmt: END - 1, loads: 0 };
        run.after_call();
        let s = run.s;
        let k = if self.img.is_code(next) {
            // Not `go`: the code behind a call is this function's.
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
        Ok(vec![(k, s)])
    }

    /// Whether the tables of the file say that another function begins here, perhaps after some padding.
    fn ends_behind(&mut self, mut at: u64) -> bool {
        for _ in 0..16 {
            if at != self.entry && self.bounds.contains(&at) {
                return true;
            }
            match self.decode(at) {
                Ok(i) if i.mnemonic() == Mnemonic::Nop => at = i.next_ip(),
                _ => return false,
            }
        }
        false
    }

    fn unmodelled(&mut self, node: &mut Node, at: u64, why: &str, s: State) -> Res<Vec<(Key, State)>> {
        let k = self.hole(at, why)?;
        node.out = Out::Goto(k);
        Ok(vec![(k, s)])
    }

    /// Whether the code at a call's target takes or changes the return address before it could return: then the
    /// call is a jump in disguise. Looks at a few instructions in a straight line. If it says no by mistake, the
    /// callee breaks the calling convention, which the result names as an assumption.
    fn drops_return(&mut self, mut at: u64) -> bool {
        let mut depth = 0i64;
        for _ in 0..24 {
            let Ok(i) = self.decode(at) else { return false };
            for n in 0..i.op_count() {
                if i.op_kind(n) == OpKind::Memory
                    && i.memory_base() == Register::RSP
                    && i.memory_index() == Register::None
                    && i.mnemonic() != Mnemonic::Lea
                    && i.mnemonic() != Mnemonic::Nop
                {
                    let d = i.memory_displacement64() as i64;
                    let from = if i.mnemonic() == Mnemonic::Pop { depth - 8 } else { depth };
                    let size = match i.memory_size().size() {
                        0 => 8,
                        n => n as i64,
                    };
                    if d < from.saturating_add(8) && d.saturating_add(size) > from {
                        return true;
                    }
                }
            }
            match i.mnemonic() {
                Mnemonic::Lea if i.op0_register() == Register::RSP => {
                    if i.memory_base() != Register::RSP || i.memory_index() != Register::None {
                        return false;
                    }
                    depth -= i.memory_displacement64() as i64;
                }
                Mnemonic::Add | Mnemonic::Sub
                    if i.op0_register() == Register::RSP && i.op0_kind() == OpKind::Register =>
                {
                    let Ok(n) = i.try_immediate(1) else { return false };
                    depth += if i.mnemonic() == Mnemonic::Sub { n as i64 } else { -(n as i64) };
                }
                Mnemonic::Leave | Mnemonic::Enter => return false,
                _ if i.is_stack_instruction() && i.flow_control() == FlowControl::Next => {
                    depth -= i64::from(i.stack_pointer_increment());
                }
                _ if i.op_count() > 0
                    && i.op0_kind() == OpKind::Register
                    && i.op0_register().full_register() == Register::RSP
                    && !matches!(i.mnemonic(), Mnemonic::Cmp | Mnemonic::Test) =>
                {
                    return false;
                }
                _ => {}
            }
            if depth < 0 {
                return true;
            }
            at = match i.flow_control() {
                FlowControl::Next => i.next_ip(),
                FlowControl::UnconditionalBranch if i.op0_kind() == OpKind::NearBranch64 => i.near_branch_target(),
                _ => return false,
            };
        }
        false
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

pub(crate) fn term(t: &Out, number: impl Fn(&Key) -> usize, stray: usize) -> Term {
    match t {
        Out::Goto(k) => Term::Goto(number(k)),
        Out::If(q, a, b) => Term::If(q.clone(), number(a), number(b)),
        Out::Switch(e, cases) => Term::Switch(e.clone(), cases.iter().map(|(v, k)| (*v, number(k))).collect(), stray),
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
