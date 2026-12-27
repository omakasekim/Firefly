//! Turns a proof into questions for a solver. If every question has the answer "impossible", the proof holds.
//!
//! This module, with [`crate::term`] and [`crate::mba`], is what has to be right; the search may be as wrong as it
//! likes. The argument is written down in `docs/proof.md`, and the names there are the names here.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;

use firefly_ir::{Abi, BinOp, CmpOp, Expr, Flag, Function, Loc, RSP, Seg, Stmt, Term, UnOp, Width};
use serde::{Deserialize, Serialize};

use crate::bounded::Bound;
use crate::mba::{Merge, Normal};
use crate::proof::{Call, Def, Edge, How, Item, Memory, Op, Proof, Relation, STACK, Side, Site, Value};
use crate::term::{MEM, Node, T, Terms};

/// Why there are no questions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The frame cannot be kept apart as [`Proof::memory`] says: its address is used or given away.
    Frame(String),
    /// A value that depends on the stack pointer is where the relation says that there is none. The definition of
    /// this cut (or the frame of a side) has to be weakened.
    Taint(usize, Tainted),
    /// A write to the frame that [`Proof::written`] does not name.
    Unwritten(Side, i64, u8),
    /// A call, as a number in [`Proof::calls`], whose callee may write up to this offset, and [`Call::dead`] does not
    /// say so.
    Dead(usize, i64),
    /// The proof does not fit the functions.
    Shape(String),
    TooLarge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tainted {
    Def(usize),
    Frame(Side),
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Refusal::Frame(s) | Refusal::Shape(s) => f.write_str(s),
            Refusal::Taint(c, _) => write!(f, "cut {c} hides that a value depends on the stack pointer"),
            Refusal::Unwritten(_, off, n) => write!(f, "a write of {n} bytes at sp + {off} that the proof leaves out"),
            Refusal::Dead(_, off) => write!(f, "a call that leaves the stack up to sp + {off} to the callee, unnamed"),
            Refusal::TooLarge => f.write_str("the formulas become too large"),
        }
    }
}

/// What has to be shown for one goal, and what the search may do if it cannot be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tag {
    /// Without this there is no proof.
    Must,
    /// Definition number so of the relation at the target.
    Def(usize),
    Fact(usize),
    /// Entry number so of [`Relation::far`] at the target.
    Far(usize),
    /// Bytes on the stack that a callee could take as arguments; the number of the call in [`Proof::calls`].
    StackArg(usize),
}

#[derive(Clone, Debug)]
pub struct Goal {
    pub tag: Tag,
    pub what: String,
    pub term: T,
    /// The address that the goal is about, if it is about one.
    pub at: Option<T>,
}

/// How both sides stop, where the proof does not expect it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Meet {
    Cuts([usize; 2]),
    Calls([usize; 2]),
    Other,
}

/// Where an obligation leads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum To {
    Cut(usize),
    /// The addresses that are not in the frame, at this cut.
    Far(usize),
    Call(usize),
    Ret,
    Trap(u8),
    /// This must not happen at all.
    Nowhere,
    /// The accesses of the candidate, see [`Kernel::owed`].
    Frame,
    /// This register is the same on both sides at this cut, see [`crate::proof::Cut::same`].
    Same(usize, Loc),
    /// What a proof can do without. If it is not shown, the result says so.
    Extra(Claim),
}

/// What is shown if it can be, and is named in the result if not.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Claim {
    /// This register, which nobody promises, is the same at the return.
    Same(Loc),
    /// What the candidate reads and writes in this block, the original reads or writes too, between the same two cuts.
    /// So it does not fault there if the original does not.
    Access(usize),
    /// So many bytes of arguments that the function has got on the stack are the same at the end. They belong to it, so
    /// nobody promises this either.
    Args(u32),
    /// No run stops with this trap. Registers are not compared there. [`crate::HOLE`] and [`crate::GONE`] are none.
    Trap(u8),
    /// Outside of the frame both sides store the same values at the same places, and in the same order.
    Stores,
}

/// An access to memory: the address, the number of bytes, whether it writes, and the block if that matters.
type Access = (T, u8, bool, usize);
/// The same with what is added to the address, and with the condition.
type Near = (u64, u8, bool, T);
/// A store: the condition, the address, the number of bytes and the value.
type Written = (T, T, u8, T);

/// From `given` follow all `goals`.
#[derive(Clone, Debug)]
pub struct Obligation {
    pub to: To,
    pub what: String,
    pub given: Vec<T>,
    /// Whether [`Kernel::assumed`] is given too. With [`Memory::Split`] it is part of the encoding already, and
    /// only a counterexample needs it in words.
    pub assume: bool,
    pub goals: Vec<Goal>,
    /// The values of the items of the target, in the order of its definitions.
    pub values: Vec<T>,
    /// For [`To::Nowhere`]: the ways in which it could happen, with their conditions.
    pub ways: Vec<(Meet, T)>,
}

impl Obligation {
    fn new(to: To, what: impl Into<String>, given: Vec<T>, goals: Vec<Goal>) -> Obligation {
        Obligation { to, what: what.into(), given, assume: false, goals, values: vec![], ways: vec![] }
    }
}

#[derive(Clone, Debug)]
pub struct State {
    pub locs: BTreeMap<Loc, T>,
    pub slots: BTreeMap<i64, T>,
    pub mem: T,
    pub frame_tainted: bool,
    /// Only directly after a call. Nothing is known then of a byte of the frame that `slots` does not hold.
    pub called: bool,
}

/// Where one side stops.
#[derive(Clone, Debug)]
pub enum Stop {
    Cut(usize),
    /// The node, and the address that is called.
    Call(usize, T),
    Ret(T),
    Trap(u8),
    Never,
}

#[derive(Clone, Debug)]
pub struct End {
    pub stop: Stop,
    pub guard: T,
    pub state: State,
}

/// Two ends that fit together, one of each side.
#[derive(Clone, Debug)]
struct Met {
    at: At,
    given: Vec<T>,
    st: [State; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum At {
    Cut(usize),
    Ret,
    Trap(u8),
}

/// What both sides can see of a call afterwards.
#[derive(Clone, Debug)]
pub struct After {
    pub locs: BTreeMap<Loc, T>,
    /// What the candidate finds in a register that was not the same on both sides before the call.
    pub others: BTreeMap<Loc, T>,
    pub mem: T,
}

/// Registers that carry the results of a call.
pub fn results() -> [Loc; 4] {
    [Loc::Reg(0), Loc::Reg(2), Loc::Xmm(0), Loc::Xmm(1)]
}

pub struct Kernel<'a> {
    pub f: [&'a Function; 2],
    pub proof: &'a Proof,
    pub t: Terms,
    pub max_terms: usize,
    /// The assumption about the frame, for each access of the original to an address that was not computed from the
    /// stack pointer.
    pub assumed: Vec<T>,
    /// The same for the candidate. It is not assumed: a candidate could make its own access impossible, and with
    /// it the whole path. It has to follow from what is assumed of the original. With the address, if it is about the
    /// frame.
    pub owed: Vec<(T, Option<T>)>,
    /// The memory at the entry, if this is the segment from the entry.
    pub entry_mem: Option<T>,
    /// The registers at the entry.
    pub inputs: Vec<(Loc, T)>,
    unknown_slots: HashMap<(Side, i64), T>,
    /// How terms are called at the cut where the segment begins, see [`Kernel::value_of`].
    names: HashMap<T, Value>,
    havoc: HashMap<(Side, Site), T>,
    bases: [T; 2],
    written: [BTreeSet<i64>; 2],
    /// Bytes of the frame that a cut names.
    asked: [BTreeSet<i64>; 2],
    cuts: [BTreeSet<usize>; 2],
    normal: Normal,
    /// Which of [`Proof::constants`] were used.
    pub constants: BTreeSet<usize>,
    /// Whether the assumption about the frame was needed.
    pub private: bool,
    /// Whether it matters that the function has got as many bytes of arguments as [`Proof::args`] says.
    pub own_args: bool,
    /// Where the frame ends, see [`frame_end`].
    end: i64,
    /// Below this offset callees may have left something before the segment begins.
    dead: Option<i64>,
    /// Whether [`crate::Assumption::DeadStack`] was needed.
    pub dead_stack: bool,
    /// The calls for which [`crate::Assumption::KeptArgs`] was needed, as numbers in [`Proof::calls`].
    pub kept_args: BTreeSet<usize>,
    /// The accesses of each side in this segment, but for those to the frame at a constant distance, each with the
    /// condition under which it happens.
    accesses: [Vec<(Access, T)>; 2],
    /// The stores among them, in the order in which they happen.
    stores: [Vec<Written>; 2],
    /// Where both sides end together in this segment.
    met: Vec<Met>,
    /// See [`Kernel::aside`]. Only then these three are kept.
    aside: bool,
    /// The block that is executed.
    block: usize,
    /// What the relation says where the segment begins.
    facts: Vec<T>,
    /// Whether the original does something that depends on its stack pointer: a test of it, not arithmetic with it. An
    /// address in the frame that comes from this way is not marked as one.
    pub stack_tests: bool,
    /// Only in a check that is no proof.
    bound: Option<Bound>,
}

const WINDOW: i64 = STACK as i64;
/// So many accesses of the original are compared with one of the candidate whose address is computed in another way.
const ALIKE: usize = 40;
/// So many stores of a side are compared with those of the other one, not counting those at the beginning and at the end
/// of the segment that both have in common.
const STORES: usize = 64;
/// So many parts has a term at most that [`Kernel::value_of`] tells.
const LONGEST: usize = 40;

/// The return address stands in the first bytes from the stack pointer at the entry on.
const RETURN: i64 = 8;
/// A proof may claim no more bytes of arguments on the stack than this.
pub const MOST_ARGS: u32 = 4096;
/// What has to be shown of each side where a cover says that an edge is never taken.
pub const TARGETS: &str = "does not leave the known targets";

/// Where the frame of a function ends, counted from the stack pointer at the entry. The return address belongs to it, on
/// Windows the 32 bytes above it, and so many bytes of its arguments as are given.
pub fn frame_end(abi: Abi, args: u32) -> i64 {
    RETURN + home(abi) + i64::from(args)
}

/// Bytes at the stack pointer of a call that belong to the callee: it may write there, and they hold no argument.
pub fn home(abi: Abi) -> i64 {
    match abi {
        Abi::SysV => 0,
        Abi::Windows => 32,
    }
}

/// Whether a callee gives this location back as it was.
pub fn kept(abi: Abi, l: Loc) -> bool {
    match l {
        Loc::Reg(r) => abi.preserved().contains(&r),
        Loc::Xmm(x) => abi == Abi::Windows && x >= 6,
        Loc::Flag(_) | Loc::Base(_) | Loc::Tmp(..) => false,
    }
}

/// The registers and vector registers that a function has to give back as they were.
pub fn preserved(abi: Abi) -> impl Iterator<Item = Loc> {
    (0..16).map(Loc::Reg).chain((0..16).map(Loc::Xmm)).filter(move |l| kept(abi, *l))
}

/// The vector registers that may carry arguments.
fn vector_args(abi: Abi) -> u8 {
    match abi {
        Abi::SysV => 8,
        Abi::Windows => 4,
    }
}

/// Every register in which a callee may be given something: the arguments of the calling convention, r10 for the
/// static chain, and rax, which holds the number of vector registers or the target of a guarded call.
pub fn arguments(abi: Abi) -> Vec<Loc> {
    let regs = abi.args().iter().copied().chain([0, 10]).map(Loc::Reg);
    regs.chain((0..vector_args(abi)).map(Loc::Xmm)).collect()
}

/// The registers that a function may leave as it likes: they carry no result and need not be given back.
pub fn volatile(abi: Abi) -> Vec<Loc> {
    let all = (0..16).map(Loc::Reg).chain((0..16).map(Loc::Xmm));
    all.filter(|l| !kept(abi, *l) && !results().contains(l)).collect()
}

/// What nobody promises at a return, but a caller might look at. What can be a result comes first.
pub fn extras(abi: Abi) -> Vec<Loc> {
    results().into_iter().skip(1).chain(volatile(abi)).chain(Flag::ALL.map(Loc::Flag)).collect()
}

/// Every location that a function names.
pub fn locs(f: &Function) -> BTreeSet<Loc> {
    let mut out = BTreeSet::new();
    for b in &f.blocks {
        let mut see = |e: &Expr| {
            e.visit(&mut |e| {
                if let Expr::Loc(l) = e {
                    out.insert(*l);
                }
            });
        };
        for s in &b.stmts {
            match s {
                Stmt::Set(_, e) => see(e),
                Stmt::Store { addr, value, .. } => {
                    see(addr);
                    see(value);
                }
                Stmt::Havoc(_) => {}
            }
        }
        if let Some(Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e)) = &b.term {
            see(e);
        }
        for s in &b.stmts {
            if let Stmt::Set(l, _) | Stmt::Havoc(l) = s {
                out.insert(*l);
            }
        }
    }
    out
}

fn side_name(s: Side) -> &'static str {
    match s {
        Side::Original => "the original",
        Side::Candidate => "the candidate",
    }
}

fn i(s: Side) -> usize {
    s as usize
}

/// Checks what does not depend on values: every copy goes to copies of the right blocks, and all numbers exist.
pub fn check_shape(f: [&Function; 2], p: &Proof) -> Result<(), Refusal> {
    let bad = |s: String| Err(Refusal::Shape(s));
    if f[0].abi != f[1].abi {
        return bad("the calling conventions differ".into());
    }
    if p.args > MOST_ARGS {
        return bad("the function has too many arguments".into());
    }
    let end = frame_end(f[0].abi, p.args);
    for (f, c) in f.iter().zip(&p.covers) {
        if c.nodes.first().is_none_or(|n| n.block != 0) {
            return bad("a cover does not start at block 0".into());
        }
        for (n, node) in c.nodes.iter().enumerate() {
            let Some(term) = f.blocks.get(node.block).and_then(|b| b.term.as_ref()) else {
                return bad(format!("node {n} is a copy of no block"));
            };
            let targets = term.targets();
            if targets.len() != node.next.len() {
                return bad(format!("node {n} has the wrong number of edges"));
            }
            for (t, e) in targets.iter().zip(&node.next) {
                let mut e = e;
                loop {
                    let ok = |m: &usize| *m != 0 && c.nodes.get(*m).is_some_and(|x| x.block == *t);
                    match e {
                        Edge::Never => break,
                        Edge::To(m) if ok(m) => break,
                        Edge::By(i, cases, rest) if !matches!(i, Item::At(..)) && cases.iter().all(|c| ok(&c.to)) => {
                            check_item(*i, end)?;
                            e = rest;
                        }
                        _ => return bad(format!("an edge of node {n} goes to a copy of the wrong block")),
                    }
                }
            }
        }
    }
    if p.constants.len() > 64 || p.constants.iter().any(|c| c.bytes.is_empty() || c.bytes.len() > 1 << 16) {
        return bad("constant memory is empty, too large or in too many pieces".into());
    }
    if p.cuts.first().is_none_or(|c| c.at != [0, 0]) {
        return bad("the first cut is not the entry".into());
    }
    let mut pairs = BTreeSet::new();
    for c in &p.cuts {
        if !pairs.insert(c.at) || c.at[0] >= p.covers[0].nodes.len() || c.at[1] >= p.covers[1].nodes.len() {
            return bad("a cut is there twice or nowhere".into());
        }
        // A side is in a block and not in a copy of it, so it may go on in any of them.
        let block = |s: usize, n: usize| p.covers[s].nodes.get(n).map(|n| n.block);
        let copies = |s: usize, on: [usize; 2]| on[s] != 0 && block(s, on[s]) == block(s, c.at[s]);
        if c.on.is_some_and(|on| c.at == [0, 0] || !copies(0, on) || !copies(1, on)) {
            return bad("a side does not go on where it is".into());
        }
        let named = |l: &Loc| c.relation.defs.iter().any(|d| d.item == Item::Loc(*l));
        let may = volatile(f[0].abi);
        if c.same.len() > may.len() || c.same.iter().any(|l| !may.contains(l) || named(l)) {
            return bad("a register is the same beside a relation that speaks of it, or there are too many".into());
        }
        check_relation(&c.relation, end)?;
    }
    let mut calls = BTreeSet::new();
    for Call { at: c, .. } in &p.calls {
        if !calls.insert(*c) {
            return bad("a call is there twice".into());
        }
        let is_call = |s: usize| {
            let node = p.covers[s].nodes.get(c[s]);
            node.is_some_and(|n| matches!(f[s].blocks[n.block].term, Some(Term::Call(..))))
        };
        if !is_call(0) || !is_call(1) {
            return bad("a call is where none is".into());
        }
    }
    let (mut a, mut b) = (BTreeSet::new(), BTreeSet::new());
    for (x, y) in &p.havoc {
        // A site of one side that is paired twice would make two free choices of the other side one.
        if !a.insert(*x) || !b.insert(*y) {
            return bad("an undefined value is paired twice".into());
        }
        if site(f[0], p, 0, *x) != site(f[1], p, 1, *y) || site(f[0], p, 0, *x).is_none() {
            return bad("undefined values of different kinds are paired".into());
        }
    }
    Ok(())
}

fn site(f: &Function, p: &Proof, side: usize, s: Site) -> Option<u8> {
    match f.blocks.get(p.covers[side].nodes.get(s.0)?.block)?.stmts.get(s.1)? {
        Stmt::Havoc(l) => Some(l.width()),
        _ => None,
    }
}

/// `end` is where the frame ends.
fn check_item(i: Item, end: i64) -> Result<(), Refusal> {
    match i {
        Item::Slot(off, n) if !matches!(n, 1..=16) || !(-WINDOW..=end - i64::from(n)).contains(&off) => {
            Err(Refusal::Shape(format!("{i} is not in the frame")))
        }
        Item::At(p, _, n) => {
            if !matches!(n, 1 | 2 | 4 | 8 | 16) || p.item().width() != 64 {
                return Err(Refusal::Shape(format!("{i} is not a place in memory")));
            }
            check_item(p.item(), end)
        }
        _ => Ok(()),
    }
}

fn check_relation(r: &Relation, end: i64) -> Result<(), Refusal> {
    let bad = |s: String| Err(Refusal::Shape(s));
    let mut seen: BTreeSet<(Side, Item)> = BTreeSet::new();
    let mut bytes = BTreeSet::new();
    let known = |v: &Value, seen: &BTreeSet<(Side, Item)>| {
        let mut ok = true;
        v.items(&mut |s, i| ok &= seen.contains(&(s, i)));
        ok
    };
    for d in &r.defs {
        check_item(d.item, end)?;
        if let Some(v) = &d.is
            && (v.width() != Some(d.item.width()) || !known(v, &seen))
        {
            return bad(format!("the definition of {} is not well formed", d.item));
        }
        if let Item::Slot(off, n) = d.item
            && !(0..n.into()).all(|k| bytes.insert((d.side, off + k)))
        {
            return bad(format!("{} overlaps another slot", d.item));
        }
        if matches!(d.item, Item::Loc(Loc::Base(_))) || !seen.insert((d.side, d.item)) {
            return bad(format!("{} is defined twice", d.item));
        }
    }
    if !r.far.iter().all(|v| v.width() == Some(64) && known(v, &seen)) {
        return bad("an address is not well formed".into());
    }
    for f in &r.facts {
        if f.1.width().is_none() || f.1.width() != f.2.width() || !known(&f.1, &seen) || !known(&f.2, &seen) {
            return bad("a fact is not well formed".into());
        }
    }
    Ok(())
}

impl<'a> Kernel<'a> {
    /// The proof must have passed [`check_shape`].
    pub fn new(f: [&'a Function; 2], proof: &'a Proof, max_terms: usize) -> Kernel<'a> {
        let mut t = Terms::new(proof.aligned);
        let bases = Seg::ALL.map(|s| t.var(64, s.name(), false));
        let written = [0, 1].map(|s: usize| {
            proof.written[s].iter().flat_map(|(o, n)| (0..i64::from(*n)).map(move |k| o.wrapping_add(k))).collect()
        });
        let asked = Side::BOTH.map(|s| {
            let defs = proof.cuts.iter().flat_map(|c| &c.relation.defs).filter(|d| d.side == s);
            let items = defs.map(|d| if let Item::At(p, ..) = d.item { p.item() } else { d.item });
            let bytes = |i| if let Item::Slot(off, n) = i { off..off + i64::from(n) } else { 0..0 };
            items.flat_map(bytes).collect()
        });
        let cuts = [0, 1].map(|s: usize| proof.cuts.iter().map(|c| c.at[s]).collect());
        let mut k = Kernel {
            f,
            proof,
            t,
            max_terms,
            assumed: vec![],
            owed: vec![],
            entry_mem: None,
            inputs: vec![],
            unknown_slots: HashMap::new(),
            names: HashMap::new(),
            havoc: HashMap::new(),
            bases,
            written,
            asked,
            cuts,
            normal: Normal::new(),
            constants: BTreeSet::new(),
            private: false,
            own_args: false,
            end: frame_end(f[0].abi, proof.args),
            dead: None,
            dead_stack: false,
            kept_args: BTreeSet::new(),
            accesses: Default::default(),
            stores: Default::default(),
            met: vec![],
            aside: false,
            block: 0,
            facts: vec![],
            stack_tests: false,
            bound: None,
        };
        for (a, b) in &proof.havoc {
            let w = site(f[0], proof, 0, *a).unwrap_or(1);
            let v = k.t.var(w, "undefined", false);
            k.havoc.insert((Side::Original, *a), v);
            k.havoc.insert((Side::Candidate, *b), v);
        }
        k
    }

    /// Leaves a part of the runs out. What is shown then is no proof.
    pub fn bounded(mut self, bound: Option<Bound>) -> Kernel<'a> {
        self.bound = bound;
        self
    }

    /// For [`Kernel::alike`] and [`Kernel::beside`]. The segment begins with what [`crate::proof::Cut::same`] says too,
    /// so the obligations of the proof itself must not come from here. `aligned` says whether the proof has needed the
    /// alignment of the stack. It is not assumed for the sake of what is beside the proof.
    pub fn aside(mut self, aligned: bool) -> Kernel<'a> {
        self.aside = true;
        if !aligned {
            self.t.forget_alignment();
        }
        self
    }

    fn left_out(&self, s: &Stop) -> bool {
        matches!((s, self.bound), (Stop::Trap(a), Some(Bound { trap: Some(b), .. })) if *a == b)
    }

    fn all_locs(&self, s: Side) -> BTreeSet<Loc> {
        let mut out: BTreeSet<Loc> = (0..16).flat_map(|r| [Loc::Reg(r), Loc::Xmm(r)]).collect();
        out.extend(Flag::ALL.map(Loc::Flag));
        out.extend(locs(self.f[i(s)]));
        out.retain(|l| !matches!(l, Loc::Base(_)));
        out
    }

    /// The states of both sides at the entry: the same registers and the same memory. A temporary that was not set
    /// is 0, as in the interpreter.
    pub fn entry(&mut self) -> [State; 2] {
        let mem = self.t.mem("memory");
        self.entry_mem = Some(mem);
        let mut common: BTreeMap<Loc, T> = BTreeMap::new();
        for l in (0..16).flat_map(|r| [Loc::Reg(r), Loc::Xmm(r)]).chain(Flag::ALL.map(Loc::Flag)) {
            let v = if l == Loc::Reg(RSP) { self.t.sp() } else { self.t.var(l.width(), &l.to_string(), false) };
            common.insert(l, v);
        }
        self.inputs = common.iter().map(|(l, v)| (*l, *v)).collect();
        self.inputs.extend(Seg::ALL.map(|s| (Loc::Base(s), self.bases[s as usize])));
        Side::BOTH.map(|s| {
            let mut locs = common.clone();
            for l in self.all_locs(s) {
                if let Loc::Tmp(_, w) = l {
                    locs.insert(l, self.t.int(w, 0));
                }
            }
            State { locs, slots: BTreeMap::new(), mem, frame_tainted: false, called: false }
        })
    }

    /// Up to which offset a callee may have left something before a run comes to a cut: what the calls say from which
    /// the cut can be reached on both sides.
    fn dead_before(&self, cut: usize) -> Option<i64> {
        let proof = self.proof;
        let from = [0, 1].map(|s: usize| {
            let nodes = &proof.covers[s].nodes;
            let mut before = vec![vec![]; nodes.len()];
            for (n, node) in nodes.iter().enumerate() {
                node.next.iter().for_each(|e| targets(e, &mut |t| before[t].push(n)));
            }
            for c in &proof.cuts {
                before[c.start()[s]].push(c.at[s]);
            }
            let mut from = BTreeSet::new();
            let mut todo = vec![proof.cuts[cut].at[s]];
            while let Some(n) = todo.pop() {
                todo.extend(before[n].iter().filter(|p| from.insert(**p)));
            }
            from
        });
        let comes = |c: &&Call| from[0].contains(&c.at[0]) && from[1].contains(&c.at[1]);
        proof.calls.iter().filter(comes).filter_map(|c| c.dead).max()
    }

    /// The states of both sides at a cut, and the facts there.
    fn at_cut(&mut self, cut: usize) -> ([State; 2], Vec<T>) {
        let r = &self.proof.cuts[cut].relation;
        let mem = self.t.mem("memory");
        self.dead = self.dead_before(cut);
        let mut states = Side::BOTH.map(|s| {
            let locs = self
                .all_locs(s)
                .into_iter()
                .map(|l| {
                    (l, self.t.var(l.width(), &format!("{}_{l}", if s == Side::Original { "o" } else { "c" }), true))
                })
                .collect();
            State { locs, slots: BTreeMap::new(), mem, frame_tainted: r.frame_tainted[i(s)], called: false }
        });
        if self.aside {
            for l in &self.proof.cuts[cut].same {
                let v = self.item(Side::Original, &states[0], Item::Loc(*l));
                states[1].locs.insert(*l, v);
            }
        }
        let mut known: HashMap<(Side, Item), T> = HashMap::new();
        let mut places = vec![];
        for d in &r.defs {
            let v = match &d.is {
                Some(v) => self.value(v, &known),
                None => self.unknown(d, r, &known),
            };
            known.insert((d.side, d.item), v);
            self.learn(v, Value::Item(d.side, d.item));
            let st = &mut states[i(d.side)];
            match d.item {
                Item::Loc(l) => {
                    st.locs.insert(l, v);
                }
                Item::Slot(off, n) => {
                    st.frame_tainted |= self.t.tainted(v);
                    self.put_slot(st, off, n, v);
                }
                Item::At(..) => places.push((d.side, d.item, v)),
            }
        }
        // Only now memory and the pointers are complete. For a place without a definition the variable is new, so
        // this only gives it its meaning; a definition was shown on the way here.
        let mut given: Vec<T> = vec![];
        for (side, item, v) in places {
            let is = self.item(side, &states[i(side)], item);
            given.push(self.t.eq(v, is));
        }
        let facts = r
            .facts
            .iter()
            .map(|f| {
                let (a, b) = (self.value(&f.1, &known), self.value(&f.2, &known));
                self.t.cmp(f.0, a, b)
            })
            .collect::<Vec<T>>();
        given.extend(facts);
        for v in &r.far {
            let a = self.value(v, &known);
            given.push(self.not_in_frame(a));
        }
        (states, given)
    }

    /// Remembers what a term is called, and with it the unknowns that it was made of.
    fn learn(&mut self, t: T, v: Value) {
        let part = |h: u8, l: u8| Value::Extract(h, l, Box::new(v.clone()));
        let w = self.t.width(t);
        let (a, b) = match self.t.node(t) {
            Node::Zext(_, x) | Node::Sext(_, x) => (Some((x, part(self.t.width(x) - 1, 0))), None),
            Node::Concat(x, y) => {
                let low = self.t.width(y);
                (Some((x, part(w - 1, low))), Some((y, part(low - 1, 0))))
            }
            _ => (None, None),
        };
        for (x, v) in a.into_iter().chain(b) {
            self.learn(x, v);
        }
        self.names.entry(t).or_insert(v);
    }

    /// A term over the items of the cut where the segment begins. This is only a hint for the search.
    pub fn value_of(&self, t: T) -> Option<Value> {
        self.named(t, &mut 0)
    }

    fn named(&self, t: T, size: &mut usize) -> Option<Value> {
        *size += 1;
        if *size > LONGEST {
            return None;
        }
        if let Some(v) = self.names.get(&t) {
            return Some(v.clone());
        }
        if t == self.t.sp() {
            return Some(Value::Sp(0));
        }
        let w = self.t.width(t);
        let mut of = |x: T| Some(Box::new(self.named(x, size)?));
        Some(match self.t.node(t) {
            Node::Const(w, c) => Value::Const(w, c),
            Node::Un(op, a) => {
                let ones = Box::new(Value::Const(w, firefly_ir::mask(w)));
                Value::Bin(if op == UnOp::Not { Op::Xor } else { Op::Mul }, of(a)?, ones)
            }
            Node::Bin(op, a, b) => Value::Bin(Op::of(op)?, of(a)?, of(b)?),
            Node::Zext(w, a) => Value::Zext(w, of(a)?),
            Node::Sext(w, a) => Value::Sext(w, of(a)?),
            Node::Extract(h, l, a) => Value::Extract(h, l, of(a)?),
            Node::Concat(a, b) => Value::Concat(of(a)?, of(b)?),
            _ => return None,
        })
    }

    /// Writes bytes of the frame, whatever the memory model.
    fn put_slot(&mut self, st: &mut State, off: i64, n: u8, v: T) {
        if self.proof.memory == Memory::Split {
            for k in 0..n {
                let b = self.t.extract(8 * k + 7, 8 * k, v);
                st.slots.insert(off + i64::from(k), b);
            }
        } else {
            let sp = self.t.sp();
            let a = self.t.add_int(sp, off as u64 as u128);
            st.mem = self.t.store_all(st.mem, a, n, v);
        }
    }

    /// A new unknown for an item without a definition. If a fact says that only its lower bits are unknown, or are those
    /// of an item before it, then every such value is made of fewer unknowns. The facts are given all the same; this
    /// only makes terms equal that a solver would have to find equal.
    fn unknown(&mut self, d: &Def, r: &Relation, known: &HashMap<(Side, Item), T>) -> T {
        let w = d.item.width();
        let me = (d.side, d.item);
        let name = format!("{}_{}", if d.side == Side::Original { "o" } else { "c" }, d.item);
        let name = name.replace(['|', '\\'], "_");
        let low = |v: &Value| match v {
            Value::Extract(h, 0, x) => match &**x {
                Value::Item(s, i) => Some((*h + 1, (*s, *i))),
                _ => None,
            },
            _ => None,
        };
        // The lower bits that decide all, and whether the others are copies of the sign.
        let mut whole: Option<(Width, bool)> = None;
        // The lower bits of something that is known.
        let mut shared: Option<(Width, T)> = None;
        for f in r.facts.iter().filter(|f| f.0 == CmpOp::Eq) {
            match (&f.1, &f.2) {
                (Value::Item(s, i), Value::Zext(_, x) | Value::Sext(_, x)) if (*s, *i) == me => {
                    if let Some((h, of)) = low(x)
                        && of == me
                        && whole.is_none_or(|w| h < w.0)
                    {
                        whole = Some((h, matches!(f.2, Value::Sext(..))));
                    }
                }
                (a, b) => {
                    if let (Some((h, x)), Some((_, y))) = (low(a), low(b))
                        && a.width() == b.width()
                        && (x == me || y == me)
                        && let Some(other) = known.get(if x == me { &y } else { &x })
                        && shared.is_none_or(|s| h > s.0)
                        && self.t.tainted(*other) <= d.tainted
                    {
                        shared = Some((h, *other));
                    }
                }
            }
        }
        let bits = whole.map_or(w, |x| x.0);
        let v = match shared {
            Some((h, other)) if h < w => {
                let low = self.t.extract(h.min(bits) - 1, 0, other);
                if h >= bits {
                    low
                } else {
                    let top = self.t.var(bits - h, &name, d.tainted);
                    self.t.concat(top, low)
                }
            }
            _ => self.t.var(bits, &name, d.tainted),
        };
        match whole {
            Some((_, true)) => self.t.sext(w, v),
            _ => self.t.zext(w, v),
        }
    }

    fn value(&mut self, v: &Value, known: &HashMap<(Side, Item), T>) -> T {
        match v {
            Value::Const(w, c) => self.t.int(*w, *c),
            Value::Sp(o) => {
                let sp = self.t.sp();
                self.t.add_int(sp, *o as u64 as u128)
            }
            // `check_relation` has seen that it is there.
            Value::Item(s, i) => known[&(*s, *i)],
            Value::Bin(op, a, b) => {
                let (a, b) = (self.value(a, known), self.value(b, known));
                self.t.bin(op.bin(), a, b)
            }
            Value::Zext(w, a) => {
                let a = self.value(a, known);
                self.t.zext(*w, a)
            }
            Value::Sext(w, a) => {
                let a = self.value(a, known);
                self.t.sext(*w, a)
            }
            Value::Extract(h, l, a) => {
                let a = self.value(a, known);
                self.t.extract(*h, *l, a)
            }
            Value::Concat(a, b) => {
                let (a, b) = (self.value(a, known), self.value(b, known));
                self.t.concat(a, b)
            }
        }
    }

    /// A byte of the frame, for [`Memory::Split`].
    fn slot(&mut self, side: Side, st: &State, off: i64) -> T {
        if let Some(v) = st.slots.get(&off) {
            return *v;
        }
        if st.called {
            return self.t.var(8, "after_call", true);
        }
        if let Some(m) = self.entry_mem {
            let sp = self.t.sp();
            let a = self.t.add_int(sp, off as u64 as u128);
            return self.t.select(m, a, false);
        }
        if let Some(v) = self.unknown_slots.get(&(side, off)) {
            return *v;
        }
        let v = self.t.var(8, &format!("unknown_{}", off.unsigned_abs()), true);
        self.unknown_slots.insert((side, off), v);
        v
    }

    pub fn item(&mut self, side: Side, st: &State, item: Item) -> T {
        match item {
            Item::Loc(Loc::Base(s)) => self.bases[s as usize],
            Item::Loc(l) => match st.locs.get(&l) {
                Some(v) => *v,
                // A register that the function never names.
                None => self.t.var(l.width(), "unknown", true),
            },
            Item::Slot(off, n) if self.proof.memory == Memory::Split => {
                let mut r = self.slot(side, st, off);
                for k in 1..n {
                    let b = self.slot(side, st, off + i64::from(k));
                    r = self.t.concat(b, r);
                }
                r
            }
            Item::Slot(off, n) => {
                let sp = self.t.sp();
                let a = self.t.add_int(sp, off as u64 as u128);
                self.at_offset(st, a, off, n, st.frame_tainted)
            }
            Item::At(p, off, n) => {
                let a = self.item(side, st, p.item());
                let a = self.t.add_int(a, i64::from(off) as u64 as u128);
                self.t.load(st.mem, a, n, st.frame_tainted)
            }
        }
    }

    /// Whether a byte at this distance from the stack pointer at the entry belongs to the frame.
    fn in_frame(&self, off: i64) -> bool {
        (-WINDOW..self.end).contains(&off)
    }

    /// The byte at an address is one of the frame.
    fn is_in_frame(&mut self, a: T) -> T {
        let sp = self.t.sp();
        let d = self.t.bin(BinOp::Sub, a, sp);
        let d = self.t.add_int(d, STACK.into());
        let size = self.t.int(64, STACK as u128 + self.end as u128);
        self.t.cmp(CmpOp::Ult, d, size)
    }

    fn not_in_frame(&mut self, a: T) -> T {
        let inside = self.is_in_frame(a);
        self.t.not(inside)
    }

    /// The assumption about the frame, for an access of `n` bytes at an address that was not computed from the
    /// stack pointer.
    fn outside(&mut self, side: Side, a: T, n: u8, guard: T) {
        self.private |= side == Side::Original;
        for k in [0, n - 1] {
            let a = self.t.add_int(a, k.into());
            let out = self.not_in_frame(a);
            let not = self.t.not(guard);
            let fact = self.t.or(not, out);
            if !self.t.is_true(fact) {
                match side {
                    Side::Original => self.assumed.push(fact),
                    Side::Candidate => self.owed.push((fact, Some(a))),
                }
            }
        }
    }

    fn eval(&mut self, side: Side, st: &State, e: &Expr, guard: T) -> Result<T, Refusal> {
        Ok(match e {
            Expr::Const(w, v) => self.t.int(*w, *v),
            Expr::Loc(l) => self.item(side, st, Item::Loc(*l)),
            Expr::Load(n, a) => {
                let a = self.eval(side, st, a, guard)?;
                self.load(side, st, a, *n, guard)?
            }
            Expr::Un(op, a) => {
                let a = self.eval(side, st, a, guard)?;
                self.t.un(*op, a)
            }
            Expr::Bin(op, a, b) => {
                let (a, b) = (self.eval(side, st, a, guard)?, self.eval(side, st, b, guard)?);
                self.t.bin(*op, a, b)
            }
            Expr::Cmp(op, a, b) => {
                let (a, b) = (self.eval(side, st, a, guard)?, self.eval(side, st, b, guard)?);
                self.t.cmp(*op, a, b)
            }
            Expr::Ite(c, a, b) => {
                let c = self.eval(side, st, c, guard)?;
                self.tested(side, c, guard);
                let n = self.t.not(c);
                let (yes, no) = (self.t.and(guard, c), self.t.and(guard, n));
                // The interpreter evaluates only one of the two.
                let (a, b) = (self.eval(side, st, a, yes)?, self.eval(side, st, b, no)?);
                self.t.ite(c, a, b)
            }
            Expr::Zext(w, a) => {
                let a = self.eval(side, st, a, guard)?;
                self.t.zext(*w, a)
            }
            Expr::Sext(w, a) => {
                let a = self.eval(side, st, a, guard)?;
                self.t.sext(*w, a)
            }
            Expr::Extract(h, l, a) => {
                let a = self.eval(side, st, a, guard)?;
                self.t.extract(*h, *l, a)
            }
            Expr::Concat(a, b) => {
                let (a, b) = (self.eval(side, st, a, guard)?, self.eval(side, st, b, guard)?);
                self.t.concat(a, b)
            }
        })
    }

    /// Takes note of a condition that something depends on.
    fn tested(&mut self, side: Side, c: T, guard: T) {
        let open = self.t.as_int(c).is_none() && !self.t.is_false(guard);
        self.stack_tests |= side == Side::Original && self.proof.memory != Memory::Flat && open && self.t.tainted(c);
    }

    /// Takes note of an access. The frame is there for everybody.
    fn access(&mut self, side: Side, a: T, n: u8, store: bool, guard: T) {
        if self.t.is_false(guard) {
            return;
        }
        if let Some(off) = self.t.sp_offset(a) {
            let last = off.wrapping_add(i64::from(n) - 1);
            // That there are arguments is assumed, see [`crate::Assumption::OwnArgs`].
            self.own_args |= side == Side::Candidate && self.in_frame(last) && last >= frame_end(self.f[0].abi, 0);
            if self.in_frame(off) && self.in_frame(last) {
                return;
            }
        }
        if !self.aside {
            return;
        }
        let block = if side == Side::Candidate { self.block } else { 0 };
        self.accesses[i(side)].push(((a, n, store, block), guard));
    }

    /// For each block of the candidate, that the original reads or writes what is read there, and writes what is written
    /// there. Whatever is plain is left out.
    fn more_accesses(&mut self) -> Vec<Obligation> {
        // The same access at several places happens if one of them does.
        let [own, other] = std::mem::take(&mut self.accesses).map(|all| {
            let mut when: BTreeMap<Access, T> = BTreeMap::new();
            for (access, guard) in all {
                let old = when.get(&access).copied();
                let guard = old.map_or(guard, |g| self.t.or(g, guard));
                when.insert(access, guard);
            }
            when
        });
        // The accesses of the original by what they add a number to.
        let mut near: HashMap<Option<T>, Vec<Near>> = HashMap::new();
        for ((a, n, store, _), g) in &own {
            let (base, c) = self.t.split(*a);
            near.entry(base).or_default().push((c as u64, *n, *store, *g));
        }
        let mut out: BTreeMap<usize, Vec<Goal>> = BTreeMap::new();
        for ((a, n, store, block), guard) in other {
            let (base, c) = self.t.split(a);
            let c = c as u64;
            if base.is_none() && !store && self.proof.constants.iter().any(|k| k.has(c, n)) {
                // Memory whose contents are known is there.
                continue;
            }
            // Each byte may come from another access.
            let mut all = self.t.bool(true);
            let place = self.t.sp_offset(a);
            for k in 0..u64::from(n) {
                let mine = place.is_some_and(|off| self.in_frame(off.wrapping_add(k as i64)));
                let mut one = self.t.bool(mine);
                for (d, m, writes, g) in near.get(&base).into_iter().flatten() {
                    if (*writes || !store) && c.wrapping_add(k).wrapping_sub(*d) < u64::from(*m) {
                        one = self.t.or(one, *g);
                    }
                }
                all = self.t.and(all, one);
            }
            let not = self.t.not(guard);
            let mut term = self.t.or(not, all);
            if self.t.tainted(a) && !self.t.is_true(term) {
                // In the frame, wherever that is.
                self.own_args = true;
                for k in [0, n - 1] {
                    let at = self.t.add_int(a, k.into());
                    let out = self.not_in_frame(at);
                    all = if k == 0 { out } else { self.t.or(all, out) };
                }
                let inside = self.t.not(all);
                term = self.t.or(term, inside);
            }
            if !self.t.is_true(term) {
                // The same address, computed in another way.
                let far = own
                    .iter()
                    .filter(|((x, m, writes, _), _)| (*writes || !store) && *m >= n && self.t.split(*x).0 != base);
                for ((x, m, ..), g) in far.take(ALIKE).collect::<Vec<_>>() {
                    let d = self.t.bin(BinOp::Sub, a, *x);
                    let room = self.t.int(64, u128::from(m - n));
                    let inside = self.t.cmp(CmpOp::Ule, d, room);
                    let is = self.t.and(*g, inside);
                    term = self.t.or(term, is);
                }
            }
            if !self.t.is_true(term) {
                let what = format!("{} of {n} bytes in bb{block}", if store { "a store" } else { "a load" });
                out.entry(block).or_default().push(Goal { tag: Tag::Must, what, term, at: Some(a) });
            }
        }
        if self.t.len() > self.max_terms {
            let no = self.t.bool(false);
            out.values_mut().flatten().for_each(|g| g.term = no);
        }
        let make = |(block, goals)| {
            let what = format!("the original reads and writes what the candidate does in bb{block}");
            Obligation::new(To::Extra(Claim::Access(block)), what, vec![], goals)
        };
        out.into_iter().map(make).collect()
    }

    /// That both sides store the same outside of the frame, in the same order. Nothing if that is plain.
    ///
    /// Each store has a place: so many were done before it. The sequences are the same exactly if they are of the same
    /// length and two stores at the same place are the same.
    fn same_stores(&mut self) -> Option<Goal> {
        let [mut own, mut other] = std::mem::take(&mut self.stores).map(|all| {
            let mut out = vec![];
            for (guard, a, n, v) in all {
                let mut when = guard;
                if self.t.sp_offset(a).is_none() && (self.proof.memory == Memory::Flat || self.t.tainted(a)) {
                    let last = self.t.add_int(a, (n - 1).into());
                    let (x, y) = (self.not_in_frame(a), self.not_in_frame(last));
                    let outside = self.t.or(x, y);
                    when = self.t.and(guard, outside);
                }
                if !self.t.is_false(when) {
                    out.push((when, a, n, v));
                }
            }
            out
        });
        // What both begin and end with says nothing about the rest.
        let n = own.iter().zip(&other).take_while(|(x, y)| x == y).count();
        own.drain(..n);
        other.drain(..n);
        while own.last().is_some_and(|x| other.last() == Some(x)) {
            own.pop();
            other.pop();
        }
        if own.is_empty() && other.is_empty() {
            return None;
        }
        let goal = |term| Some(Goal { tag: Tag::Must, what: "the stores".into(), term, at: None });
        let no = self.t.bool(false);
        if own.len().max(other.len()) > STORES {
            return goal(no);
        }
        let mut places = |all: &[Written]| {
            let mut n = self.t.int(8, 0);
            let mut out = vec![n];
            for x in all {
                let one = self.t.zext(8, x.0);
                n = self.t.bin(BinOp::Add, n, one);
                out.push(n);
            }
            out
        };
        let (p, q) = (places(&own), places(&other));
        let mut all = self.t.eq(p[own.len()], q[other.len()]);
        for (x, p) in own.iter().zip(&p) {
            for (y, q) in other.iter().zip(&q) {
                let (both, meet) = (self.t.and(x.0, y.0), self.t.eq(*p, *q));
                let both = self.t.and(both, meet);
                if self.t.is_false(both) {
                    continue;
                }
                let mut same = self.t.bool(x.2 == y.2);
                if x.2 == y.2 {
                    let (a, v) = (self.t.eq(x.1, y.1), self.t.eq(x.3, y.3));
                    same = self.t.and(a, v);
                }
                let not = self.t.not(both);
                let one = self.t.or(not, same);
                all = self.t.and(all, one);
            }
            if self.t.len() > self.max_terms {
                return goal(no);
            }
        }
        if self.t.is_true(all) { None } else { goal(all) }
    }

    /// After [`Kernel::obligations`]: that the registers of [`crate::proof::Cut::same`] are the same at the next cuts. What
    /// [`Kernel::beside`] says rests on that.
    pub fn alike(&mut self) -> Vec<Obligation> {
        let (proof, met) = (self.proof, std::mem::take(&mut self.met));
        let mut out = vec![];
        for Met { at, given, st } in &met {
            let At::Cut(c) = *at else { continue };
            for l in &proof.cuts[c].same {
                let what = format!("{l} at nodes {} and {}", proof.cuts[c].at[0], proof.cuts[c].at[1]);
                out.push(self.same_register(To::Same(c, *l), what, given, [&st[0], &st[1]], *l));
            }
        }
        self.met = met;
        self.complete(&mut out);
        out
    }

    fn same_register(&mut self, to: To, what: String, given: &[T], st: [&State; 2], l: Loc) -> Obligation {
        let [a, b] = Side::BOTH.map(|s| self.item(s, st[i(s)], Item::Loc(l)));
        let mut goals = vec![];
        self.goal(&mut goals, Tag::Must, what.clone(), a, b);
        Obligation::new(to, what, given.to_vec(), goals)
    }

    /// After [`Kernel::obligations`]: what a proof can do without, see [`Claim`]. If the formulas become too large, it is
    /// not shown.
    pub fn beside(&mut self) -> Vec<Obligation> {
        let proof = self.proof;
        let mut out = vec![];
        for Met { at, given, st } in std::mem::take(&mut self.met) {
            let st = [&st[0], &st[1]];
            let end = match at {
                At::Cut(_) => continue,
                At::Ret => "the return".to_string(),
                At::Trap(c) => format!("trap {c}"),
            };
            if at == At::Ret {
                for l in extras(self.f[0].abi).into_iter().filter(|l| !proof.outputs.contains(l)) {
                    out.push(self.same_register(
                        To::Extra(Claim::Same(l)),
                        format!("{l} at the return"),
                        &given,
                        st,
                        l,
                    ));
                }
            }
            let goals = self.own_args_goals(st);
            let what = format!("the function's own arguments at {end}");
            out.push(Obligation::new(To::Extra(Claim::Args(proof.args)), what, given.clone(), goals));
            if let At::Trap(c) = at
                && ![crate::GONE, crate::HOLE].contains(&c)
            {
                let what = format!("no run stops with trap {c}");
                let goals = vec![Goal { tag: Tag::Must, what: what.clone(), term: self.t.bool(false), at: None }];
                out.push(Obligation::new(To::Extra(Claim::Trap(c)), what, given, goals));
            }
        }
        if let Some(goal) = self.same_stores() {
            let what = "both sides store the same outside of the frame, in the same order";
            out.push(Obligation::new(To::Extra(Claim::Stores), what, vec![], vec![goal]));
        }
        out.extend(self.more_accesses());
        self.complete(&mut out);
        out
    }

    /// Adds what holds where the segment begins, and leaves out what is plain or cannot happen.
    fn complete(&self, out: &mut Vec<Obligation>) {
        for o in &mut *out {
            o.given.splice(0..0, self.facts.iter().copied());
            o.given.retain(|g| !self.t.is_true(*g));
            o.assume |= self.proof.memory == Memory::Private;
        }
        // What cannot be reached needs no proof.
        out.retain(|o| !o.goals.is_empty() && !o.given.iter().any(|g| self.t.is_false(*g)));
    }

    fn load(&mut self, side: Side, st: &State, a: T, n: u8, guard: T) -> Result<T, Refusal> {
        self.access(side, a, n, false, guard);
        let v = self.load_any(side, st, a, n, guard)?;
        // An address that is a constant in read-only memory plus something is one of a table. If it stays in the
        // table, what is loaded is known.
        let (base, at) = self.t.split(a);
        let at = at as u64;
        let proof = self.proof;
        let Some((k, c)) = proof.constants.iter().enumerate().find(|c| c.1.holds(at)) else { return Ok(v) };
        if self.t.tainted(a) || self.t.is_false(guard) {
            return Ok(v);
        }
        if self.constants.insert(k) {
            // What never changes is not on the stack.
            let ends = [c.addr, c.addr.wrapping_add(c.bytes.len() as u64 - 1)];
            for e in ends {
                let e = self.t.int(64, e.into());
                let out = self.not_in_frame(e);
                self.assumed.push(out);
            }
        }
        let word = |o: usize| {
            let b = c.bytes.get(o..o + usize::from(n))?;
            Some(b.iter().rev().fold(0u128, |v, b| v << 8 | u128::from(*b)))
        };
        if base.is_none() {
            return Ok(word((at - c.addr) as usize).map_or(v, |w| self.t.int(n * 8, w)));
        }
        let mut r = v;
        // An index times the size of an entry does not lead between two entries.
        let step = base.map_or(0, |b| self.t.low_zeros(b)).min(6);
        for o in 0..c.bytes.len() {
            let Some(w) = word(o) else { break };
            if (c.addr.wrapping_add(o as u64) ^ at) & ((1 << step) - 1) != 0 {
                continue;
            }
            let place = self.t.int(64, c.addr.wrapping_add(o as u64).into());
            let (is, w) = (self.t.eq(a, place), self.t.int(n * 8, w));
            r = self.t.ite(is, w, r);
        }
        Ok(r)
    }

    fn load_any(&mut self, side: Side, st: &State, a: T, n: u8, guard: T) -> Result<T, Refusal> {
        if self.t.is_false(guard) {
            // Not executed.
            return Ok(self.t.int(n * 8, 0));
        }
        let off = self.t.sp_offset(a);
        let memory = self.proof.memory;
        if let (Some(off), true) = (off, memory != Memory::Split) {
            return Ok(self.at_offset(st, a, off, n, memory == Memory::Private && st.frame_tainted));
        }
        if off.is_none() && self.dead.is_some() && side == Side::Original {
            // It could lead there.
            self.dead_stack |= memory == Memory::Flat || memory == Memory::Private && self.t.tainted(a);
        }
        match (memory, off) {
            (Memory::Flat, _) => Ok(self.t.load(st.mem, a, n, false)),
            (Memory::Split, Some(off)) => {
                let mut r = None;
                for k in 0..n {
                    let at = off.wrapping_add(k.into());
                    let b = if self.in_frame(at) {
                        self.slot(side, st, at)
                    } else {
                        let a = self.t.add_int(a, k.into());
                        self.t.select(st.mem, a, false)
                    };
                    r = Some(match r {
                        None => b,
                        Some(r) => self.t.concat(b, r),
                    });
                }
                r.ok_or_else(|| Refusal::Shape("a load of no bytes".into()))
            }
            (Memory::Split, None) if self.t.tainted(a) => Err(self.address(side)),
            (Memory::Private, _) if self.t.tainted(a) => Ok(self.t.load(st.mem, a, n, st.frame_tainted)),
            _ => {
                self.outside(side, a, n, guard);
                Ok(self.t.load(st.mem, a, n, false))
            }
        }
    }

    /// Whether a callee may have left something in this byte of the frame, and neither side writes it at a constant
    /// distance. Where all is one memory, this has to be told apart: there the byte is the same on both sides.
    fn left(&self, off: i64) -> bool {
        self.dead.is_some_and(|d| off < d) && self.in_frame(off) && !self.written.iter().any(|w| w.contains(&off))
    }

    /// What is in memory at a constant distance from the stack pointer, where the frame is a part of the one memory.
    fn at_offset(&mut self, st: &State, a: T, off: i64, n: u8, tainted: bool) -> T {
        if !(0..n.into()).any(|k| self.left(off.wrapping_add(k))) {
            return self.t.load(st.mem, a, n, tainted);
        }
        let mut v = None;
        for k in 0..n {
            let b = if self.left(off.wrapping_add(k.into())) {
                self.t.var(8, "left_by_callee", true)
            } else {
                let a = self.t.add_int(a, k.into());
                self.t.select(st.mem, a, tainted)
            };
            v = Some(v.map_or(b, |v| self.t.concat(b, v)));
        }
        v.unwrap_or_else(|| self.t.int(n * 8, 0))
    }

    /// Whether a callee that looks at the frame from one offset up to another could find a byte that no side has
    /// written and an earlier callee may have.
    fn leftovers(&self, from: i64, to: i64) -> bool {
        let to = to.min(self.dead.unwrap_or(i64::MIN)).min(self.end);
        let from = from.max(-WINDOW);
        from < to && self.gaps(from, to)
    }

    /// Whether neither side writes some byte in between.
    fn gaps(&self, from: i64, to: i64) -> bool {
        let both: BTreeSet<&i64> = self.written.iter().flat_map(|w| w.range(from..to)).collect();
        i64::try_from(both.len()).is_ok_and(|n| n < to - from)
    }

    fn address(&self, side: Side) -> Refusal {
        Refusal::Frame(format!("{} computes addresses in its frame that are not constant", side_name(side)))
    }

    fn escapes(&self, side: Side, how: &str) -> Refusal {
        Refusal::Frame(format!("{} {how} an address of its frame", side_name(side)))
    }

    /// Nothing is stored where memory is constant. This is assumed of the original; of the candidate it has to be
    /// shown, or it could write there, read what was assumed, and restore the bytes in the end.
    fn keeps_constants(&mut self, side: Side, a: T, n: u8, guard: T) {
        let proof = self.proof;
        let inside = |o: i64| self.in_frame(o) && self.in_frame(o.wrapping_add(i64::from(n) - 1));
        if self.t.sp_offset(a).is_some_and(inside) || self.t.is_false(guard) {
            return;
        }
        for c in &proof.constants {
            let more = u64::from(n) - 1;
            let start = self.t.int(64, c.addr.wrapping_sub(more).into());
            let size = self.t.int(64, (c.bytes.len() as u64 + more).into());
            let d = self.t.bin(BinOp::Sub, a, start);
            let out = self.t.cmp(CmpOp::Ule, size, d);
            let not = self.t.not(guard);
            let fact = self.t.or(not, out);
            if !self.t.is_true(fact) {
                match side {
                    Side::Original => self.assumed.push(fact),
                    Side::Candidate => self.owed.push((fact, None)),
                }
            }
        }
    }

    fn store(&mut self, side: Side, st: &mut State, a: T, n: u8, v: T, guard: T) -> Result<(), Refusal> {
        self.access(side, a, n, true, guard);
        self.keeps_constants(side, a, n, guard);
        let off = self.t.sp_offset(a);
        if let Some(off) = off {
            for k in 0..i64::from(n) {
                let at = off.wrapping_add(k);
                if self.in_frame(at) && !self.written[i(side)].contains(&at) {
                    return Err(Refusal::Unwritten(side, off, n));
                }
            }
        }
        let inside = off.is_some_and(|o| self.in_frame(o) && self.in_frame(o.wrapping_add(i64::from(n) - 1)));
        if self.aside && !inside {
            self.stores[i(side)].push((guard, a, n, v));
        }
        match (self.proof.memory, off) {
            (Memory::Flat, _) => {}
            (Memory::Split, Some(off)) => {
                for k in 0..n {
                    let at = off.wrapping_add(k.into());
                    let b = self.t.extract(8 * k + 7, 8 * k, v);
                    if self.in_frame(at) {
                        st.slots.insert(at, b);
                    } else {
                        if self.t.tainted(b) {
                            return Err(self.escapes(side, "stores"));
                        }
                        let a = self.t.add_int(a, k.into());
                        st.mem = self.t.store(st.mem, a, b);
                    }
                }
                return Ok(());
            }
            (Memory::Split, None) if self.t.tainted(a) => return Err(self.address(side)),
            (Memory::Private, _) if self.t.tainted(a) => {
                if self.t.tainted(v) {
                    if !inside {
                        return Err(self.escapes(side, "stores"));
                    }
                    st.frame_tainted = true;
                }
            }
            _ => {
                if self.t.tainted(v) {
                    return Err(self.escapes(side, "stores"));
                }
                self.outside(side, a, n, guard);
            }
        }
        st.mem = self.t.store_all(st.mem, a, n, v);
        Ok(())
    }

    /// The order in which ways are joined. A run comes on one of them, so every order means the same. Terms are
    /// shared by both sides, so if the sides have the same guards, they get the same joined state, whatever the order
    /// of their blocks.
    fn first(&self, guard: T) -> (T, bool) {
        match self.t.node(guard) {
            Node::Un(UnOp::Not, g) => (g, true),
            _ => (guard, false),
        }
    }

    fn merge(&mut self, side: Side, mut ways: Vec<(T, State)>) -> Option<(T, State)> {
        ways.sort_by_key(|(g, _)| self.first(*g));
        let (mut guard, mut st) = ways.pop()?;
        while let Some((g, s)) = ways.pop() {
            for (l, v) in &s.locs {
                let old = st.locs.get(l).copied().unwrap_or(*v);
                let new = self.t.ite(g, *v, old);
                st.locs.insert(*l, new);
            }
            let slots: BTreeSet<i64> = st.slots.keys().chain(s.slots.keys()).copied().collect();
            for off in slots {
                let (a, b) = (self.slot(side, &s, off), self.slot(side, &st, off));
                let v = self.t.ite(g, a, b);
                st.slots.insert(off, v);
            }
            st.mem = self.t.ite(g, s.mem, st.mem);
            st.frame_tainted |= s.frame_tainted;
            st.called |= s.called;
            guard = self.t.or(g, guard);
        }
        Some((guard, st))
    }

    /// The copies of blocks that are reached from a node without passing a cut, each after all that lead to it.
    fn order(&self, side: Side, start: usize) -> Result<Vec<usize>, Refusal> {
        let nodes = &self.proof.covers[i(side)].nodes;
        let next = |n: usize| {
            let mut out = vec![];
            // A call is a cut as well: what follows it belongs to the next segment.
            if !matches!(self.f[i(side)].blocks[nodes[n].block].term, Some(Term::Call(..))) {
                for e in &nodes[n].next {
                    targets(e, &mut |t| out.push(t));
                }
            }
            out.retain(|t| !self.cuts[i(side)].contains(t));
            out
        };
        // 1: on the way, 2: done.
        let mut mark = HashMap::from([(start, 1)]);
        let mut stack = vec![(start, next(start))];
        let mut order = vec![];
        while let Some((n, rest)) = stack.last_mut() {
            match rest.pop() {
                None => {
                    mark.insert(*n, 2);
                    order.push(*n);
                    stack.pop();
                }
                Some(t) => match mark.get(&t) {
                    Some(1) => {
                        return Err(Refusal::Shape(format!("a loop of {} has no cut", side_name(side))));
                    }
                    Some(_) => {}
                    None => {
                        mark.insert(t, 1);
                        stack.push((t, next(t)));
                    }
                },
            }
        }
        order.reverse();
        Ok(order)
    }

    /// Where an edge leads, with the condition and the state there. `None` is a place that is claimed not to be
    /// reached.
    pub fn follow(&mut self, side: Side, e: &Edge, guard: T, st: State) -> Vec<(Option<usize>, T, State)> {
        let mut out = vec![];
        let (mut e, mut guard) = (e, guard);
        loop {
            match e {
                _ if self.t.is_false(guard) => break,
                Edge::Never => {
                    out.push((None, guard, st));
                    break;
                }
                Edge::To(n) => {
                    out.push((Some(*n), guard, st));
                    break;
                }
                Edge::By(item, cases, rest) => {
                    let v = self.item(side, &st, *item);
                    self.tested(side, v, guard);
                    for c in cases {
                        let k = self.t.int(item.width(), c.value);
                        let is = self.t.eq(v, k);
                        let g = self.t.and(guard, is);
                        if !self.t.is_false(g) {
                            let mut st = st.clone();
                            // Under the condition the item has this value, so it may be written down as a number.
                            match *item {
                                Item::Loc(l) => {
                                    st.locs.insert(l, k);
                                }
                                Item::Slot(off, n) => self.put_slot(&mut st, off, n, k),
                                // `check_shape` has refused it.
                                Item::At(..) => {}
                            }
                            out.push((Some(c.to), g, st));
                        }
                        let not = self.t.not(is);
                        guard = self.t.and(guard, not);
                    }
                    e = rest;
                }
            }
        }
        out
    }

    /// Runs one side from a node until it returns, stops, calls or reaches a cut, over all paths at once.
    pub fn run(&mut self, side: Side, start: usize, st: State, guard: T) -> Result<Vec<End>, Refusal> {
        let order = self.order(side, start)?;
        let (f, proof) = (self.f[i(side)], self.proof);
        let mut waiting: HashMap<usize, Vec<(T, State)>> = HashMap::from([(start, vec![(guard, st)])]);
        let mut cuts: BTreeMap<usize, Vec<(T, State)>> = BTreeMap::new();
        let mut traps: BTreeMap<u8, Vec<(T, State)>> = BTreeMap::new();
        let mut rets: Vec<(T, T, State)> = vec![];
        let mut never = vec![];
        let mut ends = vec![];
        for n in order {
            let Some(ways) = waiting.remove(&n) else { continue };
            let Some((guard, mut st)) = self.merge(side, ways) else { continue };
            let node = &proof.covers[i(side)].nodes[n];
            let b = &f.blocks[node.block];
            self.block = node.block;
            for (at, s) in b.stmts.iter().enumerate() {
                match s {
                    Stmt::Set(l, e) => {
                        let v = self.eval(side, &st, e, guard)?;
                        st.locs.insert(*l, v);
                    }
                    Stmt::Store { bytes, addr, value } => {
                        let a = self.eval(side, &st, addr, guard)?;
                        let v = self.eval(side, &st, value, guard)?;
                        self.store(side, &mut st, a, *bytes, v, guard)?;
                    }
                    Stmt::Havoc(l) => {
                        let v = match self.havoc.get(&(side, (n, at))) {
                            Some(v) => *v,
                            None => self.t.var(l.width(), "undefined", false),
                        };
                        st.locs.insert(*l, v);
                    }
                }
            }
            if self.t.len() > self.max_terms {
                return Err(Refusal::TooLarge);
            }
            let mut ways: Vec<(usize, T)> = vec![];
            match &b.term {
                None => return Err(Refusal::Shape("a block does not end".into())),
                Some(Term::Goto(_)) => ways.push((0, guard)),
                Some(Term::If(c, ..)) => {
                    let c = self.eval(side, &st, c, guard)?;
                    self.tested(side, c, guard);
                    let not = self.t.not(c);
                    ways.push((0, self.t.and(guard, c)));
                    ways.push((1, self.t.and(guard, not)));
                }
                Some(Term::Switch(e, cases, _)) => {
                    let v = self.eval(side, &st, e, guard)?;
                    self.tested(side, v, guard);
                    let mut left = guard;
                    for (k, (c, _)) in cases.iter().enumerate() {
                        let c = self.t.int(64, (*c).into());
                        let is = self.t.eq(v, c);
                        ways.push((k, self.t.and(left, is)));
                        let not = self.t.not(is);
                        left = self.t.and(left, not);
                    }
                    ways.push((cases.len(), left));
                }
                Some(Term::Call(e, _)) => {
                    let v = self.eval(side, &st, e, guard)?;
                    ends.push(End { stop: Stop::Call(n, v), guard, state: st });
                    continue;
                }
                Some(Term::Ret(e)) => {
                    let v = self.eval(side, &st, e, guard)?;
                    rets.push((guard, v, st));
                    continue;
                }
                Some(Term::Trap(c)) => {
                    traps.entry(*c).or_default().push((guard, st));
                    continue;
                }
            }
            for (k, g) in ways {
                for (to, g, st) in self.follow(side, &node.next[k], g, st.clone()) {
                    match to {
                        None => never.push((g, st)),
                        Some(t) if self.cuts[i(side)].contains(&t) => cuts.entry(t).or_default().push((g, st)),
                        Some(t) => waiting.entry(t).or_default().push((g, st)),
                    }
                }
            }
        }
        for (n, ways) in cuts {
            if let Some((guard, state)) = self.merge(side, ways) {
                ends.push(End { stop: Stop::Cut(n), guard, state });
            }
        }
        for (c, ways) in traps {
            if let Some((guard, state)) = self.merge(side, ways) {
                ends.push(End { stop: Stop::Trap(c), guard, state });
            }
        }
        let mut target = None;
        rets.sort_by_key(|(g, ..)| self.first(*g));
        for (g, v, _) in rets.iter().rev() {
            target = Some(match target {
                None => *v,
                Some(old) => self.t.ite(*g, *v, old),
            });
        }
        let rets = rets.into_iter().map(|(g, _, s)| (g, s)).collect();
        if let (Some(v), Some((guard, state))) = (target, self.merge(side, rets)) {
            ends.push(End { stop: Stop::Ret(v), guard, state });
        }
        if let Some((guard, state)) = self.merge(side, never) {
            ends.push(End { stop: Stop::Never, guard, state });
        }
        ends.retain(|e| !self.t.is_false(e.guard));
        Ok(ends)
    }

    fn goal(&mut self, goals: &mut Vec<Goal>, tag: Tag, what: impl Into<String>, a: T, b: T) {
        let term = self.t.eq(a, b);
        if !self.t.is_true(term) {
            goals.push(Goal { tag, what: what.into(), term, at: None });
        }
    }

    /// All memory is the same at the end, but for `except`, a condition on the address.
    fn same_memory(&mut self, goals: &mut Vec<Goal>, what: &str, m: [T; 2], except: impl FnOnce(&mut Self, T) -> T) {
        if m[0] == m[1] {
            return;
        }
        let at = self.t.var(64, "address", false);
        let (a, b) = (self.t.select(m[0], at, false), self.t.select(m[1], at, false));
        let same = self.t.eq(a, b);
        let except = except(self, at);
        let term = self.t.or(except, same);
        if !self.t.is_true(term) {
            goals.push(Goal { tag: Tag::Must, what: what.into(), term, at: Some(at) });
        }
    }

    /// Whether an address is one of these bytes of the frame.
    fn one_of(&mut self, at: T, bytes: &BTreeSet<i64>) -> T {
        let t = &mut self.t;
        let sp = t.sp();
        let d = t.bin(BinOp::Sub, at, sp);
        let mut r = t.bool(false);
        let mut left = bytes.iter().copied().peekable();
        while let Some(from) = left.next() {
            let mut n = 1u64;
            while left.next_if(|x| *x == from + n as i64).is_some() {
                n += 1;
            }
            let x = t.add_int(d, u128::from((from as u64).wrapping_neg()));
            let size = t.int(64, n.into());
            let is = t.cmp(CmpOp::Ult, x, size);
            r = t.or(r, is);
        }
        r
    }

    /// That the arguments which the function has got on the stack are the same when both sides end.
    fn own_args_goals(&mut self, st: [&State; 2]) -> Vec<Goal> {
        let mut goals = vec![];
        let from = frame_end(self.f[0].abi, 0);
        if from >= self.end {
            return goals;
        }
        if self.proof.memory == Memory::Split {
            // What nobody has written is as it was at the entry, or as a callee has left it for both.
            let both = self.written[0].union(&self.written[1]).copied();
            for off in both.filter(|o| (from..self.end).contains(o)).collect::<Vec<i64>>() {
                let [a, b] = Side::BOTH.map(|s| self.item(s, st[i(s)], Item::Slot(off, 1)));
                self.goal(&mut goals, Tag::Must, format!("the argument at sp + {off:#x}"), a, b);
            }
        } else {
            let args: BTreeSet<i64> = (from..self.end).collect();
            self.same_memory(&mut goals, "the arguments on the stack", st.map(|s| s.mem), |k, at| {
                let is = k.one_of(at, &args);
                k.t.not(is)
            });
        }
        goals
    }

    /// What must be the same when both sides return.
    pub fn ret_goals(&mut self, target: [T; 2], st: [&State; 2]) -> Vec<Goal> {
        let mut goals = vec![];
        let abi = self.f[0].abi;
        self.goal(&mut goals, Tag::Must, "the return address", target[0], target[1]);
        let mut locs: BTreeSet<Loc> = self.proof.outputs.iter().copied().collect();
        locs.insert(Loc::Reg(0));
        locs.extend(preserved(abi));
        for l in locs {
            let [a, b] = Side::BOTH.map(|s| self.item(s, st[i(s)], Item::Loc(l)));
            self.goal(&mut goals, Tag::Must, format!("{l} at the return"), a, b);
        }
        // The frame is given up only if the stack pointer is above it.
        let [rsp, _] = Side::BOTH.map(|s| self.item(s, st[i(s)], Item::Loc(Loc::Reg(RSP))));
        let sp = self.t.sp();
        let d = self.t.bin(BinOp::Sub, rsp, sp);
        let d = self.t.add_int(d, u128::from(8u64.wrapping_neg()));
        let size = self.t.int(64, STACK.into());
        let term = self.t.cmp(CmpOp::Ult, d, size);
        if !self.t.is_true(term) {
            goals.push(Goal { tag: Tag::Must, what: "the frame is released at the return".into(), term, at: None });
        }
        self.same_memory(&mut goals, "memory at the return", st.map(|s| s.mem), Self::is_in_frame);
        goals
    }

    pub fn trap_goals(&mut self, st: [&State; 2]) -> Vec<Goal> {
        let mut goals = vec![];
        self.same_memory(&mut goals, "memory at the trap", st.map(|s| s.mem), Self::is_in_frame);
        goals
    }

    /// What must be the same at a call, and what both sides know afterwards.
    pub fn call(
        &mut self,
        number: usize,
        target: [T; 2],
        st: [&State; 2],
    ) -> Result<(Vec<Goal>, [State; 2], After), Refusal> {
        let mut goals = vec![];
        let abi = self.f[0].abi;
        let Some(&Call { args: limit, kept: keep, dead, .. }) = self.proof.calls.get(number) else {
            return Err(Refusal::Shape("a call that the proof does not have".into()));
        };
        let memory = self.proof.memory;
        self.goal(&mut goals, Tag::Must, "the address that is called", target[0], target[1]);
        for l in arguments(abi) {
            let v = Side::BOTH.map(|s| self.item(s, st[i(s)], Item::Loc(l)));
            for s in Side::BOTH {
                if memory != Memory::Flat && self.t.tainted(v[i(s)]) {
                    return Err(self.escapes(s, &format!("gives a callee (in {l})")));
                }
            }
            self.goal(&mut goals, Tag::Must, format!("{l} at a call"), v[0], v[1]);
        }
        let rsp = Side::BOTH.map(|s| self.item(s, st[i(s)], Item::Loc(Loc::Reg(RSP))));
        let off = rsp.map(|r| self.t.sp_offset(r));
        if memory != Memory::Split {
            self.goal(&mut goals, Tag::Must, "rsp at a call", rsp[0], rsp[1]);
        }
        // Bytes of the frame that can be different, and those that somebody asks for afterwards.
        let both = self.written[0].union(&self.written[1]).copied();
        let both: BTreeSet<i64> = both.filter(|o| self.in_frame(*o)).collect();
        let named = self.asked[0].union(&self.asked[1]).copied();
        let named: BTreeSet<i64> = named.filter(|o| self.in_frame(*o)).chain(both.iter().copied()).collect();
        let mut after = st.map(Clone::clone);
        let mem = self.t.mem("memory_after");
        let home = home(abi);
        for off in off {
            // With a stack pointer that is anywhere, or above the frame, it is not told apart what the callee leaves.
            let Some(own) = off.map(|o| o.saturating_add(home)) else {
                self.dead_stack = true;
                continue;
            };
            if dead.is_none_or(|d| d < own) {
                return Err(Refusal::Dead(number, own));
            }
            self.dead_stack |= own > self.end;
        }
        match (memory, off) {
            (Memory::Flat, off) => {
                // The callee may have the address of the frame: all of it counts, but for what is the callee's own.
                let gone: BTreeSet<i64> = match off {
                    [Some(a), Some(b)] if a == b => {
                        named.iter().copied().filter(|o| *o < a.saturating_add(home)).collect()
                    }
                    _ => BTreeSet::new(),
                };
                self.same_memory(&mut goals, "memory at a call", st.map(|s| s.mem), |k, at| k.one_of(at, &gone));
                if let Some(a) = off[0] {
                    self.dead_stack |= self.leftovers(a.saturating_add(home), self.end);
                }
                for s in &mut after {
                    s.mem = mem;
                    for o in &gone {
                        let v = self.t.var(8, "left_by_callee", true);
                        self.put_slot(s, *o, 1, v);
                    }
                }
            }
            (_, [Some(a), Some(b)]) => {
                let off = [a, b];
                // What is in the frame may be different, so the callee must not find a way there.
                self.private = true;
                if memory == Memory::Split {
                    self.same_memory(&mut goals, "memory at a call", st.map(|s| s.mem), |k, _| k.t.bool(false));
                } else {
                    self.same_memory(&mut goals, "memory at a call", st.map(|s| s.mem), |k, at| k.one_of(at, &both));
                }
                let end = self.end_of_args(limit, off[0])?;
                let places = self.stack_args(&mut goals, number, end, st, off)?;
                // The bytes of each side that somebody could ask for, by their distance from its stack pointer.
                let bytes = Side::BOTH.map(|s| -> BTreeSet<i64> {
                    let s = i(s);
                    let away = |o: &i64| o - off[s];
                    if memory == Memory::Split {
                        let known = st[s].slots.keys().chain(&self.written[s]).chain(&self.asked[s]);
                        known.filter(|o| self.in_frame(**o)).map(away).collect()
                    } else {
                        named.iter().map(away).collect()
                    }
                });
                let keep = keep && limit.is_none();
                let mut changed: BTreeMap<i64, [Option<T>; 2]> = BTreeMap::new();
                for k in bytes[0].union(&bytes[1]).filter(|k| (home..end).contains(k)) {
                    if keep {
                        self.kept_args.insert(number);
                        break;
                    }
                    changed.insert(*k, self.argument_after(st, off, *k, places.contains(k)));
                }
                for s in Side::BOTH {
                    let new = &mut after[i(s)];
                    new.mem = mem;
                    new.called = true;
                    for k in &bytes[i(s)] {
                        let at = off[i(s)] + *k;
                        let v = if *k < home {
                            self.t.var(8, "left_by_callee", true)
                        } else if let Some(v) = changed.get(k).and_then(|v| v[i(s)]) {
                            v
                        } else {
                            self.item(s, st[i(s)], Item::Slot(at, 1))
                        };
                        self.put_slot(new, at, 1, v);
                    }
                }
            }
            _ => return Err(Refusal::Frame("the stack pointer at a call is not at a constant distance".into())),
        }
        let (mut locs, mut others) = (BTreeMap::new(), BTreeMap::new());
        for l in (0..16).flat_map(|r| [Loc::Reg(r), Loc::Xmm(r)]).chain(Flag::ALL.map(Loc::Flag)) {
            if kept(abi, l) {
                continue;
            }
            let v = self.t.var(l.width(), &format!("{l}_after"), false);
            locs.insert(l, v);
            // The results are the same as the arguments were. What else is in a register afterwards may be what was
            // there before, so it is the same on both sides only if it was.
            let mut w = v;
            if !results().contains(&l) {
                let [a, b] = Side::BOTH.map(|s| self.item(s, st[i(s)], Item::Loc(l)));
                let same = self.t.eq(a, b);
                let other = self.t.var(l.width(), &format!("{l}_after"), false);
                w = self.t.ite(same, v, other);
                if !self.t.is_true(same) {
                    others.insert(l, other);
                }
            }
            after[0].locs.insert(l, v);
            after[1].locs.insert(l, w);
        }
        Ok((goals, after, After { locs, others, mem }))
    }

    /// Where the arguments of a callee end, counted from the stack pointer of its call. They lie below the return address
    /// of the original, which no callee uses. If the original has given up its frame, as before a jump to another
    /// function, they are among its own arguments, and the frame ends where these end.
    fn end_of_args(&self, limit: Option<u32>, off: i64) -> Result<i64, Refusal> {
        let room = if off < RETURN { off.min(0).saturating_neg() } else { self.end.saturating_sub(off) };
        match limit.map(|n| (n, home(self.f[0].abi) + i64::from(n))) {
            None => Ok(room),
            Some((1.., end)) if off < RETURN && end > room => {
                Err(Refusal::Frame("a callee has the return address of the original among its arguments".into()))
            }
            Some((_, end)) => Ok(end),
        }
    }

    /// Whether a side can have an argument of a callee in the byte at a distance from the stack pointer of the call.
    fn for_args(&self, off: i64, k: i64) -> bool {
        let at = off.saturating_add(k);
        self.in_frame(at) && (at < 0 || off >= RETURN)
    }

    /// What both sides find after a call in a byte that the callee may take for an argument. If it was the same, the
    /// callee has done the same with it. Otherwise nobody knows whether it has done anything. Nothing where a side has
    /// no place for arguments.
    fn argument_after(&mut self, st: [&State; 2], off: [i64; 2], k: i64, same: bool) -> [Option<T>; 2] {
        if same {
            // This is one of the goals at the call.
            return [Some(self.t.var(8, "argument_after", false)); 2];
        }
        if !off.iter().all(|o| self.for_args(*o, k)) {
            // Nobody has written there, so it is no argument, see [`crate::Assumption::DeadStack`].
            self.dead_stack = true;
            return off.map(|o| self.for_args(o, k).then(|| self.t.var(8, "argument_after", true)));
        }
        let [a, b] = Side::BOTH.map(|s| self.item(s, st[i(s)], Item::Slot(off[i(s)] + k, 1)));
        let (same, tainted) = (self.t.eq(a, b), self.t.tainted(a) || self.t.tainted(b));
        let v = self.t.var(8, "argument_after", tainted);
        let other = self.t.var(8, "argument_after", true);
        [Some(v), Some(self.t.ite(same, v, other))]
    }

    /// Everything that a side has put on the stack at or above the stack pointer could be an argument, up to `end`.
    /// Returns the distances of these bytes from the stack pointer.
    fn stack_args(
        &mut self,
        goals: &mut Vec<Goal>,
        number: usize,
        end: i64,
        st: [&State; 2],
        off: [i64; 2],
    ) -> Result<BTreeSet<i64>, Refusal> {
        let home = home(self.f[0].abi);
        if off[0] != off[1] && off.iter().any(|o| *o >= 0) {
            return Err(Refusal::Frame("the stack pointers at a call differ above the frame".into()));
        }
        if off.iter().any(|o| *o < -WINDOW) {
            return Err(Refusal::Frame("the frame at a call is too large".into()));
        }
        let mut places: BTreeSet<i64> = BTreeSet::new();
        // Bytes that nobody has written are the same on both sides only if they are the same bytes, and no callee has
        // left something there.
        let mut others = off[0] != off[1];
        for s in [0, 1] {
            places.extend(self.written[s].iter().map(|o| o - off[s]).filter(|k| (home..end).contains(k)));
            others |= self.leftovers(off[s].saturating_add(home), off[s].saturating_add(end));
        }
        if others && i64::try_from(places.len()).is_ok_and(|n| n < end - home) {
            if self.proof.calls[number].args.is_some() {
                // The callee is known to take them.
                let what = "an argument of a callee that nobody has written".into();
                goals.push(Goal { tag: Tag::StackArg(number), what, term: self.t.bool(false), at: None });
            }
            self.dead_stack = true;
        }
        for k in &places {
            let what = format!("the byte at rsp + {k:#x} at a call, which may be an argument");
            if !off.iter().all(|o| self.for_args(*o, *k)) {
                // One side has something else there, like its return address, and the callee could change it.
                goals.push(Goal { tag: Tag::StackArg(number), what, term: self.t.bool(false), at: None });
                continue;
            }
            let v = Side::BOTH.map(|s| self.item(s, st[i(s)], Item::Slot(off[i(s)] + k, 1)));
            for s in Side::BOTH {
                if self.t.tainted(v[i(s)]) {
                    return Err(self.escapes(s, "may give a callee (on the stack)"));
                }
            }
            self.goal(goals, Tag::StackArg(number), what, v[0], v[1]);
        }
        Ok(places)
    }

    /// The goals at a cut, and the values of its items.
    pub fn cut_goals(&mut self, cut: usize, st: [&State; 2]) -> Result<(Vec<Goal>, Vec<T>), Refusal> {
        let proof = self.proof;
        let r = &proof.cuts[cut].relation;
        let mut goals = vec![];
        let mut known: HashMap<(Side, Item), T> = HashMap::new();
        let mut values = vec![];
        for (n, d) in r.defs.iter().enumerate() {
            let v = self.item(d.side, st[i(d.side)], d.item);
            known.insert((d.side, d.item), v);
            values.push(v);
            let allowed = match &d.is {
                None => d.tainted,
                // A number is no address of the frame, however it was computed.
                Some(Value::Const(..)) => true,
                Some(e) => self.claims_taint(r, e),
            };
            if proof.memory != Memory::Flat && !allowed && self.t.tainted(v) {
                return Err(Refusal::Taint(cut, Tainted::Def(n)));
            }
            if let Some(e) = &d.is {
                let e = self.value(e, &known);
                let what = format!("{}{} = {}", d.item, if d.side == Side::Candidate { "'" } else { "" }, d_text(d));
                self.goal(&mut goals, Tag::Def(n), what, v, e);
            }
        }
        for (n, f) in r.facts.iter().enumerate() {
            let (a, b) = (self.value(&f.1, &known), self.value(&f.2, &known));
            let term = self.t.cmp(f.0, a, b);
            if !self.t.is_true(term) {
                goals.push(Goal { tag: Tag::Fact(n), what: f.to_string(), term, at: None });
            }
        }
        for s in Side::BOTH {
            if st[i(s)].frame_tainted && !r.frame_tainted[i(s)] && proof.memory == Memory::Private {
                return Err(Refusal::Taint(cut, Tainted::Frame(s)));
            }
        }
        let mut open = BTreeSet::new();
        if proof.memory != Memory::Split {
            for d in &r.defs {
                if let Item::Slot(off, n) = d.item {
                    open.extend((0..i64::from(n)).map(|k| off + k));
                }
            }
        }
        self.same_memory(&mut goals, "memory at a cut", st.map(|s| s.mem), |k, at| k.one_of(at, &open));
        // These come last, because they are a question of their own.
        for (n, v) in r.far.iter().enumerate() {
            let a = self.value(v, &known);
            let term = self.not_in_frame(a);
            if !self.t.is_true(term) {
                goals.push(Goal { tag: Tag::Far(n), what: format!("{v} is not in the frame"), term, at: Some(a) });
            }
        }
        Ok((goals, values))
    }

    /// Whether the relation admits that this value may depend on the stack pointer. A number does not, even if it
    /// was computed so.
    fn claims_taint(&self, r: &Relation, v: &Value) -> bool {
        // Definitions only point backwards, so this ends.
        let mut todo = vec![v];
        while let Some(v) = todo.pop() {
            match v {
                Value::Const(..) => {}
                Value::Sp(_) => return true,
                Value::Item(s, i) => {
                    let Some(d) = r.defs.iter().find(|d| (d.side, d.item) == (*s, *i)) else { return false };
                    match &d.is {
                        None if d.tainted => return true,
                        None => {}
                        Some(v) => todo.push(v),
                    }
                }
                Value::Bin(_, a, b) | Value::Concat(a, b) => todo.extend([a.as_ref(), b.as_ref()]),
                Value::Zext(_, a) | Value::Sext(_, a) | Value::Extract(_, _, a) => todo.push(a),
            }
        }
        false
    }

    fn cut_at(&self, at: [usize; 2]) -> Option<usize> {
        self.proof.cuts.iter().position(|c| c.at == at)
    }

    /// Everything that has to be shown for the way from one cut to the next ones.
    pub fn obligations(&mut self, cut: usize) -> Result<Vec<Obligation>, Refusal> {
        let proof = self.proof;
        let from = &proof.cuts[cut];
        let (states, mut facts) = if cut == 0 { (self.entry(), vec![]) } else { self.at_cut(cut) };
        if let (0, Some(Bound { bits: Some(bits), .. })) = (cut, self.bound) {
            for (l, v) in self.inputs.clone() {
                if l.width() >= 64 && l.width() > bits && l != Loc::Reg(RSP) && !matches!(l, Loc::Base(_)) {
                    let top = self.t.extract(l.width() - 1, bits, v);
                    let zero = self.t.int(l.width() - bits, 0);
                    facts.push(self.t.eq(top, zero));
                }
            }
        }
        let yes = self.t.bool(true);
        let [a, b] = states;
        let start = from.start();
        let ends = [self.run(Side::Original, start[0], a, yes)?, self.run(Side::Candidate, start[1], b, yes)?];
        let mut out = vec![];
        for (s, ends) in Side::BOTH.iter().zip(&ends) {
            for e in ends.iter().filter(|e| matches!(e.stop, Stop::Never)) {
                let what = format!("{} {TARGETS}", side_name(*s));
                out.push(self.nowhere(what, vec![e.guard], vec![]));
            }
        }
        let left: Vec<T> = ends.iter().flatten().filter(|e| self.left_out(&e.stop)).map(|e| e.guard).collect();
        let ends = ends.map(|e| e.into_iter().filter(|e| !self.left_out(&e.stop)).collect::<Vec<End>>());
        for x in ends[0].iter().filter(|e| !matches!(e.stop, Stop::Never)) {
            let mut others = self.t.bool(false);
            let mut ways = vec![];
            for y in ends[1].iter().filter(|e| !matches!(e.stop, Stop::Never)) {
                let given = vec![x.guard, y.guard];
                let st = [&x.state, &y.state];
                match (&x.stop, &y.stop) {
                    (Stop::Cut(n), Stop::Cut(m)) if self.cut_at([*n, *m]).is_some() => {
                        let to = self.cut_at([*n, *m]).unwrap_or(0);
                        self.cut_obligations(to, given, st, &mut out)?;
                    }
                    (Stop::Call(n, a), Stop::Call(m, b))
                        if let Some(c) = proof.calls.iter().position(|c| c.at == [*n, *m]) =>
                    {
                        let (goals, after, _) = self.call(c, [*a, *b], st)?;
                        let what = format!("the call at nodes {n} and {m}");
                        out.push(Obligation::new(To::Call(c), what, given, goals));
                        self.after_call([*n, *m], [x.guard, y.guard], after, &mut out)?;
                    }
                    (Stop::Ret(a), Stop::Ret(b)) => {
                        let goals = self.ret_goals([*a, *b], st);
                        self.meet(At::Ret, &given, st);
                        out.push(Obligation::new(To::Ret, "both return the same", given, goals));
                    }
                    (Stop::Trap(a), Stop::Trap(b)) if a == b => {
                        let goals = self.trap_goals(st);
                        self.meet(At::Trap(*a), &given, st);
                        out.push(Obligation::new(To::Trap(*a), format!("both stop with trap {a}"), given, goals));
                    }
                    (x, y) => {
                        let meet = match (x, y) {
                            (Stop::Cut(n), Stop::Cut(m)) => Meet::Cuts([*n, *m]),
                            (Stop::Call(n, _), Stop::Call(m, _)) => Meet::Calls([*n, *m]),
                            _ => Meet::Other,
                        };
                        others = self.t.or(others, given[1]);
                        ways.push((meet, given[1]));
                    }
                }
            }
            let what = format!("when the original {}, the candidate does so too", stop_text(&x.stop));
            out.push(self.nowhere(what, vec![x.guard, others], ways));
        }
        let mut goals: Vec<Goal> = vec![];
        for (term, at) in std::mem::take(&mut self.owed) {
            if !self.assumed.contains(&term) && !facts.contains(&term) && !goals.iter().any(|g| g.term == term) {
                goals.push(Goal {
                    tag: Tag::Must,
                    what: "that the candidate reads and writes outside of its frame and of constant memory".into(),
                    term,
                    at,
                });
            }
        }
        let what = "no address that the candidate computes points into the frame by chance";
        out.push(Obligation { assume: true, ..Obligation::new(To::Frame, what, vec![], goals) });
        self.facts = facts;
        self.complete(&mut out);
        if self.t.len() > self.max_terms {
            return Err(Refusal::TooLarge);
        }
        for guard in left {
            // Nothing is said of these runs beside the proof either.
            let not = self.t.not(guard);
            self.facts.push(not);
        }
        Ok(out)
    }

    /// Takes note of two ends that fit together.
    fn meet(&mut self, at: At, given: &[T], st: [&State; 2]) {
        if self.aside {
            self.met.push(Met { at, given: given.to_vec(), st: st.map(Clone::clone) });
        }
    }

    fn nowhere(&mut self, what: String, given: Vec<T>, ways: Vec<(Meet, T)>) -> Obligation {
        let goals = vec![Goal { tag: Tag::Must, what: what.clone(), term: self.t.bool(false), at: None }];
        Obligation { ways, ..Obligation::new(To::Nowhere, what, given, goals) }
    }

    fn cut_obligations(
        &mut self,
        to: usize,
        given: Vec<T>,
        st: [&State; 2],
        out: &mut Vec<Obligation>,
    ) -> Result<(), Refusal> {
        let (mut goals, values) = self.cut_goals(to, st)?;
        self.meet(At::Cut(to), &given, st);
        let at = self.proof.cuts[to].at;
        let of = |what: &str| format!("{what} at nodes {} and {}", at[0], at[1]);
        let far = goals.iter().position(|g| matches!(g.tag, Tag::Far(_))).map(|n| goals.split_off(n));
        out.push(Obligation { values, ..Obligation::new(To::Cut(to), of("the relation"), given.clone(), goals) });
        // What the original has used on the way is not in the frame.
        if let Some(goals) = far {
            let what = of("the addresses outside of the frame");
            out.push(Obligation { assume: true, ..Obligation::new(To::Far(to), what, given, goals) });
        }
        Ok(())
    }

    fn after_call(
        &mut self,
        at: [usize; 2],
        guards: [T; 2],
        after: [State; 2],
        out: &mut Vec<Obligation>,
    ) -> Result<(), Refusal> {
        let proof = self.proof;
        let [a, b] = after;
        let edge = |s: usize| proof.covers[s].nodes[at[s]].next.first();
        let (Some(e), Some(g)) = (edge(0), edge(1)) else {
            return Err(Refusal::Shape("a call that goes nowhere".into()));
        };
        let xs = self.follow(Side::Original, e, guards[0], a);
        let ys = self.follow(Side::Candidate, g, guards[1], b);
        for (n, g, st) in &xs {
            for (m, h, su) in &ys {
                let given = vec![*g, *h];
                match (n, m) {
                    (Some(n), Some(m)) if self.cut_at([*n, *m]).is_some() => {
                        let to = self.cut_at([*n, *m]).unwrap_or(0);
                        self.cut_obligations(to, given, [st, su], out)?;
                    }
                    _ => {
                        let meet = match (n, m) {
                            (Some(n), Some(m)) => Meet::Cuts([*n, *m]),
                            _ => Meet::Other,
                        };
                        let yes = self.t.bool(true);
                        out.push(self.nowhere(
                            "both go on at the same place after a call".into(),
                            given,
                            vec![(meet, yes)],
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// The question whether an obligation can be violated. `unsat` means that it holds. The terms in `also` are
    /// defined, so that a model can tell their values. [`How`] says in which form it is put.
    pub fn question(&mut self, o: &Obligation, goals: &[&Goal], how: How, extra: Extra) -> Asked {
        use std::fmt::Write;
        let mut roots = o.given.clone();
        if extra.assume || o.assume {
            roots.extend(&self.assumed);
        }
        if how.slice {
            roots = self.near(&roots, goals);
        }
        let mut rest: Vec<T> = goals.iter().map(|g| g.term).chain(extra.also.iter().copied()).collect();
        if !self.aside {
            // What is beside a proof has to do with one budget for all questions of a segment.
            self.normal.begin();
        }
        let solved = how.normal && self.t.solve(&mut roots, &mut rest);
        let mut split = false;
        if how.parts {
            let also = rest.split_off(goals.len());
            let mut all = vec![];
            for g in &rest {
                for (other, goal) in self.t.cases(&roots, *g) {
                    let goal = self.normal.addresses(&mut self.t, goal);
                    all.push(self.t.or(other, goal));
                }
            }
            split = all != rest;
            rest = all;
            rest.extend(also);
        }
        let given = roots.len();
        let all = roots.len() + rest.len() - extra.also.len();
        roots.extend(rest);
        let mut merges = vec![];
        if how.normal {
            let mut form = std::mem::take(&mut self.normal);
            (roots, merges) = form.shrink(&mut self.t, &roots);
            self.normal = form;
        }
        let mut s = String::from(if how.apart { "(set-logic QF_AUFBV)\n" } else { "(set-logic QF_ABV)\n" });
        let apart = if how.apart {
            self.t.smt_apart(&roots, &mut s)
        } else {
            self.t.smt(&roots, &mut s);
            false
        };
        for g in &roots[..given] {
            let _ = writeln!(s, "(assert (= {} #b1))", self.t.smt_ref(*g));
        }
        s.push_str("(assert (or false");
        for g in &roots[given..all] {
            let _ = write!(s, " (= {} #b0)", self.t.smt_ref(*g));
        }
        s.push_str("))\n(check-sat)\n");
        Asked { text: s, also: roots.split_off(all), solved, apart, split, merges }
    }

    pub fn relation(&self, cut: usize) -> &Relation {
        &self.proof.cuts[cut].relation
    }

    /// Whether a value is no address in the frame or near it. Nothing if it is the stack pointer.
    pub fn far(&mut self, x: T) -> Option<T> {
        if x == self.t.sp() {
            return None;
        }
        let sp = self.t.sp();
        let end = self.t.add_int(sp, u128::from(STACK));
        let from = self.t.bin(BinOp::Sub, end, x);
        let size = self.t.int(64, u128::from(2 * STACK));
        let near = self.t.cmp(CmpOp::Ult, from, size);
        Some(self.t.not(near))
    }

    /// One text that asks for each goal alone whether it can fail. The answers are only good for taking guesses away.
    pub fn each(&self, o: &Obligation, goals: &[&Goal]) -> String {
        use std::fmt::Write;
        let roots: Vec<T> = o.given.iter().copied().chain(goals.iter().map(|g| g.term)).collect();
        let mut s = String::from("(set-logic QF_ABV)\n");
        self.t.smt(&roots, &mut s);
        for g in &o.given {
            let _ = writeln!(s, "(assert (= {} #b1))", self.t.smt_ref(*g));
        }
        for g in goals {
            let _ = writeln!(s, "(push 1)\n(assert (= {} #b0))\n(check-sat)\n(pop 1)", self.t.smt_ref(g.term));
        }
        s
    }

    /// The parts of conditions that share a variable with the goals and do not speak of memory. To know less is
    /// always allowed.
    fn near(&self, given: &[T], goals: &[&Goal]) -> Vec<T> {
        let vars = |roots: &[T]| {
            let mut out = BTreeSet::new();
            let mut memory = false;
            for t in self.t.reachable(roots) {
                memory |= self.t.width(t) == MEM;
                if matches!(self.t.node(t), Node::Var(..)) {
                    out.insert(t);
                }
            }
            (out, memory)
        };
        let goals: Vec<T> = goals.iter().map(|g| g.term).collect();
        let (wanted, _) = vars(&goals);
        let mut todo = given.to_vec();
        let mut seen = BTreeSet::new();
        let mut out = vec![];
        while let Some(g) = todo.pop() {
            if !seen.insert(g) {
                continue;
            }
            if let (Node::Bin(BinOp::And, a, b), 1) = (self.t.node(g), self.t.width(g)) {
                todo.extend([a, b]);
                continue;
            }
            let (has, memory) = vars(&[g]);
            if !memory && !has.is_disjoint(&wanted) {
                out.push(g);
            }
        }
        out.sort_unstable();
        out
    }

    /// The question whether two terms can differ.
    pub fn differ(&self, a: T, b: T) -> String {
        let mut s = String::from("(set-logic QF_ABV)\n");
        self.t.smt(&[a, b], &mut s);
        s + &format!("(assert (not (= {} {})))\n(check-sat)\n", self.t.smt_ref(a), self.t.smt_ref(b))
    }
}

/// What else a question contains.
#[derive(Clone, Copy, Debug, Default)]
pub struct Extra<'a> {
    /// The assumption about the frame, even where the encoding makes it unnecessary.
    pub assume: bool,
    pub also: &'a [T],
}

#[derive(Clone, Debug)]
pub struct Asked {
    pub text: String,
    /// The terms of [`Extra::also`] as they are named in the text.
    pub also: Vec<T>,
    /// Whether a variable was replaced by what a condition says that it is.
    pub solved: bool,
    /// Whether a function of which nothing is known stands for something.
    pub apart: bool,
    /// Whether a goal was taken apart.
    pub split: bool,
    pub merges: Vec<Merge>,
}

fn d_text(d: &crate::proof::Def) -> String {
    d.is.as_ref().map_or("anything".into(), ToString::to_string)
}

fn stop_text(s: &Stop) -> String {
    match s {
        Stop::Cut(n) => format!("reaches node {n}"),
        Stop::Call(n, _) => format!("calls at node {n}"),
        Stop::Ret(_) => "returns".into(),
        Stop::Trap(c) => format!("stops with trap {c}"),
        Stop::Never => "leaves its known targets".into(),
    }
}

pub fn targets(e: &Edge, f: &mut impl FnMut(usize)) {
    let mut e = e;
    loop {
        match e {
            Edge::To(n) => return f(*n),
            Edge::By(_, cases, rest) => {
                cases.iter().for_each(|c| f(c.to));
                e = rest;
            }
            Edge::Never => return,
        }
    }
}
