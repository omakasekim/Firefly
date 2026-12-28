//! What a function takes and gives back, as far as its code shows it, and the function made ready for the text that
//! people read: without what no caller can use, and with the lower part of a register under its own name.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use firefly_ir::{Abi, BinOp, Block, CmpOp, Expr, Function, Loc, REGS, RSP, Stmt, Term, Width};
use firefly_simplify::{class, join, live_after, number, order, reads, sweep_for, with};

use crate::cname::CName;
use crate::fold::fold;
use crate::stack::{
    FRAME, argument, first_free, follow_frame, forget_return, forget_saved, forget_unread, hand_over, name_frame,
    step_back,
};

/// What is known of the functions that are called.
#[derive(Clone, Debug, Default)]
pub struct Names {
    pub functions: BTreeMap<u64, Callee>,
    /// Functions from outside, by the place where the loader puts their address.
    pub imports: BTreeMap<u64, Callee>,
    /// What is known of a number in a function: the text at that address, or the name behind a hash.
    pub notes: BTreeMap<(u64, u128), String>,
    /// What the calls in a function are given in the code itself: a simplified form does not show all of it any more.
    pub calls: BTreeMap<u64, Calls>,
}

#[derive(Clone, Debug)]
pub struct Callee {
    pub name: CName,
    /// `None`: not known.
    pub shape: Option<Shape>,
}

/// The type of a parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A number of so many bits.
    Number(Width),
    /// The address of values with so many bytes.
    Pointer(u8),
    /// The address of anything.
    Address,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Shape {
    /// What it is given, in the order of the calling convention: more than there are registers for only if it comes from
    /// outside.
    pub arguments: Vec<Kind>,
    /// Whether it can be given more than that, as `printf` can.
    pub more: bool,
    /// The bits of the result. 0: there is none.
    pub result: Width,
    /// Other registers that it reads what the caller left in.
    pub others: Vec<Loc>,
}

/// Where a statement is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// Where it stands.
    Statement,
    /// As an argument or as the result, or nowhere.
    Elsewhere,
    /// As a remark: it changes what the caller finds.
    Remark,
}

pub struct Shown {
    pub f: Function,
    pub shape: Shape,
    /// How a place is called whose own name would not do: `edi` for the lower half of rdi.
    labels: HashMap<Loc, String>,
    /// For each block that ends in a call: whether something reads what the call returns.
    pub wanted: Vec<bool>,
    /// For each block that ends in a call: what the callee gets in registers.
    pub passed: Vec<Passed>,
    /// For each block that returns: whether the caller finds something in `rdx` that was put there in an earlier block.
    pub left: Vec<bool>,
    /// Where the results of calls are read.
    pub returned: Loc,
    /// For each statement of each block.
    pub roles: Vec<Vec<Role>>,
    /// Places that belong to the function: they are set before they are read.
    pub variables: BTreeSet<Loc>,
    /// Whether something is read or written by way of rsp, so that its changes matter.
    pub stack: bool,
    /// Places that hold addresses of values with so many bytes, and nothing else.
    pointers: Pointers,
    /// Places that hold what the function was given.
    given: BTreeSet<Loc>,
    /// The size of its memory on the stack, if that is one array in the text.
    pub frame: Option<u64>,
    /// Where in that array a call finds an argument that its block does not put there, by the numbers of both.
    pub handed: BTreeMap<(usize, usize), i64>,
}

impl Shown {
    /// Whether a place holds what the function was given.
    pub fn given(&self, l: Loc) -> bool {
        self.given.contains(&l)
    }

    /// The bytes of the values that a place holds the address of, if it is a pointer.
    pub fn points(&self, l: Loc) -> Option<u8> {
        self.pointers.get(&l).copied()
    }

    /// An address as a pointer and the number of the element that so many bytes there are.
    pub fn element(&self, bytes: u8, addr: &Expr) -> Option<(Loc, Expr)> {
        element(addr, bytes, &|l| rank(l, self.f.abi, &self.pointers)).filter(|x| self.points(x.0) == Some(bytes))
    }

    pub fn name(&self, l: Loc) -> String {
        match (self.labels.get(&l), l) {
            (Some(name), _) => name.clone(),
            (None, Loc::Tmp(n, _)) => format!("v{n}"),
            (None, l) => l.to_string(),
        }
    }

    /// The name of a register for arguments, or of the part of it that is used.
    pub fn argument(&self, r: u8) -> String {
        let at = self.f.abi.args().iter().position(|a| *a == r);
        match at.and_then(|at| self.shape.arguments.get(at)) {
            Some(Kind::Number(w)) if *w < 64 => lower(r, *w),
            _ => REGS[usize::from(r)].into(),
        }
    }
}

const RAX: Loc = Loc::Reg(0);

type Pointers = BTreeMap<Loc, u8>;

/// The order in which places are taken for the address in a sum of which the others count elements: the memory on the stack,
/// then what the function was given.
fn rank(l: Loc, abi: Abi, pointers: &Pointers) -> Option<usize> {
    match l {
        FRAME => Some(0),
        Loc::Reg(r) => abi.args().iter().position(|a| *a == r).map(|n| n + 1),
        Loc::Tmp(n, _) if pointers.contains_key(&l) => Some(9 + n as usize),
        _ => None,
    }
}

/// Where the callee finds an argument, if rsp is there at the call: its first and last byte, and one more.
fn place_of(k: usize, rsp: i64, abi: Abi) -> (i64, i64) {
    // On Windows the first ones have a place there as well.
    let before = if abi == Abi::Windows { 0 } else { abi.args().len() };
    let at = rsp + 8 * (k - before) as i64;
    (at, at + 8)
}

/// The callee of a block that ends in a call, if it is known.
pub fn callee<'a>(b: &Block, names: &'a Names) -> Option<&'a Callee> {
    match &b.term {
        Some(Term::Call(Expr::Const(_, a), _)) => names.functions.get(&(*a as u64)),
        Some(Term::Call(e, _)) => import(e, names),
        _ => None,
    }
}

/// The function from outside whose address is read here.
fn import<'a>(e: &Expr, names: &'a Names) -> Option<&'a Callee> {
    match e {
        Expr::Load(8, a) if let Expr::Const(_, a) = **a => names.imports.get(&(a as u64)),
        _ => None,
    }
}

/// The registers for arguments where a block ends, one bit for each of them.
#[derive(Clone, Copy, PartialEq)]
struct Ready {
    /// Something was put there since the last call, or it holds what the function was given: on every way that leads here.
    every: u8,
    /// The same on one of the ways.
    some: u8,
    /// It holds what the function was given, on every way.
    own: u8,
    /// It was set right before: in this block, or in one that only leads here and does not read it any more.
    near: u8,
}

impl Ready {
    fn meet(self, o: Ready) -> Ready {
        Ready { every: self.every & o.every, some: self.some | o.some, own: self.own & o.own, near: self.near | o.near }
    }
}

/// What the registers for arguments hold at the end of each block that is reached.
fn ready(f: &Function) -> Vec<Option<Ready>> {
    let args = f.abi.args();
    let bit = |l: &Loc| args.iter().position(|a| *l == Loc::Reg(*a)).map_or(0, |i| 1u8 << i);
    let bits = |e: &Expr| {
        let mut all = 0;
        e.visit(&mut |e| {
            if let Expr::Loc(l) = e {
                all |= bit(l);
            }
        });
        all
    };
    // What a block reads before it sets it, what it sets, what has no known value then, and what it sets and does not read.
    let own = |b: &Block| {
        let (mut read, mut set, mut lost) = (0, 0, 0);
        for s in &b.stmts {
            match s {
                Stmt::Set(l, e) => {
                    read |= bits(e) & !(set | lost);
                    (set, lost) = (set | bit(l), lost & !bit(l));
                }
                Stmt::Havoc(l) => (set, lost) = (set & !bit(l), lost | bit(l)),
                Stmt::Store { addr, value, .. } => read |= (bits(addr) | bits(value)) & !(set | lost),
            }
        }
        let last = args.iter().filter(|r| at_end(b, Loc::Reg(**r)).is_some()).fold(0, |n, r| n | bit(&Loc::Reg(*r)));
        (read, set, lost, last)
    };
    let own: Vec<_> = f.blocks.iter().map(own).collect();
    let end = |n: usize, at: Ready| {
        let (read, set, lost, _) = own[n];
        Ready {
            every: (at.every | set) & !lost,
            some: (at.some | set) & !lost,
            own: at.own & !(set | lost),
            near: at.near & !(read | lost) | set,
        }
    };
    let mut at: Vec<Option<Ready>> = vec![None; f.blocks.len()];
    at[0] = Some(Ready { every: u8::MAX, some: u8::MAX, own: u8::MAX, near: 0 });
    let mut work = vec![0];
    while let Some(n) = work.pop() {
        let Some(now) = at[n].map(|a| end(n, a)) else { continue };
        let now = match &f.blocks[n].term {
            // They belong to the callee.
            Some(Term::Call(..)) => Ready { every: 0, some: 0, own: 0, near: 0 },
            Some(Term::Goto(_)) => Ready { near: now.near & !own[n].1 | own[n].3, ..now },
            _ => Ready { near: 0, ..now },
        };
        for t in next(&f.blocks[n]) {
            let new = Some(at[t].map_or(now, |old| old.meet(now)));
            if new != at[t] {
                at[t] = new;
                work.push(t);
            }
        }
    }
    at.into_iter().enumerate().map(|(n, a)| a.map(|a| end(n, a))).collect()
}

/// How many registers there are up to the last one of these.
fn width(bits: u8) -> usize {
    8 - bits.leading_zeros() as usize
}

/// How many registers for arguments a function sets right before its calls, by what it calls.
#[derive(Clone, Debug, Default)]
pub struct Calls {
    /// The most for one function, by its address or by the place where its address is.
    to: BTreeMap<(bool, u64), usize>,
    /// The least for all others: which of these calls is which cannot be told in another form of the function.
    others: usize,
}

impl Calls {
    pub fn of(f: &Function) -> Calls {
        let mut f = f.clone();
        join(&mut f);
        let (mut out, mut others) = (Calls::default(), None);
        for (b, ready) in f.blocks.iter().zip(ready(&f)) {
            let (Some(Term::Call(..)), Some(ready)) = (&b.term, ready) else { continue };
            let n = width(ready.near);
            match target(b) {
                Some(t) => {
                    let most = out.to.entry(t).or_default();
                    *most = n.max(*most);
                }
                None => others = Some(others.map_or(n, |o: usize| o.min(n))),
            }
        }
        out.others = others.unwrap_or(0);
        out
    }

    fn before(&self, b: &Block) -> usize {
        target(b).and_then(|t| self.to.get(&t)).copied().unwrap_or(self.others)
    }
}

/// What a block calls: the function at an address, or the one whose address is kept there.
fn target(b: &Block) -> Option<(bool, u64)> {
    let Some(Term::Call(e, _)) = &b.term else { return None };
    match read_before(&b.stmts, e).unwrap_or(e) {
        Expr::Const(_, a) => Some((false, *a as u64)),
        Expr::Load(8, a) if let Expr::Const(_, a) = **a => Some((true, a as u64)),
        _ => None,
    }
}

/// What the call at the end of a block is shown with.
#[derive(Clone, Debug, Default)]
pub struct Passed {
    /// So many registers with arguments: those that the callee takes, or those that are set.
    pub count: usize,
    /// Of these the ones with a value that nobody knows, one bit for each.
    lost: u8,
    /// Registers behind them that something was put into earlier, or that hold what the function was given. Whether the
    /// callee takes it cannot be told.
    pub rest: Vec<u8>,
    /// Of the rest those that hold what the function was given, one bit for each register for arguments.
    own: u8,
}

impl Passed {
    /// Whether the register for the argument with this number holds something that is known.
    pub fn known(&self, i: usize) -> bool {
        self.lost >> i & 1 == 0
    }
}

fn passed(f: &Function, names: &Names) -> Vec<Passed> {
    let args = f.abi.args();
    let calls = names.calls.get(&f.addr);
    let of = |(b, ready): (&Block, Option<Ready>)| {
        let (Some(Term::Call(..)), Some(ready)) = (&b.term, ready) else { return Passed::default() };
        // What the code itself sets for this function is an argument too if the register held it already.
        let before = calls.map_or(0, |c| c.before(b));
        let set = width(ready.near | ready.every & ((1 << before) - 1));
        let shape = callee(b, names).and_then(|c| c.shape.as_ref());
        let count = match shape {
            Some(s) if s.more => s.arguments.len().max(set),
            Some(s) => s.arguments.len(),
            None => set,
        };
        let count = count.min(args.len());
        let rest = (count..args.len()).take_while(|i| shape.is_none() && ready.every >> i & 1 == 1);
        Passed { count, lost: !ready.some, rest: rest.map(|i| args[i]).collect(), own: ready.own }
    };
    f.blocks.iter().zip(ready(f)).map(of).collect()
}

/// The arguments on the stack that the callee at the end of a block takes.
pub fn on_stack(b: &Block, abi: Abi, names: &Names) -> std::ops::Range<usize> {
    let all = callee(b, names).and_then(|c| c.shape.as_ref()).map_or(0, |s| s.arguments.len());
    let first = abi.args().len();
    first..all.max(first)
}

/// The registers in which the callee at the end of a block gets something. One that is not known is a function of C: what is in
/// rax or r10 at the call is nothing to it.
fn taken(b: &Block, abi: Abi, names: &Names) -> Vec<Loc> {
    let args = abi.args().iter().map(|r| Loc::Reg(*r));
    match callee(b, names).and_then(|c| c.shape.as_ref()) {
        Some(s) if !s.more => args.take(s.arguments.len()).chain(s.others.iter().copied()).collect(),
        _ => args.chain((0..if abi == Abi::SysV { 8 } else { 4 }).map(Loc::Xmm)).collect(),
    }
}

/// The last value that a block gives a register, if it can as well be written where the block ends: nothing
/// in between reads the register or changes what the value is made of.
pub fn at_end(b: &Block, l: Loc) -> Option<(usize, &Expr)> {
    let n = b.stmts.iter().rposition(|s| matches!(s, Stmt::Set(m, _) | Stmt::Havoc(m) if *m == l))?;
    let Stmt::Set(_, e) = &b.stmts[n] else { return None };
    if last_read(b).is_some_and(|e| reads(e, l)) {
        return None;
    }
    let mut loads = false;
    e.visit(&mut |e| loads |= matches!(e, Expr::Load(..)));
    let free = |s: &Stmt| match s {
        Stmt::Set(m, x) => !reads(e, *m) && !reads(x, l),
        Stmt::Havoc(m) => !reads(e, *m),
        Stmt::Store { addr, value, .. } => !loads && !reads(addr, l) && !reads(value, l),
    };
    b.stmts[n + 1..].iter().all(free).then_some((n, e))
}

fn next(b: &Block) -> impl Iterator<Item = usize> + '_ {
    b.term.iter().flat_map(Term::targets)
}

fn before(f: &Function) -> Vec<Vec<usize>> {
    let mut all = vec![Vec::new(); f.blocks.len()];
    for (n, b) in f.blocks.iter().enumerate() {
        next(b).for_each(|t| all[t].push(n));
    }
    all
}

/// What [`at_end`] says of every register that a block sets.
fn ends(b: &Block, stack: std::ops::Range<usize>) -> HashMap<Loc, usize> {
    let all = (0..16).map(Loc::Reg).chain([Loc::Xmm(0)]).chain(stack.map(argument));
    all.filter_map(|l| Some((l, at_end(b, l)?.0))).collect()
}

/// What a place was set to last.
fn read_before<'a>(stmts: &'a [Stmt], l: &Expr) -> Option<&'a Expr> {
    for s in stmts.iter().rev() {
        match s {
            Stmt::Set(m, e) if Expr::Loc(*m) == *l => return Some(e),
            Stmt::Havoc(m) if Expr::Loc(*m) == *l => return None,
            _ => {}
        }
    }
    None
}

/// What is read where a block ends.
fn last_read(b: &Block) -> Option<&Expr> {
    match b.term.as_ref()? {
        Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e) => Some(e),
        Term::Goto(_) | Term::Trap(_) => None,
    }
}

/// Whether the function can return with a place as it was at the entry, or as a callee without a result left it. No
/// caller can use what is there then.
fn untouched(f: &Function, place: Loc, names: &Names) -> bool {
    let mut at: Vec<HashSet<Loc>> = vec![HashSet::new(); f.blocks.len()];
    let mut seen = vec![false; f.blocks.len()];
    at[0].insert(place);
    seen[0] = true;
    let mut work = vec![0];
    while let Some(n) = work.pop() {
        let b = &f.blocks[n];
        let mut now = at[n].clone();
        for s in &b.stmts {
            match s {
                Stmt::Set(l, Expr::Loc(m)) if now.contains(m) => {
                    now.insert(*l);
                }
                Stmt::Set(l, _) | Stmt::Havoc(l) => {
                    now.remove(l);
                }
                Stmt::Store { .. } => {}
            }
        }
        if matches!(b.term, Some(Term::Ret(_))) && now.contains(&place) {
            return true;
        }
        if matches!(b.term, Some(Term::Call(..))) {
            now.retain(|l| match l {
                Loc::Reg(r) => f.abi.preserved().contains(r),
                l => matches!(l, Loc::Tmp(..)),
            });
            if callee(b, names).and_then(|c| c.shape.as_ref()).is_some_and(|s| s.result == 0) {
                now.insert(place);
            }
        }
        for t in next(b) {
            let known = at[t].len();
            at[t].extend(&now);
            // So many copies make no sense, and could fill the memory.
            if at[t].len() > 200 {
                return false;
            }
            if at[t].len() > known || !std::mem::replace(&mut seen[t], true) {
                work.push(t);
            }
        }
    }
    false
}

/// Puts a last block that only hands over the result behind each block that goes to it: `return x;` in every
/// branch reads better than a variable that is set there and returned below.
fn return_early(f: &mut Function) {
    let small = |e: &Expr| {
        let mut n = 0;
        e.visit(&mut |_| n += 1);
        n < 40
    };
    let short = |b: &Block| {
        let rax = b.stmts.iter().filter(|s| matches!(s, Stmt::Set(RAX, e) if small(e))).count();
        let rsp = b.stmts.iter().filter(|s| matches!(s, Stmt::Set(Loc::Reg(RSP), _))).count();
        matches!(b.term, Some(Term::Ret(_))) && rax == 1 && rsp < 3 && rax + rsp == b.stmts.len()
    };
    let last: Vec<Option<Block>> = f.blocks.iter().map(|b| short(b).then(|| b.clone())).collect();
    for b in &mut f.blocks {
        let Some(Term::Goto(t)) = b.term else { continue };
        let Some(last) = &last[t] else { continue };
        b.term.clone_from(&last.term);
        for s in &last.stmts {
            let mut s = s.clone();
            // The value itself, if it was put into a temporary just before.
            if let (Stmt::Set(RAX, e), Some(Stmt::Set(t @ Loc::Tmp(..), v))) = (&s, b.stmts.last())
                && once(e, *t)
            {
                s = Stmt::Set(RAX, with(e, &[(*t, v.clone())]));
                b.stmts.pop();
            }
            b.stmts.push(s);
        }
    }
}

fn once(e: &Expr, l: Loc) -> bool {
    let mut n = 0;
    e.visit(&mut |e| n += usize::from(*e == Expr::Loc(l)));
    n == 1
}

fn parts(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::Const(..) | Expr::Loc(_) => vec![],
        Expr::Load(_, a) | Expr::Un(_, a) | Expr::Zext(_, a) | Expr::Sext(_, a) | Expr::Extract(_, _, a) => vec![a],
        Expr::Bin(_, a, b) | Expr::Cmp(_, a, b) | Expr::Concat(a, b) => vec![a, b],
        Expr::Ite(a, b, c) => vec![a, b, c],
    }
}

/// How a register is read.
#[derive(Clone, Default)]
struct Use {
    /// All of it, as a number.
    whole: bool,
    /// The lowest bits, at most so many.
    bits: Width,
    /// As the address of values with so many bytes.
    items: BTreeSet<u8>,
    /// Handed on as the address of something.
    address: bool,
    /// Given back to the caller.
    back: bool,
    /// While it held what it held at the entry.
    given: bool,
    /// When it held something else.
    later: bool,
}

/// The registers that may still hold what they held at the entry, and those that may hold something else. Where ways
/// meet, one can be both.
#[derive(Clone, Copy, Default, PartialEq)]
struct Holds {
    given: u16,
    other: u16,
}

impl Holds {
    fn set(&mut self, r: u8) {
        self.given &= !(1 << r);
        self.other |= 1 << r;
    }
}

struct Uses<'a> {
    abi: Abi,
    names: &'a Names,
    passed: &'a [Passed],
    pointers: &'a Pointers,
    of: [Use; 16],
}

impl Uses<'_> {
    fn take(&mut self, r: u8, now: Holds) -> &mut Use {
        let u = &mut self.of[usize::from(r)];
        u.given |= now.given >> r & 1 == 1;
        u.later |= now.other >> r & 1 == 1;
        u
    }

    fn read(&mut self, e: &Expr, now: Holds) {
        let bare = |e: &Expr| if let Expr::Loc(Loc::Reg(r)) = e { Some(*r) } else { None };
        match e {
            Expr::Loc(Loc::Reg(r)) => self.take(*r, now).whole = true,
            Expr::Extract(hi, _, a) if let Some(r) = bare(a) => {
                let u = self.take(r, now);
                u.bits = u.bits.max(hi + 1);
            }
            Expr::Load(n, a) => self.address(*n, a, now),
            Expr::Cmp(_, a, b) if let Some(n) = compared(e, self.abi, self.pointers) => {
                self.address(n, a, now);
                self.address(n, b, now);
            }
            e => parts(e).into_iter().for_each(|p| self.read(p, now)),
        }
    }

    fn address(&mut self, bytes: u8, a: &Expr, now: Holds) {
        match element(a, bytes, &|l| rank(l, self.abi, self.pointers)) {
            Some((l, index)) => {
                if let Loc::Reg(r) = l {
                    self.take(r, now).items.insert(bytes);
                }
                self.read(&index, now);
            }
            None => self.read(a, now),
        }
    }

    /// Something that a callee takes as `kind`.
    fn pass(&mut self, e: &Expr, kind: Option<Kind>, now: Holds) {
        match (e, kind) {
            (Expr::Loc(Loc::Reg(r)), Some(Kind::Number(w))) if w < 64 => {
                let u = self.take(*r, now);
                u.bits = u.bits.max(w);
            }
            (Expr::Loc(Loc::Reg(r)), Some(Kind::Address)) => self.take(*r, now).address = true,
            (e, Some(Kind::Pointer(n))) => self.address(n, e, now),
            _ => self.read(e, now),
        }
    }

    fn function(&mut self, f: &Function) {
        let mut at = vec![None; f.blocks.len()];
        at[0] = Some(Holds { given: u16::MAX, other: 0 });
        let mut work = vec![0];
        // First what the registers hold, then how they are read.
        while let Some(n) = work.pop() {
            let end = self.block(&f.blocks[n], &self.passed[n], at[n].unwrap_or_default(), false);
            for t in next(&f.blocks[n]) {
                let old = at[t].unwrap_or_default();
                let now = Some(Holds { given: old.given | end.given, other: old.other | end.other });
                if now != at[t] {
                    at[t] = now;
                    work.push(t);
                }
            }
        }
        for ((b, passed), at) in f.blocks.iter().zip(self.passed).zip(at) {
            if let Some(at) = at {
                self.block(b, passed, at, true);
            }
        }
    }

    fn block(&mut self, b: &Block, passed: &Passed, mut now: Holds, look: bool) -> Holds {
        let call = matches!(b.term, Some(Term::Call(..)));
        let last = matches!(b.term, Some(Term::Ret(_))).then(|| at_end(b, RAX).map(|x| x.0)).flatten();
        let names = self.names;
        let shape = if call { callee(b, names).and_then(|c| c.shape.as_ref()) } else { None };
        let args = &self.abi.args()[..passed.count];
        let kind = |r: u8| Some(*shape?.arguments.get(args.iter().position(|a| *a == r)?)?);
        let ends = if look && call { ends(b, 0..0) } else { HashMap::new() };
        for (n, s) in b.stmts.iter().enumerate() {
            match s {
                Stmt::Set(l, e) => {
                    if look {
                        match l {
                            Loc::Reg(r) if args.contains(r) && ends.get(l) == Some(&n) => {
                                self.pass(e, kind(*r), now);
                            }
                            // Many functions give back what they were given.
                            Loc::Reg(0)
                                if last == Some(n)
                                    && let Expr::Loc(Loc::Reg(r)) = e =>
                            {
                                self.take(*r, now).back = true;
                            }
                            l => match self.pointers.get(l) {
                                Some(bytes) => self.address(*bytes, e, now),
                                None => self.read(e, now),
                            },
                        }
                    }
                    if let Loc::Reg(r) = l {
                        now.set(*r);
                    }
                }
                Stmt::Havoc(Loc::Reg(r)) => now.set(*r),
                Stmt::Havoc(_) => {}
                Stmt::Store { bytes, addr, value } if look => {
                    self.address(*bytes, addr, now);
                    self.read(value, now);
                }
                Stmt::Store { .. } => {}
            }
        }
        if let Some(e) = last_read(b).filter(|_| look) {
            self.read(e, now);
        }
        if call {
            let there = |x: &(usize, &u8)| look && passed.known(x.0) && !ends.contains_key(&Loc::Reg(*x.1));
            for (_, r) in args.iter().enumerate().filter(there) {
                // What was not set for the call is handed on.
                let kind = kind(*r).filter(|_| now.other >> r & 1 == 0);
                self.pass(&Expr::reg(*r), kind, now);
            }
            for r in (0..16).filter(|r| *r != RSP && !self.abi.preserved().contains(r)) {
                now.set(r);
            }
        }
        now
    }
}

/// Whether two addresses of elements of the same size are compared, or one with 0, and the bytes of such an element.
fn compared(e: &Expr, abi: Abi, pointers: &Pointers) -> Option<u8> {
    let Expr::Cmp(op @ (CmpOp::Eq | CmpOp::Ne | CmpOp::Ult | CmpOp::Ule), a, b) = e else { return None };
    // One of them is known to be a pointer; the other one has to fit.
    let mut size = None;
    [a, b].iter().for_each(|e| {
        e.visit(&mut |e| {
            if let Expr::Loc(l) = e {
                size = size.or_else(|| pointers.get(l).copied());
            }
        });
    });
    let n = size?;
    let zero = |e: &Expr| matches!(e, Expr::Const(_, 0)) && matches!(op, CmpOp::Eq | CmpOp::Ne);
    let fixed = |e: &Expr| matches!(element(e, n, &|l| rank(l, abi, pointers)), Some((_, Expr::Const(..))));
    ((fixed(a) || zero(a)) && (fixed(b) || zero(b))).then_some(n)
}

/// Temporaries that walk through memory: they hold addresses of values of one size, and nothing is done with them but
/// to read and write there, to go on by whole values, to compare them with each other, and to give them back.
fn walkers(f: &Function, names: &Names) -> Pointers {
    let mut sizes: BTreeMap<Loc, BTreeSet<u8>> = BTreeMap::new();
    let all: Pointers = set(f).filter(|l| matches!(l, Loc::Tmp(_, 64))).map(|l| (l, 0)).collect();
    if all.is_empty() {
        return all;
    }
    let mut look = |bytes: u8, addr: &Expr| {
        let mut sum = Vec::new();
        terms(addr, true, &mut sum);
        // Of two temporaries nobody can say which is the address.
        let one = sum.iter().filter(|t| matches!(t.1, Expr::Loc(Loc::Tmp(_, 64)))).count() == 1;
        match element(addr, bytes, &|l| rank(l, f.abi, &all)) {
            Some((l @ Loc::Tmp(..), _)) if one && l != FRAME => {
                sizes.entry(l).or_default().insert(bytes);
            }
            _ => {}
        }
    };
    for b in &f.blocks {
        for s in &b.stmts {
            let (read, addr) = match s {
                Stmt::Set(_, e) => (vec![e], None),
                Stmt::Store { bytes, addr, value } => (vec![addr, value], Some((*bytes, addr))),
                Stmt::Havoc(_) => continue,
            };
            read.into_iter().for_each(|e| loads(e, &mut look));
            addr.into_iter().for_each(|(n, a)| look(n, a));
        }
        last_read(b).into_iter().for_each(|e| loads(e, &mut look));
    }
    let mut out: Pointers =
        sizes.iter().filter(|s| s.1.len() == 1).map(|(l, s)| (*l, *s.first().unwrap_or(&1))).collect();
    // What is a number for one of them may make a number of another one.
    for _ in 0..20 {
        let mut check = Check { abi: f.abi, names, pointers: &out, numbers: BTreeSet::new() };
        f.blocks.iter().for_each(|b| check.block(b));
        let numbers = check.numbers;
        if numbers.is_empty() {
            return out;
        }
        out.retain(|l, _| !numbers.contains(l));
    }
    Pointers::new()
}

/// Calls `f` for every load in an expression.
fn loads(e: &Expr, f: &mut impl FnMut(u8, &Expr)) {
    e.visit(&mut |e| {
        if let Expr::Load(n, a) = e {
            f(*n, a);
        }
    });
}

/// Finds out which of the pointers are used as numbers after all.
struct Check<'a> {
    abi: Abi,
    names: &'a Names,
    pointers: &'a Pointers,
    numbers: BTreeSet<Loc>,
}

impl Check<'_> {
    fn number(&mut self, e: &Expr) {
        match e {
            Expr::Loc(l) if self.pointers.contains_key(l) => {
                self.numbers.insert(*l);
            }
            Expr::Load(n, a) => self.address(*n, a),
            Expr::Cmp(_, a, b) if let Some(n) = compared(e, self.abi, self.pointers) => {
                self.address(n, a);
                self.address(n, b);
            }
            e => parts(e).into_iter().for_each(|e| self.number(e)),
        }
    }

    fn address(&mut self, bytes: u8, a: &Expr) {
        match element(a, bytes, &|l| rank(l, self.abi, self.pointers)) {
            Some((l, index)) if self.leads(l, bytes) => self.number(&index),
            _ => self.number(a),
        }
    }

    /// Whether a place holds an address of such values.
    fn leads(&self, l: Loc, bytes: u8) -> bool {
        l == FRAME || matches!(l, Loc::Reg(_)) || self.pointers.get(&l) == Some(&bytes)
    }

    /// Whether a value looks like an address: it was made of another one, comes from memory, or is large.
    fn is_address(&self, bytes: u8, e: &Expr) -> bool {
        match e {
            Expr::Load(8, _) => true,
            Expr::Const(_, c) => *c >= 0x1000,
            e => element(e, bytes, &|l| rank(l, self.abi, self.pointers)).is_some_and(|x| self.leads(x.0, bytes)),
        }
    }

    fn block(&mut self, b: &Block) {
        let (abi, names) = (self.abi, self.names);
        let kinds = callee(b, names).and_then(|c| c.shape.as_ref()).map_or(&[][..], |s| &s.arguments);
        let kind = |l: &Loc| match l {
            Loc::Reg(r) => kinds.get(abi.args().iter().position(|a| a == r)?),
            _ => None,
        };
        let back = matches!(b.term, Some(Term::Ret(_))).then(|| at_end(b, RAX).map(|x| x.0)).flatten();
        for (n, s) in b.stmts.iter().enumerate() {
            match s {
                Stmt::Set(l, e) => match (self.pointers.get(l), kind(l)) {
                    (Some(bytes), _) => {
                        self.address(*bytes, e);
                        if !self.is_address(*bytes, e) {
                            self.numbers.insert(*l);
                        }
                    }
                    (_, Some(Kind::Pointer(bytes))) => self.address(*bytes, e),
                    (_, Some(Kind::Address)) if matches!(e, Expr::Loc(_)) => {}
                    _ if back == Some(n) && matches!(e, Expr::Loc(_)) => {}
                    _ => self.number(e),
                },
                Stmt::Store { bytes, addr, value } => {
                    self.address(*bytes, addr);
                    self.number(value);
                }
                Stmt::Havoc(l) => {
                    self.numbers.extend(self.pointers.contains_key(l).then_some(*l));
                }
            }
        }
        if let Some(e) = last_read(b) {
            self.number(e);
        }
    }
}

/// The terms of a sum, each with whether it is added.
pub fn terms<'a>(e: &'a Expr, plus: bool, out: &mut Vec<(bool, &'a Expr)>) {
    match e {
        Expr::Bin(BinOp::Add, a, b) => [a, b].into_iter().for_each(|x| terms(x, plus, out)),
        Expr::Bin(BinOp::Sub, a, b) => {
            terms(a, plus, out);
            terms(b, !plus, out);
        }
        e => out.push((plus, e)),
    }
}

/// An address as a place that can hold one, and the number of an element with so many bytes, counted from there. `rank` says
/// which places can; of several in a sum the one with the lowest rank is the address.
fn element(a: &Expr, bytes: u8, rank: &dyn Fn(Loc) -> Option<usize>) -> Option<(Loc, Expr)> {
    let mut all = Vec::new();
    terms(a, true, &mut all);
    let place = |e: &Expr| if let Expr::Loc(l) = e { rank(*l).map(|n| (n, *l)) } else { None };
    let base = all.iter().filter(|t| t.0).filter_map(|t| place(t.1)).min()?;
    let n = i128::from(bytes);
    let (mut index, mut c, mut found): (Option<Expr>, i128, bool) = (None, 0, false);
    for (plus, t) in all {
        if plus && !found && place(t) == Some(base) {
            found = true;
            continue;
        }
        if let Expr::Const(_, k) = t {
            let k = i128::from(*k as u64 as i64);
            c += if plus { k } else { -k };
            continue;
        }
        let t = if bytes == 1 { t.clone() } else { scaled(t, bytes)? };
        index = Some(match (index, plus) {
            (None, true) => t,
            (None, false) => return None,
            (Some(i), _) => Expr::bin(if plus { BinOp::Add } else { BinOp::Sub }, i, t),
        });
    }
    if c % n != 0 {
        return None;
    }
    let c = c / n;
    let number = Expr::int(64, c.unsigned_abs());
    let index = match index {
        None if c < 0 => Expr::int(64, c as u128),
        None => number,
        Some(i) if c == 0 => i,
        Some(i) => Expr::bin(if c > 0 { BinOp::Add } else { BinOp::Sub }, i, number),
    };
    Some((base.1, index))
}

/// What is multiplied by so many bytes.
fn scaled(e: &Expr, bytes: u8) -> Option<Expr> {
    let n = u128::from(bytes);
    let (x, k) = match e {
        Expr::Bin(BinOp::Shl, x, k) if let Expr::Const(_, k) = **k => (x, 1 << k.min(63)),
        Expr::Bin(BinOp::Mul, x, k) if let Expr::Const(_, k) = **k => (x, k.min(1 << 63)),
        _ => return None,
    };
    let x = (**x).clone();
    (k % n == 0).then(|| if k == n { x } else { Expr::bin(BinOp::Mul, x, Expr::int(64, k / n)) })
}

/// An address as that of a table, which is a number, and the number of the element with so many bytes. Without a multiplication
/// the other part could be an address as well, unless it has too few bits for one.
pub fn table(a: &Expr, bytes: u8) -> Option<(u64, Expr)> {
    let mut all = Vec::new();
    terms(a, true, &mut all);
    let (mut at, mut index): (i128, Option<Expr>) = (0, None);
    for (plus, t) in all {
        let t = match t {
            Expr::Const(_, k) => {
                let k = i128::from(*k as u64 as i64);
                at += if plus { k } else { -k };
                continue;
            }
            _ if !plus => return None,
            t if bytes > 1 => scaled(t, bytes)?,
            Expr::Zext(_, x) if x.width().is_ok_and(|w| w <= 32) => t.clone(),
            Expr::Bin(BinOp::And, _, k) if matches!(**k, Expr::Const(_, k) if k < 1 << 32) => t.clone(),
            _ => return None,
        };
        index = Some(match index {
            Some(i) => Expr::bin(BinOp::Add, i, t),
            None => t,
        });
    }
    let at = u64::try_from(at).ok().filter(|a| (0x100..1 << 47).contains(a))?;
    Some((at, index?))
}

/// Everything but a temporary has a bit of its own.
fn place(l: &Loc) -> u64 {
    match l {
        Loc::Reg(r) => 1 << r,
        Loc::Flag(x) => 1 << (16 + *x as u32),
        Loc::Xmm(n) => 1 << (24 + u32::from(*n)),
        Loc::Base(s) => 1 << (40 + *s as u32),
        Loc::Tmp(..) => 0,
    }
}

/// Of each block the places that something reads before they are set, from there on.
fn read_later(f: &Function, names: &Names, passed: &[Passed], at_return: u64) -> Vec<u64> {
    let all = |e: &Expr| {
        let mut now = 0;
        e.visit(&mut |e| {
            if let Expr::Loc(l) = e {
                now |= place(l);
            }
        });
        now
    };
    let kept: u64 = f.abi.preserved().iter().fold(3 << 40, |n, r| n | 1 << r);
    // For each block what it reads itself, and what it sets.
    let own = |(b, passed): (&Block, &Passed)| {
        let (mut read, mut set) = (0, 0);
        for s in &b.stmts {
            let (e, l) = match s {
                Stmt::Set(l, e) => (all(e), place(l)),
                Stmt::Havoc(l) => (0, place(l)),
                Stmt::Store { addr, value, .. } => (all(addr) | all(value), 0),
            };
            read |= e & !set;
            set |= l;
        }
        read |= last_read(b).map_or(0, all) & !set;
        match b.term {
            Some(Term::Call(..)) => {
                let args = f.abi.args().iter().take(passed.count).fold(0, |n, r| n | 1 << r);
                let others = callee(b, names).and_then(|c| c.shape.as_ref()).map_or(&[][..], |s| &s.others);
                read |= (args | others.iter().map(place).sum::<u64>()) & !set;
                set |= !kept;
            }
            Some(Term::Ret(_)) => read |= at_return & !set,
            _ => {}
        }
        (read, set)
    };
    let own: Vec<(u64, u64)> = f.blocks.iter().zip(passed).map(own).collect();
    let before = before(f);
    let mut out: Vec<u64> = own.iter().map(|o| o.0).collect();
    let mut work: Vec<usize> = (0..f.blocks.len()).collect();
    while let Some(t) = work.pop() {
        for b in &before[t] {
            let now = out[*b] | (out[t] & !own[*b].1);
            if now != out[*b] {
                out[*b] = now;
                work.push(*b);
            }
        }
    }
    out
}

/// The bits of a value that a function returns, and whether they are computed.
fn needs(e: &Expr) -> (Width, bool) {
    match e {
        Expr::Const(_, c) => ((128 - c.leading_zeros()) as Width, false),
        Expr::Zext(_, a) => (a.width().unwrap_or(64), true),
        Expr::Ite(_, a, b) => {
            let (a, b) = (needs(a), needs(b));
            (a.0.max(b.0), a.1 || b.1)
        }
        _ => (64, true),
    }
}

fn result(f: &Function, names: &Names) -> Width {
    let before = before(f);
    // What a callee returned is handed on.
    let handed = |n: usize| {
        let from = before[n].iter().map(|b| callee(&f.blocks[*b], names)?.shape.as_ref().map(|s| s.result));
        from.max_by_key(|w| w.unwrap_or(64)).flatten()
    };
    let ends = f.blocks.iter().enumerate().filter(|b| matches!(b.1.term, Some(Term::Ret(_))));
    let all: Vec<_> =
        ends.map(|(n, b)| at_end(b, RAX).map_or_else(|| (handed(n).unwrap_or(64), true), |x| needs(x.1))).collect();
    let widest = |computed: bool| all.iter().filter(|x| x.1 == computed).map(|x| x.0).max();
    match (widest(true), widest(false)) {
        (None, None) => 0,
        // A few small numbers do not make a small type.
        (None, Some(c)) => class(c.max(32)),
        (Some(1), Some(c)) if c > 1 => class(c.max(32)),
        (Some(w), c) => class(w.max(c.unwrap_or(0))),
    }
}

/// The name of the lower part of a register.
pub(crate) fn lower(r: u8, w: Width) -> String {
    let old = ["a", "c", "d", "b", "sp", "bp", "si", "di"];
    let name = REGS[usize::from(r)];
    match (old.get(usize::from(r)), w) {
        (_, 64) => name.into(),
        (None, 32) => format!("{name}d"),
        (None, 16) => format!("{name}w"),
        (None, _) => format!("{name}b"),
        (Some(s), _) => {
            let x = if r < 4 { "x" } else { "" };
            match w {
                32 => format!("e{s}{x}"),
                16 => format!("{s}{x}"),
                _ => format!("{s}l"),
            }
        }
    }
}

/// Reads the lower part of a register from a place of its own.
fn part(e: &Expr, r: u8, to: Loc) -> Expr {
    let go = |e: &Expr| part(e, r, to);
    match e {
        Expr::Extract(hi, lo, a) if **a == Expr::reg(r) => {
            if *lo == 0 && hi + 1 == to.width() {
                Expr::Loc(to)
            } else {
                Expr::extract(*hi, *lo, Expr::Loc(to))
            }
        }
        // Handed on to a callee that reads no more than that.
        Expr::Loc(l) if *l == Loc::Reg(r) => Expr::zext(64, Expr::Loc(to)),
        Expr::Const(..) | Expr::Loc(_) => e.clone(),
        Expr::Load(n, a) => Expr::load(*n, go(a)),
        Expr::Un(op, a) => Expr::un(*op, go(a)),
        Expr::Bin(op, a, b) => Expr::bin(*op, go(a), go(b)),
        Expr::Cmp(op, a, b) => Expr::cmp(*op, go(a), go(b)),
        Expr::Ite(c, a, b) => Expr::ite(go(c), go(a), go(b)),
        Expr::Zext(w, a) => Expr::zext(*w, go(a)),
        Expr::Sext(w, a) => Expr::sext(*w, go(a)),
        Expr::Extract(hi, lo, a) => Expr::extract(*hi, *lo, go(a)),
        Expr::Concat(a, b) => Expr::concat(go(a), go(b)),
    }
}

fn read_part(f: &mut Function, r: u8, to: Loc) {
    for b in &mut f.blocks {
        for s in &mut b.stmts {
            match s {
                Stmt::Set(_, e) => *e = part(e, r, to),
                Stmt::Store { addr, value, .. } => (*addr, *value) = (part(addr, r, to), part(value, r, to)),
                Stmt::Havoc(_) => {}
            }
        }
        if let Some(Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e)) = &mut b.term {
            *e = part(e, r, to);
        }
    }
}

/// The function without what is in blocks that no way leads to, and without questions whose answer changes nothing. A block
/// that only leads to one that nothing else leads to is one with it. All others keep their numbers.
fn reached(f: &Function, names: &Names) -> Function {
    let mut f = f.clone();
    if first_free(&f) > 1 << 30 {
        // Room for a few more.
        number(&mut f, &[]);
    }
    // Where a call takes its address from is known before it.
    for b in &mut f.blocks {
        if let Some(Term::Call(to @ Expr::Loc(_), _)) = &mut b.term
            && let Some(e) = read_before(&b.stmts, to)
            && import(e, names).is_some()
        {
            *to = e.clone();
        }
    }
    for b in &mut f.blocks {
        if let Some(Term::If(_, a, c)) = b.term
            && a == c
        {
            b.term = Some(Term::Goto(a));
        }
    }
    let mut seen = vec![false; f.blocks.len()];
    order(f.blocks.len(), |b| next(&f.blocks[b]).collect()).into_iter().for_each(|b| seen[b] = true);
    for (b, _) in f.blocks.iter_mut().zip(seen).filter(|x| !x.1) {
        (b.stmts, b.term) = (Vec::new(), Some(Term::Trap(0)));
    }
    // What is set for a call is seen where the call is.
    join(&mut f);
    f
}

/// The function as it is shown. Left out is what it leaves in rax, rdx or xmm0 if on some way it leaves there what was
/// in it before.
pub fn shown(f: &Function, names: &Names) -> Shown {
    let mut results = vec![RAX, Loc::Xmm(0)];
    if f.abi == Abi::SysV {
        results.push(Loc::Reg(2));
    }
    results.retain(|l| !untouched(f, *l, names));
    let clean = |f: Function| {
        let taken = |b: &Block| Some(taken(b, f.abi, names));
        let mut f = sweep_for(&f, &results, &taken).unwrap_or_else(|| f.clone());
        let after = live_after(&f, &results, &taken);
        fold(&mut f, &after);
        f
    };
    let f = reached(f, names);
    // Before anything is left out: that a register gets what it holds already says that it is an argument.
    let mut passed = passed(&f, names);
    let mut f = clean(f);
    step_back(&mut f);
    forget_return(&mut f);
    let mut kept = forget_saved(&mut f);
    f = clean(f);
    follow_frame(&mut f);
    let mut frame = None;
    let mut handed = BTreeMap::new();
    if let Some(named) = name_frame(&f) {
        f = named.f;
        // What a callee finds on the stack: nothing, if something is left in the registers.
        let mut taken = Vec::new();
        for (n, b) in f.blocks.iter().enumerate().filter(|b| matches!(b.1.term, Some(Term::Call(..)))) {
            let known = callee(b, names).and_then(|c| c.shape.as_ref()).is_some_and(|s| !s.more);
            let all = passed[n].count == f.abi.args().len();
            match named.at_call.get(&n) {
                Some(at) if known => taken.extend(on_stack(b, f.abi, names).map(|k| place_of(k, *at, f.abi))),
                at if all => taken.push((*at.unwrap_or(&0), i64::MAX)),
                _ => {}
            }
        }
        frame = named.size.filter(|_| forget_unread(&mut f, &taken));
        f = clean(f);
        let abi = f.abi;
        for n in 0..f.blocks.len() {
            if let Some(at) = named.at_call.get(&n) {
                let wanted = on_stack(&f.blocks[n], f.abi, names);
                handed.extend(
                    hand_over(&mut f.blocks[n], wanted, |k| place_of(k, *at, abi).0)
                        .into_iter()
                        .map(|(k, at)| ((n, k), at)),
                );
            }
        }
    }
    // All that was there can have become arguments.
    let there = |e: &Expr| reads(e, FRAME);
    let left = f.blocks.iter().any(|b| {
        last_read(b).is_some_and(there)
            || b.stmts.iter().any(|s| match s {
                Stmt::Set(_, e) => there(e),
                Stmt::Store { addr, value, .. } => there(addr) || there(value),
                Stmt::Havoc(_) => false,
            })
    });
    frame = frame.filter(|_| left || !handed.is_empty());
    let keep: Vec<Loc> = std::iter::once(FRAME).chain((0..32).map(argument)).collect();
    let to = number(&mut f, &keep);
    kept.retain_mut(|(t, _)| to.get(t).map(|n| *t = *n).is_some());
    return_early(&mut f);
    let read = read_later(&f, names, &passed, u64::from(results.contains(&RAX)));
    // Whether what a call leaves in rax is read.
    let wanted: Vec<bool> =
        f.blocks.iter().map(|b| matches!(b.term, Some(Term::Call(_, t)) if read[t] & 1 == 1)).collect();
    let result = if results.contains(&RAX) { result(&f, names) } else { 0 };

    let mut pointers = walkers(&f, names);
    let mut uses = Uses { abi: f.abi, names, passed: &passed, pointers: &pointers, of: Default::default() };
    uses.function(&f);
    let args = f.abi.args();
    let count = args.iter().rposition(|r| uses.of[usize::from(*r)].given);
    let kind = |u: &Use| match (u.whole || u.later || u.back && u.items.is_empty(), u.bits, u.items.len()) {
        (false, 0, 1) => Kind::Pointer(*u.items.first().unwrap_or(&1)),
        (false, 0, 0) if u.address => Kind::Address,
        (false, n, 0) if n > 0 && !u.address => Kind::Number(class(n.max(8))),
        _ => Kind::Number(64),
    };
    let arguments: Vec<Kind> =
        args.iter().take(count.map_or(0, |n| n + 1)).map(|r| kind(&uses.of[usize::from(*r)])).collect();
    let rax = uses.of[0].clone();
    pointers.extend(args.iter().zip(&arguments).filter_map(|(r, k)| match k {
        Kind::Pointer(n) => Some((Loc::Reg(*r), *n)),
        Kind::Number(_) | Kind::Address => None,
    }));
    if frame.is_some() {
        pointers.insert(FRAME, 1);
    }

    // Two temporaries can have the same number and other widths.
    let mut widths: BTreeMap<u32, BTreeSet<Width>> = BTreeMap::new();
    for l in set(&f) {
        if let Loc::Tmp(n, w) = l {
            widths.entry(n).or_default().insert(w);
        }
    }
    let mut fresh = widths.last_key_value().map_or(0, |x| x.0 + 1);
    let mut labels = HashMap::new();
    for (n, all) in widths.iter().filter(|x| x.1.len() > 1) {
        labels.extend(all.iter().map(|w| (Loc::Tmp(*n, *w), format!("v{n}_{w}"))));
    }
    let mut name = |f: &mut Function, r: u8, w: Width| {
        let to = Loc::Tmp(fresh, w);
        fresh += 1;
        read_part(f, r, to);
        labels.insert(to, lower(r, w));
        to
    };
    let mut from_caller = BTreeSet::from([FRAME]);
    for (r, k) in args.iter().zip(&arguments) {
        from_caller.insert(match k {
            Kind::Number(w) if *w < 64 => name(&mut f, *r, *w),
            _ => Loc::Reg(*r),
        });
    }
    // What calls return is read from rax, unless the function uses rax for itself.
    let mut returned = RAX;
    let own = f.blocks.iter().any(|b| {
        let ret = matches!(b.term, Some(Term::Ret(_)));
        let set = b.stmts.iter().any(|s| matches!(s, Stmt::Set(RAX, _) | Stmt::Havoc(RAX)));
        if ret { result > 0 && at_end(b, RAX).is_none() } else { set }
    });
    if !own && !rax.whole && rax.bits > 0 && wanted.contains(&true) {
        returned = name(&mut f, 0, class(rax.bits.max(8)));
    }
    let from_outside = read_later(&f, names, &passed, 0)[0];
    let stack = uses_stack(&f);
    let role = |(b, passed): (&Block, &Passed)| roles(b, f.abi, names, passed.count, result, stack);
    let mut roles: Vec<Vec<Role>> = f.blocks.iter().zip(&passed).map(role).collect();
    labels.insert(FRAME, "frame".into());
    labels.extend(kept.iter().map(|(t, l)| (*t, l.to_string())));
    // A copy of an argument that is kept over a call: in the text the argument is still there itself.
    for (n, copy, of) in copies(&f, &roles, &from_caller, &pointers) {
        roles[0][n] = Role::Elsewhere;
        let own = if let Loc::Reg(r) = of { Some(REGS[usize::from(r)].to_string()) } else { labels.get(&of).cloned() };
        labels.extend(own.map(|name| (copy, name)));
        from_caller.insert(copy);
    }
    let mut variables = BTreeSet::new();
    for (b, roles) in f.blocks.iter().zip(&roles) {
        for (s, _) in b.stmts.iter().zip(roles).filter(|x| *x.1 == Role::Statement) {
            if let Stmt::Set(l, _) | Stmt::Havoc(l) = s {
                variables.insert(*l);
            }
        }
    }
    let given = &args[..arguments.len()];
    // What the function was given and does not look at itself may be handed on as well, but so may anything else.
    for p in &mut passed {
        let own = p.own;
        let there = |i: usize| own >> i & 1 == 0 || i < given.len();
        let count = (p.count..).zip(&p.rest).take_while(|x| there(x.0)).count();
        p.rest.truncate(count);
    }
    variables.retain(|l| match l {
        Loc::Tmp(..) => true,
        l if from_outside & place(l) > 0 => false,
        Loc::Reg(r) => !given.contains(r) && *r != RSP,
        _ => true,
    });
    if wanted.contains(&true) {
        variables.insert(returned);
    }
    let rdx = Loc::Reg(2);
    let sets = |b: &Block, roles: Option<&Vec<Role>>| {
        let role = |n| roles.is_none_or(|r| r[n] == Role::Statement);
        b.stmts.iter().enumerate().any(|(n, s)| matches!(s, Stmt::Set(l, _) if *l == rdx) && role(n))
    };
    let earlier = results.contains(&rdx) && f.blocks.iter().zip(&roles).any(|(b, r)| sets(b, Some(r)));
    let bit = args.iter().position(|r| *r == 2).map_or(0, |i| 1 << i);
    let left = |(b, ready): (&Block, Option<Ready>)| {
        let there = ready.is_some_and(|r| r.every & !r.own & bit > 0);
        earlier && there && matches!(b.term, Some(Term::Ret(_))) && !sets(b, None)
    };
    let left = f.blocks.iter().zip(ready(&f)).map(left).collect();
    labels.extend((0..32).map(|k| (argument(k), format!("arg{}", k + 1))));
    let others = [0, 10, 11].map(Loc::Reg).into_iter().chain((0..16).map(Loc::Xmm));
    let others = others.filter(|l| from_outside & place(l) > 0).collect();
    let shape = Shape { arguments, more: false, result, others };
    let given = from_caller;
    Shown { f, shape, labels, wanted, passed, left, returned, roles, variables, stack, pointers, given, frame, handed }
}

/// Statements of the first block that copy what the function was given to a place that is set nowhere else: their
/// numbers, the places, and what is in them.
fn copies(f: &Function, roles: &[Vec<Role>], given: &BTreeSet<Loc>, pointers: &Pointers) -> Vec<(usize, Loc, Loc)> {
    if !before(f)[0].is_empty() {
        return Vec::new();
    }
    let mut times: HashMap<Loc, usize> = HashMap::new();
    set(f).for_each(|l| *times.entry(l).or_default() += 1);
    // An argument that the text gives another value.
    let written = f.blocks.iter().zip(roles).flat_map(|(b, roles)| b.stmts.iter().zip(roles));
    let changed: HashSet<Loc> = written
        .filter(|(_, role)| **role == Role::Statement)
        .filter_map(|(s, _)| if let Stmt::Set(l, _) | Stmt::Havoc(l) = s { Some(*l) } else { None })
        .collect();
    let first = &f.blocks[0].stmts;
    let copy = |(n, s): (usize, &Stmt)| match s {
        Stmt::Set(to @ Loc::Tmp(..), Expr::Loc(of)) if given.contains(of) && !changed.contains(of) => {
            let same = pointers.get(to) == pointers.get(of) && times.get(to) == Some(&1);
            let early = first[..n].iter().any(|s| match s {
                Stmt::Set(l, e) => l == of || reads(e, *to),
                Stmt::Store { addr, value, .. } => reads(addr, *to) || reads(value, *to),
                Stmt::Havoc(l) => l == of,
            });
            (same && !early && roles[0][n] == Role::Statement).then_some((n, *to, *of))
        }
        _ => None,
    };
    first.iter().enumerate().filter_map(copy).collect()
}

/// All places that a function sets.
fn set(f: &Function) -> impl Iterator<Item = Loc> + '_ {
    f.blocks.iter().flat_map(|b| &b.stmts).filter_map(|s| match s {
        Stmt::Set(l, _) | Stmt::Havoc(l) => Some(*l),
        Stmt::Store { .. } => None,
    })
}

fn roles(b: &Block, abi: Abi, names: &Names, args: usize, result: Width, stack: bool) -> Vec<Role> {
    let ret = matches!(b.term, Some(Term::Ret(_)));
    let call = matches!(b.term, Some(Term::Call(..)));
    let known = callee(b, names).is_some_and(|c| c.shape.is_some());
    let ends = if ret || call { ends(b, on_stack(b, abi, names)) } else { HashMap::new() };
    let role = |(n, s): (usize, &Stmt)| {
        let Stmt::Set(l, e) = s else { return Role::Statement };
        let last = || ends.get(l) == Some(&n);
        match l {
            Loc::Reg(RSP) if is_stack(e) && !stack => Role::Elsewhere,
            Loc::Tmp(..) if call && last() => Role::Elsewhere,
            &RAX if ret && result > 0 && last() => Role::Elsewhere,
            Loc::Reg(_) | Loc::Xmm(_) if ret && last() => Role::Remark,
            Loc::Reg(r) if call => match abi.args().iter().position(|a| a == r) {
                // One that the callee does not look at is left out.
                Some(i) if (i < args || known) && last() => Role::Elsewhere,
                _ => Role::Statement,
            },
            _ => Role::Statement,
        }
    };
    b.stmts.iter().enumerate().map(role).collect()
}

/// Whether rsp is used for more than to come back from the function.
fn uses_stack(f: &Function) -> bool {
    let rsp = |e: &Expr| reads(e, Loc::Reg(RSP));
    f.blocks.iter().flat_map(|b| &b.stmts).any(|s| match s {
        Stmt::Set(Loc::Reg(RSP), e) => !is_stack(e),
        Stmt::Set(_, e) => rsp(e),
        Stmt::Store { addr, value, .. } => rsp(addr) || rsp(value),
        Stmt::Havoc(_) => false,
    })
}

/// `rsp` and a constant.
fn is_stack(e: &Expr) -> bool {
    match e {
        Expr::Bin(BinOp::Add | BinOp::Sub, a, b) => **a == Expr::reg(RSP) && matches!(**b, Expr::Const(..)),
        _ => false,
    }
}

pub fn shape(f: &Function, names: &Names) -> Shape {
    shown(f, names).shape
}
