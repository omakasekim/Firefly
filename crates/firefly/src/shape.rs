//! What a function takes and gives back, as far as its code shows it, and the function made ready for the text that
//! people read: without what no caller can use, and with the lower part of a register under its own name.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use firefly_ir::{Abi, BinOp, Block, CmpOp, Expr, Function, Loc, REGS, RSP, Stmt, Term, Width};
use firefly_simplify::{class, reads, sweep_for, with};

/// What is known of the functions that are called.
#[derive(Clone, Debug, Default)]
pub struct Names {
    pub functions: BTreeMap<u64, Callee>,
    /// A better name for the function itself, if somebody has one.
    pub own: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Callee {
    pub name: String,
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
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Shape {
    /// What is in the registers for arguments, in the order of the calling convention.
    pub arguments: Vec<Kind>,
    /// The bits of the result. 0: there is none.
    pub result: Width,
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

/// The order in which places are taken for the address in a sum of which the others count elements: what the function was
/// given comes first.
fn rank(l: Loc, abi: Abi, pointers: &Pointers) -> Option<usize> {
    match l {
        Loc::Reg(r) => abi.args().iter().position(|a| *a == r),
        Loc::Tmp(n, _) if pointers.contains_key(&l) => Some(8 + n as usize),
        _ => None,
    }
}

/// The callee of a block that ends in a call, if it is known.
pub fn callee<'a>(b: &Block, names: &'a Names) -> Option<&'a Callee> {
    match &b.term {
        Some(Term::Call(Expr::Const(_, a), _)) => names.functions.get(&(*a as u64)),
        _ => None,
    }
}

/// How many arguments the call at the end of a block is shown with: those of the callee, or those that are set.
pub fn given(b: &Block, abi: Abi, names: &Names) -> usize {
    let set = |r: &u8| b.stmts.iter().any(|s| matches!(s, Stmt::Set(Loc::Reg(x), _) if x == r));
    match callee(b, names).and_then(|c| c.shape.as_ref()) {
        Some(s) => s.arguments.len(),
        None => abi.args().iter().rposition(set).map_or(0, |i| i + 1),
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
fn ends(b: &Block) -> HashMap<Loc, usize> {
    let all = (0..16).map(Loc::Reg).chain([Loc::Xmm(0)]);
    all.filter_map(|l| Some((l, at_end(b, l)?.0))).collect()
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
            let end = self.block(&f.blocks[n], at[n].unwrap_or_default(), false);
            for t in next(&f.blocks[n]) {
                let old = at[t].unwrap_or_default();
                let now = Some(Holds { given: old.given | end.given, other: old.other | end.other });
                if now != at[t] {
                    at[t] = now;
                    work.push(t);
                }
            }
        }
        for (b, at) in f.blocks.iter().zip(at) {
            if let Some(at) = at {
                self.block(b, at, true);
            }
        }
    }

    fn block(&mut self, b: &Block, mut now: Holds, look: bool) -> Holds {
        let call = matches!(b.term, Some(Term::Call(..)));
        let last = matches!(b.term, Some(Term::Ret(_))).then(|| at_end(b, RAX).map(|x| x.0)).flatten();
        let names = self.names;
        let shape = if call { callee(b, names).and_then(|c| c.shape.as_ref()) } else { None };
        let args = if call { &self.abi.args()[..given(b, self.abi, names)] } else { &[] };
        let kind = |r: u8| Some(*shape?.arguments.get(args.iter().position(|a| *a == r)?)?);
        let ends = if look && call { ends(b) } else { HashMap::new() };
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
            for r in args.iter().filter(|r| look && !ends.contains_key(&Loc::Reg(**r))) {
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
        if let (true, Some((l @ Loc::Tmp(..), _))) = (one, element(addr, bytes, &|l| rank(l, f.abi, &all))) {
            sizes.entry(l).or_default().insert(bytes);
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
            Some((l, index)) if matches!(l, Loc::Reg(_)) || self.pointers.get(&l) == Some(&bytes) => {
                self.number(&index);
            }
            _ => self.number(a),
        }
    }

    /// Whether a value looks like an address: it was made of another one, comes from memory, or is large.
    fn is_address(&self, bytes: u8, e: &Expr) -> bool {
        match e {
            Expr::Load(8, _) => true,
            Expr::Const(_, c) => *c >= 0x1000,
            e => match element(e, bytes, &|l| rank(l, self.abi, self.pointers)) {
                Some((l, _)) => matches!(l, Loc::Reg(_)) || self.pointers.get(&l) == Some(&bytes),
                None => false,
            },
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
fn terms<'a>(e: &'a Expr, plus: bool, out: &mut Vec<(bool, &'a Expr)>) {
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
        let by = |x: &Expr, k: u128| {
            let k = k as i128;
            (k % n == 0).then(|| {
                if k == n { x.clone() } else { Expr::bin(BinOp::Mul, x.clone(), Expr::int(64, (k / n) as u128)) }
            })
        };
        let t = match t {
            t if bytes == 1 => t.clone(),
            Expr::Bin(BinOp::Shl, x, k) if let Expr::Const(_, k) = **k => by(x, 1 << k.min(63))?,
            Expr::Bin(BinOp::Mul, x, k) if let Expr::Const(_, k) = **k => by(x, k.min(1 << 63))?,
            _ => return None,
        };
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
fn read_later(f: &Function, names: &Names, at_return: u64) -> Vec<u64> {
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
    let own = |b: &Block| {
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
                let args = f.abi.args().iter().take(given(b, f.abi, names)).fold(0, |n, r| n | 1 << r);
                read |= args & !set;
                set |= !kept;
            }
            Some(Term::Ret(_)) => read |= at_return & !set,
            _ => {}
        }
        (read, set)
    };
    let own: Vec<(u64, u64)> = f.blocks.iter().map(own).collect();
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
fn lower(r: u8, w: Width) -> String {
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

/// The function as it is shown. Left out is what it leaves in rax, rdx or xmm0 if on some way it leaves there what was
/// in it before.
pub fn shown(f: &Function, names: &Names) -> Shown {
    let mut results = vec![RAX, Loc::Xmm(0)];
    if f.abi == Abi::SysV {
        results.push(Loc::Reg(2));
    }
    results.retain(|l| !untouched(f, *l, names));
    let mut f = sweep_for(f, &results).unwrap_or_else(|| f.clone());
    return_early(&mut f);
    let read = read_later(&f, names, u64::from(results.contains(&RAX)));
    // Whether what a call leaves in rax is read.
    let wanted: Vec<bool> =
        f.blocks.iter().map(|b| matches!(b.term, Some(Term::Call(_, t)) if read[t] & 1 == 1)).collect();
    let result = if results.contains(&RAX) { result(&f, names) } else { 0 };

    let mut pointers = walkers(&f, names);
    let mut uses = Uses { abi: f.abi, names, pointers: &pointers, of: Default::default() };
    uses.function(&f);
    let args = f.abi.args();
    let count = args.iter().rposition(|r| uses.of[usize::from(*r)].given);
    let kind = |u: &Use| match (u.whole || u.later || u.back && u.items.is_empty(), u.bits, u.items.len()) {
        (false, 0, 1) => Kind::Pointer(*u.items.first().unwrap_or(&1)),
        (false, n, 0) if n > 0 => Kind::Number(class(n.max(8))),
        _ => Kind::Number(64),
    };
    let arguments: Vec<Kind> =
        args.iter().take(count.map_or(0, |n| n + 1)).map(|r| kind(&uses.of[usize::from(*r)])).collect();
    let rax = uses.of[0].clone();
    pointers.extend(args.iter().zip(&arguments).filter_map(|(r, k)| match k {
        Kind::Pointer(n) => Some((Loc::Reg(*r), *n)),
        Kind::Number(_) => None,
    }));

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
    let mut from_caller = BTreeSet::new();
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
    let from_outside = read_later(&f, names, 0)[0];
    let stack = uses_stack(&f);
    let mut roles: Vec<Vec<Role>> = f.blocks.iter().map(|b| roles(b, f.abi, names, result, stack)).collect();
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
    variables.retain(|l| match l {
        Loc::Tmp(..) => true,
        l if from_outside & place(l) > 0 => false,
        Loc::Reg(r) => !given.contains(r) && *r != RSP,
        _ => true,
    });
    if wanted.contains(&true) {
        variables.insert(returned);
    }
    let shape = Shape { arguments, result };
    Shown { f, shape, labels, wanted, returned, roles, variables, stack, pointers, given: from_caller }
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

fn roles(b: &Block, abi: Abi, names: &Names, result: Width, stack: bool) -> Vec<Role> {
    let ret = matches!(b.term, Some(Term::Ret(_)));
    let call = matches!(b.term, Some(Term::Call(..)));
    let args = if call { given(b, abi, names) } else { 0 };
    let known = callee(b, names).is_some_and(|c| c.shape.is_some());
    let ends = if ret || call { ends(b) } else { HashMap::new() };
    let role = |(n, s): (usize, &Stmt)| {
        let Stmt::Set(l, e) = s else { return Role::Statement };
        let last = || ends.get(l) == Some(&n);
        match l {
            Loc::Reg(RSP) if is_stack(e) && !stack => Role::Elsewhere,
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
