//! The memory of a function on the stack, as its text shows it. Where registers are stored at the start and loaded again
//! before each return is left out: that is what every compiler does, and it says nothing. What is left is one array with a
//! name.

use std::collections::{BTreeMap, BTreeSet};

use firefly_ir::{Abi, BinOp, Block, Expr, Function, Loc, RSP, Stmt, Term};
use firefly_simplify::{over, reads, with};

use crate::shape::terms;

/// The array. No function has so many temporaries.
pub const FRAME: Loc = Loc::Tmp(u32::MAX, 64);

/// What a block puts on the stack for its callee: the argument with this number, from 0 on.
pub fn argument(k: usize) -> Loc {
    Loc::Tmp(u32::MAX - 1 - k as u32, 64)
}

/// The first number that no temporary has. What is shown has few of them, see [`crate::shape::shown`].
pub fn first_free(f: &Function) -> u32 {
    let set = f.blocks.iter().flat_map(|b| &b.stmts).filter_map(|s| match s {
        Stmt::Set(Loc::Tmp(n, _), _) | Stmt::Havoc(Loc::Tmp(n, _)) => Some(n.saturating_add(1)),
        _ => None,
    });
    set.max().unwrap_or(0)
}

/// How far `rsp` is from where it was at the entry, at the start of every block that is reached. `None`: that is not known, or
/// not the same on every way.
fn depths(f: &Function) -> Option<Vec<Option<i64>>> {
    let mut at = vec![None; f.blocks.len()];
    *at.first_mut()? = Some(0);
    let mut work = vec![0];
    while let Some(b) = work.pop() {
        let mut now = at[b]?;
        for s in &f.blocks[b].stmts {
            now = behind(s, now)?;
        }
        for t in f.blocks[b].term.iter().flat_map(Term::targets) {
            match at[t] {
                None => {
                    at[t] = Some(now);
                    work.push(t);
                }
                Some(x) if x == now => {}
                Some(_) => return None,
            }
        }
    }
    Some(at)
}

/// The same behind a statement.
fn behind(s: &Stmt, now: i64) -> Option<i64> {
    match s {
        Stmt::Set(Loc::Reg(RSP), e) => place(e, now),
        Stmt::Havoc(Loc::Reg(RSP)) => None,
        _ => Some(now),
    }
}

/// What `rsp` and a number are, told from the entry.
fn place(e: &Expr, now: i64) -> Option<i64> {
    match e {
        Expr::Loc(Loc::Reg(RSP)) => Some(now),
        Expr::Bin(op @ (BinOp::Add | BinOp::Sub), a, c) if **a == Expr::reg(RSP) => match (op, &**c) {
            (BinOp::Add, Expr::Const(_, c)) => now.checked_add(*c as u64 as i64),
            (_, Expr::Const(_, c)) => now.checked_sub(*c as u64 as i64),
            _ => None,
        },
        _ => None,
    }
}

/// Every expression that a statement or the end of a block computes, and the memory that a statement writes.
fn touched(s: &Stmt) -> (Vec<&Expr>, Option<(u8, &Expr)>) {
    match s {
        Stmt::Set(_, e) => (vec![e], None),
        Stmt::Store { bytes, addr, value } => (vec![addr, value], Some((*bytes, addr))),
        Stmt::Havoc(_) => (vec![], None),
    }
}

fn at_end(t: &Term) -> Option<&Expr> {
    match t {
        Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e) => Some(e),
        Term::Goto(_) | Term::Trap(_) => None,
    }
}

fn at_end_mut(t: &mut Term) -> Option<&mut Expr> {
    match t {
        Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e) => Some(e),
        Term::Goto(_) | Term::Trap(_) => None,
    }
}

/// Whether an expression reads a part of the stack.
fn loads(e: &Expr, now: i64, part: (i64, i64)) -> bool {
    let mut found = false;
    e.visit(&mut |e| {
        if let Expr::Load(n, a) = e
            && let Some(o) = place(a, now)
        {
            found |= o < part.1 && o + i64::from(*n) > part.0;
        }
    });
    found
}

/// Leaves out where the function stores a register of the caller and loads it again. Between that the register is a variable
/// like any other: temporaries take the place of those that are used, and are returned with the registers.
pub fn forget_saved(f: &mut Function) -> Vec<(Loc, Loc)> {
    let Some(depths) = depths(f) else { return Vec::new() };
    if f.blocks.iter().any(|b| b.term.iter().flat_map(Term::targets).any(|t| t == 0)) {
        return Vec::new();
    }
    let regs = f.abi.preserved().iter().filter(|r| **r != RSP).map(|r| Loc::Reg(*r));
    let all: Vec<Loc> = regs.chain(if f.abi == Abi::Windows { 6..16 } else { 0..0 }.map(Loc::Xmm)).collect();
    let mut drop: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut renamed = Vec::new();
    let mut fresh = first_free(f);
    for l in all {
        if let Some((found, used)) = saved(f, &depths, l) {
            drop.extend(found);
            if used {
                renamed.push((Loc::Tmp(fresh, l.width()), l));
                fresh += 1;
            }
        }
    }
    for (b, block) in f.blocks.iter_mut().enumerate() {
        let mut n = 0;
        block.stmts.retain(|_| {
            n += 1;
            !drop.contains(&(b, n - 1))
        });
    }
    let to: Vec<(Loc, Expr)> = renamed.iter().map(|(t, l)| (*l, Expr::Loc(*t))).collect();
    for b in f.blocks.iter_mut().filter(|_| !to.is_empty()) {
        for s in &mut b.stmts {
            match s {
                Stmt::Set(l, e) => {
                    *e = with(e, &to);
                    *l = renamed.iter().find(|r| r.1 == *l).map_or(*l, |r| r.0);
                }
                Stmt::Havoc(l) => *l = renamed.iter().find(|r| r.1 == *l).map_or(*l, |r| r.0),
                Stmt::Store { addr, value, .. } => (*addr, *value) = (with(addr, &to), with(value, &to)),
            }
        }
        if let Some(e) = b.term.as_mut().and_then(at_end_mut) {
            *e = with(e, &to);
        }
    }
    renamed
}

/// The sum of a place for which `at` knows where it is, and of any numbers.
fn sum(e: &Expr, at: &dyn Fn(Loc) -> Option<i64>) -> Option<i64> {
    let mut all = Vec::new();
    terms(e, true, &mut all);
    let (mut numbers, mut from) = (0i64, None);
    for t in all {
        match t {
            (true, Expr::Loc(l)) if from.is_none() => from = Some(at(*l)?),
            (true, Expr::Const(_, c)) => numbers = numbers.checked_add(*c as u64 as i64)?,
            (false, Expr::Const(_, c)) => numbers = numbers.checked_sub(*c as u64 as i64)?,
            _ => return None,
        }
    }
    from?.checked_add(numbers)
}

/// At its end a function can get `rsp` back from another register, as `leave` does. Where that is a known way from where `rsp`
/// is, it becomes a step of `rsp`.
pub fn step_back(f: &mut Function) {
    let from_other = |s: &Stmt| matches!(s, Stmt::Set(Loc::Reg(RSP), e) if place(e, 0).is_none());
    if !f.blocks.iter().flat_map(|b| &b.stmts).any(from_other) {
        return;
    }
    type Known = [Option<i64>; 16];
    let next = |s: &Stmt, now: &mut Known| match s {
        Stmt::Set(Loc::Reg(r), e) => {
            now[usize::from(*r)] = sum(e, &|l| if let Loc::Reg(r) = l { now[usize::from(r)] } else { None });
        }
        Stmt::Havoc(Loc::Reg(r)) => now[usize::from(*r)] = None,
        _ => {}
    };
    let mut at: Vec<Option<Known>> = vec![None; f.blocks.len()];
    let mut start = Known::default();
    start[usize::from(RSP)] = Some(0);
    let mut work = vec![(0, start)];
    while let Some((b, new)) = work.pop() {
        // What is known on every way. That only gets less, so this ends.
        let now = match at[b] {
            None => new,
            Some(old) => std::array::from_fn(|r| old[r].filter(|_| old[r] == new[r])),
        };
        if at[b] == Some(now) {
            continue;
        }
        at[b] = Some(now);
        let mut now = now;
        f.blocks[b].stmts.iter().for_each(|s| next(s, &mut now));
        if matches!(f.blocks[b].term, Some(Term::Call(..))) {
            for (r, known) in now.iter_mut().enumerate() {
                *known = known.filter(|_| r == usize::from(RSP) || f.abi.preserved().contains(&(r as u8)));
            }
        }
        work.extend(f.blocks[b].term.iter().flat_map(Term::targets).map(|t| (t, now)));
    }
    for (b, now) in f.blocks.iter_mut().zip(at) {
        let Some(mut now) = now else { continue };
        for s in &mut b.stmts {
            let before = now[usize::from(RSP)];
            next(s, &mut now);
            if from_other(s)
                && let (Some(from), Some(to), Stmt::Set(_, e)) = (before, now[usize::from(RSP)], s)
            {
                *e = from_rsp(to.wrapping_sub(from));
            }
        }
    }
}

/// Code that was not optimized reaches its variables from `rbp`, which gets its value at the start. Where such an address is
/// given to a temporary once and for all, it is written wherever the temporary is read.
pub fn follow_frame(f: &mut Function) {
    let Some(depths) = depths(f) else { return };
    if f.blocks.iter().any(|b| b.term.iter().flat_map(Term::targets).any(|t| t == 0)) {
        return;
    }
    let mut times: BTreeMap<Loc, u32> = BTreeMap::new();
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        if let Stmt::Set(l, _) | Stmt::Havoc(l) = s {
            *times.entry(*l).or_default() += 1;
        }
    }
    let mut fixed: BTreeMap<Loc, i64> = BTreeMap::new();
    let here = |e: &Expr, fixed: &BTreeMap<Loc, i64>, now: i64| {
        let to: Vec<(Loc, Expr)> = fixed.iter().map(|(l, at)| (*l, from_rsp(at.wrapping_sub(now)))).collect();
        with(e, &to)
    };
    for (b, block) in f.blocks.iter_mut().enumerate() {
        let Some(mut now) = depths[b] else { continue };
        let mut read: BTreeSet<Loc> = BTreeSet::new();
        for s in &mut block.stmts {
            let Some(next) = behind(s, now) else { return };
            match s {
                Stmt::Set(l, e) => {
                    *e = here(e, &fixed, now);
                    if b == 0
                        && matches!(l, Loc::Tmp(..))
                        && times.get(l) == Some(&1)
                        && !read.contains(l)
                        && let Some(at) = sum(e, &|l| (l == Loc::Reg(RSP)).then_some(now))
                    {
                        fixed.insert(*l, at);
                    }
                }
                Stmt::Store { addr, value, .. } => {
                    (*addr, *value) = (here(addr, &fixed, now), here(value, &fixed, now));
                }
                Stmt::Havoc(_) => {}
            }
            if b == 0 {
                for e in touched(s).0 {
                    e.visit(&mut |e| {
                        if let Expr::Loc(l) = e {
                            read.insert(*l);
                        }
                    });
                }
            }
            now = next;
        }
        block.stmts.retain(|s| !matches!(s, Stmt::Set(l, _) if fixed.contains_key(l)));
        if let Some(e) = block.term.as_mut().and_then(at_end_mut) {
            *e = here(e, &fixed, now);
        }
    }
}

fn from_rsp(at: i64) -> Expr {
    let n = Expr::int(64, at.unsigned_abs().into());
    match at {
        0 => Expr::reg(RSP),
        1.. => Expr::bin(BinOp::Add, Expr::reg(RSP), n),
        _ => Expr::bin(BinOp::Sub, Expr::reg(RSP), n),
    }
}

/// Leaves out where the function reads its return address, if it does nothing with it but to go there.
pub fn forget_return(f: &mut Function) {
    let Some(depths) = depths(f) else { return };
    let (mut back, mut other): (BTreeSet<Loc>, BTreeSet<Loc>) = Default::default();
    let all = |e: &Expr, other: &mut BTreeSet<Loc>| {
        e.visit(&mut |e| {
            if let Expr::Loc(l) = e {
                other.insert(*l);
            }
        });
    };
    // Where rsp is at each return.
    let mut ends = Vec::new();
    for (b, block) in f.blocks.iter().enumerate() {
        let Some(mut now) = depths[b] else { continue };
        for s in &block.stmts {
            match s {
                Stmt::Set(t @ Loc::Tmp(..), e) if self::back(e, now) => {
                    back.insert(*t);
                }
                Stmt::Set(l, _) | Stmt::Havoc(l) => {
                    other.insert(*l);
                }
                Stmt::Store { .. } => {}
            }
            touched(s).0.into_iter().for_each(|e| all(e, &mut other));
            let Some(next) = behind(s, now) else { return };
            now = next;
        }
        match &block.term {
            Some(Term::Ret(Expr::Loc(t))) => ends.push((b, *t, now)),
            Some(t) => at_end(t).into_iter().for_each(|e| all(e, &mut other)),
            None => {}
        }
    }
    back.retain(|t| !other.contains(t));
    for (b, _, now) in ends.into_iter().filter(|x| back.contains(&x.1)) {
        f.blocks[b].term = Some(Term::Ret(Expr::load(8, from_rsp(now.wrapping_neg()))));
    }
    f.blocks.iter_mut().for_each(|b| b.stmts.retain(|s| !matches!(s, Stmt::Set(t, _) if back.contains(t))));
}

/// Whether the function reads what the caller has in a register, but for the statements that are left out.
fn read_from_caller(f: &Function, l: Loc, without: &[(usize, usize)]) -> bool {
    let mut seen = vec![false; f.blocks.len()];
    let mut work = vec![0];
    'blocks: while let Some(b) = work.pop() {
        if std::mem::replace(&mut seen[b], true) {
            continue;
        }
        let Block { stmts, term, .. } = &f.blocks[b];
        for s in stmts.iter().enumerate().filter(|s| !without.contains(&(b, s.0))).map(|s| s.1) {
            if touched(s).0.iter().any(|e| reads(e, l)) {
                return true;
            }
            if matches!(s, Stmt::Set(m, _) | Stmt::Havoc(m) if *m == l) {
                continue 'blocks;
            }
        }
        if term.as_ref().and_then(at_end).is_some_and(|e| reads(e, l)) {
            return true;
        }
        work.extend(term.iter().flat_map(Term::targets));
    }
    false
}

/// The statements that store a register at the start and load it again before each return, if nothing else uses its place on
/// the stack, and whether the function uses the register in between.
fn saved(f: &Function, depths: &[Option<i64>], l: Loc) -> Option<(Vec<(usize, usize)>, bool)> {
    let n = l.width() / 8;
    let mut now = 0;
    let mut store = None;
    for (i, s) in f.blocks[0].stmts.iter().enumerate() {
        match s {
            Stmt::Store { bytes, addr, value } if *value == Expr::Loc(l) && *bytes == n => {
                store = Some((i, place(addr, now)?));
                break;
            }
            Stmt::Set(m, _) | Stmt::Havoc(m) if *m == l => return None,
            _ => now = behind(s, now)?,
        }
    }
    let (at, from) = store?;
    let part = (from, from + i64::from(n));
    let mut out = vec![(0, at)];
    // Whether it is loaded already, at the start of every block that is reached.
    let mut loaded = vec![None; f.blocks.len()];
    loaded[0] = Some(false);
    let mut work = vec![0];
    // Whether the function sets it, and whether something then needs what the caller had there.
    let (mut used, mut needed) = (false, false);
    while let Some(b) = work.pop() {
        let Block { stmts, term, .. } = &f.blocks[b];
        let (mut now, mut back) = (depths[b]?, loaded[b]?);
        for (i, s) in stmts.iter().enumerate() {
            let (read, written) = touched(s);
            match s {
                Stmt::Set(m, Expr::Load(k, a)) if *m == l && *k == n && place(a, now) == Some(from) => {
                    if std::mem::replace(&mut back, true) {
                        return None;
                    }
                    out.push((b, i));
                    continue;
                }
                _ if (b, i) == (0, at) => continue,
                Stmt::Set(m, _) | Stmt::Havoc(m) if *m == l => {
                    used = true;
                    needed |= back;
                }
                _ => {}
            }
            let write = written.and_then(|(k, a)| Some((place(a, now)?, i64::from(k))));
            if write.is_some_and(|(o, k)| o < part.1 && o + k > part.0) || read.iter().any(|e| loads(e, now, part)) {
                return None;
            }
            needed |= back && read.iter().any(|e| reads(e, l));
            now = behind(s, now)?;
        }
        if let Some(e) = term.as_ref().and_then(at_end) {
            if loads(e, now, part) {
                return None;
            }
            needed |= if back { reads(e, l) } else { matches!(term, Some(Term::Ret(_))) };
        }
        for t in term.iter().flat_map(Term::targets) {
            match loaded[t] {
                None => {
                    loaded[t] = Some(back);
                    work.push(t);
                }
                Some(x) if x == back => {}
                Some(_) => return None,
            }
        }
    }
    (!used || !needed && !read_from_caller(f, l, &out)).then_some((out, used))
}

/// A function with [`FRAME`] in the place of the memory below its return address. What is above that is told from where `rsp`
/// is at the entry, and `rsp` does not move any more.
pub struct Named {
    pub f: Function,
    /// The size of the array, if there is one.
    pub size: Option<u64>,
    /// For the blocks that end in a call where `rsp` is then, told from the start of the array.
    pub at_call: BTreeMap<usize, i64>,
}

/// `None`: the function uses neither the array nor what is above it, or does more with its stack than that.
pub fn name_frame(f: &Function) -> Option<Named> {
    let depths = &depths(f)?;
    let mut look = Look { low: 0, used: false, above: false, frame: None, at_call: BTreeMap::new() };
    look.function(f, depths)?;
    let below = look.used && look.low < 0;
    if !below && !look.above {
        return None;
    }
    look.frame = Some(look.low);
    let f = look.function(f, depths)?;
    Some(Named { f, size: below.then_some(look.low.unsigned_abs()), at_call: look.at_call })
}

struct Look {
    /// The lowest address that is used, or that `rsp` has, told from the entry.
    low: i64,
    used: bool,
    /// Whether the function reads its return address, or what the caller left behind that.
    above: bool,
    /// Where the array begins, once that is known.
    frame: Option<i64>,
    at_call: BTreeMap<usize, i64>,
}

impl Look {
    fn function(&mut self, f: &Function, depths: &[Option<i64>]) -> Option<Function> {
        let mut out = f.clone();
        for (b, block) in out.blocks.iter_mut().enumerate() {
            let Some(mut now) = depths[b] else { continue };
            for s in &mut block.stmts {
                let next = behind(s, now)?;
                self.low = self.low.min(next);
                match s {
                    Stmt::Set(Loc::Reg(RSP), _) | Stmt::Havoc(_) => {}
                    Stmt::Set(_, e) => *e = self.expr(e, now, 0)?,
                    Stmt::Store { bytes, addr, value } => {
                        *addr = self.expr(addr, now, *bytes)?;
                        *value = self.expr(value, now, 0)?;
                    }
                }
                now = next;
            }
            block.stmts.retain(|s| !matches!(s, Stmt::Set(Loc::Reg(RSP), _)));
            if let (Some(Term::Call(..)), Some(low)) = (&block.term, self.frame) {
                self.at_call.insert(b, now - low);
            }
            match &mut block.term {
                // The way back to the caller.
                Some(Term::Ret(e @ Expr::Load(8, _))) if back(e, now) => *e = Expr::load(8, Expr::reg(RSP)),
                Some(Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e)) => {
                    *e = self.expr(e, now, 0)?;
                }
                _ => {}
            }
        }
        Some(out)
    }

    /// The same expression with the array in it; so many bytes are written there if it is an address.
    fn expr(&mut self, e: &Expr, now: i64, bytes: u8) -> Option<Expr> {
        if !reads(e, Loc::Reg(RSP)) {
            return Some(e.clone());
        }
        if let Expr::Load(n, a) = e {
            return Some(Expr::load(*n, self.expr(a, now, *n)?));
        }
        let mut all = Vec::new();
        terms(e, true, &mut all);
        let stack = |t: &(bool, &Expr)| *t.1 == Expr::reg(RSP);
        // Somebody else's temporary has the name already.
        if reads(e, FRAME) {
            return None;
        }
        if !all.iter().any(stack) {
            // Somewhere inside of it.
            return over(e, &mut |e| self.expr(e, now, 0));
        }
        let (mut at, mut others): (i64, Option<Expr>) = (now, None);
        let mut found = false;
        for t in all {
            match t {
                t if stack(&t) => {
                    if !t.0 || std::mem::replace(&mut found, true) {
                        return None;
                    }
                }
                (true, Expr::Const(_, c)) => at = at.checked_add(*c as u64 as i64)?,
                (false, Expr::Const(_, c)) => at = at.checked_sub(*c as u64 as i64)?,
                (plus, t) => {
                    let t = self.expr(t, now, 0)?;
                    others = Some(match (others, plus) {
                        (None, true) => t,
                        (None, false) => return None,
                        (Some(o), true) => Expr::bin(BinOp::Add, o, t),
                        (Some(o), false) => Expr::bin(BinOp::Sub, o, t),
                    });
                }
            }
        }
        // The return address, and what the caller has on the stack, are no part of the array. With an index its end can be meant,
        // from which others count back.
        let above = at > 0 || at == 0 && others.is_none();
        if !above && others.is_none() && at + i64::from(bytes) > 0 {
            return None;
        }
        let (base, from) = if above {
            self.above = true;
            (Expr::reg(RSP), at)
        } else {
            self.used = true;
            self.low = self.low.min(at);
            (Expr::Loc(FRAME), at - self.frame.unwrap_or(at))
        };
        let base = others.map_or(base.clone(), |o| Expr::bin(BinOp::Add, base, o));
        Some(if from == 0 { base } else { Expr::bin(BinOp::Add, base, Expr::int(64, from as u128)) })
    }
}

/// Whether this is the return address.
fn back(e: &Expr, now: i64) -> bool {
    matches!(e, Expr::Load(8, a) if place(a, now) == Some(0))
}

/// The part of the array at an address, if that is known.
fn part(bytes: u8, a: &Expr) -> Option<(i64, i64)> {
    match a {
        &Expr::Loc(FRAME) => Some((0, i64::from(bytes))),
        Expr::Bin(BinOp::Add, a, o) if **a == Expr::Loc(FRAME) => match **o {
            Expr::Const(_, o) => Some((o as i64, o as i64 + i64::from(bytes))),
            _ => None,
        },
        _ => None,
    }
}

/// Puts what a block stores on the stack for its callee into places of their own, and names the arguments that it does not
/// store there itself. `at` says where in the array one of them is.
pub fn hand_over(b: &mut Block, wanted: std::ops::Range<usize>, at: impl Fn(usize) -> i64) -> Vec<(usize, i64)> {
    let mut left = Vec::new();
    for k in wanted {
        let own = (at(k), at(k) + 8);
        let over = |p: (i64, i64)| p.0 < own.1 && own.0 < p.1;
        // Whether an expression reads the place, or could.
        let look = |e: &Expr| {
            let mut found = false;
            e.visit(&mut |e| {
                if let Expr::Load(n, a) = e
                    && reads(a, FRAME)
                {
                    found |= part(*n, a).is_none_or(over);
                }
            });
            found
        };
        let last = b.stmts.iter().rposition(|s| {
            let (read, written) = touched(s);
            read.into_iter().any(look) || written.is_some_and(|(n, a)| reads(a, FRAME) && part(n, a).is_none_or(over))
        });
        let new = last.and_then(|n| match &b.stmts[n] {
            Stmt::Store { bytes, addr, value } if *bytes <= 8 && part(8, addr) == Some(own) && !look(value) => {
                Some((n, Expr::zext(64, value.clone())))
            }
            _ => None,
        });
        match new {
            Some((n, e)) => b.stmts[n] = Stmt::Set(argument(k), e),
            None => left.push((k, own.0)),
        }
    }
    left
}

/// Leaves out what is stored in the array and read by nobody; `taken` are the parts in which callees find arguments. Whether
/// something of the array is left.
pub fn forget_unread(f: &mut Function, taken: &[(i64, i64)]) -> bool {
    let (mut read, mut known) = (taken.to_vec(), true);
    let mut look = |e: &Expr| {
        let (mut all, mut loads) = (0, 0);
        e.visit(&mut |e| {
            all += usize::from(*e == Expr::Loc(FRAME));
            if let Expr::Load(n, a) = e
                && let Some(p) = part(*n, a)
            {
                loads += 1;
                read.push(p);
            }
        });
        // Its address goes somewhere else, or is computed.
        known &= all == loads;
        all > 0
    };
    let mut used = false;
    for b in &f.blocks {
        for s in &b.stmts {
            match s {
                Stmt::Store { bytes, addr, value } => {
                    used |= look(value) | (reads(addr, FRAME) && (part(*bytes, addr).is_some() || look(addr)));
                }
                s => used |= touched(s).0.into_iter().fold(false, |u, e| look(e) | u),
            }
        }
        used |= b.term.as_ref().and_then(at_end).is_some_and(&mut look);
    }
    if !known || !used {
        return used;
    }
    let dead = |s: &Stmt| match s {
        Stmt::Store { bytes, addr, .. } => {
            part(*bytes, addr).is_some_and(|p| !read.iter().any(|r| r.0 < p.1 && p.0 < r.1))
        }
        _ => false,
    };
    f.blocks.iter_mut().for_each(|b| b.stmts.retain(|s| !dead(s)));
    read.len() > taken.len()
        || f.blocks.iter().any(|b| b.stmts.iter().any(|s| matches!(s, Stmt::Store { addr, .. } if reads(addr, FRAME))))
}

#[cfg(test)]
mod tests {
    use firefly_ir::text::parse;

    use super::*;

    fn f(abi: &str, body: &str) -> Function {
        parse(&format!("fn f @ 0x1000 {abi} {{\n{body}\n}}")).unwrap()
    }

    #[test]
    fn registers_that_are_kept() {
        let kept = |middle: &str, end: &str| {
            let (middle, more) =
                middle.split_once("bb3:").map_or((middle, String::new()), |m| (m.0, format!("bb3:{}", m.1)));
            let mut f = f(
                "sysv",
                &format!(
                    "bb0: mem64[rsp - 8] = rbx rsp = rsp - 8 rbx = rdi call 0x2000 then bb1 bb1: {middle}
                     bb2: {end} rsp = rsp + 8 rsp = rsp + 8 ret mem64[rsp - 8] {more}"
                ),
            );
            let n = forget_saved(&mut f);
            assert_eq!(n.is_empty(), f.to_string().contains("rbx"), "{f}");
            assert_eq!(n.is_empty(), f.to_string().contains("mem64[rsp - 8] ="), "{f}");
            n
        };
        let back = "rbx = mem64[rsp]";
        assert_eq!(kept("rax = rax + rbx goto bb2", back), [(Loc::Tmp(0, 64), Loc::Reg(3))]);
        assert_eq!(kept("t7:64 = rbx rax = t7:64 goto bb2", back), [(Loc::Tmp(8, 64), Loc::Reg(3))]);
        assert_eq!(kept(&format!("{back} goto bb2"), "rax = 1").len(), 1);
        for (middle, end) in [
            // Somebody else uses the place: all of it, or a part.
            ("rax = mem64[rsp] goto bb2", back),
            ("mem8[rsp + 3] = 1 goto bb2", back),
            ("if mem8[rsp + 7] == 1 goto bb2 else bb2", back),
            // The caller gets something else, or what the caller had is used after all.
            ("rax = 1 goto bb2", "rbx = mem64[rsp + 8]"),
            ("rax = 1 goto bb2", "rbx = mem64[rsp] rbx = rbx + 1"),
            ("rax = 1 goto bb2", "rbx = mem64[rsp] rax = rbx"),
            ("rax = 1 goto bb2", "rax = 1"),
            ("rbx = mem64[rsp] goto bb2", back),
            ("if rax == 0 goto bb2 else bb3 bb3: rbx = mem64[rsp] goto bb2", "rax = 1"),
            // Nobody knows where rsp is.
            ("rsp = rsp & -16 goto bb2", back),
            ("if rax == 0 goto bb2 else bb3 bb3: rsp = rsp + 8 goto bb2", back),
        ] {
            assert_eq!(kept(middle, end), [], "{middle}, {end}");
        }
        // A register that is not used needs no other name, and may be left as it is on one of the ways.
        let mut a = f(
            "windows",
            "bb0: mem128[rsp - 0x18] = xmm6 mem64[rsp - 0x20] = rsi rsp = rsp - 0x40 if rcx == 0 goto bb1 else bb2
             bb1: xmm6 = mem128[rsp + 0x28] rsp = rsp + 0x48 ret mem64[rsp - 8]
             bb2: rsp = rsp + 0x48 ret mem64[rsp - 8]",
        );
        assert_eq!(forget_saved(&mut a), []);
        assert!(!a.to_string().contains("xmm6") && !a.to_string().contains("rsi"), "{a}");
        // One that is read before the function has set it is the caller's.
        let mut a = f(
            "sysv",
            "bb0: mem64[rsp - 8] = rbx rax = rbx rbx = 5 rbx = mem64[rsp - 8] rsp = rsp + 8 ret mem64[rsp - 8]",
        );
        let before = a.to_string();
        assert_eq!((forget_saved(&mut a), a.to_string()), (vec![], before));
    }

    #[test]
    fn rsp_from_another_register() {
        let text = |body: &str| {
            let mut f = f("sysv", body);
            step_back(&mut f);
            f.to_string()
        };
        // enter, a call, leave.
        let a = "bb0: mem64[rsp - 8] = rbp rsp = rsp - 8 rbp = rsp rsp = rsp - 0x20 call 0x2000 then bb1
                 bb1: if rdi == 0 goto bb2 else bb1
                 bb2: rsp = rbp rbp = mem64[rsp] rsp = rsp + 0x10 ret mem64[rsp - 8]";
        assert!(text(a).contains("rsp = rsp + 0x20\n"), "{}", text(a));
        for other in [
            // A callee may change rcx, one way gives rbp another value, and rsp is not known where they meet.
            a.replace("rbp", "rcx"),
            a.replace("bb1: if", "bb1: rbp = rbp + 8 if"),
            a.replace("bb1: if", "bb1: rsp = rsp - 8 if"),
        ] {
            assert!(!text(&other).contains("rsp = rsp + 0x20\n"), "{other}");
        }
    }

    #[test]
    fn a_register_that_stays_where_it_is() {
        let text = |body: &str| {
            let mut f = f("sysv", body);
            forget_saved(&mut f);
            follow_frame(&mut f);
            let text = f.to_string();
            text.lines().map(str::trim).filter(|l| l.contains('=')).collect::<Vec<_>>().join("; ")
        };
        // push rbp; mov rbp, rsp; sub rsp, 0x20 and what follows in another block.
        assert_eq!(
            text(
                "bb0: mem64[rsp - 8] = rbp rsp = rsp - 8 rbp = rsp rsp = rsp - 0x20 mem64[rbp - 8] = rdi goto bb1
                 bb1: rax = mem64[rbp - 8] rsp = rsp + 0x20 rbp = mem64[rsp] rsp = rsp + 0x10 ret mem64[rsp - 8]"
            ),
            "rsp = rsp - 8; rsp = rsp - 0x20; mem64[rsp + 0x20 - 8] = rdi; rax = mem64[rsp + 0x20 - 8]; rsp = rsp + 0x20; \
             rsp = rsp + 0x10"
        );
        // Set again, or read before that.
        for other in [
            "bb0: t0:64 = rsp - 8; rax = t0:64; t0:64 = rdi; rax = rax + t0:64; rsp = rsp + 8; ret mem64[rsp - 8]",
            "bb0: rax = t0:64; t0:64 = rsp - 8; mem64[t0:64] = rax; rsp = rsp + 8; ret mem64[rsp - 8]",
            "bb0: t0:64 = rsp - 8; goto bb0",
        ] {
            assert!(text(&other.replace(';', "")).contains("t0:64 = rsp - 8"), "{other}");
        }
    }

    #[test]
    fn the_way_back() {
        let end = |body: &str| {
            let mut f = f("sysv", body);
            forget_return(&mut f);
            let text = f.to_string();
            text.lines().map(str::trim).filter(|l| l.contains("mem64")).collect::<Vec<_>>().join("; ")
        };
        // As it is lifted, and with a jump to another function.
        assert_eq!(end("bb0: t0:64 = mem64[rsp] rsp = rsp + 8 ret t0:64"), "ret mem64[rsp - 8]");
        assert_eq!(
            end("bb0: t0:64 = mem64[rsp] rsp = rsp + 8 call 0x2000 then bb1 bb1: ret t0:64"),
            "ret mem64[rsp - 8]"
        );
        for other in [
            // From somewhere else, or read for more than to go there.
            "bb0: t0:64 = mem64[rdi]; rsp = rsp + 8; ret t0:64",
            "bb0: t0:64 = mem64[rsp + 8]; rsp = rsp + 8; ret t0:64",
            "bb0: t0:64 = mem64[rsp]; rax = t0:64; rsp = rsp + 8; ret t0:64",
            "bb0: t0:64 = mem64[rsp]; t0:64 = t0:64 + 1; rsp = rsp + 8; ret t0:64",
        ] {
            let text = end(&other.replace(';', ""));
            assert!(text.starts_with("t0:64 = mem64["), "{other}: {text}");
        }
    }

    #[test]
    fn one_array() {
        let named = |abi: &str, body: &str| name_frame(&f(abi, body)).map(|n| (n.f.to_string(), n.size));
        let (text, size) = named(
            "sysv",
            "bb0: rsp = rsp - 0x20 mem32[rsp + 4] = 1 rdi = rsp + 8 rax = zx64(mem8[rsp + rsi]) rsp = rsp + 0x28 ret mem64[rsp - 8]",
        )
        .unwrap();
        assert_eq!(size, Some(0x20));
        for want in ["+ 4] = 1", "+ 8\n", "ret mem64[rsp]"] {
            assert!(text.contains(want), "{text}");
        }
        assert!(!text.contains("rsp +") && !text.contains("rsp ="), "{text}");
        // What the caller put on the stack is told from where rsp is at the entry.
        let (text, size) = named(
            "windows",
            "bb0: rsp = rsp - 0x28 rax = mem64[rsp + 0x50] mem32[rsp + 0x20] = 7 rsp = rsp + 0x30 ret mem64[rsp - 8]",
        )
        .unwrap();
        assert_eq!(size, Some(0x28));
        assert!(text.contains("rax = mem64[rsp + 0x28]") && text.contains("+ 0x20] = 7"), "{text}");
        let (text, size) = named("windows", "bb0: rax = mem64[rsp + 0x28] rsp = rsp + 8 ret mem64[rsp - 8]").unwrap();
        assert_eq!(size, None);
        assert!(text.contains("rax = mem64[rsp + 0x28]"), "{text}");
        for other in [
            // Not at all, over the return address, a stack that ends somewhere, and an address that is no sum.
            "bb0: rax = 1 rsp = rsp + 8 ret mem64[rsp - 8]",
            "bb0: mem64[rsp - 4] = 1 rsp = rsp + 8 ret mem64[rsp - 8]",
            "bb0: rsp = rsp - rdi mem64[rsp] = 1 rsp = rsp + 8 ret mem64[rsp - 8]",
            "bb0: rax = 1 - rsp rsp = rsp + 8 ret mem64[rsp - 8]",
        ] {
            assert_eq!(named("sysv", other), None, "{other}");
        }
    }
}
