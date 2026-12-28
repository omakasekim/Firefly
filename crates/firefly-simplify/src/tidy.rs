//! The shape of a function without looking at values: blocks that only go on, blocks that belong together,
//! the order of blocks and the numbers of temporaries.

use std::collections::{HashMap, HashSet};

use firefly_ir::{BinOp, Expr, Function, Loc, Stmt, Term, Width};

use crate::graph::{Graph, Leaf, Node, V};
use crate::ssa::order;

fn retarget(t: &mut Term, to: impl Fn(usize) -> usize) {
    match t {
        Term::Goto(a) | Term::Call(_, a) => *a = to(*a),
        Term::If(_, a, b) => (*a, *b) = (to(*a), to(*b)),
        Term::Switch(_, cases, other) => {
            cases.iter_mut().for_each(|c| c.1 = to(c.1));
            *other = to(*other);
        }
        Term::Ret(_) | Term::Trap(_) => {}
    }
}

fn next(f: &Function, b: usize) -> Vec<usize> {
    f.blocks[b].term.iter().flat_map(Term::targets).collect()
}

/// Gives a function whose entry is a jump target an entry of its own.
pub fn own_entry(f: &mut Function) {
    if (0..f.blocks.len()).any(|b| next(f, b).contains(&0)) {
        for b in &mut f.blocks {
            if let Some(t) = &mut b.term {
                retarget(t, |x| x + 1);
            }
        }
        let first = firefly_ir::Block { addr: None, stmts: Vec::new(), term: Some(Term::Goto(1)) };
        f.blocks.insert(0, first);
    }
}

pub fn tidy(f: &mut Function) {
    skip_empty(f);
    join(f);
    loops_end(f);
    leave(f);
    coalesce(f);
    skip_empty(f);
    join(f);
    arrange(f);
    number(f, &[]);
}

/// Jumps to a block that only jumps go to where it leads.
pub fn skip_empty(f: &mut Function) {
    let to: Vec<usize> = (0..f.blocks.len())
        .map(|start| {
            let mut b = start;
            // A circle of empty blocks is an endless loop, and stays one.
            for _ in 0..f.blocks.len() {
                match &f.blocks[b].term {
                    Some(Term::Goto(t)) if f.blocks[b].stmts.is_empty() && *t != b => b = *t,
                    _ => return b,
                }
            }
            start
        })
        .collect();
    for b in &mut f.blocks {
        if let Some(t) = &mut b.term {
            retarget(t, |x| to[x]);
            match t {
                Term::If(_, a, b) if a == b => *t = Term::Goto(*a),
                Term::Switch(_, cases, other) if cases.iter().all(|c| c.1 == *other) => *t = Term::Goto(*other),
                _ => {}
            }
        }
    }
}

pub fn entries(f: &Function) -> Vec<usize> {
    let mut n = vec![0; f.blocks.len()];
    n[0] = 1;
    for b in order(f.blocks.len(), |b| next(f, b)) {
        next(f, b).into_iter().for_each(|t| n[t] += 1);
    }
    n
}

/// A block with one way in belongs to the block it is reached from, if that only goes there. The others keep their numbers,
/// and nothing leads any more to what is left of this one.
pub fn join(f: &mut Function) {
    let entries = entries(f);
    for b in order(f.blocks.len(), |b| next(f, b)) {
        while let Some(Term::Goto(t)) = f.blocks[b].term {
            if t == b || entries[t] != 1 {
                break;
            }
            let mut from = std::mem::take(&mut f.blocks[t]);
            f.blocks[t].term = Some(Term::Trap(0));
            f.blocks[b].stmts.append(&mut from.stmts);
            f.blocks[b].term = from.term;
        }
    }
}

/// Puts the assignments on the way back of a loop before its test, if the test and what follows the loop can be told
/// from the new values and get no longer by it: `t = t + 1; if t < n goto loop`. Nothing is read from memory that the
/// test did not read already: it may be there to keep the loop from an address that is not valid.
fn loops_end(f: &mut Function) {
    let entries = entries(f);
    let live = live_temporaries(f);
    let loops = loops(f);
    for b in 0..f.blocks.len() {
        let Some(Term::If(c, x, y)) = f.blocks[b].term.clone() else { continue };
        for (way, other) in [(x, y), (y, x)] {
            let block = &f.blocks[way];
            let Some(Term::Goto(head)) = block.term else { continue };
            let back = loops.get(b).is_some_and(|l| l.contains(&head));
            if !back || entries[way] != 1 || way == other || way == b || block.stmts.len() > 12 {
                continue;
            }
            let Some(new) = after(&block.stmts, &c) else { continue };
            let old = |l: &Loc| new.iter().any(|n| n.0 == *l);
            let mut read = vec![&c];
            if live[other].iter().any(old) {
                let out = &f.blocks[other];
                let kept = |s: &Stmt| !matches!(s, Stmt::Set(l, _) | Stmt::Havoc(l) if old(l));
                let ends = !next(f, other).iter().any(|t| live[*t].iter().any(old));
                // Behind a store a load may give something else than before it.
                let still =
                    !new.iter().any(|n| loads(&n.1)) || !out.stmts.iter().any(|s| matches!(s, Stmt::Store { .. }));
                let whole = ends && still && out.stmts.iter().all(kept);
                if entries[other] != 1 || loops[other].contains(&head) || !whole {
                    continue;
                }
                read.extend(out.stmts.iter().flat_map(read_by).chain(out.term.as_ref().and_then(read_at_end)));
            }
            // What the test gets shorter by, the rest may get longer by.
            let Some(told) = shorter(&read, &new) else { continue };
            let mut told = told.into_iter();
            let Some(test) = told.next() else { continue };
            if nodes(&test) > nodes(&c) || matches!(test, Expr::Const(..)) {
                continue;
            }
            let stmts = std::mem::take(&mut f.blocks[way].stmts);
            f.blocks[b].stmts.extend(stmts);
            f.blocks[b].term = Some(Term::If(test, x, y));
            // Nothing is left of this if the other way reads none of the old values.
            let out = &mut f.blocks[other];
            let places = out.stmts.iter_mut().flat_map(read_by_mut);
            let places = places.chain(out.term.as_mut().and_then(read_at_end_mut));
            told.zip(places).for_each(|(new, e)| *e = new);
            break;
        }
    }
}

/// What the temporaries hold after these assignments, in the values before them. `None`: something else is among them, or a
/// load that the test does not do.
fn after(stmts: &[Stmt], test: &Expr) -> Option<Vec<(Loc, Expr)>> {
    let mut out: Vec<(Loc, Expr)> = Vec::new();
    for s in stmts {
        let Stmt::Set(l @ Loc::Tmp(..), e) = s else { return None };
        let e = with(e, &out);
        let mut fine = nodes(&e) < 200;
        e.visit(&mut |e| fine &= !matches!(e, Expr::Load(..)) || contains(test, e));
        if !fine {
            return None;
        }
        out.retain(|o| o.0 != *l);
        out.push((*l, e));
    }
    (!out.is_empty()).then_some(out)
}

/// The same expressions on the new values, if they are not longer than before.
fn shorter(old: &[&Expr], new: &[(Loc, Expr)]) -> Option<Vec<Expr>> {
    let mut out = Vec::new();
    for e in old {
        out.push(if reads_any(e, new) { polished(&on_new(e, new)?)? } else { (*e).clone() });
    }
    let before: usize = old.iter().map(|e| nodes(e)).sum();
    (out.iter().map(nodes).sum::<usize>() <= before).then_some(out)
}

/// Once through the rules for single values.
fn polished(e: &Expr) -> Option<Expr> {
    fn leaf(g: &Graph, v: V) -> Result<Expr, V> {
        match g.node(v) {
            Node::Leaf(Leaf::Entry(l)) => Ok(Expr::Loc(l)),
            Node::Load(n, a, _) => Ok(Expr::load(n, g.write(a, &mut leaf)?)),
            _ => Err(v),
        }
    }
    let mut g = Graph::default();
    let v = g.read(e, &mut |g, l| g.leaf(Leaf::Entry(l), l.width()), &mut |g, n, a| {
        let memory = g.mem_entry();
        g.load(n, a, memory)
    });
    g.write(v, &mut leaf).ok()
}

pub fn nodes(e: &Expr) -> usize {
    let mut n = 0;
    e.visit(&mut |_| n += 1);
    n
}

fn contains(e: &Expr, part: &Expr) -> bool {
    let mut yes = false;
    e.visit(&mut |e| yes |= e == part);
    yes
}

/// What a loop sets in every round and only what follows the loop reads is set on the way out.
fn leave(f: &mut Function) {
    let loops = loops(f);
    let live = live_temporaries(f);
    for b in 0..loops.len() {
        let Some(Term::If(c, x, y)) = f.blocks[b].term.clone() else { continue };
        for (out, other) in [(x, y), (y, x)] {
            // Not the same when a loop is left for the head of another one: that is outside too.
            if out == other || out >= loops.len() || loops[b].is_subset(&loops[out]) {
                continue;
            }
            let mut stay: Vec<Stmt> = Vec::new();
            let mut go: Vec<Stmt> = Vec::new();
            for s in std::mem::take(&mut f.blocks[b].stmts).into_iter().rev() {
                let free = match &s {
                    Stmt::Set(l @ Loc::Tmp(..), e) => {
                        !live[other].contains(l)
                            && !reads(&c, *l)
                            && stay.iter().all(|t| {
                                let clash = match t {
                                    Stmt::Set(m, _) | Stmt::Havoc(m) => m == l || reads(e, *m),
                                    Stmt::Store { .. } => loads(e),
                                };
                                !clash && read_by(t).iter().all(|r| !reads(r, *l))
                            })
                    }
                    _ => false,
                };
                if free { go.push(s) } else { stay.push(s) }
            }
            stay.reverse();
            go.reverse();
            f.blocks[b].stmts = stay;
            if go.is_empty() {
                continue;
            }
            let new = f.blocks.len();
            f.blocks.push(firefly_ir::Block { addr: None, stmts: go, term: Some(Term::Goto(out)) });
            if let Some(Term::If(_, p, q)) = &mut f.blocks[b].term {
                *(if *p == out { p } else { q }) = new;
            }
        }
    }
}

/// Two temporaries of which one is copied to the other become one, if they never hold different values that are
/// both still needed.
fn coalesce(f: &mut Function) {
    let live = live_temporaries(f);
    // More than this is no function that anybody reads.
    if live.iter().map(HashSet::len).sum::<usize>() > 200_000 {
        return;
    }
    let mut apart: HashMap<Loc, HashSet<Loc>> = HashMap::new();
    let mut copies: Vec<(Loc, Loc)> = Vec::new();
    for b in &f.blocks {
        let mut now: HashSet<Loc> = b.term.iter().flat_map(Term::targets).flat_map(|t| live[t].clone()).collect();
        let add = |e: &Expr, now: &mut HashSet<Loc>| {
            e.visit(&mut |e| {
                if let Expr::Loc(l @ Loc::Tmp(..)) = e {
                    now.insert(*l);
                }
            });
        };
        if let Some(e) = b.term.as_ref().and_then(read_at_end) {
            add(e, &mut now);
        }
        for s in b.stmts.iter().rev() {
            if let Stmt::Set(l @ Loc::Tmp(..), _) | Stmt::Havoc(l @ Loc::Tmp(..)) = s {
                let from = match s {
                    Stmt::Set(_, Expr::Loc(from @ Loc::Tmp(..))) => Some(*from),
                    _ => None,
                };
                copies.extend(from.map(|from| (*l, from)));
                now.remove(l);
                for other in now.iter().filter(|o| Some(**o) != from) {
                    apart.entry(*l).or_default().insert(*other);
                    apart.entry(*other).or_default().insert(*l);
                }
            }
            read_by(s).into_iter().for_each(|e| add(e, &mut now));
        }
    }
    // One that is read before it is set holds 0, and has to keep that to itself.
    let zero = live.first().cloned().unwrap_or_default();
    let mut to: HashMap<Loc, Loc> = HashMap::new();
    let find = |to: &HashMap<Loc, Loc>, mut l: Loc| {
        while let Some(n) = to.get(&l) {
            l = *n;
        }
        l
    };
    for (a, b) in copies {
        let (a, b) = (find(&to, a), find(&to, b));
        if a == b || zero.contains(&a) || zero.contains(&b) || apart.get(&a).is_some_and(|x| x.contains(&b)) {
            continue;
        }
        for n in apart.remove(&a).unwrap_or_default() {
            if let Some(x) = apart.get_mut(&n) {
                x.remove(&a);
                x.insert(b);
            }
            apart.entry(b).or_default().insert(n);
        }
        to.insert(a, b);
    }
    if to.is_empty() {
        return;
    }
    rename_all(f, &mut |l| find(&to, l));
    for b in &mut f.blocks {
        b.stmts.retain(|s| !matches!(s, Stmt::Set(l, Expr::Loc(m)) if l == m));
    }
}

fn loads(e: &Expr) -> bool {
    let mut yes = false;
    e.visit(&mut |e| yes |= matches!(e, Expr::Load(..)));
    yes
}

fn reads_any(e: &Expr, sets: &[(Loc, Expr)]) -> bool {
    let mut yes = false;
    e.visit(&mut |e| yes |= matches!(e, Expr::Loc(l) if sets.iter().any(|s| s.0 == *l)));
    yes
}

/// The expression with the values that were assigned read from where they are now. `None`: it needs an old one that
/// nothing leads back to.
fn on_new(e: &Expr, sets: &[(Loc, Expr)]) -> Option<Expr> {
    if let Some((l, _)) = sets.iter().find(|s| s.1 == *e && !matches!(e, Expr::Const(..))) {
        return Some(Expr::Loc(*l));
    }
    Some(match e {
        Expr::Loc(l) => match sets.iter().find(|s| s.0 == *l) {
            None => e.clone(),
            // l was l + 1: before that it was l - 1.
            Some((_, Expr::Bin(op, a, k))) if **a == *e && matches!(**k, Expr::Const(..)) => match op {
                BinOp::Add => Expr::bin(BinOp::Sub, e.clone(), (**k).clone()),
                BinOp::Sub => Expr::bin(BinOp::Add, e.clone(), (**k).clone()),
                BinOp::Xor => Expr::bin(BinOp::Xor, e.clone(), (**k).clone()),
                _ => return None,
            },
            Some(_) => return None,
        },
        _ => return over(e, &mut |e| on_new(e, sets)),
    })
}

/// The expression with these places replaced, all at once.
pub fn with(e: &Expr, by: &[(Loc, Expr)]) -> Expr {
    let new = match e {
        Expr::Loc(l) => by.iter().find(|b| b.0 == *l).map(|b| b.1.clone()),
        _ => over(e, &mut |e| Some(with(e, by))),
    };
    new.unwrap_or_else(|| e.clone())
}

/// The same operation on other operands: `f` says what takes the place of each.
pub fn over(e: &Expr, f: &mut dyn FnMut(&Expr) -> Option<Expr>) -> Option<Expr> {
    Some(match e {
        Expr::Const(..) | Expr::Loc(_) => e.clone(),
        Expr::Load(n, a) => Expr::load(*n, f(a)?),
        Expr::Un(op, a) => Expr::un(*op, f(a)?),
        Expr::Bin(op, a, b) => Expr::bin(*op, f(a)?, f(b)?),
        Expr::Cmp(op, a, b) => Expr::cmp(*op, f(a)?, f(b)?),
        Expr::Ite(c, a, b) => Expr::ite(f(c)?, f(a)?, f(b)?),
        Expr::Zext(w, a) => Expr::zext(*w, f(a)?),
        Expr::Sext(w, a) => Expr::sext(*w, f(a)?),
        Expr::Extract(hi, lo, a) => Expr::extract(*hi, *lo, f(a)?),
        Expr::Concat(a, b) => Expr::concat(f(a)?, f(b)?),
    })
}

/// The expressions a statement reads.
pub fn read_by(s: &Stmt) -> Vec<&Expr> {
    match s {
        Stmt::Set(_, e) => vec![e],
        Stmt::Store { addr, value, .. } => vec![addr, value],
        Stmt::Havoc(_) => vec![],
    }
}

pub fn read_at_end(t: &Term) -> Option<&Expr> {
    match t {
        Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e) => Some(e),
        Term::Goto(_) | Term::Trap(_) => None,
    }
}

fn read_by_mut(s: &mut Stmt) -> Vec<&mut Expr> {
    match s {
        Stmt::Set(_, e) => vec![e],
        Stmt::Store { addr, value, .. } => vec![addr, value],
        Stmt::Havoc(_) => vec![],
    }
}

fn read_at_end_mut(t: &mut Term) -> Option<&mut Expr> {
    match t {
        Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e) => Some(e),
        Term::Goto(_) | Term::Trap(_) => None,
    }
}

/// The temporaries whose value is still needed at the start of each block.
pub fn live_temporaries(f: &Function) -> Vec<HashSet<Loc>> {
    let mut live: Vec<HashSet<Loc>> = vec![HashSet::new(); f.blocks.len()];
    let mut order = order(f.blocks.len(), |b| next(f, b));
    order.reverse();
    let mut changed = true;
    while changed {
        changed = false;
        for &b in &order {
            let mut now: HashSet<Loc> = next(f, b).iter().flat_map(|t| live[*t].iter().copied()).collect();
            let add = |e: &Expr, now: &mut HashSet<Loc>| {
                e.visit(&mut |e| {
                    if let Expr::Loc(l @ Loc::Tmp(..)) = e {
                        now.insert(*l);
                    }
                });
            };
            if let Some(e) = f.blocks[b].term.as_ref().and_then(read_at_end) {
                add(e, &mut now);
            }
            for s in f.blocks[b].stmts.iter().rev() {
                if let Stmt::Set(l, _) | Stmt::Havoc(l) = s {
                    now.remove(l);
                }
                read_by(s).into_iter().for_each(|e| add(e, &mut now));
            }
            if now != live[b] {
                live[b] = now;
                changed = true;
            }
        }
    }
    live
}

/// Leaves out what is set and never read, and nothing else. `None`: there is no such thing.
pub fn sweep(f: &Function) -> Option<Function> {
    let mut g = sweep_for(f, &[Loc::Reg(0), Loc::Reg(2), Loc::Xmm(0)], &|_| None)?;
    number(&mut g, &[]);
    Some(g)
}

/// The same if a caller looks at these results, beside what the convention preserves, and the callee at the end of a block
/// only at those places that `taken` names, if it does. Temporaries keep their numbers.
pub fn sweep_for(f: &Function, results: &[Loc], taken: Taken) -> Option<Function> {
    let mut g = f.clone();
    let mut any = false;
    for (new, mut now) in g.blocks.iter_mut().zip(live_after(f, results, taken)) {
        let mut keep = vec![true; new.stmts.len()];
        backward(new, &mut now, &mut |n, needed| keep[n] = needed);
        any |= keep.contains(&false);
        let mut k = keep.into_iter();
        new.stmts.retain(|_| k.next() == Some(true));
    }
    any.then_some(g)
}

/// What the callee at the end of a block looks at.
pub type Taken<'a> = &'a dyn Fn(&firefly_ir::Block) -> Option<Vec<Loc>>;

/// Goes backward through a block, from what is read behind it to what is read before it. A statement that is not needed
/// reads nothing.
fn backward(b: &firefly_ir::Block, now: &mut HashSet<Loc>, keep: &mut dyn FnMut(usize, bool)) {
    let add = |e: &Expr, now: &mut HashSet<Loc>| {
        e.visit(&mut |e| {
            if let Expr::Loc(l) = e {
                now.insert(*l);
            }
        });
    };
    if let Some(e) = b.term.as_ref().and_then(read_at_end) {
        add(e, now);
    }
    for (n, s) in b.stmts.iter().enumerate().rev() {
        if let Stmt::Set(l, _) | Stmt::Havoc(l) = s {
            let needed = now.remove(l);
            keep(n, needed);
            if !needed {
                continue;
            }
        }
        read_by(s).into_iter().for_each(|e| add(e, now));
    }
}

/// For each block the places whose values somebody reads behind it: a caller only these results, beside what the convention
/// preserves, and the callee what `taken` names, or any register.
pub fn live_after(f: &Function, results: &[Loc], taken: Taken) -> Vec<HashSet<Loc>> {
    let changed_by_callee = |l: &Loc| match l {
        Loc::Reg(r) => !f.abi.preserved().contains(r) && *r != firefly_ir::RSP,
        Loc::Xmm(n) => f.abi == firefly_ir::Abi::SysV || !(6..16).contains(n),
        Loc::Flag(_) => true,
        Loc::Tmp(..) | Loc::Base(_) => false,
    };
    let volatile = |l: &Loc| !results.contains(l) && (changed_by_callee(l) || matches!(l, Loc::Tmp(..)));
    // Named by what is not needed: all of the machine counts unless it is known not to.
    let mut set: HashSet<Loc> = HashSet::new();
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        if let Stmt::Set(l, _) | Stmt::Havoc(l) = s {
            set.insert(*l);
        }
    }
    let after = |b: &firefly_ir::Block, live: &[HashSet<Loc>]| -> HashSet<Loc> {
        let mut now: HashSet<Loc> =
            b.term.iter().flat_map(Term::targets).flat_map(|t| live[t].iter().copied()).collect();
        match &b.term {
            Some(Term::Ret(_)) => now.extend(set.iter().filter(|l| !volatile(l))),
            Some(Term::Call(..)) => match taken(b) {
                Some(taken) => {
                    now.retain(|l| !changed_by_callee(l));
                    now.extend(taken);
                }
                // A callee may read any register, and what it leaves alone may be read after it.
                None => now.extend(set.iter().filter(|l| matches!(l, Loc::Reg(_) | Loc::Xmm(_)))),
            },
            _ => {}
        }
        now
    };
    let mut live: Vec<HashSet<Loc>> = vec![HashSet::new(); f.blocks.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for b in (0..f.blocks.len()).rev() {
            let mut now = after(&f.blocks[b], &live);
            backward(&f.blocks[b], &mut now, &mut |_, _| {});
            if now != live[b] {
                live[b] = now;
                changed = true;
            }
        }
    }
    f.blocks.iter().map(|b| after(b, &live)).collect()
}

/// For each block the first blocks of the loops it lies in. A graph with so many loops inside of loops that this would
/// take gigabytes is no work of a compiler: there it says of none.
pub fn loops(f: &Function) -> Vec<HashSet<usize>> {
    let n = f.blocks.len();
    let order = order(n, |b| next(f, b));
    let mut rank = vec![usize::MAX; n];
    order.iter().enumerate().for_each(|(i, b)| rank[*b] = i);
    let mut preds = vec![Vec::new(); n];
    for b in &order {
        next(f, *b).into_iter().for_each(|t| preds[t].push(*b));
    }
    let mut out = vec![HashSet::new(); n];
    let mut count = 0;
    for head in &order {
        if count > 2_000_000 {
            return vec![HashSet::new(); n];
        }
        let mut work: Vec<usize> = preds[*head].iter().copied().filter(|p| rank[*p] >= rank[*head]).collect();
        if !work.is_empty() {
            out[*head].insert(*head);
        }
        while let Some(b) = work.pop() {
            // Blocks before the head are on another way into the loop.
            if rank[b] > rank[*head] && out[b].insert(*head) {
                count += 1;
                work.extend(&preds[b]);
            }
        }
    }
    out
}

/// Puts the blocks in an order that follows the control flow, loops in one piece, and drops those that are not
/// reached.
pub fn arrange(f: &mut Function) {
    let loops = loops(f);
    let order = order(f.blocks.len(), |b| {
        let mut t = next(f, b);
        t.sort_by_key(|t| std::cmp::Reverse(loops[*t].intersection(&loops[b]).count()));
        t
    });
    let mut to = vec![0; f.blocks.len()];
    order.iter().enumerate().for_each(|(i, b)| to[*b] = i);
    let mut old: Vec<_> = std::mem::take(&mut f.blocks);
    for b in order {
        let mut b = std::mem::take(&mut old[b]);
        if let Some(t) = &mut b.term {
            retarget(t, |x| to[x]);
        }
        f.blocks.push(b);
    }
}

/// Temporaries that are read only in the block that sets them get the same names in every block. What is remembered of all
/// variables for each block depends on the largest block then, and not on all of them together.
pub fn share_names(f: &mut Function) {
    let live: HashSet<Loc> = live_temporaries(f).into_iter().flatten().collect();
    let first = live.iter().filter_map(|l| if let Loc::Tmp(n, _) = l { Some(*n) } else { None }).max();
    let first = first.map_or(0, |n| n.saturating_add(1));
    if first > u32::MAX / 2 {
        return;
    }
    let mut shared: HashMap<(Width, usize), Loc> = HashMap::new();
    for b in &mut f.blocks {
        let mut own: HashMap<Loc, Loc> = HashMap::new();
        let mut count: HashMap<Width, usize> = HashMap::new();
        rename_block(b, &mut |l| match l {
            Loc::Tmp(_, w) if !live.contains(&l) => *own.entry(l).or_insert_with(|| {
                let k = count.entry(w).or_default();
                *k += 1;
                let next = first + shared.len() as u32;
                *shared.entry((w, *k)).or_insert(Loc::Tmp(next, w))
            }),
            l => l,
        });
    }
}

/// Numbers the temporaries in the order in which they appear, but for some, and says which one has become which.
pub fn number(f: &mut Function, but: &[Loc]) -> HashMap<Loc, Loc> {
    let mut to: HashMap<Loc, Loc> = HashMap::new();
    let mut name = |l: Loc| match l {
        Loc::Tmp(_, w) if !but.contains(&l) => {
            let n = to.len() as u32;
            *to.entry(l).or_insert(Loc::Tmp(n, w))
        }
        l => l,
    };
    rename_all(f, &mut name);
    to
}

fn rename_all(f: &mut Function, name: &mut impl FnMut(Loc) -> Loc) {
    f.blocks.iter_mut().for_each(|b| rename_block(b, name));
}

fn rename_block(b: &mut firefly_ir::Block, name: &mut impl FnMut(Loc) -> Loc) {
    for s in &mut b.stmts {
        match s {
            Stmt::Set(l, e) => {
                *e = rename(e, name);
                *l = name(*l);
            }
            Stmt::Store { addr, value, .. } => {
                *addr = rename(addr, name);
                *value = rename(value, name);
            }
            Stmt::Havoc(l) => *l = name(*l),
        }
    }
    if let Some(Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e)) = &mut b.term {
        *e = rename(e, name);
    }
}

fn rename(e: &Expr, name: &mut impl FnMut(Loc) -> Loc) -> Expr {
    match e {
        Expr::Loc(l) => Expr::Loc(name(*l)),
        _ => over(e, &mut |e| Some(rename(e, name))).unwrap_or_else(|| e.clone()),
    }
}

/// Whether the expression reads the location.
pub fn reads(e: &Expr, l: Loc) -> bool {
    let mut yes = false;
    e.visit(&mut |e| yes |= *e == Expr::Loc(l));
    yes
}
