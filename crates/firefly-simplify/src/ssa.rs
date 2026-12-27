//! What a function computes: every variable's value at every point as a node of the [`Graph`].
//!
//! Blocks are run on symbolic values until nothing changes, beginning with the hope that every join is of
//! equal values and that every branch goes one way. So constants, copies and equal values are found also where
//! they go around a loop, and code that is never reached plays no part.

use std::collections::{BTreeMap, HashMap, HashSet};

use firefly_ir::{Expr, Function, Loc, RSP, Stmt, Term};

use crate::frame::{Frame, clobber, home};
use crate::graph::{Graph, Leaf, Node, V};
use crate::narrow::Widths;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Var {
    Loc(Loc),
    /// A part of the frame, by its number.
    Part(usize),
    Memory,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    Store {
        bytes: u8,
        addr: V,
        value: V,
    },
    /// The value is made up here.
    Havoc(V),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    Goto(usize),
    If(V, usize, usize),
    Switch(V, Vec<(u64, usize)>, usize),
    /// Target, block after it.
    Call(V, usize),
    Ret(V),
    Trap(u8),
}

impl End {
    pub fn targets(&self) -> Vec<usize> {
        match self {
            End::Goto(a) | End::Call(_, a) => vec![*a],
            End::If(_, a, b) => vec![*a, *b],
            End::Switch(_, cases, other) => cases.iter().map(|c| c.1).chain([*other]).collect(),
            End::Ret(_) | End::Trap(_) => vec![],
        }
    }
}

pub struct Block {
    /// Memory at the start, and after each effect.
    pub memory: Vec<V>,
    pub effects: Vec<Effect>,
    pub end: End,
    /// Values of the variables where the block begins.
    pub start: Vec<V>,
    /// The same where it ends (before a call).
    pub out: Vec<V>,
    /// The same at the start of the next block.
    pub after: Vec<V>,
    /// The joins at the start, as variable and value.
    pub joins: Vec<(usize, V)>,
    /// What is read from memory here.
    pub reads: Vec<V>,
}

pub struct Ssa {
    pub index: HashMap<Var, usize>,
    /// `None` for a block that is never reached.
    pub blocks: Vec<Option<Block>>,
}

struct Run<'a> {
    f: &'a Function,
    g: &'a mut Graph,
    frame: &'a Frame,
    /// Stores to the frame at and above the `rsp` of a call are kept: the callee may take them as arguments.
    keep: Option<i64>,
    vars: Vec<Var>,
    index: HashMap<Var, usize>,
    parts: BTreeMap<i64, usize>,
    widths: &'a Widths,
    /// What the block that is run now has read.
    reads: Vec<V>,
}

/// Facts: conditions whose value is known in a block.
type Facts = BTreeMap<V, bool>;

impl Ssa {
    /// The blocks that lead to each block.
    pub fn preds(&self) -> Vec<Vec<usize>> {
        let mut out = vec![Vec::new(); self.blocks.len()];
        for (n, b) in self.blocks.iter().enumerate() {
            for t in b.iter().flat_map(|b| b.end.targets()) {
                if !out[t].contains(&n) {
                    out[t].push(n);
                }
            }
        }
        out
    }
}

/// What is remembered for all blocks together is not more than this many values.
const VALUES: usize = 20_000_000;

/// `f` must not go back to block 0. The joins in `widths` are cut to so many bits. `None`: it did not settle, or is too
/// large.
pub fn build(f: &Function, g: &mut Graph, frame: &Frame, keep_arguments: bool, widths: &Widths) -> Option<Ssa> {
    let mut vars: Vec<Var> = (0..16).map(|r| Var::Loc(Loc::Reg(r))).collect();
    vars.extend(firefly_ir::Flag::ALL.map(|x| Var::Loc(Loc::Flag(x))));
    vars.extend((0..16).map(|x| Var::Loc(Loc::Xmm(x))));
    vars.extend(firefly_ir::Seg::ALL.map(|x| Var::Loc(Loc::Base(x))));
    vars.push(Var::Memory);
    let mut index: HashMap<Var, usize> = vars.iter().enumerate().map(|(i, v)| (*v, i)).collect();
    let mut need = |l: Loc| {
        index.entry(Var::Loc(l)).or_insert_with(|| {
            vars.push(Var::Loc(l));
            vars.len() - 1
        });
    };
    let each = |e: &Expr, need: &mut dyn FnMut(Loc)| {
        e.visit(&mut |e| {
            if let Expr::Loc(l) = e {
                need(*l);
            }
        });
    };
    for b in &f.blocks {
        for s in &b.stmts {
            match s {
                Stmt::Set(l, e) => {
                    need(*l);
                    each(e, &mut need);
                }
                Stmt::Havoc(l) => need(*l),
                Stmt::Store { addr, value, .. } => {
                    each(addr, &mut need);
                    each(value, &mut need);
                }
            }
        }
        if let Some(Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e)) = &b.term {
            each(e, &mut need);
        }
    }
    let mut parts = BTreeMap::new();
    for (i, (o, _)) in frame.parts.iter().enumerate() {
        parts.insert(*o, i);
        index.insert(Var::Part(i), vars.len());
        vars.push(Var::Part(i));
    }
    if vars.len().saturating_mul(f.blocks.len()) > VALUES {
        return None;
    }
    g.private_frame = frame.private;
    g.home = home(f.abi, 0).map_or(0, |h| h.1);
    let keep = if keep_arguments { frame.lowest_call } else { None };
    let mut run = Run { f, g, frame, keep, vars, index, parts, widths, reads: Vec::new() };
    let blocks = run.fixpoint()?;
    Some(Ssa { index: run.index, blocks })
}

/// The order in which every block comes after those that lead to it, but for loops.
pub fn order(n: usize, next: impl Fn(usize) -> Vec<usize>) -> Vec<usize> {
    let mut seen = vec![false; n];
    let mut out = Vec::new();
    let mut stack = vec![(0, next(0))];
    seen[0] = true;
    while let Some((b, left)) = stack.last_mut() {
        match left.pop() {
            Some(t) if !seen[t] => {
                seen[t] = true;
                stack.push((t, next(t)));
            }
            Some(_) => {}
            None => {
                out.push(*b);
                stack.pop();
            }
        }
    }
    out.reverse();
    out
}

/// The parts of the frame that an access is made of, from the lowest.
fn parts_of(g: &Graph, parts: &BTreeMap<i64, usize>, addr: V, bytes: u8) -> Option<Vec<usize>> {
    let (base, o) = g.offset(addr);
    if !g.is_frame(base) {
        return None;
    }
    let o = o as i64;
    parts.get(&o)?;
    Some(parts.range(o..o.checked_add(bytes.into())?).map(|(_, i)| *i).collect())
}

impl Run<'_> {
    fn width(&self, var: usize) -> u8 {
        match self.vars[var] {
            Var::Loc(l) => l.width(),
            Var::Part(i) => self.frame.parts[i].1 * 8,
            Var::Memory => 0,
        }
    }

    fn entry_state(&mut self) -> Vec<V> {
        let memory = self.g.mem_entry();
        (0..self.vars.len())
            .map(|i| match self.vars[i] {
                // The interpreter gives 0 for a temporary that was never set.
                Var::Loc(Loc::Tmp(_, w)) => self.g.int(w, 0),
                Var::Loc(l) => self.g.leaf(Leaf::Entry(l), l.width()),
                Var::Memory => memory,
                Var::Part(p) => self.in_memory(p, memory),
            })
            .collect()
    }

    /// What a state of the memory has in a part of the frame. Sizes that no load has are put together.
    fn in_memory(&mut self, part: usize, memory: V) -> V {
        let sp = self.g.leaf(Leaf::Entry(Loc::Reg(RSP)), 64);
        let (mut o, mut left) = self.frame.parts[part];
        let mut v: Option<V> = None;
        while left > 0 {
            let n = 1 << left.min(16).ilog2();
            let at = self.g.add_const(sp, o as u128);
            let piece = self.g.load(n, at, memory);
            v = Some(v.map_or(piece, |low| self.g.concat(piece, low)));
            o += i64::from(n);
            left -= n;
        }
        v.unwrap_or(memory)
    }

    fn eval(&mut self, e: &Expr, s: &[V]) -> V {
        let (index, parts, reads) = (&self.index, &self.parts, &mut self.reads);
        let mut load = |g: &mut Graph, bytes: u8, addr: V| {
            if let Some(own) = parts_of(g, parts, addr, bytes) {
                let values = own.iter().map(|p| s[index[&Var::Part(*p)]]);
                if let Some(v) = values.reduce(|low, x| g.concat(x, low)) {
                    return v;
                }
            }
            let v = g.load(bytes, addr, s[index[&Var::Memory]]);
            if let Node::Load(..) = g.node(v) {
                reads.push(v);
            }
            v
        };
        self.g.read(e, &mut |_, l| s[index[&Var::Loc(l)]], &mut load)
    }

    /// Runs a block on the values at its start.
    fn block(&mut self, i: usize, start: Vec<V>, facts: &Facts) -> Block {
        let f = self.f;
        let mut s = start.clone();
        self.reads.clear();
        let mem = self.index[&Var::Memory];
        let mut memory = vec![s[mem]];
        let mut effects = Vec::new();
        for (n, stmt) in f.blocks[i].stmts.iter().enumerate() {
            match stmt {
                Stmt::Set(l, e) => s[self.index[&Var::Loc(*l)]] = self.eval(e, &s),
                Stmt::Havoc(l) => {
                    let v = self.g.leaf(Leaf::Havoc(i as u32, n as u32), l.width());
                    s[self.index[&Var::Loc(*l)]] = v;
                    effects.push(Effect::Havoc(v));
                    memory.push(s[mem]);
                }
                Stmt::Store { bytes, addr, value } => {
                    let (addr, value) = (self.eval(addr, &s), self.eval(value, &s));
                    if let Some(parts) = parts_of(self.g, &self.parts, addr, *bytes) {
                        let mut lo = 0;
                        for p in parts {
                            let w = self.frame.parts[p].1 * 8;
                            s[self.index[&Var::Part(p)]] = self.g.extract(lo + w - 1, lo, value);
                            lo += w;
                        }
                        let below = |low: i64| (self.g.offset(addr).1 as i64).saturating_add((*bytes).into()) <= low;
                        if self.keep.is_none_or(below) {
                            continue;
                        }
                    }
                    let new = self.g.store(*bytes, s[mem], addr, value);
                    if new != s[mem] {
                        s[mem] = new;
                        effects.push(Effect::Store { bytes: *bytes, addr, value });
                        memory.push(new);
                    }
                }
            }
        }
        let mut after = None;
        let end = match &f.blocks[i].term {
            Some(Term::Goto(t)) => End::Goto(*t),
            Some(Term::If(c, a, b)) => {
                let c = self.eval(c, &s);
                match self.decided(c, facts) {
                    Some(true) => End::Goto(*a),
                    Some(false) => End::Goto(*b),
                    None if a == b => End::Goto(*a),
                    None => End::If(c, *a, *b),
                }
            }
            Some(Term::Switch(e, cases, other)) => {
                let e = self.eval(e, &s);
                let mut known = HashSet::new();
                let cases: Vec<_> = cases.iter().copied().filter(|c| known.insert(c.0) && c.1 != *other).collect();
                match self.g.as_const(e) {
                    Some(v) => End::Goto(cases.iter().find(|c| u128::from(c.0) == v).map_or(*other, |c| c.1)),
                    None if cases.is_empty() => End::Goto(*other),
                    None => End::Switch(e, cases, *other),
                }
            }
            Some(Term::Call(e, t)) => {
                let e = self.eval(e, &s);
                let mut next = s.clone();
                clobber(f.abi, |l| next[self.index[&Var::Loc(l)]] = self.g.leaf(Leaf::After(i as u32, l), l.width()));
                let rsp = s[self.index[&Var::Loc(Loc::Reg(RSP))]];
                next[mem] = self.g.mem_call(i as u32, s[mem], rsp);
                if let Some((from, to)) = home(f.abi, self.g.offset(rsp).1 as i64) {
                    for p in 0..self.frame.parts.len() {
                        let (o, n) = self.frame.parts[p];
                        if o < to && o.saturating_add(n.into()) > from {
                            next[self.index[&Var::Part(p)]] = self.in_memory(p, next[mem]);
                        }
                    }
                }
                after = Some(next);
                End::Call(e, *t)
            }
            Some(Term::Ret(e)) => End::Ret(self.eval(e, &s)),
            Some(Term::Trap(n)) => End::Trap(*n),
            None => End::Trap(0),
        };
        let after = after.unwrap_or_else(|| s.clone());
        let reads = std::mem::take(&mut self.reads);
        Block { memory, effects, end, start, out: s, after, joins: Vec::new(), reads }
    }

    fn decided(&mut self, c: V, facts: &Facts) -> Option<bool> {
        if let Some(c) = self.g.as_const(c) {
            return Some(c == 1);
        }
        if facts.is_empty() {
            return None;
        }
        let not = self.g.not(c);
        facts.get(&c).copied().or_else(|| facts.get(&not).map(|b| !b))
    }

    fn fixpoint(&mut self) -> Option<Vec<Option<Block>>> {
        let n = self.f.blocks.len();
        let all = self.vars.len();
        let next = |b: usize| self.f.blocks[b].term.iter().flat_map(Term::targets).collect::<Vec<_>>();
        let order = order(n, next);
        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
        for b in &order {
            for t in next(*b) {
                if !preds[t].contains(b) {
                    preds[t].push(*b);
                }
            }
        }
        // Once an edge was taken or a variable joined, it stays so: that is why this ends.
        let mut taken: HashSet<(usize, usize)> = HashSet::new();
        let mut joined: HashMap<(usize, usize), usize> = HashMap::new();
        let mut state: Vec<Option<(Block, Facts)>> = (0..n).map(|_| None).collect();
        let limit = 40 + 4 * order.len();
        for _ in 0..limit {
            let mut changed = false;
            let entry = self.entry_state();
            for &b in &order {
                let from: Vec<usize> =
                    preds[b].iter().copied().filter(|p| taken.contains(&(*p, b)) && state[*p].is_some()).collect();
                if from.is_empty() && b != 0 {
                    continue;
                }
                let mut s = entry.clone();
                let mut joins = Vec::new();
                let mut facts = Facts::new();
                if b != 0 {
                    let outs: Vec<&Vec<V>> =
                        from.iter().filter_map(|p| state[*p].as_ref().map(|x| &x.0.after)).collect();
                    // Variables that join the same values, and always did, share one join.
                    let mut groups: HashMap<(Option<usize>, Vec<V>), usize> = HashMap::new();
                    for v in 0..all {
                        let before = joined.get(&(b, v)).copied();
                        let w = self.width(v);
                        let mine = before.map(|r| self.join(b, r, w));
                        let args: Vec<V> = outs.iter().map(|o| o[v]).collect();
                        let mut real = args.iter().filter(|a| Some(**a) != mine);
                        let first = real.next().copied();
                        if before.is_none()
                            && let Some(x) = first
                            && real.all(|a| *a == x)
                        {
                            s[v] = x;
                            continue;
                        }
                        let r = *groups.entry((before, args)).or_insert(v);
                        if before != Some(r) {
                            joined.insert((b, v), r);
                            changed = true;
                        }
                        s[v] = self.join(b, r, w);
                        if r == v {
                            joins.push((v, s[v]));
                        }
                    }
                    facts = self.facts(&from, b, &state);
                }
                let mut block = self.block(b, s, &facts);
                block.joins = joins;
                // Both ways were taken once: then it stays so.
                if let End::If(c, x, y) = block.end
                    && !(taken.contains(&(b, x)) && taken.contains(&(b, y)))
                    && let Some(yes) = self.on_every_way(c, &preds, &taken, &state)
                {
                    block.end = End::Goto(if yes { x } else { y });
                    facts.insert(c, yes);
                }
                for t in block.end.targets() {
                    changed |= taken.insert((b, t));
                }
                let same = |x: &(Block, Facts)| x.0.after == block.after && x.0.end == block.end && x.1 == facts;
                changed |= !state[b].as_ref().is_some_and(same);
                state[b] = Some((block, facts));
            }
            if !changed {
                return Some(state.into_iter().map(|s| s.map(|s| s.0)).collect());
            }
        }
        None
    }

    /// Whether a condition on values that meet at the start of a block has the same answer on every way there. Then it
    /// always has it, also if the block begins a loop: each round starts on one of these ways.
    fn on_every_way(
        &mut self,
        c: V,
        preds: &[Vec<usize>],
        taken: &HashSet<(usize, usize)>,
        state: &[Option<(Block, Facts)>],
    ) -> Option<bool> {
        let mut head = None;
        if !self.on_joins(c, &mut head, &mut 0) {
            return None;
        }
        let head = head?;
        let mut all = None;
        for p in &preds[head] {
            let Some((from, facts)) = state[*p].as_ref().filter(|_| taken.contains(&(*p, head))) else { continue };
            let there = self.put(c, &from.after);
            let not = self.g.not(there);
            let way = match from.end {
                End::If(c, x, _) if c == there => Some(x == head),
                End::If(c, x, _) if c == not => Some(x != head),
                _ => None,
            };
            let yes = way.or_else(|| self.decided(there, facts))?;
            if all.is_some_and(|a| a != yes) {
                return None;
            }
            all = Some(yes);
        }
        all
    }

    /// Whether a small expression is made of nothing but numbers, what the function was given, and values that meet in
    /// one and the same block.
    fn on_joins(&self, v: V, head: &mut Option<usize>, size: &mut usize) -> bool {
        *size += 1;
        match self.g.node(v) {
            _ if *size > 50 => false,
            Node::Leaf(Leaf::Phi(b, _)) => *head.get_or_insert(b as usize) == b as usize,
            Node::Leaf(l) => matches!(l, Leaf::Entry(_)),
            Node::Const(_) => true,
            Node::Un(..)
            | Node::Bin(..)
            | Node::Cmp(..)
            | Node::Ite(..)
            | Node::Zext(_)
            | Node::Sext(_)
            | Node::Extract(..)
            | Node::Concat(..) => self.g.children(v).all(|c| self.on_joins(c, head, size)),
            _ => false,
        }
    }

    /// Such an expression with the values that come from one of the ways.
    fn put(&mut self, v: V, after: &[V]) -> V {
        if let Node::Leaf(Leaf::Phi(_, var)) = self.g.node(v) {
            let (new, w) = (after[var as usize], self.g.width(v));
            return if w < self.g.width(new) { self.g.extract(w - 1, 0, new) } else { new };
        }
        let old: Vec<V> = self.g.children(v).collect();
        if old.is_empty() {
            return v;
        }
        let new: Vec<V> = old.iter().map(|c| self.put(*c, after)).collect();
        if new == old { v } else { self.g.rebuild(v, &new) }
    }

    fn join(&mut self, b: usize, var: usize, w: u8) -> V {
        if w == 0 {
            return self.g.mem_phi(b as u32);
        }
        let n = self.widths.get(&(b, var)).copied().unwrap_or(w);
        let v = self.g.leaf(Leaf::Phi(b as u32, var as u32), n);
        if n < w { self.g.zext(w, v) } else { v }
    }

    /// What is known on every way into a block.
    fn facts(&self, from: &[usize], b: usize, state: &[Option<(Block, Facts)>]) -> Facts {
        let mut out: Option<Facts> = None;
        for p in from {
            let Some((block, facts)) = &state[*p] else { continue };
            let mut facts = facts.clone();
            if let End::If(c, x, _) = block.end {
                facts.insert(c, x == b);
            }
            out = Some(match out {
                None => facts,
                Some(o) => o.into_iter().filter(|(k, v)| facts.get(k) == Some(v)).collect(),
            });
        }
        out.unwrap_or_default()
    }
}
