//! From values back to statements.
//!
//! What has to happen is written down: stores, calls and what a caller sees at a return. Every value goes to
//! where it is used. It gets a temporary only if it is used more than once and is not short, if it joins two
//! ways, or if the register or memory it comes from is overwritten before its use.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use firefly_ir::{Abi, BinOp, Block as IrBlock, CmpOp, Expr, Function, Loc, RSP, Stmt, Term, UnOp, Width, mask};

use crate::Options;
use crate::frame::{Frame, clobber};
use crate::graph::{Graph, Leaf, Node, V};
use crate::narrow::{class, demand};
use crate::ssa::{Effect, End, Ssa, Var, order};
use crate::tidy::{over, reads};

/// A value that is larger gets a name if it is used twice, and one of this size if it is used three times.
const SHORT: u32 = 5;
/// An expression is at most about as deep as this: what lies further down gets a name. Everybody who works on a function
/// after this goes down into its expressions, and the text of one that is nested deeper is not read any more.
const DEEP: u32 = 64;

/// A point in a block: before the effect with this number, or before the end, or after the call that ends it.
type Place = (usize, usize);

/// Which value each register, flag and vector register holds.
type Hold = BTreeMap<Loc, V>;

struct Emit<'a> {
    f: &'a Function,
    g: &'a mut Graph,
    ssa: &'a Ssa,
    frame: &'a Frame,
    options: &'a Options,
    order: Vec<usize>,
    preds: Vec<Vec<usize>>,
    dominator: Vec<usize>,
    rank: Vec<usize>,
    /// What the shortener made of each value.
    short: HashMap<V, V>,
    effects: Vec<Vec<Effect>>,
    dead: HashSet<Place>,
    /// Memory after the call that ends a block.
    memory_after: HashMap<usize, V>,
    /// Joins that are used: the block, and the variable whose values join there.
    joins: BTreeMap<V, (usize, usize)>,
    /// Those that have a temporary which is set on every way to the block. The others are in a register.
    moved: BTreeSet<V>,
    /// What the registers hold at the start of a block, and after its call.
    hold: Vec<Hold>,
    hold_after: Vec<Hold>,
    /// The same for values with fewer bits, of which a register holds just these.
    low: Vec<Hold>,
    low_after: Vec<Hold>,
    /// `rsp` is set once at the start, to this value.
    rsp_at_start: Option<V>,
    names: HashMap<V, Loc>,
    /// Values whose temporary holds only so many of the lower bits, because nobody asks for the others.
    thin: HashMap<V, Width>,
    /// The values that get their name at a place, in order.
    at: BTreeMap<Place, Vec<V>>,
    /// The blocks in which the function itself reads a value from memory.
    read_in: HashMap<V, Vec<usize>>,
    next: u32,
}

/// Locations that a call reads: arguments, the number of vector arguments in al, the static chain in r10.
pub fn call_reads(abi: Abi) -> Vec<Loc> {
    let xmm = if abi == Abi::SysV { 8 } else { 4 };
    let regs = abi.args().iter().copied().chain([0, 10, RSP]);
    regs.map(Loc::Reg).chain((0..xmm).map(Loc::Xmm)).collect()
}

/// Locations that a caller reads.
pub fn return_reads(abi: Abi, options: &Options) -> Vec<Loc> {
    let mut out = vec![Loc::Reg(0)];
    if options.returns_rdx {
        out.push(Loc::Reg(2));
    }
    if options.returns_xmm0 {
        out.push(Loc::Xmm(0));
    }
    out.extend(abi.preserved().iter().map(|r| Loc::Reg(*r)));
    if abi == Abi::Windows {
        out.extend((6..16).map(Loc::Xmm));
    }
    out
}

pub fn emit(f: &Function, g: &mut Graph, ssa: &Ssa, frame: &Frame, options: &Options) -> Option<Function> {
    let n = f.blocks.len();
    let order = order(n, |b| ssa.blocks[b].as_ref().map_or(vec![], |b| b.end.targets()));
    let mut rank = vec![usize::MAX; n];
    order.iter().enumerate().for_each(|(i, b)| rank[*b] = i);
    let preds = ssa.preds();
    let dominator = dominators(&order, &rank, &preds);
    let mut e = Emit {
        f,
        g,
        ssa,
        frame,
        options,
        order,
        preds,
        dominator,
        rank,
        short: HashMap::new(),
        effects: vec![Vec::new(); n],
        dead: HashSet::new(),
        memory_after: HashMap::new(),
        joins: BTreeMap::new(),
        moved: BTreeSet::new(),
        hold: vec![Hold::new(); n],
        hold_after: vec![Hold::new(); n],
        low: Vec::new(),
        low_after: Vec::new(),
        rsp_at_start: None,
        names: HashMap::new(),
        thin: HashMap::new(),
        at: BTreeMap::new(),
        read_in: HashMap::new(),
        next: 0,
    };
    e.prepare();
    e.find_dead_frame_stores();
    e.find_joins();
    e.follow_registers();
    e.name_values()?;
    e.write()
}

/// The immediate dominator of each block in `order`, which begins with block 0; `rank` is the place in it.
pub fn dominators(order: &[usize], rank: &[usize], preds: &[Vec<usize>]) -> Vec<usize> {
    let mut dom = vec![usize::MAX; rank.len()];
    dom[0] = 0;
    let mut changed = true;
    while changed {
        changed = false;
        for b in order.iter().skip(1) {
            let mut new = usize::MAX;
            for p in preds[*b].iter().filter(|p| dom[**p] != usize::MAX) {
                new = if new == usize::MAX { *p } else { common_dominator(&dom, rank, new, *p) };
            }
            if new != dom[*b] {
                dom[*b] = new;
                changed = true;
            }
        }
    }
    dom
}

/// The nearest block that dominates both.
pub fn common_dominator(dom: &[usize], rank: &[usize], mut a: usize, mut b: usize) -> usize {
    while a != b {
        while rank[a] > rank[b] {
            a = dom[a];
        }
        while rank[b] > rank[a] {
            b = dom[b];
        }
    }
    a
}

fn replace(e: &Expr, l: Loc, by: &Expr) -> Expr {
    // rsp + 8, where rsp is now rsp - 0x10, is one sum.
    if let Expr::Bin(op @ (BinOp::Add | BinOp::Sub), a, c) = e
        && **a == Expr::Loc(l)
        && let Expr::Const(w, c) = **c
        && let Expr::Bin(way @ (BinOp::Add | BinOp::Sub), base, d) = by
        && let Expr::Const(_, d) = **d
    {
        let signed = |op: BinOp, c: u128| if op == BinOp::Add { c } else { c.wrapping_neg() };
        return plus((**base).clone(), w, signed(*way, d).wrapping_add(signed(*op, c)));
    }
    let new = match e {
        Expr::Loc(m) => (*m == l).then(|| by.clone()),
        _ => over(e, &mut |e| Some(replace(e, l, by))),
    };
    new.unwrap_or_else(|| e.clone())
}

/// `e + c`, or `e - c` where that is shorter.
fn plus(e: Expr, w: Width, c: u128) -> Expr {
    let c = c & mask(w);
    if c == 0 {
        e
    } else if c > mask(w) >> 1 {
        Expr::bin(BinOp::Sub, e, Expr::int(w, c.wrapping_neg()))
    } else {
        Expr::bin(BinOp::Add, e, Expr::int(w, c))
    }
}

/// Some conditions read better turned round, with the two ways changed: without `~`, with the constant on the
/// right, and with `<` for `<=`.
fn opposite(c: &Expr) -> Option<Expr> {
    match c {
        Expr::Un(UnOp::Not, c) => Some((**c).clone()),
        Expr::Cmp(op @ (CmpOp::Ult | CmpOp::Slt), a, b) => match (&**a, &**b) {
            // 5 < x is not x < 6. The constant is not the greatest: that comparison would be decided.
            (Expr::Const(w, c), x) => Some(Expr::cmp(*op, x.clone(), Expr::int(*w, c.wrapping_add(1)))),
            _ => None,
        },
        Expr::Cmp(CmpOp::Ule, a, b) => Some(Expr::cmp(CmpOp::Ult, (**b).clone(), (**a).clone())),
        Expr::Cmp(CmpOp::Sle, a, b) => Some(Expr::cmp(CmpOp::Slt, (**b).clone(), (**a).clone())),
        _ => None,
    }
}

impl Emit<'_> {
    fn block(&self, b: usize) -> &crate::ssa::Block {
        // Only blocks of `order` are asked for, and those exist.
        self.ssa.blocks[b].as_ref().expect("a block that is reached")
    }

    fn shorten(&mut self, v: V) -> V {
        if self.options.mba { crate::shorten_all(self.g, v, &mut self.short) } else { v }
    }

    fn var(&self, l: Loc) -> usize {
        self.ssa.index[&Var::Loc(l)]
    }

    fn prepare(&mut self) {
        for b in self.order.clone() {
            let effects = self.block(b).effects.clone();
            self.effects[b] = effects
                .into_iter()
                .map(|e| match e {
                    Effect::Store { bytes, addr, value } => {
                        Effect::Store { bytes, addr: self.shorten(addr), value: self.shorten(value) }
                    }
                    e => e,
                })
                .collect();
            let memory = self.block(b).after[self.ssa.index[&Var::Memory]];
            self.memory_after.insert(b, memory);
        }
    }

    fn memory(&self, (b, i): Place) -> V {
        self.block(b).memory.get(i).copied().unwrap_or(self.memory_after[&b])
    }

    fn end_of(&self, b: usize) -> usize {
        self.effects[b].len()
    }

    /// Stores to a private frame are only kept for calls that may read them. Those that no call can see go.
    fn find_dead_frame_stores(&mut self) {
        if self.frame.parts.is_empty() {
            return;
        }
        let parts = &self.frame.parts;
        let mut live: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); self.f.blocks.len()];
        let rsp = self.var(Loc::Reg(RSP));
        let mut changed = true;
        while changed {
            changed = false;
            self.dead.clear();
            for &b in self.order.iter().rev() {
                let Some(block) = self.ssa.blocks[b].as_ref() else { continue };
                let mut now: BTreeSet<usize> =
                    block.end.targets().iter().flat_map(|t| live[*t].iter().copied()).collect();
                if let End::Call(..) = block.end {
                    let low = self.g.offset(block.out[rsp]).1 as i64;
                    now.extend((0..parts.len()).filter(|i| parts[*i].0 >= low));
                }
                for (i, e) in block.effects.iter().enumerate().rev() {
                    let Effect::Store { bytes, addr, .. } = e else { continue };
                    let (base, o) = self.g.offset(*addr);
                    let o = o as i64;
                    let end = o.saturating_add((*bytes).into());
                    if !self.g.is_frame(base) || end > 0 {
                        continue;
                    }
                    let mine: Vec<usize> = (0..parts.len()).filter(|i| parts[*i].0 >= o && parts[*i].0 < end).collect();
                    if mine.is_empty() {
                        continue;
                    }
                    if !mine.iter().any(|p| now.contains(p)) {
                        self.dead.insert((b, i));
                    }
                    mine.iter().for_each(|p| {
                        now.remove(p);
                    });
                }
                if now != live[b] {
                    live[b] = now;
                    changed = true;
                }
            }
        }
    }

    /// The values that something visible needs, with the place where, and the register in which it has to be.
    fn roots(&mut self) -> Vec<(V, Place, Option<Loc>)> {
        let mut out = Vec::new();
        for b in self.order.clone() {
            for (i, e) in self.effects[b].iter().enumerate() {
                if let Effect::Store { addr, value, .. } = e
                    && !self.dead.contains(&(b, i))
                {
                    out.extend([(*addr, (b, i), None), (*value, (b, i), None)]);
                }
            }
            let at = (b, self.end_of(b));
            match self.block(b).end.clone() {
                End::If(c, ..) | End::Switch(c, ..) => out.push((self.shorten(c), at, None)),
                End::Call(t, _) => {
                    out.push((self.shorten(t), at, None));
                    out.extend(self.call_values(b).into_iter().map(|(l, v)| (v, at, Some(l))));
                }
                End::Ret(t) => {
                    out.push((self.shorten(t), at, None));
                    out.extend(self.return_values(b).into_iter().map(|(l, v)| (v, at, Some(l))));
                }
                End::Goto(_) | End::Trap(_) => {}
            }
        }
        out
    }

    /// What the registers that the call reads have to hold.
    fn call_values(&mut self, b: usize) -> Vec<(Loc, V)> {
        let out = call_reads(self.f.abi);
        let out: Vec<(Loc, V)> = out.into_iter().map(|l| (l, self.block(b).out[self.var(l)])).collect();
        out.into_iter().map(|(l, v)| (l, self.shorten(v))).collect()
    }

    fn return_values(&mut self, b: usize) -> Vec<(Loc, V)> {
        let out = return_reads(self.f.abi, self.options);
        let out: Vec<(Loc, V)> = out.into_iter().map(|l| (l, self.block(b).out[self.var(l)])).collect();
        out.into_iter().map(|(l, v)| (l, self.shorten(v))).collect()
    }

    /// The value a join takes on the way from `p`.
    fn argument(&mut self, join: V, p: usize) -> V {
        let mut v = self.block(p).after[self.joins[&join].1];
        let n = self.g.width(join);
        if n < self.g.width(v) {
            v = self.g.extract(n - 1, 0, v);
        }
        self.shorten(v)
    }

    fn find_joins(&mut self) {
        let mut work: Vec<V> = self.roots().into_iter().map(|r| r.0).collect();
        let mut seen: HashSet<V> = HashSet::new();
        while let Some(v) = work.pop() {
            if self.g.width(v) == 0 || !seen.insert(v) {
                continue;
            }
            if let Node::Leaf(Leaf::Phi(b, var)) = self.g.node(v) {
                let (b, var) = (b as usize, var as usize);
                self.joins.insert(v, (b, var));
                for p in self.preds[b].clone() {
                    work.push(self.argument(v, p));
                }
            }
            work.extend(self.g.children(v));
        }
        self.find_covered_stores(&seen);
    }

    /// Marks stores that a later one in the same block covers before anything could read them.
    fn find_covered_stores(&mut self, live: &HashSet<V>) {
        let read: HashSet<V> = live
            .iter()
            .filter_map(|v| if let Node::Load(_, _, m) = self.g.node(*v) { Some(m) } else { None })
            .collect();
        for b in self.order.clone() {
            let block = self.block(b);
            let stores: Vec<(usize, u8, V)> = (0..block.effects.len())
                .filter_map(|i| match block.effects[i] {
                    Effect::Store { bytes, addr, .. } => Some((i, bytes, addr)),
                    Effect::Havoc(_) => None,
                })
                .collect();
            let mut gone = Vec::new();
            for (k, (i, n, a)) in stores.iter().enumerate() {
                for (j, m, c) in stores[k + 1..].iter().take(64) {
                    if block.memory[i + 1..=*j].iter().any(|x| read.contains(x)) {
                        break;
                    }
                    let ((p, x), (q, y)) = (self.g.offset(*a), self.g.offset(*c));
                    let d = (x as u64).wrapping_sub(y as u64);
                    if p == q && d <= 16 && d + u64::from(*n) <= u64::from(*m) {
                        gone.push((b, *i));
                        break;
                    }
                }
            }
            self.dead.extend(gone);
        }
    }

    // ----- registers -----

    /// Finds out what the registers hold at every block of the new function.
    fn follow_registers(&mut self) {
        let mut entry = Hold::new();
        for l in crate::places() {
            let v = self.g.leaf(Leaf::Entry(l), l.width());
            entry.insert(l, v);
        }
        let calls: Vec<usize> =
            self.order.iter().copied().filter(|b| matches!(self.block(*b).end, End::Call(..))).collect();
        let rsp = Loc::Reg(RSP);
        let wanted: BTreeMap<usize, Vec<(Loc, V)>> = calls.iter().map(|b| (*b, self.call_values(*b))).collect();
        let mut depths: Vec<V> = wanted.values().flatten().filter(|x| x.0 == rsp).map(|x| x.1).collect();
        depths.sort_unstable();
        depths.dedup();
        if let [v] = depths.as_slice()
            && *v != entry[&rsp]
            && self.g.is_frame(self.g.offset(*v).0)
        {
            self.rsp_at_start = Some(*v);
            entry.insert(rsp, *v);
        }
        let mut hold: Vec<Option<Hold>> = vec![None; self.f.blocks.len()];
        let mut changed = true;
        while changed {
            changed = false;
            for b in self.order.clone() {
                let mut now: Option<Hold> = (b == 0).then(|| entry.clone());
                for p in &self.preds[b] {
                    if hold[*p].is_none() {
                        continue;
                    }
                    let other = &self.hold_after[*p];
                    now = Some(match now {
                        None => other.clone(),
                        Some(n) => n.into_iter().filter(|(l, v)| other.get(l) == Some(v)).collect(),
                    });
                }
                let Some(now) = now else { continue };
                let mut after = now.clone();
                if let Some(w) = wanted.get(&b) {
                    after.extend(w.iter().copied());
                    clobber(self.f.abi, |l| {
                        let v = self.g.leaf(Leaf::After(b as u32, l), l.width());
                        after.insert(l, v);
                    });
                }
                if hold[b].as_ref() != Some(&now) || self.hold_after[b] != after {
                    changed = true;
                    self.hold_after[b] = after;
                    hold[b] = Some(now);
                }
            }
        }
        self.hold = hold.into_iter().map(Option::unwrap_or_default).collect();
        self.follow_joins();
    }

    /// A register that has another value on each way to a block may still hold what it holds in the function itself: what
    /// different callees left there, for example. Then the value that joins there is in it already.
    fn follow_joins(&mut self) {
        let places: Vec<(Loc, usize)> = crate::places().map(|l| (l, self.var(l))).collect();
        // What the call at the end of a block changes: the registers that were set for it, and those of the callee.
        let mut called: BTreeMap<usize, Hold> = BTreeMap::new();
        for b in self.order.clone() {
            if let End::Call(..) = self.block(b).end {
                let mut set: Hold = self.call_values(b).into_iter().collect();
                clobber(self.f.abi, |l| {
                    set.insert(l, self.hold_after[b][&l]);
                });
                called.insert(b, set);
            }
        }
        // For each block and place so many of the lowest bits are there what they are in the function itself. First all
        // are, until one way is found on which they are not.
        let mut same: Vec<Vec<Width>> = vec![places.iter().map(|p| p.0.width()).collect(); self.f.blocks.len()];
        let holds = |h: &Hold, l: Loc, v: V| h.get(&l).is_some_and(|x| *x == v || self.short.get(&v) == Some(x));
        let at_end = |b: usize, n: usize, same: &[Vec<Width>]| -> Width {
            let ((l, var), block) = (places[n], self.block(b));
            let after = block.after[var];
            match called.get(&b) {
                Some(set) if set.contains_key(&l) => l.width() * Width::from(holds(set, l, after)),
                _ if holds(&self.hold[b], l, after) => l.width(),
                _ if block.start[var] == after => same[b][n],
                _ => 0,
            }
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &self.order {
                for (n, (l, var)) in places.iter().enumerate() {
                    if same[b][n] == 0 {
                        continue;
                    }
                    let v = self.block(b).start[*var];
                    let least = self.preds[b].iter().map(|p| at_end(*p, n, &same)).min();
                    let least = least.unwrap_or_else(|| l.width() * Width::from(holds(&self.hold[b], *l, v)));
                    let now = match self.g.node(v) {
                        // Only so many bits are used of what joins here. The others can be anything.
                        Node::Zext(a) if matches!(self.g.node(a), Node::Leaf(Leaf::Phi(at, _)) if at as usize == b) => {
                            let (w, rest) = (self.g.width(a), mask(l.width() - self.g.width(a)));
                            let clear = |p: &usize| self.g.zeros(self.block(*p).after[*var]) >> w & rest == rest;
                            match least {
                                _ if least == l.width() && self.preds[b].iter().all(clear) => least,
                                _ if least >= w => w,
                                _ => 0,
                            }
                        }
                        _ => least,
                    };
                    changed |= now < same[b][n];
                    same[b][n] = now.min(same[b][n]);
                }
            }
        }
        self.low = vec![Hold::new(); self.f.blocks.len()];
        self.low_after = self.low.clone();
        for b in self.order.clone() {
            for (n, (l, var)) in places.iter().enumerate() {
                let v = self.block(b).start[*var];
                let kept = called.get(&b).is_none_or(|c| !c.contains_key(l));
                let (now, after, v) = match self.g.node(v) {
                    _ if same[b][n] == l.width() && (self.is_join(v) || !self.hold[b].contains_key(l)) => {
                        (&mut self.hold, &mut self.hold_after, v)
                    }
                    Node::Zext(a) if self.g.width(a) <= same[b][n] => (&mut self.low, &mut self.low_after, a),
                    _ => continue,
                };
                now[b].insert(*l, v);
                if kept {
                    after[b].insert(*l, v);
                }
            }
        }
    }

    /// Whether a value joins two ways, or is that of so many bits that are used of it.
    fn is_join(&self, v: V) -> bool {
        let v = if let Node::Zext(a) = self.g.node(v) { a } else { v };
        matches!(self.g.node(v), Node::Leaf(Leaf::Phi(..)))
    }

    fn hold_at(&self, (b, i): Place) -> &Hold {
        if i > self.end_of(b) { &self.hold_after[b] } else { &self.hold[b] }
    }

    /// The register that holds a value at a place, or `rsp` and an offset.
    fn held(&self, v: V, at: Place) -> Option<Expr> {
        let hold = self.hold_at(at);
        if let Node::Leaf(Leaf::Entry(l) | Leaf::After(_, l)) = self.g.node(v)
            && hold.get(&l) == Some(&v)
        {
            return Some(Expr::Loc(l));
        }
        let (base, o) = self.g.offset(v);
        if self.g.is_frame(base)
            && let Some(sp) = hold.get(&Loc::Reg(RSP))
            && let (b, from) = self.g.offset(*sp)
            && b == base
        {
            return Some(plus(Expr::reg(RSP), 64, o.wrapping_sub(from)));
        }
        if let Node::Leaf(leaf) = self.g.node(v) {
            if let Some((l, _)) = hold.iter().find(|x| *x.1 == v) {
                return Some(Expr::Loc(*l));
            }
            // The register has more bits than are used of it.
            let low = if at.1 > self.end_of(at.0) { &self.low_after[at.0] } else { &self.low[at.0] };
            let wide = hold.iter().find(|x| self.g.node(*x.1) == Node::Zext(v));
            if let (Leaf::Phi(..), Some((l, _))) = (leaf, wide.or_else(|| low.iter().find(|x| *x.1 == v))) {
                return Some(Expr::extract(self.g.width(v) - 1, 0, Expr::Loc(*l)));
            }
        }
        None
    }

    // ----- names -----

    fn new_name(&mut self, v: V) -> Loc {
        let l = Loc::Tmp(self.next, self.thin.get(&v).copied().unwrap_or(self.g.width(v)));
        self.next += 1;
        self.names.insert(v, l);
        l
    }

    /// The last place that comes before all of these on every way.
    fn meet(&self, places: &[Place]) -> Place {
        let mut out = places[0];
        for p in &places[1..] {
            if p.0 == out.0 {
                out.1 = out.1.min(p.1);
                continue;
            }
            let d = common_dominator(&self.dominator, &self.rank, out.0, p.0);
            out = match (d == out.0, d == p.0) {
                (true, _) => out,
                (_, true) => *p,
                _ => (d, self.end_of(d)),
            };
        }
        out
    }

    /// The nearest place at or before `p` where the load `v` gives its value.
    fn climb(&self, v: V, p: Place) -> Option<Place> {
        let (mut b, mut i) = p;
        loop {
            if let Some(i) = (0..=i).rev().find(|i| self.g.loads_same(v, self.memory((b, *i)))) {
                return Some((b, i));
            }
            if b == 0 {
                return None;
            }
            b = self.dominator[b];
            i = self.end_of(b);
        }
    }

    /// Whether a loop begins between where the function reads `v` from memory and block `b`. Memory is not read in or
    /// after a loop if the function has read it before: it would be read in each round, or at a time at which the function
    /// may not use it any more.
    fn late(&self, v: V, b: usize) -> bool {
        const FAR: usize = 100;
        let Some(made) = self.read_in.get(&v) else { return false };
        let (mut seen, mut work) = (HashSet::from([b]), vec![b]);
        while let Some(b) = work.pop() {
            if made.contains(&b) {
                continue;
            }
            if seen.len() > FAR || self.preds[b].iter().any(|p| self.rank[*p] >= self.rank[b]) {
                return true;
            }
            work.extend(self.preds[b].iter().filter(|p| seen.insert(**p)));
        }
        false
    }

    /// Where the function itself reads the load `v`, on every way to block `b`.
    fn made(&self, v: V, mut b: usize) -> Option<Place> {
        let made = self.read_in.get(&v)?;
        while !made.contains(&b) {
            if b == 0 {
                return None;
            }
            b = self.dominator[b];
        }
        self.climb(v, (b, self.end_of(b)))
    }

    /// Whether a value that is written so many times is easier to read as a temporary.
    fn worth_a_name(&self, v: V, times: u32) -> bool {
        let cost = self.g.cost(v);
        times > 1 && cost > SHORT || times > 2 && cost == SHORT
    }

    /// Decides which values get a temporary, and where. Children have lower numbers than what is made of them,
    /// so going down the numbers meets every use of a value before the value.
    fn name_values(&mut self) -> Option<()> {
        let mut uses: BTreeMap<V, Vec<Place>> = BTreeMap::new();
        let mut count: HashMap<V, u32> = HashMap::new();
        let mut roots = self.roots();
        for b in self.order.clone() {
            for v in self.block(b).reads.clone() {
                let short = self.short.get(&v).copied().filter(|s| *s != v);
                for v in [v].into_iter().chain(short) {
                    self.read_in.entry(v).or_default().push(b);
                }
            }
        }
        // What is in its register already is not written.
        roots.retain(|(v, p, l)| l.is_none_or(|l| self.hold_at(*p).get(&l) != Some(v)));
        let mut roots: Vec<(V, Place)> = roots.into_iter().map(|r| (r.0, r.1)).collect();
        let whole: Vec<(V, Width)> = roots.iter().map(|r| (r.0, self.g.width(r.0))).collect();
        let mut args: HashMap<V, Vec<V>> = HashMap::new();
        self.moved = self.joins_to_set(roots.iter().map(|r| r.0).collect());
        for v in self.moved.clone() {
            let (b, _) = self.joins[&v];
            self.new_name(v);
            for p in self.preds[b].clone() {
                // After a call, and otherwise at the end of the block.
                let i = self.end_of(p) + usize::from(matches!(self.block(p).end, End::Call(..)));
                let arg = self.argument(v, p);
                args.entry(v).or_default().push(arg);
                roots.push((arg, (p, i)));
            }
        }
        let asked = demand(self.g, whole, &|v| args.get(&v).cloned().unwrap_or_default());
        for (v, p) in roots {
            uses.entry(v).or_default().push(p);
            *count.entry(v).or_default() += 1;
        }
        let mut chosen: Vec<(Place, V)> = Vec::new();
        // Parts of values that are deeper by at least one more times [`DEEP`].
        let mut far: HashSet<V> = HashSet::new();
        while let Some((v, mut places)) = uses.pop_last() {
            places.sort_unstable();
            places.dedup();
            let mut place = None;
            match self.g.node(v) {
                Node::Const(_) => continue,
                // Set on every way to the block.
                Node::Leaf(Leaf::Phi(..)) if self.moved.contains(&v) => continue,
                Node::Leaf(l) => {
                    if places.iter().all(|p| self.held(v, *p).is_some()) {
                        continue;
                    }
                    place = Some(match l {
                        Leaf::After(b, _) => {
                            let b = b as usize;
                            let next = self.block(b).end.targets()[0];
                            if self.preds[next].len() == 1 { (next, 0) } else { (b, self.end_of(b) + 1) }
                        }
                        // Written by the statement itself.
                        Leaf::Havoc(..) => {
                            self.new_name(v);
                            continue;
                        }
                        Leaf::Phi(b, _) => (b as usize, 0),
                        _ => (0, 0),
                    });
                    let n = asked.get(&v).map_or(128, |n| class((*n).max(8)));
                    if n < self.g.width(v) {
                        self.thin.insert(v, n);
                    }
                }
                Node::Load(..) => {
                    let here = |p: &Place| self.g.loads_same(v, self.memory(*p)) && !self.late(v, p.0);
                    if self.worth_a_name(v, count[&v]) || far.contains(&v) || !places.iter().all(here) {
                        let p = self.climb(v, self.meet(&places))?;
                        let before = if self.late(v, p.0) { self.made(v, p.0) } else { None };
                        place = Some(before.unwrap_or(p));
                    }
                }
                _ => {
                    // An offset from rsp is written as such.
                    let frame = self.g.is_frame(self.g.offset(v).0);
                    if frame && places.iter().all(|p| self.held(v, *p).is_some()) {
                        continue;
                    }
                    if self.worth_a_name(v, count[&v]) || far.contains(&v) {
                        place = Some(self.meet(&places));
                    }
                }
            }
            if let Some(p) = place {
                self.new_name(v);
                chosen.push((p, v));
                places = vec![p];
            }
            for c in self.g.children(v).filter(|c| self.g.width(*c) > 0) {
                uses.entry(c).or_default().extend(&places);
                *count.entry(c).or_default() += 1;
                if self.g.deep(c) / DEEP < self.g.deep(v) / DEEP {
                    far.insert(c);
                }
            }
        }
        // Lower numbers first: a value may be made of others that get a name at the same place.
        chosen.sort_unstable();
        for (p, v) in chosen {
            self.at.entry(p).or_default().push(v);
        }
        Some(())
    }

    /// The joins that these values are made of, but for those that are in a register where the ways meet.
    fn joins_to_set(&mut self, mut work: Vec<V>) -> BTreeSet<V> {
        let mut out = BTreeSet::new();
        let mut seen: HashSet<V> = HashSet::new();
        while let Some(v) = work.pop() {
            if self.g.width(v) == 0 || !seen.insert(v) {
                continue;
            }
            if let Some((b, _)) = self.joins.get(&v).copied()
                && self.held(v, (b, 0)).is_none()
            {
                out.insert(v);
                for p in self.preds[b].clone() {
                    work.push(self.argument(v, p));
                }
            }
            work.extend(self.g.children(v));
        }
        out
    }

    // ----- writing -----

    fn leaf(&self, v: V, at: Place, own: Option<V>) -> Result<Expr, V> {
        if own != Some(v)
            && let Some(l) = self.names.get(&v)
        {
            let l = Expr::Loc(*l);
            return Ok(if self.thin.contains_key(&v) { Expr::zext(self.g.width(v), l) } else { l });
        }
        if let Node::Extract(hi, lo, a) = self.g.node(v)
            && own != Some(a)
            && self.thin.contains_key(&a)
            && let Some(l) = self.names.get(&a)
        {
            let whole = lo == 0 && hi + 1 == l.width();
            return Ok(if whole { Expr::Loc(*l) } else { Expr::extract(hi, lo, Expr::Loc(*l)) });
        }
        if let Some(e) = self.held(v, at) {
            return Ok(e);
        }
        if let Node::Load(n, a, _) = self.g.node(v)
            && self.g.loads_same(v, self.memory(at))
        {
            return Ok(Expr::load(n, self.expr(a, at, None)?));
        }
        Err(v)
    }

    fn expr(&self, v: V, at: Place, own: Option<V>) -> Result<Expr, V> {
        self.g.write(v, &mut |_, x| self.leaf(x, at, own))
    }

    fn write_names(&self, at: Place, out: &mut Vec<Stmt>) -> Option<()> {
        for v in self.at.get(&at).into_iter().flatten() {
            let (l, e) = (self.names[v], self.expr(*v, at, Some(*v)).ok()?);
            let e = if self.thin.contains_key(v) { Expr::extract(l.width() - 1, 0, e) } else { e };
            out.push(Stmt::Set(l, e));
        }
        Some(())
    }

    /// Does all assignments at once, one after the other; then `tail` is evaluated as if before them.
    fn parallel(&mut self, mut sets: Vec<(Loc, Expr)>, tail: Option<Expr>, out: &mut Vec<Stmt>) -> Option<Expr> {
        sets.retain(|(l, e)| *e != Expr::Loc(*l));
        let mut tail = tail;
        if let Some(t) = &mut tail {
            for (l, e) in &sets {
                if !reads(t, *l) {
                    continue;
                }
                // rsp = rsp + 8: what was rsp is rsp - 8 now.
                let back = match e {
                    Expr::Bin(op @ (BinOp::Add | BinOp::Sub), a, c) if **a == Expr::Loc(*l) => match (op, &**c) {
                        (BinOp::Add, Expr::Const(w, c)) => Some((*w, c.wrapping_neg())),
                        (_, Expr::Const(w, c)) => Some((*w, *c)),
                        _ => None,
                    },
                    _ => None,
                };
                match back {
                    Some((w, c)) => {
                        let by = plus(Expr::Loc(*l), w, c);
                        *t = replace(t, *l, &by);
                    }
                    None => {
                        let keep = Loc::Tmp(self.next, 64);
                        self.next += 1;
                        out.push(Stmt::Set(keep, t.clone()));
                        *t = Expr::Loc(keep);
                        break;
                    }
                }
            }
        }
        while !sets.is_empty() {
            let free = |i: usize| (0..sets.len()).all(|j| j == i || !reads(&sets[j].1, sets[i].0));
            match (0..sets.len()).find(|i| free(*i)) {
                Some(i) => {
                    let (l, e) = sets.remove(i);
                    out.push(Stmt::Set(l, e));
                }
                None => {
                    // They go round in a circle: one that still reads another is computed aside.
                    let reads = |i: &usize| (0..sets.len()).any(|j| j != *i && reads(&sets[*i].1, sets[j].0));
                    let i = (0..sets.len()).find(reads).unwrap_or(0);
                    let keep = Loc::Tmp(self.next, sets[i].0.width());
                    self.next += 1;
                    out.push(Stmt::Set(keep, std::mem::replace(&mut sets[i].1, Expr::Loc(keep))));
                }
            }
        }
        tail
    }

    /// The assignments to the joins of `to` on the way from `from`.
    fn copies(&mut self, from: usize, to: usize, out: &mut Vec<Stmt>) -> Option<()> {
        let call = matches!(self.block(from).end, End::Call(..));
        let at = (from, self.end_of(from) + usize::from(call));
        let mut sets = Vec::new();
        let moved: Vec<V> = self.moved.iter().copied().filter(|v| self.joins[v].0 == to).collect();
        for v in moved {
            let arg = self.argument(v, from);
            sets.push((self.names[&v], self.expr(arg, at, None).ok()?));
        }
        self.parallel(sets, None, out);
        Some(())
    }

    fn write(&mut self) -> Option<Function> {
        let mut blocks: Vec<IrBlock> = (0..self.f.blocks.len())
            .map(|i| IrBlock { addr: self.f.blocks[i].addr, stmts: Vec::new(), term: Some(Term::Trap(0)) })
            .collect();
        for b in self.order.clone() {
            let mut out = Vec::new();
            if b == 0
                && let Some(v) = self.rsp_at_start
            {
                out.push(Stmt::Set(Loc::Reg(RSP), plus(Expr::reg(RSP), 64, self.g.offset(v).1)));
            }
            for i in 0..self.end_of(b) {
                self.write_names((b, i), &mut out)?;
                match self.effects[b][i] {
                    Effect::Store { bytes, addr, value } if !self.dead.contains(&(b, i)) => out.push(Stmt::Store {
                        bytes,
                        addr: self.expr(addr, (b, i), None).ok()?,
                        value: self.expr(value, (b, i), None).ok()?,
                    }),
                    Effect::Havoc(v) => out.extend(self.names.get(&v).map(|l| Stmt::Havoc(*l))),
                    Effect::Store { .. } => {}
                }
            }
            let at = (b, self.end_of(b));
            self.write_names(at, &mut out)?;
            let end = self.block(b).end.clone();
            let term = match end {
                End::Goto(t) => {
                    self.copies(b, t, &mut out)?;
                    Term::Goto(t)
                }
                End::Trap(n) => Term::Trap(n),
                End::If(c, x, y) => {
                    let c = self.shorten(c);
                    let c = self.expr(c, at, None).ok()?;
                    let (x, y) = (self.edge(b, x, &mut blocks)?, self.edge(b, y, &mut blocks)?);
                    match c {
                        Expr::Const(_, c) => Term::Goto(if c == 1 { x } else { y }),
                        c => match opposite(&c) {
                            Some(c) => Term::If(c, y, x),
                            None => Term::If(c, x, y),
                        },
                    }
                }
                End::Switch(v, cases, other) => {
                    let v = self.shorten(v);
                    let v = self.expr(v, at, None).ok()?;
                    let mut ways: BTreeMap<usize, usize> = BTreeMap::new();
                    for t in cases.iter().map(|c| c.1).chain([other]) {
                        if let Entry::Vacant(way) = ways.entry(t) {
                            way.insert(self.edge(b, t, &mut blocks)?);
                        }
                    }
                    Term::Switch(v, cases.iter().map(|c| (c.0, ways[&c.1])).collect(), ways[&other])
                }
                End::Call(t, next) => {
                    let t = self.shorten(t);
                    let mut sets = Vec::new();
                    for (l, v) in self.call_values(b) {
                        if self.hold[b].get(&l) != Some(&v) {
                            sets.push((l, self.expr(v, at, None).ok()?));
                        }
                    }
                    let t = self.expr(t, at, None).ok()?;
                    let t = self.parallel(sets, Some(t), &mut out)?;
                    let next = self.edge(b, next, &mut blocks)?;
                    Term::Call(t, next)
                }
                End::Ret(t) => {
                    let t = self.shorten(t);
                    let mut sets = Vec::new();
                    for (l, v) in self.return_values(b) {
                        if self.hold[b].get(&l) != Some(&v) {
                            sets.push((l, self.expr(v, at, None).ok()?));
                        }
                    }
                    let t = self.expr(t, at, None).ok()?;
                    Term::Ret(self.parallel(sets, Some(t), &mut out)?)
                }
            };
            blocks[b].stmts = out;
            blocks[b].term = Some(term);
        }
        let f = Function { blocks, ..self.f.clone() };
        f.check().ok()?;
        Some(f)
    }

    /// Where the way from `b` to `to` leads: there, or to a new block that sets the joins first.
    fn edge(&mut self, b: usize, to: usize, blocks: &mut Vec<IrBlock>) -> Option<usize> {
        let mut stmts = Vec::new();
        self.write_names((b, self.end_of(b) + 1), &mut stmts)?;
        self.copies(b, to, &mut stmts)?;
        if stmts.is_empty() {
            return Some(to);
        }
        blocks.push(IrBlock { addr: None, stmts, term: Some(Term::Goto(to)) });
        Some(blocks.len() - 1)
    }
}
