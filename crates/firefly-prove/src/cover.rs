//! Finds copies of blocks that make a proof easier: the states of a dispatcher and the rounds of a short loop are
//! told apart by the numbers that some items hold. Also finds out which items matter where.
//!
//! All of this only guesses. A cover that is wrong gives a proof that fails.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::rc::Rc;

use firefly_ir::{BinOp, Expr, Flag, Function, Loc, RSP, Stmt, Term, eval, mask};

use crate::kernel::{MOST_ARGS, arguments, frame_end, home, kept, locs, preserved, targets};
use crate::proof::{Case, Cover, Edge, Item, Node, STACK};
use crate::solver::Clock;

/// A value may be one of so many numbers.
const NUMBERS: usize = 64;

/// What is known of a value.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Known {
    /// One of these numbers.
    Num(Rc<BTreeSet<u128>>),
    /// The stack pointer at the entry plus this.
    Sp(i64),
    Any,
}

fn one(v: u128) -> Known {
    Known::Num(Rc::new(BTreeSet::from([v])))
}

fn numbers(it: impl Iterator<Item = u128>) -> Known {
    let mut s = BTreeSet::new();
    for v in it {
        s.insert(v);
        if s.len() > NUMBERS {
            return Known::Any;
        }
    }
    Known::Num(Rc::new(s))
}

/// A value of the frame that a byte is a part of, and which byte of how many.
type Byte = (Known, u8, u8);

/// What is known at a point. What is missing is not known. There are many of these with little difference between them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Env {
    locs: Rc<BTreeMap<Loc, Known>>,
    /// By the distance from the stack pointer at the entry.
    slots: Rc<BTreeMap<i64, Byte>>,
    /// A callee may have the address of something in the frame.
    open: bool,
}

impl Env {
    fn entry(f: &Function, open: bool) -> Env {
        let temporaries = locs(f).into_iter().filter(|l| matches!(l, Loc::Tmp(..))).map(|l| (l, one(0)));
        let locs = temporaries.chain([(Loc::Reg(RSP), Known::Sp(0))]).collect();
        Env { locs: Rc::new(locs), slots: Rc::default(), open }
    }

    fn set(&mut self, l: Loc, v: Known) {
        // A map that others have too is copied only if something changes.
        let old = self.locs.get(&l).unwrap_or(&Known::Any);
        if *old != v {
            let locs = Rc::make_mut(&mut self.locs);
            if v == Known::Any {
                locs.remove(&l)
            } else {
                locs.insert(l, v)
            };
        }
    }

    fn load(&self, off: i64, n: u8) -> Known {
        let Some((v, 0, len)) = self.slots.get(&off).cloned() else { return Known::Any };
        let all = (0..n).all(|k| self.slots.get(&(off + i64::from(k))).is_some_and(|s| s.0 == v && s.1 == k));
        match v {
            _ if !all || n > len => Known::Any,
            v if n == len => v,
            Known::Num(s) => numbers(s.iter().map(|v| v & mask(n * 8))),
            _ => Known::Any,
        }
    }

    fn store(&mut self, off: i64, n: u8, v: Known) {
        for k in 0..n {
            let at = off + i64::from(k);
            if v == Known::Any {
                if self.slots.contains_key(&at) {
                    Rc::make_mut(&mut self.slots).remove(&at);
                }
            } else if self.slots.get(&at).is_none_or(|b| (&b.0, b.1, b.2) != (&v, k, n)) {
                Rc::make_mut(&mut self.slots).insert(at, (v.clone(), k, n));
            }
        }
    }

    fn item(&self, i: Item) -> Known {
        match i {
            Item::Loc(l) => self.locs.get(&l).cloned().unwrap_or(Known::Any),
            Item::Slot(off, n) => self.load(off, n),
            Item::At(..) => Known::Any,
        }
    }

    fn put(&mut self, i: Item, v: Known) {
        match i {
            Item::Loc(l) => self.set(l, v),
            Item::Slot(off, n) => self.store(off, n, v),
            Item::At(..) => {}
        }
    }

    /// Takes in what is known on another way here. Returns whether something was lost.
    fn join(&mut self, o: &Env) -> bool {
        // All bytes of a value have the same two sets.
        let mut last: Option<(Known, Known, Known)> = None;
        let mut both = |a: &Known, b: Option<&Known>| -> Known {
            let (Known::Num(x), Some(b @ Known::Num(y))) = (a, b) else { return Known::Any };
            if let Some((p, q, new)) = &last
                && (p, q) == (a, b)
            {
                return new.clone();
            }
            let new = if y.is_subset(x) { a.clone() } else { numbers(x.union(y).copied()) };
            last = Some((a.clone(), b.clone(), new.clone()));
            new
        };
        let mut changed = false;
        if !Rc::ptr_eq(&self.locs, &o.locs) {
            let new = |(l, v): (&Loc, &Known)| {
                let other = o.locs.get(l);
                (other != Some(v)).then(|| (*l, both(v, other))).filter(|x| x.1 != *v)
            };
            let new: Vec<(Loc, Known)> = self.locs.iter().filter_map(new).collect();
            changed |= !new.is_empty();
            new.into_iter().for_each(|(l, v)| self.set(l, v));
        }
        if !Rc::ptr_eq(&self.slots, &o.slots) {
            let new = |(at, b): (&i64, &Byte)| {
                let other = o.slots.get(at);
                if other == Some(b) {
                    return None;
                }
                let same = other.filter(|s| (s.1, s.2) == (b.1, b.2)).map(|s| &s.0);
                Some((*at, both(&b.0, same))).filter(|x| x.1 != b.0)
            };
            let new: Vec<(i64, Known)> = self.slots.iter().filter_map(new).collect();
            if !new.is_empty() {
                changed = true;
                let slots = Rc::make_mut(&mut self.slots);
                for (at, v) in new {
                    if v == Known::Any {
                        slots.remove(&at);
                    } else if let Some(b) = slots.get_mut(&at) {
                        b.0 = v;
                    }
                }
            }
        }
        changed
    }

    fn eval(&self, e: &Expr) -> Known {
        let wide = |e: &Expr| e.width().unwrap_or(64);
        match e {
            Expr::Const(_, v) => one(*v),
            Expr::Loc(l) => self.item(Item::Loc(*l)),
            Expr::Load(n, a) => match self.eval(a) {
                Known::Sp(off) => self.load(off, *n),
                _ => Known::Any,
            },
            Expr::Un(op, a) => match self.eval(a) {
                Known::Num(s) => numbers(s.iter().map(|v| eval::un(*op, wide(a), *v))),
                _ => Known::Any,
            },
            Expr::Bin(op, a, b) => {
                let w = wide(a);
                match (op, self.eval(a), self.eval(b)) {
                    (_, Known::Num(x), Known::Num(y)) if x.len() * y.len() <= NUMBERS * 4 => {
                        numbers(x.iter().flat_map(|x| y.iter().map(|y| eval::bin(*op, w, *x, *y))))
                    }
                    (BinOp::Add, Known::Sp(o), Known::Num(s)) | (BinOp::Add, Known::Num(s), Known::Sp(o))
                        if s.len() == 1 =>
                    {
                        Known::Sp(s.iter().fold(o, |o, v| o.wrapping_add(*v as u64 as i64)))
                    }
                    (BinOp::Sub, Known::Sp(o), Known::Num(s)) if s.len() == 1 => {
                        Known::Sp(s.iter().fold(o, |o, v| o.wrapping_sub(*v as u64 as i64)))
                    }
                    (BinOp::And, Known::Sp(o), Known::Num(s)) | (BinOp::And, Known::Num(s), Known::Sp(o))
                        if s.len() == 1 && s.iter().all(|m| *m as u64 | 15 == u64::MAX) =>
                    {
                        // The entry stack pointer leaves 8 when divided by 16.
                        let m = s.iter().fold(0, |_, m| *m as u64);
                        Known::Sp((o.wrapping_add(8) as u64 & m) as i64 - 8)
                    }
                    (BinOp::And, Known::Num(s), _) | (BinOp::And, _, Known::Num(s)) if s.iter().eq([&0]) => one(0),
                    (BinOp::Sub | BinOp::Xor, ..) if a == b => one(0),
                    _ => Known::Any,
                }
            }
            Expr::Cmp(op, a, b) => match (self.eval(a), self.eval(b)) {
                (Known::Num(x), Known::Num(y)) if x.len() * y.len() <= NUMBERS * 4 => {
                    let w = wide(a);
                    numbers(x.iter().flat_map(|x| y.iter().map(|y| eval::cmp(*op, w, *x, *y).into())))
                }
                _ => numbers([0, 1].into_iter()),
            },
            Expr::Ite(c, a, b) => match self.eval(c) {
                Known::Num(s) if s.len() == 1 => self.eval(if s.contains(&1) { a } else { b }),
                _ => match (self.eval(a), self.eval(b)) {
                    (Known::Num(x), Known::Num(y)) => numbers(x.union(&y).copied()),
                    (x, y) if x == y => x,
                    _ => Known::Any,
                },
            },
            Expr::Zext(_, a) => match self.eval(a) {
                Known::Num(s) => Known::Num(s),
                _ => Known::Any,
            },
            Expr::Sext(w, a) => match self.eval(a) {
                Known::Num(s) => numbers(s.iter().map(|v| eval::signed(wide(a), *v) as u128 & mask(*w))),
                _ => Known::Any,
            },
            Expr::Extract(hi, lo, a) => match self.eval(a) {
                Known::Num(s) => numbers(s.iter().map(|v| v >> lo & mask(hi - lo + 1))),
                _ => Known::Any,
            },
            Expr::Concat(a, b) => match (self.eval(a), self.eval(b)) {
                (Known::Num(x), Known::Num(y)) if x.len() * y.len() <= NUMBERS * 4 => {
                    let w = wide(b);
                    numbers(x.iter().flat_map(|x| y.iter().map(move |y| x << w | y)))
                }
                _ => Known::Any,
            },
        }
    }

    fn step(&mut self, s: &Stmt) {
        match s {
            Stmt::Set(l, e) => {
                let v = self.eval(e);
                self.set(*l, v);
            }
            Stmt::Havoc(l) => self.set(*l, if l.width() == 1 { numbers([0, 1].into_iter()) } else { Known::Any }),
            Stmt::Store { bytes, addr, value } => {
                if let Known::Sp(off) = self.eval(addr) {
                    let v = self.eval(value);
                    self.store(off, *bytes, v);
                }
            }
        }
    }

    fn call(&mut self, f: &Function) {
        let rsp = self.item(Item::Loc(Loc::Reg(RSP)));
        Rc::make_mut(&mut self.locs).retain(|l, _| kept(f.abi, *l) || matches!(l, Loc::Tmp(..)));
        if self.open {
            self.slots = Rc::default();
        } else if let Known::Sp(rsp) = rsp {
            Rc::make_mut(&mut self.slots).retain(|k, _| *k >= rsp.saturating_add(home(f.abi)));
        }
    }

    /// The targets of a block's end that are possible, by their number.
    fn ways(&self, t: &Term) -> Vec<usize> {
        match t {
            Term::Goto(_) | Term::Call(..) => vec![0],
            Term::If(c, ..) => match self.eval(c) {
                Known::Num(s) => [(1, 0), (0, 1)].iter().filter(|(v, _)| s.contains(v)).map(|x| x.1).collect(),
                _ => vec![0, 1],
            },
            Term::Switch(e, cases, _) => match self.eval(e) {
                Known::Num(s) => {
                    let of = |v: u128| cases.iter().position(|c| u128::from(c.0) == v).unwrap_or(cases.len());
                    s.iter().map(|v| of(*v)).collect::<BTreeSet<_>>().into_iter().collect()
                }
                _ => (0..=cases.len()).collect(),
            },
            Term::Ret(_) | Term::Trap(_) => vec![],
        }
    }
}

/// The values of the keys, where they are known.
type Values = Vec<Option<u128>>;
/// The item by which the ways part, and for each of its values the key.
type Split = (Option<Item>, Vec<(Option<u128>, Values)>);

/// How a node is reached.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum From {
    Entry,
    Call,
    Jump,
}

/// How much work may still go into covers.
struct Budget {
    steps: usize,
    until: Clock,
}

impl Budget {
    fn step(&mut self) -> Option<()> {
        self.steps = self.steps.checked_sub(1)?;
        // To ask for the time costs more than a small step.
        (!self.steps.is_multiple_of(64) || !self.until.over()).then_some(())
    }
}

/// A cover whose nodes are told apart by the values of `keys`, with what is known at each node. `None` if it would
/// have more than `limit` nodes, or if it is too much work.
fn explore(f: &Function, keys: &[Item], limit: usize, open: bool, budget: &mut Budget) -> Option<(Cover, Vec<Env>)> {
    // What comes after a call has a node of its own, as the sides meet there. A block that is also reached in another
    // way would have to be a meeting point then too.
    type Key = (From, usize, Values);
    let mut ids: HashMap<Key, usize> = HashMap::new();
    let mut nodes: Vec<(Key, Env)> = vec![];
    let start: Key = (From::Entry, 0, vec![None; keys.len()]);
    ids.insert(start.clone(), 0);
    nodes.push((start, Env::entry(f, open)));
    let mut todo = VecDeque::from([0]);
    // Where a way out of a node goes: the choices of one item, or a single one.
    let split = |env: &Env| -> Split {
        let vals: Vec<Known> = keys.iter().map(|k| env.item(*k)).collect();
        let single = |v: &Known| match v {
            Known::Num(s) if s.len() == 1 => s.first().copied(),
            _ => None,
        };
        let base: Vec<Option<u128>> = vals.iter().map(single).collect();
        for (n, v) in vals.iter().enumerate() {
            if let Known::Num(s) = v
                && s.len() > 1
            {
                let with = |v: &u128| {
                    let mut k = base.clone();
                    k[n] = Some(*v);
                    (Some(*v), k)
                };
                return (Some(keys[n]), s.iter().map(with).collect());
            }
        }
        (None, vec![(None, base)])
    };
    let after = |b: usize, env: &Env| {
        let mut env = env.clone();
        f.blocks[b].stmts.iter().for_each(|s| env.step(s));
        env
    };
    let from = |term: &Term| if matches!(term, Term::Call(..)) { From::Call } else { From::Jump };
    while let Some(n) = todo.pop_front() {
        budget.step()?;
        let ((_, b, _), env) = &nodes[n];
        let b = *b;
        let mut env = after(b, env);
        let term = f.blocks[b].term.as_ref()?;
        let ways = env.ways(term);
        if matches!(term, Term::Call(..)) {
            env.call(f);
        }
        let targets = term.targets();
        for w in ways {
            let (item, choices) = split(&env);
            for (v, key) in choices {
                let mut env = env.clone();
                if let (Some(i), Some(v)) = (item, v) {
                    env.put(i, one(v));
                }
                let key = (from(term), targets[w], key);
                let changed = match ids.get(&key) {
                    Some(m) => nodes[*m].1.join(&env).then_some(*m),
                    None => {
                        ids.insert(key.clone(), nodes.len());
                        nodes.push((key, env));
                        Some(nodes.len() - 1)
                    }
                };
                if nodes.len() > limit {
                    return None;
                }
                if let Some(m) = changed
                    && !todo.contains(&m)
                {
                    todo.push_back(m);
                }
            }
        }
    }
    let mut cover = Cover::default();
    for ((_, b, _), env) in &nodes {
        let term = f.blocks[*b].term.as_ref()?;
        let targets = term.targets();
        let mut env = after(*b, env);
        let ways = env.ways(term);
        if matches!(term, Term::Call(..)) {
            env.call(f);
        }
        let next = (0..targets.len())
            .map(|w| {
                if !ways.contains(&w) {
                    return Edge::Never;
                }
                let (item, choices) = split(&env);
                let id = |k: Vec<Option<u128>>| ids.get(&(from(term), targets[w], k)).copied();
                match item {
                    None => choices.into_iter().next().and_then(|c| id(c.1)).map_or(Edge::Never, Edge::To),
                    Some(i) => {
                        let cases =
                            choices.into_iter().filter_map(|(v, k)| Some(Case { value: v?, to: id(k)? })).collect();
                        Edge::By(i, cases, Box::new(Edge::Never))
                    }
                }
            })
            .collect();
        cover.nodes.push(Node { block: *b, next });
    }
    Some((cover, nodes.into_iter().map(|n| n.1).collect()))
}

/// The successors of each node.
pub fn successors(c: &Cover) -> Vec<Vec<usize>> {
    c.nodes
        .iter()
        .map(|n| {
            let mut out = vec![];
            n.next.iter().for_each(|e| targets(e, &mut |t| out.push(t)));
            out.sort_unstable();
            out.dedup();
            out
        })
        .collect()
}

/// The parts of a graph in which every node can be reached from every other one without passing `without`: for each
/// the node where it is entered, and all of its nodes.
pub fn components(next: &[Vec<usize>], without: &BTreeSet<usize>) -> Vec<(usize, BTreeSet<usize>)> {
    // Tarjan's components, without recursion.
    let n = next.len();
    let (mut index, mut low) = (vec![usize::MAX; n], vec![0; n]);
    let mut on = vec![false; n];
    let (mut stack, mut count) = (vec![], 0);
    let mut out = vec![];
    for root in 0..n {
        if index[root] != usize::MAX || without.contains(&root) {
            continue;
        }
        let mut work = vec![(root, 0)];
        while let Some((v, k)) = work.pop() {
            if k == 0 {
                index[v] = count;
                low[v] = count;
                count += 1;
                stack.push(v);
                on[v] = true;
            }
            let mut k = k;
            let mut down = None;
            while let Some(w) = next[v].get(k) {
                k += 1;
                if without.contains(w) {
                    continue;
                }
                if index[*w] == usize::MAX {
                    down = Some(*w);
                    break;
                }
                if on[*w] {
                    low[v] = low[v].min(index[*w]);
                }
            }
            if let Some(w) = down {
                work.push((v, k));
                work.push((w, 0));
                continue;
            }
            if let Some((p, _)) = work.last() {
                low[*p] = low[*p].min(low[v]);
            }
            if low[v] == index[v] {
                let mut part = BTreeSet::new();
                while let Some(w) = stack.pop() {
                    on[w] = false;
                    part.insert(w);
                    if w == v {
                        break;
                    }
                }
                if part.len() > 1 || next[v].contains(&v) {
                    // The first one that the search met is where the loop is entered.
                    out.push((v, part));
                }
            }
        }
    }
    out
}

/// The items at the start of a block that an expression at its end depends on.
fn sources(f: &Function, b: usize, env: &Env, e: &Expr) -> BTreeSet<Item> {
    // Forward: for each location what it depends on.
    let mut deps: BTreeMap<Item, BTreeSet<Item>> = BTreeMap::new();
    let mut env = env.clone();
    fn of(e: &Expr, env: &Env, deps: &BTreeMap<Item, BTreeSet<Item>>) -> BTreeSet<Item> {
        let mut out = BTreeSet::new();
        let mut see = |i: Item| match deps.get(&i) {
            Some(d) => out.extend(d.iter().copied()),
            None => {
                out.insert(i);
            }
        };
        e.visit(&mut |e| match e {
            Expr::Loc(l) => see(Item::Loc(*l)),
            Expr::Load(n, a) => {
                if let Known::Sp(off) = env.eval(a) {
                    see(Item::Slot(off, *n));
                }
            }
            _ => {}
        });
        out
    }
    for s in &f.blocks[b].stmts {
        match s {
            Stmt::Set(l, e) => {
                let d = of(e, &env, &deps);
                deps.insert(Item::Loc(*l), d);
            }
            Stmt::Havoc(l) => {
                deps.insert(Item::Loc(*l), BTreeSet::new());
            }
            Stmt::Store { bytes, addr, value } => {
                if let Known::Sp(off) = env.eval(addr) {
                    let d = of(value, &env, &deps);
                    deps.insert(Item::Slot(off, *bytes), d);
                }
            }
        }
        env.step(s);
    }
    of(e, &env, &deps)
}

/// What the search knows of one function before it starts.
pub struct Facts {
    /// The cover without copies (but for the entry).
    pub plain: Cover,
    /// Covers that tell more apart, from the simplest on.
    pub finer: Vec<Cover>,
    /// For each block the items that are used later.
    pub live: Vec<BTreeSet<Item>>,
    /// The same without the bytes on the stack that only a callee could use, as its arguments.
    pub read: Vec<BTreeSet<Item>>,
    /// For each block the distance of the stack pointer from that at the entry, at its end, if it is known.
    pub rsp: Vec<Option<i64>>,
    /// The frame, cut into the pieces in which it is used, and the bytes that are written.
    pub written: Vec<(i64, u8)>,
    pub pieces: BTreeSet<(i64, u8)>,
    /// Items that are compared somewhere, and the numbers they are compared with.
    pub compared: BTreeSet<Item>,
    pub numbers: BTreeSet<u128>,
    /// The sizes of loads, and the constant offsets in their addresses.
    pub loads: BTreeSet<(u8, i32)>,
    /// Small expressions of the function without loads. One side may keep the value of one that the other computes
    /// again and again.
    pub exprs: Vec<Expr>,
    /// What is compared somewhere, where it is more than two locations or a location and a number.
    pub tests: Vec<[Expr; 2]>,
    /// Whether a call gets an address in the frame.
    pub open: bool,
}

const NODES: usize = 3000;
/// So many nodes for a cover that tells more apart. A counter without a small bound soon needs more.
const COPIES: usize = 1000;
/// So many steps may be taken for the covers that are not plain, for all of them together.
const STEPS: usize = 40_000;

fn limit(f: &Function) -> usize {
    NODES.max(f.blocks.len() * 2 + 2)
}

/// The cover in which every block is one node, or few, and what is known at each of them.
fn plain(f: &Function, open: bool, until: Clock) -> Option<(Cover, Vec<Env>)> {
    let limit = limit(f);
    explore(f, &[], limit, open, &mut Budget { steps: limit * 64, until })
}

/// How many bytes of arguments a function finds on the stack, as far as it says so itself: it reads or writes them at a
/// constant distance.
pub fn own_args(f: &Function, until: Clock) -> u32 {
    let Some((plain, envs)) = plain(f, false, until) else { return 0 };
    let from = frame_end(f.abi, 0);
    let last = ranges(f, &plain, &envs).0.iter().map(|(off, n)| off.saturating_add((*n).into())).max();
    let n = u32::try_from(last.unwrap_or(from).saturating_sub(from).max(0)).unwrap_or(u32::MAX);
    if n > MOST_ARGS { 0 } else { n }
}

/// Whether a function calls another, or writes anywhere but to its frame without arguments.
pub fn writes(f: &Function, until: Clock) -> bool {
    let Some((plain, envs)) = plain(f, false, until) else { return true };
    let own = -(STACK as i64)..frame_end(f.abi, 0);
    plain.nodes.iter().zip(&envs).any(|(node, env)| {
        let b = &f.blocks[node.block];
        let mut env = env.clone();
        let mut out = matches!(b.term, Some(Term::Call(..)));
        for s in &b.stmts {
            if let Stmt::Store { bytes, addr, .. } = s {
                let inside = |o: i64| own.contains(&o) && own.contains(&(o + i64::from(*bytes) - 1));
                out |= !matches!(env.eval(addr), Known::Sp(o) if inside(o));
            }
            env.step(s);
        }
        out
    })
}

/// `args` is how many bytes of arguments on the stack belong to the frame.
///
/// Covers that are not plain are left out where the time in `finer` is over, and there is nothing at all if that in
/// `until` is.
pub fn facts(f: &Function, args: u32, until: Clock, finer: Clock) -> Option<Facts> {
    let end = frame_end(f.abi, args);
    let (mut simple, mut envs) = plain(f, false, until)?;
    let open = gives_away(f, &simple, &envs, end);
    if open {
        (simple, envs) = plain(f, true, until)?;
    }
    let plain = simple;
    let mut budget = Budget { steps: STEPS, until: finer };
    let next = successors(&plain);
    let inside: BTreeSet<usize> = components(&next, &BTreeSet::new()).into_iter().flat_map(|c| c.1).collect();
    let mut before: Vec<Vec<usize>> = vec![vec![]; next.len()];
    for (n, to) in next.iter().enumerate() {
        to.iter().for_each(|t| before[*t].push(n));
    }
    // What decides a branch inside of a loop, directly or through copies in earlier blocks of the loop.
    let mut deciding: BTreeSet<Item> = BTreeSet::new();
    let mut state: BTreeSet<Item> = BTreeSet::new();
    let mut compared = BTreeSet::new();
    let mut numbers = BTreeSet::new();
    for (n, node) in plain.nodes.iter().enumerate() {
        let (b, env) = (node.block, &envs[n]);
        let cond = match f.blocks[b].term.as_ref()? {
            Term::If(c, ..) => c,
            Term::Switch(c, ..) => c,
            _ => continue,
        };
        // A flag may have been set in an earlier block.
        let mut items = BTreeSet::new();
        let mut seen: BTreeSet<(usize, Item)> = BTreeSet::new();
        let mut from: BTreeSet<usize> = [b].into();
        let mut work: Vec<(usize, Item)> = sources(f, b, env, cond).into_iter().map(|i| (n, i)).collect();
        while let Some((at, i)) = work.pop() {
            if !seen.insert((at, i)) || seen.len() > 200 {
                continue;
            }
            if i.width() > 1 {
                items.insert(i);
            }
            match i {
                Item::Loc(l) if l.width() == 1 || matches!(l, Loc::Tmp(..)) => {
                    for p in &before[at] {
                        from.insert(plain.nodes[*p].block);
                        let more = sources(f, plain.nodes[*p].block, &envs[*p], &Expr::Loc(l));
                        work.extend(more.into_iter().map(|i| (*p, i)));
                    }
                }
                _ => {}
            }
        }
        compared.extend(items.iter().copied());
        if inside.contains(&n) {
            for i in items {
                deciding.insert(i);
                if matches!(env.item(i), Known::Num(s) if s.len() > 1) && i.width() > 1 {
                    state.insert(i);
                }
            }
        }
        let mut see = |e: &Expr| {
            e.visit(&mut |e| {
                if let Expr::Cmp(_, a, b) = e {
                    for x in [a, b] {
                        if let Expr::Const(_, v) = &**x {
                            numbers.insert(*v);
                        }
                    }
                }
            });
        };
        see(cond);
        for s in from.iter().flat_map(|b| &f.blocks[*b].stmts) {
            if let Stmt::Set(_, e) = s {
                see(e);
            }
        }
    }
    deciding.retain(|i| i.width() > 1);
    let mut covers: Vec<Cover> = vec![];
    let single = deciding.clone();
    for keys in [state, deciding] {
        let keys: Vec<Item> = keys.into_iter().collect();
        if keys.is_empty() || keys.len() > 24 {
            continue;
        }
        if let Some((c, _)) = explore(f, &keys, COPIES, open, &mut budget)
            && c != plain
            && !covers.contains(&c)
        {
            covers.push(c);
        }
    }
    // A counter with a bound next to one without: only the first can be told apart.
    let mut keys: Vec<Item> = vec![];
    let mut best: Option<Cover> = None;
    for i in single.into_iter().take(24) {
        keys.push(i);
        match explore(f, &keys, COPIES, open, &mut budget) {
            Some((c, _)) if c != plain => best = Some(c),
            _ => {
                keys.pop();
            }
        }
    }
    covers.extend(best.filter(|c| !covers.contains(c)));
    let (live, written, pieces) = liveness(f, &plain, &envs, end, true);
    let (read, ..) = liveness(f, &plain, &envs, end, false);
    let mut ends: Vec<BTreeSet<Option<i64>>> = vec![BTreeSet::new(); f.blocks.len()];
    for (node, env) in plain.nodes.iter().zip(&envs) {
        let mut env = env.clone();
        f.blocks[node.block].stmts.iter().for_each(|s| env.step(s));
        let rsp = env.item(Item::Loc(Loc::Reg(RSP)));
        ends[node.block].insert(if let Known::Sp(o) = rsp { Some(o) } else { None });
    }
    let rsp = ends.iter().map(|e| if e.len() == 1 { e.first().copied().flatten() } else { None }).collect();
    let loads = loads(f);
    let (exprs, tests) = (exprs(f), tests(f));
    Some(Facts { plain, finer: covers, live, read, rsp, written, pieces, compared, numbers, loads, exprs, tests, open })
}

fn gives_away(f: &Function, plain: &Cover, envs: &[Env], end: i64) -> bool {
    plain.nodes.iter().zip(envs).any(|(node, env)| {
        let b = &f.blocks[node.block];
        if !matches!(b.term, Some(Term::Call(..))) {
            return false;
        }
        let mut env = env.clone();
        b.stmts.iter().for_each(|s| env.step(s));
        arguments(f.abi).into_iter().any(|l| matches!(env.item(Item::Loc(l)), Known::Sp(o) if o < end))
    })
}

/// Whether an expression has a location in it, or `None` if it has a load or more nodes than are left.
fn small(e: &Expr, left: &mut u32) -> Option<bool> {
    *left = left.checked_sub(1)?;
    let mut both = |a: &Expr, b: &Expr| Some(small(a, left)? | small(b, left)?);
    match e {
        Expr::Const(..) => Some(false),
        Expr::Loc(_) => Some(true),
        Expr::Bin(_, a, b) | Expr::Concat(a, b) => both(a, b),
        Expr::Un(_, a) | Expr::Zext(_, a) | Expr::Sext(_, a) | Expr::Extract(_, _, a) => small(a, left),
        Expr::Load(..) | Expr::Cmp(..) | Expr::Ite(..) => None,
    }
}

fn exprs(f: &Function) -> Vec<Expr> {
    let mut out: Vec<Expr> = vec![];
    // A vector register that is filled with copies of a byte is a concatenation of many parts. There are as many of
    // these in code that shuffles vectors, so they must not take the place of the others.
    let mut cats: Vec<Expr> = vec![];
    let mut see = |e: &Expr| {
        e.visit(&mut |e| {
            let (list, size, most) = match e {
                Expr::Bin(..) | Expr::Zext(..) | Expr::Sext(..) | Expr::Extract(..) => (&mut out, 9, 96),
                Expr::Concat(..) if matches!(e.width(), Ok(32 | 64 | 128)) => (&mut cats, 50, 48),
                _ => return,
            };
            let mut left = size;
            if list.len() < most && small(e, &mut left) == Some(true) && left < size - 2 && !list.contains(e) {
                list.push(e.clone());
            }
        });
    };
    for b in &f.blocks {
        for s in &b.stmts {
            if let Stmt::Set(_, e) | Stmt::Store { value: e, .. } = s {
                see(e);
            }
        }
        if let Some(Term::If(e, ..) | Term::Switch(e, ..)) = &b.term {
            see(e);
        }
    }
    out.extend(cats);
    out
}

fn tests(f: &Function) -> Vec<[Expr; 2]> {
    let mut out: Vec<[Expr; 2]> = vec![];
    let mut see = |e: &Expr| {
        e.visit(&mut |e| {
            let Expr::Cmp(_, a, b) = e else { return };
            let plain = |e: &Expr| matches!(e, Expr::Const(..) | Expr::Loc(_));
            let mut left = 12;
            let (x, y) = (small(a, &mut left), small(b, &mut left));
            let pair = [(**a).clone(), (**b).clone()];
            let new = out.len() < 32 && a.width().is_ok_and(|w| w >= 8) && !out.contains(&pair);
            if new && !(plain(a) && plain(b)) && x.zip(y).is_some_and(|(x, y)| x | y) {
                out.push(pair);
            }
        });
    };
    for b in &f.blocks {
        for s in &b.stmts {
            if let Stmt::Set(_, e) = s {
                see(e);
            }
        }
        if let Some(Term::If(e, ..)) = &b.term {
            see(e);
        }
    }
    out
}

fn loads(f: &Function) -> BTreeSet<(u8, i32)> {
    let mut out = BTreeSet::new();
    let mut see = |e: &Expr| {
        e.visit(&mut |e| {
            if let Expr::Load(n, a) = e {
                let off = match &**a {
                    Expr::Bin(BinOp::Add, _, b) => match &**b {
                        Expr::Const(_, v) => i32::try_from(*v as u64 as i64).unwrap_or(0),
                        _ => 0,
                    },
                    _ => 0,
                };
                // A pointer is often one element before or after the one that was loaded.
                for d in [0, 1, -1, i32::from(*n), -i32::from(*n)] {
                    out.insert((*n, off.saturating_add(d)));
                }
            }
        });
    };
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        if let Stmt::Set(_, e) | Stmt::Store { value: e, .. } = s {
            see(e);
        }
    }
    out
}

/// The accesses of an expression to constant places of the frame, and the locations in it.
fn uses(e: &Expr, env: &Env, f: &mut impl FnMut(Item)) {
    e.visit(&mut |e| match e {
        Expr::Loc(l) => f(Item::Loc(*l)),
        Expr::Load(n, a) => {
            if let Known::Sp(off) = env.eval(a) {
                f(Item::Slot(off, *n));
            }
        }
        _ => {}
    });
}

/// What is live at the start of each block, what is written, and all pieces.
type Frame = (Vec<BTreeSet<Item>>, Vec<(i64, u8)>, BTreeSet<(i64, u8)>);

/// What a statement reads, and where in the frame it stores.
type Step = (Vec<Item>, Option<i64>);

/// Accesses to the frame: where they begin, and how many bytes they have.
type Ranges = BTreeSet<(i64, u8)>;

/// The bytes that a function uses at a constant distance from the stack pointer, and among them those that it writes.
fn ranges(f: &Function, plain: &Cover, envs: &[Env]) -> (Ranges, Ranges) {
    let (mut ranges, mut written) = (Ranges::new(), Ranges::new());
    for (n, node) in plain.nodes.iter().enumerate() {
        let mut env = envs[n].clone();
        let b = &f.blocks[node.block];
        for s in &b.stmts {
            let mut see = |i: Item| {
                if let Item::Slot(off, n) = i {
                    ranges.insert((off, n));
                }
            };
            match s {
                Stmt::Set(_, e) => uses(e, &env, &mut see),
                Stmt::Store { bytes, addr, value } => {
                    uses(addr, &env, &mut see);
                    uses(value, &env, &mut see);
                    if let Known::Sp(off) = env.eval(addr) {
                        see(Item::Slot(off, *bytes));
                        written.insert((off, *bytes));
                    }
                }
                Stmt::Havoc(_) => {}
            }
            env.step(s);
        }
        if let Some(Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e)) = &b.term {
            uses(e, &env, &mut |i| {
                if let Item::Slot(off, n) = i {
                    ranges.insert((off, n));
                }
            });
        }
    }
    (ranges, written)
}

/// Up to `end` it is the frame. With `given` everything on the stack at a call that could be an argument is used by it.
fn liveness(f: &Function, plain: &Cover, envs: &[Env], end: i64, given: bool) -> Frame {
    let frame = |off: i64| (-(STACK as i64)..end).contains(&off);
    let (ranges, written) = ranges(f, plain, envs);
    // The pieces of the frame: cut wherever an access begins or ends.
    let mut edges = BTreeSet::from([0, end]);
    for (off, n) in &ranges {
        edges.extend([*off, off + i64::from(*n)]);
    }
    let pieces = |off: i64, n: u8| -> Vec<Item> {
        let last = off + i64::from(n);
        let mut at: Vec<i64> = edges.range(off..=last).copied().collect();
        at.retain(|a| *a <= end);
        at.windows(2).filter(|w| frame(w[0])).map(|w| Item::Slot(w[0], (w[1] - w[0]) as u8)).collect()
    };
    let mut live: Vec<BTreeSet<Item>> = vec![BTreeSet::new(); f.blocks.len()];
    // What all nodes of a block know. If a loop leads back to the first block, the entry does not count.
    let mut env_of: HashMap<usize, Env> = HashMap::new();
    for (n, e) in plain.nodes.iter().zip(envs).skip(1) {
        env_of
            .entry(n.block)
            .and_modify(|old| {
                old.join(e);
            })
            .or_insert_with(|| e.clone());
    }
    if let Some(e) = envs.first() {
        env_of.entry(0).or_insert_with(|| e.clone());
    }
    // What each statement does with what is known before it, and what is known at the end of the block. Not all that is
    // known before each statement: in a long block that is as much as the square of its length.
    let of = |(b, mut env): (usize, Env)| {
        let step = |s: &Stmt| {
            let (mut read, mut to) = (vec![], None);
            match s {
                Stmt::Set(_, e) => uses(e, &env, &mut |i| read.push(i)),
                Stmt::Store { addr, value, .. } => {
                    if let Known::Sp(off) = env.eval(addr) {
                        to = Some(off);
                    }
                    uses(addr, &env, &mut |i| read.push(i));
                    uses(value, &env, &mut |i| read.push(i));
                }
                Stmt::Havoc(_) => {}
            }
            env.step(s);
            (read, to)
        };
        let steps: Vec<Step> = f.blocks[b].stmts.iter().map(step).collect();
        (b, (env, steps))
    };
    let env_of: HashMap<usize, (Env, Vec<Step>)> = env_of.into_iter().map(of).collect();
    let mut changed = true;
    let mut rounds = 0;
    while changed && rounds < 200 {
        changed = false;
        rounds += 1;
        for b in (0..f.blocks.len()).rev() {
            let Some((env, steps)) = env_of.get(&b) else { continue };
            let block = &f.blocks[b];
            let Some(term) = &block.term else { continue };
            let mut out: BTreeSet<Item> = term.targets().iter().flat_map(|t| live[*t].iter().copied()).collect();
            let add = |out: &mut BTreeSet<Item>, i: Item| match i {
                Item::Slot(off, n) => out.extend(pieces(off, n)),
                i => {
                    out.insert(i);
                }
            };
            let regs = |rs: &[u8]| rs.iter().map(|r| Item::Loc(Loc::Reg(*r))).collect::<Vec<_>>();
            if matches!(term, Term::Ret(_) | Term::Trap(_)) {
                // What the function leaves in its own arguments.
                let own = written.iter().filter(|w| w.0 + i64::from(w.1) > frame_end(f.abi, 0));
                own.for_each(|(off, n)| add(&mut out, Item::Slot(*off, *n)));
            }
            match term {
                Term::Ret(_) => {
                    out.extend(preserved(f.abi).map(Item::Loc));
                    out.extend(regs(&[0, 2]));
                    out.extend([0, 1].map(|x| Item::Loc(Loc::Xmm(x))));
                    out.extend(Flag::ALL.map(|x| Item::Loc(Loc::Flag(x))));
                }
                Term::Call(..) => {
                    // A register that is not the same before the call is not the same after it. So those that are
                    // used after it matter before it, except for the results.
                    for r in crate::kernel::results() {
                        out.remove(&Item::Loc(r));
                    }
                    out.extend(arguments(f.abi).into_iter().map(Item::Loc));
                    if let Known::Sp(rsp) = env.item(Item::Loc(Loc::Reg(RSP))) {
                        // What is read afterwards below this is what the callee has left.
                        let own = rsp.saturating_add(home(f.abi));
                        out.retain(|i| !matches!(i, Item::Slot(off, _) if *off < own));
                        // No argument lies at the return address or above it, unless that is off the stack.
                        let could = |w: &&(i64, u8)| given && w.0 >= own && (w.0 < 0 || rsp > 0);
                        for (off, n) in written.iter().filter(could) {
                            add(&mut out, Item::Slot(*off, *n));
                        }
                    }
                }
                _ => {}
            }
            if let Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e) = term {
                uses(e, env, &mut |i| add(&mut out, i));
            }
            for (s, (read, to)) in block.stmts.iter().zip(steps).rev() {
                match s {
                    Stmt::Set(l, _) | Stmt::Havoc(l) => {
                        out.remove(&Item::Loc(*l));
                    }
                    Stmt::Store { bytes, .. } => {
                        for p in to.iter().flat_map(|off| pieces(*off, *bytes)) {
                            out.remove(&p);
                        }
                    }
                }
                read.iter().for_each(|i| add(&mut out, *i));
            }
            out.insert(Item::Loc(Loc::Reg(RSP)));
            out.retain(|i| !matches!(i, Item::Loc(Loc::Base(_))));
            if out != live[b] {
                live[b] = out;
                changed = true;
            }
        }
    }
    let all = ranges
        .iter()
        .flat_map(|(o, n)| pieces(*o, *n))
        .filter_map(|i| match i {
            Item::Slot(o, n) => Some((o, n)),
            Item::Loc(_) | Item::At(..) => None,
        })
        .collect();
    (live, written.into_iter().filter(|(o, _)| frame(*o)).collect(), all)
}
