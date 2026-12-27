//! Follows variables that hold constants through the control flow.
//!
//! A flattened function keeps the number of its next step in a variable, and a dispatcher branches on it. Here
//! the function is run on what is known of such variables: a block is copied for each set of constants with
//! which it is reached, and in each copy the branches on them are decided. The dispatcher disappears, and what
//! remains is the control flow from before. The same takes out flags that are set in one place and tested in
//! the next.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use firefly_ir::{Block, Expr, Function, Loc, Stmt, Term, eval, mask};

use crate::frame::clobber;
use crate::{Options, size, tidy};

type Env = BTreeMap<Loc, u128>;

pub struct Unflattened {
    pub function: Function,
    /// A variable was compared with three or more constants: a dispatcher, not a flag.
    pub dispatcher: bool,
}

/// `None`: there is nothing of that kind, or following it makes the function longer.
pub fn unflatten(f: &Function, options: &Options) -> Option<Unflattened> {
    let before = size(f);
    let weight = |f: &Function| size(f).nodes + 4 * f.blocks.len();
    let mut tried: Vec<BTreeSet<Loc>> = Vec::new();
    for kind in [Kind::Constants, Kind::Flags, Kind::Arithmetic] {
        let vars = states(f, kind);
        if vars.is_empty() || tried.contains(&vars) {
            continue;
        }
        let limit = 64 + 4 * before.blocks;
        if let Some(g) = specialise(f, &vars, limit)
            && let Some(g) = crate::round(&g, options)
            && weight(&g.0) < weight(f)
        {
            return Some(Unflattened { function: g.0, dispatcher: tested(f, &vars) >= 3 });
        }
        tried.push(vars);
    }
    None
}

/// Which variables are followed.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// Those that are set to nothing but constants.
    Constants,
    /// Those that are set to a constant somewhere and never depend on themselves: what `a && b` leaves behind. The
    /// counter of a loop is none of them; following it would take every round apart.
    Flags,
    /// All that are set to a constant somewhere: a state can be computed from the one before.
    Arithmetic,
}

/// With how many constants the variables are compared.
fn tested(f: &Function, vars: &BTreeSet<Loc>) -> usize {
    let mut seen = HashSet::new();
    for b in &f.blocks {
        match &b.term {
            Some(Term::If(e, ..)) => e.visit(&mut |e| {
                if let Expr::Cmp(_, a, b) = e
                    && let (Expr::Loc(l), Expr::Const(_, c)) = (&**a, &**b)
                    && vars.contains(l)
                {
                    seen.insert(*c);
                }
            }),
            Some(Term::Switch(_, cases, _)) => seen.extend(cases.iter().map(|c| u128::from(c.0))),
            _ => {}
        }
    }
    seen.len()
}

/// A constant, or a choice between constants.
fn constants(e: &Expr) -> bool {
    match e {
        Expr::Const(..) => true,
        Expr::Ite(_, a, b) => constants(a) && constants(b),
        _ => false,
    }
}

/// Variables of this kind that decide branches.
fn states(f: &Function, kind: Kind) -> BTreeSet<Loc> {
    let mut set: HashMap<Loc, Vec<&Expr>> = HashMap::new();
    let mut lost = HashSet::new();
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        match s {
            Stmt::Set(l, e) => set.entry(*l).or_default().push(e),
            Stmt::Havoc(l) => {
                lost.insert(*l);
            }
            Stmt::Store { .. } => {}
        }
    }
    // What the branches depend on.
    let mut work: Vec<&Expr> = Vec::new();
    for b in &f.blocks {
        if let Some(Term::If(e, ..) | Term::Switch(e, ..)) = &b.term {
            work.push(e);
        }
    }
    let mut decide = BTreeSet::new();
    while let Some(e) = work.pop() {
        e.visit(&mut |e| {
            if let Expr::Loc(l) = e
                && decide.insert(*l)
            {
                work.extend(set.get(l).into_iter().flatten());
            }
        });
    }
    let mut out: BTreeSet<Loc> =
        decide.into_iter().filter(|l| set.contains_key(l) && !lost.contains(l) && *l != Loc::Reg(4)).collect();
    if kind == Kind::Flags {
        let circular = circular(&set);
        out.retain(|l| !circular.contains(l));
    }
    loop {
        let good = |l: &Loc| {
            let all = &set[l];
            let simple = |e: &Expr| constants(e) || matches!(e, Expr::Loc(m) if out.contains(m));
            if kind == Kind::Constants { all.iter().all(|e| simple(e)) } else { all.iter().any(|e| simple(e)) }
        };
        let next: BTreeSet<Loc> = out.iter().copied().filter(good).collect();
        if next == out {
            // Copies that only copy each other hold no constant.
            let some = out.iter().any(|l| set[l].iter().any(|e| constants(e)));
            return if some { out } else { BTreeSet::new() };
        }
        out = next;
    }
}

/// The variables whose new value is made from an older one of them, directly or by way of others.
fn circular(set: &HashMap<Loc, Vec<&Expr>>) -> HashSet<Loc> {
    let all: Vec<Loc> = set.keys().copied().collect();
    let number: HashMap<Loc, usize> = all.iter().enumerate().map(|(n, l)| (*l, n)).collect();
    let (mut from, mut to) = (vec![Vec::new(); all.len()], vec![Vec::new(); all.len()]);
    for (n, l) in all.iter().enumerate() {
        for e in &set[l] {
            e.visit(&mut |e| {
                if let Expr::Loc(m) = e
                    && let Some(m) = number.get(m)
                {
                    from[n].push(*m);
                    to[*m].push(n);
                }
            });
        }
    }
    // One walk along the arrows gives the order for one against them, which stays inside of a circle.
    let mut order = Vec::new();
    let mut seen = vec![false; all.len()];
    for start in 0..all.len() {
        let mut path = vec![(start, 0)];
        while let Some((n, next)) = path.pop() {
            if next == 0 && std::mem::replace(&mut seen[n], true) {
                continue;
            }
            match from[n].get(next) {
                Some(m) => path.extend([(n, next + 1), (*m, 0)]),
                None => order.push(n),
            }
        }
    }
    let mut out = HashSet::new();
    let mut seen = vec![false; all.len()];
    for start in order.into_iter().rev() {
        let mut circle = Vec::new();
        let mut work = vec![start];
        while let Some(n) = work.pop() {
            if !std::mem::replace(&mut seen[n], true) {
                circle.push(n);
                work.extend(&to[n]);
            }
        }
        if circle.len() > 1 || circle.first().is_some_and(|n| from[*n].contains(n)) {
            out.extend(circle.into_iter().map(|n| all[n]));
        }
    }
    out
}

/// The expression with what is known put in, and computed where nothing else is left.
fn fold(e: &Expr, env: &Env) -> Expr {
    let r = |e: &Expr| fold(e, env);
    let num = |e: &Expr| if let Expr::Const(w, c) = e { Some((*w, *c)) } else { None };
    match e {
        Expr::Loc(l) => env.get(l).map_or_else(|| e.clone(), |c| Expr::Const(l.width(), *c)),
        Expr::Const(..) => e.clone(),
        Expr::Load(n, a) => Expr::load(*n, r(a)),
        Expr::Un(op, a) => {
            let a = r(a);
            num(&a).map_or_else(|| Expr::un(*op, a.clone()), |(w, c)| Expr::Const(w, eval::un(*op, w, c)))
        }
        Expr::Bin(op, a, b) => {
            let (a, b) = (r(a), r(b));
            match (num(&a), num(&b)) {
                (Some((w, x)), Some((_, y))) => Expr::Const(w, eval::bin(*op, w, x, y)),
                _ => Expr::bin(*op, a, b),
            }
        }
        Expr::Cmp(op, a, b) => {
            let (a, b) = (r(a), r(b));
            match (num(&a), num(&b)) {
                (Some((w, x)), Some((_, y))) => Expr::Const(1, eval::cmp(*op, w, x, y).into()),
                _ => Expr::cmp(*op, a, b),
            }
        }
        Expr::Ite(c, a, b) => {
            let c = r(c);
            match num(&c) {
                Some((_, 1)) => r(a),
                Some(_) => r(b),
                None => Expr::ite(c, r(a), r(b)),
            }
        }
        Expr::Zext(w, a) => {
            let a = r(a);
            num(&a).map_or_else(|| Expr::zext(*w, a.clone()), |(_, c)| Expr::Const(*w, c))
        }
        Expr::Sext(w, a) => {
            let a = r(a);
            num(&a).map_or_else(
                || Expr::sext(*w, a.clone()),
                |(v, c)| Expr::Const(*w, eval::signed(v, c) as u128 & mask(*w)),
            )
        }
        Expr::Extract(hi, lo, a) => {
            let a = r(a);
            let w = hi - lo + 1;
            num(&a).map_or_else(|| Expr::extract(*hi, *lo, a.clone()), |(_, c)| Expr::Const(w, (c >> lo) & mask(w)))
        }
        Expr::Concat(a, b) => {
            let (a, b) = (r(a), r(b));
            match (num(&a), num(&b)) {
                (Some((v, x)), Some((w, y))) => Expr::Const(v + w, x << w | y),
                _ => Expr::concat(a, b),
            }
        }
    }
}

/// A point in the old function with what is known there.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Point {
    block: usize,
    stmt: usize,
    env: Env,
    /// Set first: the choice that led here.
    first: Option<(Loc, u128)>,
}

struct Copier<'a> {
    f: &'a Function,
    vars: &'a BTreeSet<Loc>,
    live: Vec<HashSet<Loc>>,
    ids: HashMap<Point, usize>,
    work: Vec<Point>,
}

impl Copier<'_> {
    fn id(&mut self, p: Point) -> usize {
        let n = self.ids.len();
        *self.ids.entry(p).or_insert_with_key(|p| {
            self.work.push(p.clone());
            n
        })
    }

    /// The copy of a block for what is known. Blocks that do nothing but decide are passed over at once.
    fn enter(&mut self, mut block: usize, mut env: Env) -> usize {
        // A circle of such blocks is an endless loop; it ends here after a few rounds.
        for _ in 0..4 * self.f.blocks.len() {
            env.retain(|l, _| !matches!(l, Loc::Tmp(..)) || self.live[block].contains(l));
            let Some(next) = self.pass(block, &env) else { break };
            (block, env) = next;
        }
        env.retain(|l, _| !matches!(l, Loc::Tmp(..)) || self.live[block].contains(l));
        self.id(Point { block, stmt: 0, env, first: None })
    }

    /// Where the block leads if it only sets temporaries to constants and goes one way.
    fn pass(&self, block: usize, env: &Env) -> Option<(usize, Env)> {
        let mut env = env.clone();
        for s in &self.f.blocks[block].stmts {
            match s {
                Stmt::Set(l @ Loc::Tmp(..), e) if self.vars.contains(l) => match fold(e, &env) {
                    Expr::Const(_, c) => env.insert(*l, c),
                    _ => return None,
                },
                _ => return None,
            };
        }
        match self.f.blocks[block].term.as_ref()? {
            Term::Goto(t) => Some((*t, env)),
            Term::If(c, a, b) => match fold(c, &env) {
                Expr::Const(_, c) => Some((if c == 1 { *a } else { *b }, env)),
                _ => None,
            },
            Term::Switch(e, cases, other) => match fold(e, &env) {
                Expr::Const(_, v) => Some((cases.iter().find(|c| u128::from(c.0) == v).map_or(*other, |c| c.1), env)),
                _ => None,
            },
            _ => None,
        }
    }

    fn copy(&mut self, p: Point) -> Block {
        let old = &self.f.blocks[p.block];
        let mut env = p.env;
        let mut stmts = Vec::new();
        if let Some((l, c)) = p.first {
            stmts.push(Stmt::Set(l, Expr::Const(l.width(), c)));
        }
        let addr = if p.stmt == 0 { old.addr } else { None };
        for (i, s) in old.stmts.iter().enumerate().skip(p.stmt) {
            match s {
                Stmt::Set(l, e) => {
                    let e = fold(e, &env);
                    if self.vars.contains(l) {
                        if let Expr::Ite(c, a, b) = &e
                            && let (Expr::Const(_, x), Expr::Const(_, y)) = (&**a, &**b)
                        {
                            let mut way = |x: u128| {
                                let mut env = env.clone();
                                env.insert(*l, x);
                                self.id(Point { block: p.block, stmt: i + 1, env, first: Some((*l, x)) })
                            };
                            let term = Term::If((**c).clone(), way(*x), way(*y));
                            return Block { addr, stmts, term: Some(term) };
                        }
                        match &e {
                            Expr::Const(_, c) => env.insert(*l, *c),
                            _ => env.remove(l),
                        };
                    }
                    stmts.push(Stmt::Set(*l, e));
                }
                Stmt::Store { bytes, addr, value } => {
                    stmts.push(Stmt::Store { bytes: *bytes, addr: fold(addr, &env), value: fold(value, &env) });
                }
                Stmt::Havoc(l) => {
                    env.remove(l);
                    stmts.push(s.clone());
                }
            }
        }
        let term = match old.term.as_ref() {
            Some(Term::Goto(t)) => Term::Goto(self.enter(*t, env)),
            Some(Term::If(c, a, b)) => match fold(c, &env) {
                Expr::Const(_, c) => Term::Goto(self.enter(if c == 1 { *a } else { *b }, env)),
                c => {
                    let (a, b) = (self.enter(*a, env.clone()), self.enter(*b, env));
                    Term::If(c, a, b)
                }
            },
            Some(Term::Switch(e, cases, other)) => match fold(e, &env) {
                Expr::Const(_, v) => {
                    let t = cases.iter().find(|c| u128::from(c.0) == v).map_or(*other, |c| c.1);
                    Term::Goto(self.enter(t, env))
                }
                e => {
                    let cases = cases.iter().map(|c| (c.0, self.enter(c.1, env.clone()))).collect();
                    Term::Switch(e, cases, self.enter(*other, env))
                }
            },
            Some(Term::Call(e, t)) => {
                let e = fold(e, &env);
                clobber(self.f.abi, |l| {
                    env.remove(&l);
                });
                Term::Call(e, self.enter(*t, env))
            }
            Some(Term::Ret(e)) => Term::Ret(fold(e, &env)),
            Some(Term::Trap(n)) => Term::Trap(*n),
            None => Term::Trap(0),
        };
        Block { addr, stmts, term: Some(term) }
    }
}

fn specialise(f: &Function, vars: &BTreeSet<Loc>, limit: usize) -> Option<Function> {
    let mut c = Copier { f, vars, live: tidy::live_temporaries(f), ids: HashMap::new(), work: Vec::new() };
    c.id(Point { block: 0, stmt: 0, env: Env::new(), first: None });
    let mut blocks: Vec<Option<Block>> = Vec::new();
    while let Some(p) = c.work.pop() {
        let id = c.ids[&p];
        let b = c.copy(p);
        if c.ids.len() > limit {
            return None;
        }
        blocks.resize(blocks.len().max(id + 1), None);
        blocks[id] = Some(b);
    }
    let blocks = blocks.into_iter().collect::<Option<Vec<_>>>()?;
    Some(Function { blocks, ..f.clone() })
}
