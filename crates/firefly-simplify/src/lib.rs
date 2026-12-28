//! Firefly's own simplifier. It needs no model: it finds the values a function computes, brings them into a
//! short form, takes out branches that always go one way, follows the state of a flattened function to its real
//! control flow, and writes down what is left.
//!
//! What it returns is a proposal like that of any agent. Whether it does the same as the original is decided by
//! the prover and nobody else.

mod emit;
mod frame;
mod graph;
mod local;
mod mba;
mod narrow;
mod ssa;
#[cfg(test)]
mod testing;
mod tidy;
mod unflatten;

use std::collections::{BTreeSet, HashMap};
use std::time::{Duration, Instant};

pub use emit::{common_dominator, dominators};
use firefly_ir::{Expr, Flag, Function, Loc, Seg, Stmt, Term, UnOp};
use graph::{Graph, V};
pub use local::local;
pub use narrow::class;
pub use ssa::order;
pub use tidy::{Taken, join, live_after, live_temporaries, loops, number, over, reads, sweep, sweep_for, with};

/// Answers whether a condition is the same in every state. It may say that it does not know.
pub trait Oracle {
    /// `Some(b)`: under the assumptions (1 bit each) the condition is always `b`. Temporaries in the expressions
    /// stand for any value.
    fn always(&mut self, assumptions: &[Expr], condition: &Expr) -> Option<bool>;
}

/// An oracle that knows nothing.
pub struct Nobody;

impl Oracle for Nobody {
    fn always(&mut self, _: &[Expr], _: &Expr) -> Option<bool> {
        None
    }
}

#[derive(Clone, Debug)]
pub struct Options {
    /// Bring mixed boolean and arithmetic expressions into a short form.
    pub mba: bool,
    /// Follow states of a dispatcher.
    pub unflatten: bool,
    /// Turn stack slots into temporaries where nothing else can reach the frame.
    pub promote_frame: bool,
    /// Keep what is stored at or above `rsp` at a call: it may be an argument.
    pub keep_stack_arguments: bool,
    pub returns_rdx: bool,
    pub returns_xmm0: bool,
    pub time: Duration,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            mba: true,
            unflatten: true,
            promote_frame: true,
            keep_stack_arguments: true,
            returns_rdx: true,
            returns_xmm0: true,
            time: Duration::from_secs(20),
        }
    }
}

/// What was found and taken out.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Pattern {
    OpaquePredicate,
    /// A branch on a flag that was set to a constant on the way.
    KnownBranch,
    Flattening,
    Mba,
    DeadCode,
    StackSlots,
}

impl Pattern {
    pub fn name(self) -> &'static str {
        match self {
            Pattern::OpaquePredicate => "opaque-predicate",
            Pattern::KnownBranch => "known-branch",
            Pattern::Flattening => "flattening",
            Pattern::Mba => "mba",
            Pattern::DeadCode => "dead-code",
            Pattern::StackSlots => "stack-slots",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Outcome {
    pub function: Function,
    pub patterns: BTreeSet<Pattern>,
}

/// How much there is to read in a function: blocks, and the nodes of all expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Size {
    pub blocks: usize,
    pub statements: usize,
    pub nodes: usize,
}

pub fn size(f: &Function) -> Size {
    let mut nodes = 0;
    let mut statements = 0;
    for b in &f.blocks {
        for s in &b.stmts {
            statements += 1;
            nodes += 1;
            tidy::read_by(s).into_iter().for_each(|e| e.visit(&mut |_| nodes += 1));
        }
        nodes += 1;
        if let Some(e) = b.term.as_ref().and_then(tidy::read_at_end) {
            e.visit(&mut |_| nodes += 1);
        }
    }
    Size { blocks: f.blocks.len(), statements, nodes }
}

/// Functions with more statements than this are left alone.
const STATEMENTS: usize = 60_000;
const ROUNDS: usize = 12;
/// The work is recursive over values, which may be as deep as a function is long.
const STACK: usize = 1 << 30;

/// Simplifies a function that passes [`Function::check`]. `None`: nothing was found, or the function is too
/// large.
pub fn simplify(f: &Function, options: &Options, oracle: &mut (dyn Oracle + Send)) -> Option<Outcome> {
    if size(f).statements > STATEMENTS {
        return None;
    }
    let out = on_deep_stack(|| rounds(f, options, oracle))??;
    (out.function.blocks != f.blocks).then_some(out)
}

/// Runs on a thread with a stack of its own. `None`: the work panicked.
fn on_deep_stack<T: Send>(work: impl FnOnce() -> T + Send) -> Option<T> {
    std::thread::scope(|s| std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, work).ok()?.join().ok())
}

fn rounds(f: &Function, options: &Options, oracle: &mut dyn Oracle) -> Option<Outcome> {
    let end = Instant::now() + options.time;
    let mut patterns = BTreeSet::new();
    let mut now = f.clone();
    tidy::own_entry(&mut now);
    now = noted(round(&now, options)?, &mut patterns);
    let mut asked = HashMap::new();
    for _ in 0..ROUNDS {
        let before = now.clone();
        if Instant::now() < end
            && options.unflatten
            && let Some(better) = unflatten::unflatten(&now, options)
        {
            patterns.insert(if better.dispatcher { Pattern::Flattening } else { Pattern::KnownBranch });
            now = better.function;
        }
        if Instant::now() < end && decide(&mut now, oracle, &mut asked) {
            patterns.insert(Pattern::OpaquePredicate);
        }
        now = noted(round(&now, options)?, &mut patterns);
        if now.blocks == before.blocks || Instant::now() >= end {
            break;
        }
    }
    Some(Outcome { function: now, patterns })
}

fn noted((f, found): (Function, BTreeSet<Pattern>), patterns: &mut BTreeSet<Pattern>) -> Function {
    patterns.extend(found);
    f
}

/// Which expressions are brought into a shorter form, counted in the order in which they are met.
#[derive(Clone, Debug, Default)]
pub struct Portion {
    /// Only those before this one.
    pub below: usize,
    pub skip: BTreeSet<usize>,
}

/// The function with only some of its expressions in their shorter form, and how many there are in all. Between two
/// functions that differ in few of them it is easier to prove that they are the same.
pub fn shorten_some(f: &Function, options: &Options, some: &Portion) -> Option<(Function, usize)> {
    if size(f).statements > STATEMENTS {
        return None;
    }
    let mut g = Graph::default();
    g.some = Some(some.clone());
    let (f, _, met) = on_deep_stack(|| round_with(g, f, options))??;
    Some((f, met))
}

/// Once to values and back.
fn round(f: &Function, options: &Options) -> Option<(Function, BTreeSet<Pattern>)> {
    round_with(Graph::default(), f, options).map(|(f, p, _)| (f, p))
}

fn round_with(mut g: Graph, f: &Function, options: &Options) -> Option<(Function, BTreeSet<Pattern>, usize)> {
    let mut f = f.clone();
    tidy::own_entry(&mut f);
    tidy::share_names(&mut f);
    let frame = if options.promote_frame { frame::study(&f) } else { frame::Frame::default() };
    let keep = options.keep_stack_arguments;
    let mut ssa = ssa::build(&f, &mut g, &frame, keep, &Default::default())?;
    let widths = narrow::widths(&g, &ssa, f.abi, options);
    if !widths.is_empty() {
        ssa = ssa::build(&f, &mut g, &frame, keep, &widths)?;
    }
    let mut out = emit::emit(&f, &mut g, &ssa, &frame, options)?;
    tidy::tidy(&mut out);
    out.check().ok()?;
    let mut found = BTreeSet::new();
    let decided = ssa.blocks.iter().zip(&f.blocks).any(|(new, old)| match (&old.term, new) {
        (Some(Term::If(_, a, b)), Some(ssa::Block { end: ssa::End::Goto(t), .. })) if a != b => {
            !only_stops(&f, if t == a { *b } else { *a })
        }
        _ => false,
    });
    if decided {
        found.insert(Pattern::OpaquePredicate);
    }
    if ssa.blocks.iter().enumerate().any(|(i, b)| b.is_none() && !only_stops(&f, i)) {
        found.insert(Pattern::DeadCode);
    }
    if g.mixed > 0 {
        found.insert(Pattern::Mba);
    }
    if !frame.parts.is_empty() {
        found.insert(Pattern::StackSlots);
    }
    Some((out, found, g.met))
}

/// Whether a block is nothing but an exception. The way to one that cannot happen, such as a division by a constant,
/// is in every compiled program and is no sign of obfuscation.
fn only_stops(f: &Function, block: usize) -> bool {
    f.blocks[block].stmts.is_empty() && matches!(f.blocks[block].term, Some(Term::Trap(_)))
}

/// Asks the oracle about the branches. Whether one was decided that looked like a real one.
fn decide(f: &mut Function, oracle: &mut dyn Oracle, asked: &mut HashMap<String, Option<bool>>) -> bool {
    let mut any = false;
    let entries = tidy::entries(f);
    let mut only_from: Vec<Option<usize>> = vec![None; f.blocks.len()];
    for (b, block) in f.blocks.iter().enumerate() {
        for t in block.term.iter().flat_map(Term::targets) {
            only_from[t] = (entries[t] == 1).then_some(b);
        }
    }
    for b in 0..f.blocks.len() {
        let Some(Term::If(c, x, y)) = &f.blocks[b].term else { continue };
        let (condition, given) = context(f, &only_from, b, c);
        let key = format!("{given:?} {condition}");
        let answer = *asked.entry(key).or_insert_with(|| {
            // What decides alone is known sooner than what needs the way there.
            let alone = oracle.always(&[], &condition);
            if alone.is_none() && !given.is_empty() { oracle.always(&given, &condition) } else { alone }
        });
        if let Some(a) = answer {
            let (taken, never) = if a { (*x, *y) } else { (*y, *x) };
            any |= !only_stops(f, never);
            f.blocks[b].term = Some(Term::Goto(taken));
        }
    }
    any
}

/// How many blocks back what is known at a branch is collected.
const BACK: usize = 6;
/// A condition does not grow beyond this many nodes by what is put in for temporaries.
const GROWN: usize = 400;

/// The condition of a branch on the values at an earlier point, and what is known to be true there: the
/// conditions of the branches that led to it.
fn context(f: &Function, only_from: &[Option<usize>], b: usize, c: &Expr) -> (Expr, Vec<Expr>) {
    let mut now = vec![c.clone()];
    let mut at = b;
    for _ in 0..BACK {
        for s in f.blocks[at].stmts.iter().rev() {
            if !before(&mut now, s) {
                return split(now);
            }
        }
        let Some(p) = only_from[at] else { break };
        match &f.blocks[p].term {
            Some(Term::If(d, x, y)) if x != y => {
                now.push(if *x == at { d.clone() } else { Expr::un(UnOp::Not, d.clone()) });
            }
            Some(Term::Goto(_)) => {}
            _ => break,
        }
        at = p;
    }
    split(now)
}

fn split(mut all: Vec<Expr>) -> (Expr, Vec<Expr>) {
    let first = all.remove(0);
    (first, all)
}

/// Turns expressions on the values after a statement into the same on the values before it. `false`: that
/// cannot be done, and nothing was changed.
fn before(all: &mut [Expr], s: &Stmt) -> bool {
    match s {
        Stmt::Set(l, e) => {
            let new: Vec<Expr> = all.iter().map(|x| tidy::with(x, &[(*l, e.clone())])).collect();
            let small = |e: &Expr| {
                let mut n = 0;
                e.visit(&mut |_| n += 1);
                n <= GROWN
            };
            if !new.iter().all(small) {
                return false;
            }
            all.clone_from_slice(&new);
            true
        }
        Stmt::Store { .. } => {
            let mut loads = false;
            all.iter().for_each(|e| e.visit(&mut |e| loads |= matches!(e, Expr::Load(..))));
            !loads
        }
        Stmt::Havoc(l) => !all.iter().any(|e| tidy::reads(e, *l)),
    }
}

/// How many bytes of arguments the function takes from the stack of its caller. `None`: it cannot be told,
/// because the frame escapes or the arguments are handed on to another function.
pub fn stack_arguments(f: &Function) -> Option<u32> {
    let frame = frame::study(f);
    // Above the return address.
    (frame.private && frame.highest_call.is_none_or(|c| c < 8)).then(|| (frame.top - 8).max(0) as u32)
}

/// Every place of the machine.
fn places() -> impl Iterator<Item = Loc> {
    (0..16).map(Loc::Reg).chain(Flag::ALL.map(Loc::Flag)).chain((0..16).map(Loc::Xmm)).chain(Seg::ALL.map(Loc::Base))
}

/// Shortens a value from the leaves up.
fn shorten_all(g: &mut Graph, v: V, memo: &mut HashMap<V, V>) -> V {
    if let Some(s) = memo.get(&v) {
        return *s;
    }
    // Memory stays as it is: loads are recognised by it.
    if g.width(v) == 0 {
        return v;
    }
    let children: Vec<V> = g.children(v).collect();
    let new: Vec<V> = children.iter().map(|c| shorten_all(g, *c, memo)).collect();
    let mut s = if children == new { v } else { g.rebuild(v, &new) };
    let short = mba::shorten(g, s);
    if short != s {
        let n = g.met;
        g.met += 1;
        if g.some.as_ref().is_none_or(|x| n < x.below && !x.skip.contains(&n)) {
            s = short;
        }
    }
    memo.insert(v, s);
    memo.insert(s, s);
    s
}
