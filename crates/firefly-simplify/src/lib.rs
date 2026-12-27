//! Firefly's own simplifier. It needs no model: it finds the values a function computes, brings them into a
//! short form, takes out branches that always go one way, follows the state of a flattened function to its real
//! control flow, and writes down what is left.
//!
//! What it returns is a proposal like that of any agent. Whether it does the same as the original is decided by
//! the prover and nobody else.

mod emit;
mod frame;
mod graph;
mod mba;
mod ssa;
#[cfg(test)]
mod testing;
mod tidy;
mod unflatten;

use std::collections::{BTreeSet, HashMap};
use std::time::{Duration, Instant};

use firefly_ir::{Expr, Flag, Function, Loc, Seg, Term};
use graph::{Graph, V};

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
    /// What functions at known addresses read when they are called. Others are taken to read every register
    /// that can carry an argument.
    pub callee_reads: HashMap<u64, Vec<Loc>>,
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
            callee_reads: HashMap::new(),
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
        if Instant::now() < end && options.unflatten {
            if let Some(better) = unflatten::unflatten(&now, options) {
                patterns.insert(if better.dispatcher { Pattern::Flattening } else { Pattern::KnownBranch });
                now = better.function;
            }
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

/// Once to values and back.
fn round(f: &Function, options: &Options) -> Option<(Function, BTreeSet<Pattern>)> {
    let mut f = f.clone();
    tidy::own_entry(&mut f);
    let mut g = Graph::default();
    let frame = if options.promote_frame { frame::study(&f) } else { frame::Frame::default() };
    let ssa = ssa::build(&f, &mut g, &frame, options.keep_stack_arguments)?;
    let mut out = emit::emit(&f, &mut g, &ssa, &frame, options)?;
    tidy::tidy(&mut out);
    out.check().ok()?;
    let mut found = BTreeSet::new();
    let decided = ssa.blocks.iter().zip(&f.blocks).any(|(new, old)| {
        let two = matches!(old.term, Some(Term::If(_, a, b)) if a != b);
        two && matches!(new, Some(ssa::Block { end: ssa::End::Goto(_), .. }))
    });
    if decided {
        found.insert(Pattern::OpaquePredicate);
    }
    if ssa.blocks.iter().any(Option::is_none) {
        found.insert(Pattern::DeadCode);
    }
    if g.mixed > 0 {
        found.insert(Pattern::Mba);
    }
    if !frame.parts.is_empty() {
        found.insert(Pattern::StackSlots);
    }
    Some((out, found))
}

/// Asks the oracle about the branches. Whether one was decided.
fn decide(f: &mut Function, oracle: &mut dyn Oracle, asked: &mut HashMap<String, Option<bool>>) -> bool {
    let mut any = false;
    for b in 0..f.blocks.len() {
        let Some(Term::If(c, x, y)) = &f.blocks[b].term else { continue };
        let answer = match asked.get(&c.to_string()) {
            Some(a) => *a,
            None => {
                let a = oracle.always(&[], c);
                asked.insert(c.to_string(), a);
                a
            }
        };
        if let Some(a) = answer {
            f.blocks[b].term = Some(Term::Goto(if a { *x } else { *y }));
            any = true;
        }
    }
    any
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
    s = mba::shorten(g, s);
    memo.insert(v, s);
    memo.insert(s, s);
    s
}
