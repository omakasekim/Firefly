//! Looks for a proof, and for a counterexample where there is none.
//!
//! Both functions are run side by side on concrete inputs. From these runs come the points at which they meet, and
//! first guesses of what holds there. The solver then refutes guesses, each time with values that become one more
//! sample, until all that is left follows from itself (Houdini). In the end the proof is made into questions once
//! more, by the kernel alone, and every one has to be answered with "impossible".

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::time::Duration;

use firefly_ir::interp::{State, mix};
use firefly_ir::{Function, Loc, Stmt};

use crate::bounded::{Bound, has_loop, unroll, unused_trap};
use crate::certificate::{self, Certificate, with_open};
use crate::concrete::{self, Differ, Eyes, Run, Stop};
use crate::cover::{self, Facts, cyclic, successors};
use crate::guess::{Place, Sample, sort};
use crate::kernel::{Extra, Goal, Kernel, Meet, Obligation, Refusal, Tag, Tainted, To, frame_end, home, targets};
use crate::proof::{
    Call, Constant, Cover, Cut, Edge, How, Item, Memory, Pointer, Proof, Relation, Side, Site, Value, Way,
};
use crate::solver::{Clock, Sat, Solver};
use crate::term::{Node, T};
use crate::{Assumption, Counterexample, Error, Input, Options, StackArgs, Tested, Verdict};

const BLOCKS_UNROLLED: usize = 4000;
/// So many blocks are run by the first test, more or less.
const BLOCKS: u64 = 1_000_000;
/// Runs with more steps than this do not help to find where the loops meet, if there are others.
const LONG: usize = 1200;
/// So many inputs show where two loops are alike, for so many pairs of nodes.
const LIKE: usize = 12;
/// So many choices of meeting points are tried: blocks with the same address, those at which most is the same, the
/// simplest, and the second best.
const CHOICES: usize = 4;
const PAIRS: usize = 100;

pub fn eyes(original: &Function, o: &Options) -> Eyes {
    Eyes {
        abi: original.abi,
        outputs: o.outputs.clone(),
        callee_args: o.callee_args.clone(),
        constants: o.constants.clone(),
        args: cover::own_args(original, Clock::new(o.total_ms)),
    }
}

pub struct Search<'a> {
    f: [&'a Function; 2],
    /// The functions that inputs are tried on: those that were given, also when `f` are unrolled ones.
    real: [&'a Function; 2],
    bound: Option<Bound>,
    o: &'a Options,
    eyes: Eyes,
    clock: Clock,
    pub tested: Tested,
    pub questions: u32,
    /// Questions that were answered with "impossible".
    settled: HashSet<String>,
    /// Questions that got no answer.
    hopeless: HashMap<String, u64>,
    /// Whether constant memory is used in the next attempts.
    tables: bool,
    /// How many bytes of its arguments on the stack belong to the function in the next attempts.
    args: u32,
    /// What was found out about the functions, by the number of these bytes.
    known: BTreeMap<u32, Rc<[Facts; 2]>>,
    /// Inputs whose runs take different ways.
    inputs: Vec<Input>,
    /// Why an input said nothing.
    pub witness: Option<String>,
}

/// What an input shows.
enum Look {
    Same,
    Differ(Box<Counterexample>),
    /// It does not count.
    Skipped,
    Nothing,
}

/// How an attempt ended.
enum Attempt {
    Proven(Verdict),
    Refuted(Box<Counterexample>),
    /// The frame cannot be modelled like this.
    Frame(String),
    Stuck(String),
}

/// More rounds of weakening than this mean that something is wrong with the approach.
const ROUNDS: usize = 600;
/// So many states are made from one that the solver found, each with so many attempts. With few of them, every flag is
/// equal to some bit of some register.
const VARIED: u32 = 24;
const TRIES: usize = 60;
const TRACES: usize = 48;
/// So long a question may take in each way before the next one is tried: at first, and in the second round.
const QUICK_MS: u64 = 300;
const FIRST_MS: u64 = 1000;
/// So many visits to cuts are looked at in one run.
const VISITS: usize = 64;

/// Two traces up to their cuts: the nodes, and the states there.
type Trace = Vec<(usize, State)>;

/// Why nothing was found when the time is over.
fn late(last: &str) -> String {
    if last.is_empty() || last.starts_with("out of time") {
        "out of time".into()
    } else {
        format!("out of time; last: {last}")
    }
}

impl<'a> Search<'a> {
    pub fn new(f: [&'a Function; 2], o: &'a Options) -> Search<'a> {
        Search {
            f,
            real: f,
            bound: None,
            o,
            eyes: eyes(f[0], o),
            clock: Clock::new(o.total_ms),
            tested: Tested::default(),
            questions: 0,
            settled: HashSet::new(),
            hopeless: HashMap::new(),
            tables: true,
            args: 0,
            known: BTreeMap::new(),
            inputs: vec![],
            witness: None,
        }
    }

    fn alive(&self) -> Result<bool, Error> {
        if self.o.cancelled() { Err(Error::Cancelled) } else { Ok(!self.clock.over()) }
    }

    fn solver(&self) -> Solver {
        let left = self.clock.left().max(Duration::from_millis(50)).as_millis();
        let ms = u64::try_from(left).unwrap_or(u64::MAX).min(self.o.solver.timeout_ms);
        Solver { timeout_ms: ms, ..self.o.solver.clone() }
    }

    fn ask(&mut self, text: &str, ms: u64) -> Result<Sat, Error> {
        if self.settled.contains(text) {
            return Ok(Sat::No);
        }
        let mut solver = self.solver();
        solver.timeout_ms = solver.timeout_ms.min(ms);
        if self.hopeless.get(text).is_some_and(|t| *t >= solver.timeout_ms) || !self.alive()? {
            return Ok(Sat::Unknown);
        }
        self.questions += 1;
        let a = solver.check(text)?;
        match a {
            Sat::No => {
                self.settled.insert(text.into());
            }
            Sat::Unknown => {
                self.hopeless.insert(text.into(), solver.timeout_ms);
            }
            Sat::Yes => {}
        }
        Ok(a)
    }

    /// Asks whether goals can fail, in one way after the other. The answer comes with the way that gave it. Where only
    /// the easy questions are wanted, no answer within a short time is no answer.
    fn ask_goals(&mut self, k: &mut Kernel, o: &Obligation, goals: &[&Goal], easy: bool) -> Result<(Sat, How), Error> {
        let plain = How::default();
        let near = How { slice: true, ..plain };
        let normal = How { normal: true, ..plain };
        // The first round has asked for all goals in the plain way, so for one alone the short question comes first.
        let mut ways = if goals.len() == 1 {
            vec![(near, QUICK_MS), (plain, QUICK_MS), (normal, FIRST_MS), (near, FIRST_MS), (plain, FIRST_MS)]
        } else {
            vec![(plain, QUICK_MS), (normal, FIRST_MS), (plain, FIRST_MS), (near, FIRST_MS)]
        };
        if !easy {
            ways.push((normal, u64::MAX));
            // One by one they may be easier.
            if goals.len() == 1 {
                ways.push((plain, u64::MAX));
            }
        }
        let mut texts: Vec<(How, Option<String>)> = vec![];
        for (how, ms) in ways {
            let n = match texts.iter().position(|t| t.0 == how) {
                Some(n) => n,
                None => {
                    let q = k.question(o, goals, how, Extra::default());
                    // If nothing has become simpler, it is the plain question.
                    texts.push((how, (!how.normal || q.solved || !q.merges.is_empty()).then_some(q.text)));
                    texts.len() - 1
                }
            };
            let Some(text) = &texts[n].1 else { continue };
            match self.ask(text, ms)? {
                Sat::No => return Ok((Sat::No, how)),
                // Without all conditions it means nothing.
                Sat::Yes if !how.slice => return Ok((Sat::Yes, how)),
                _ => {}
            }
        }
        Ok((Sat::Unknown, plain))
    }

    fn model(&mut self, text: &str, terms: &[String]) -> Result<Option<HashMap<String, u128>>, Error> {
        if !self.alive()? {
            return Ok(None);
        }
        self.questions += 1;
        let (sat, values) = self.solver().model(text, terms)?;
        Ok((sat == Sat::Yes).then_some(values))
    }

    /// The values of the terms in `extra.also`, if the goals can fail.
    fn values(
        &mut self,
        k: &mut Kernel,
        o: &Obligation,
        goals: &[&Goal],
        extra: Extra,
    ) -> Result<Option<HashMap<T, u128>>, Error> {
        for normal in [false, true] {
            let asked = k.question(o, goals, How { normal, slice: false }, extra);
            let names: Vec<String> = asked.also.iter().map(|t| k.t.smt_ref(*t)).collect();
            if let Some(m) = self.model(&asked.text, &names)? {
                let of = |(t, n): (&T, &T)| match k.t.node(*n) {
                    Node::Const(_, v) => (*t, v),
                    _ => (*t, m.get(&k.t.smt_ref(*n)).copied().unwrap_or(0)),
                };
                return Ok(Some(extra.also.iter().zip(&asked.also).map(of).collect()));
            }
        }
        Ok(None)
    }

    /// Runs both sides on one input.
    fn look(&mut self, input: &Input) -> Look {
        match concrete::compare(self.real, &self.eyes, input, self.o.steps) {
            Differ::No => Look::Same,
            Differ::Perhaps(why) => {
                self.witness.get_or_insert(why);
                Look::Nothing
            }
            Differ::Yes(d) => {
                let (mut input, a, b, difference) = *d;
                if self.o.private_frame && concrete::meets_frame(self.real[0], &mut input, self.o.steps) {
                    self.tested.skipped += 1;
                    return Look::Skipped;
                }
                Look::Differ(Box::new(Counterexample { input, ends: [a.stop, b.stop], difference }))
            }
        }
    }

    /// `Some` is a difference that counts.
    fn try_input(&mut self, input: &Input) -> Option<Box<Counterexample>> {
        if let Look::Differ(c) = self.look(input) { Some(c) } else { None }
    }

    pub fn test(&mut self) -> Result<Option<Counterexample>, Error> {
        let words = concrete::dictionary(self.f);
        let mut ways: HashSet<[Vec<usize>; 2]> = HashSet::new();
        let mut blocks = 0u64;
        for n in 0..self.o.runs {
            // Long loops cost much and show little that is new.
            if !self.alive()? || (blocks > BLOCKS && n >= 64) {
                break;
            }
            let args = frame_end(self.eyes.abi, 0)..frame_end(self.eyes.abi, self.eyes.args);
            let mut input = concrete::input(self.o.seed, n.into(), &words, self.o.aligned_stack, args);
            input.constants.clone_from(&self.o.constants);
            input.callee_args.clone_from(&self.o.callee_args);
            input.args = self.eyes.args;
            let same = match self.look(&input) {
                Look::Differ(c) => return Ok(Some(*c)),
                Look::Skipped => continue,
                Look::Same => true,
                Look::Nothing => false,
            };
            let mut seen = [BTreeSet::new(), BTreeSet::new()];
            let [x, y] = &mut seen;
            let mut watch = |s: &mut BTreeSet<usize>, b| {
                blocks += 1;
                s.insert(b);
                true
            };
            let a = concrete::run(self.f[0], 0, &mut input, None, self.o.steps, |b, _| watch(x, b));
            let b = concrete::run(self.f[1], 1, &mut input, Some(&a.calls), self.o.steps, |b, _| watch(y, b));
            if a.stop == Stop::Limit || b.stop == Stop::Limit {
                self.tested.unfinished += 1;
                continue;
            }
            self.tested.same += u32::from(same);
            self.tested.unclear += u32::from(!same);
            let new = ways.len() < 200 && ways.insert(seen.map(|s| s.into_iter().collect()));
            if new || self.inputs.len() < TRACES {
                self.inputs.push(input);
            }
        }
        Ok(None)
    }

    pub fn decide(&mut self) -> Result<Verdict, Error> {
        if let Some(c) = self.test()? {
            return Ok(Verdict::Refuted(Box::new(c)));
        }
        if self.o.unroll == 0 {
            return self.prove();
        }
        // The check of a part comes only after the proof has failed, but it needs some time as well.
        let whole = self.clock;
        self.clock = Clock::new(u64::try_from(whole.left().as_millis()).unwrap_or(u64::MAX) / 4 * 3);
        let v = self.prove()?;
        self.clock = whole;
        match v {
            Verdict::Unknown { why } => self.bounded(why),
            v => Ok(v),
        }
    }

    /// Looks at a part of the inputs after no proof was found.
    fn bounded(&mut self, why: String) -> Result<Verdict, Error> {
        let Some(trap) = unused_trap(self.f) else { return Ok(Verdict::Unknown { why }) };
        let loops = self.f.iter().any(|f| has_loop(f));
        let times = if loops { self.o.unroll } else { 0 };
        let bits: &[Option<u8>] = if loops { &[None, Some(8)] } else { &[Some(8)] };
        let [Some((a, from)), Some((b, copies))] = self.f.map(|f| unroll(f, times, trap, BLOCKS_UNROLLED)) else {
            return Ok(Verdict::Unknown { why });
        };
        let mut s = Search::new([&a, &b], self.o);
        s.real = self.real;
        s.eyes.clone_from(&self.eyes);
        s.clock = self.clock;
        for i in &self.inputs {
            let mut input = i.clone();
            let x = concrete::run(&a, 0, &mut input, None, self.o.steps, |_, _| true);
            let y = concrete::run(&b, 1, &mut input, Some(&x.calls), self.o.steps, |_, _| true);
            if ![&x.stop, &y.stop].contains(&&Stop::Trapped(trap)) {
                s.inputs.push(i.clone());
            }
        }
        let mut found = Verdict::Unknown { why: why.clone() };
        for bits in bits {
            s.bound = Some(Bound { trap: Some(trap), bits: *bits });
            match s.prove()? {
                Verdict::Bounded { mut assumptions, .. } => {
                    let mut limit = vec![];
                    if loops {
                        limit.push(format!("neither function goes back in a loop more than {times} times"));
                    }
                    if let Some(n) = bits {
                        limit.push(format!("the registers at the entry, but for rsp, are below 2^{n}"));
                    }
                    for a in &mut assumptions {
                        match a {
                            Assumption::NoStackArgs(names) | Assumption::KeptArgs(names) => {
                                *names = self.callees(&from)
                            }
                            // The blocks of the unrolled function are copies.
                            Assumption::MoreAccesses(blocks) => {
                                let real: BTreeSet<usize> = blocks.iter().map(|b| copies[*b]).collect();
                                *blocks = real.into_iter().collect();
                            }
                            _ => {}
                        }
                    }
                    found = Verdict::Bounded { limit: limit.join(", and "), why, assumptions };
                    break;
                }
                Verdict::Refuted(c) => {
                    found = Verdict::Refuted(c);
                    break;
                }
                _ => {}
            }
        }
        self.questions += s.questions;
        self.tested.skipped += s.tested.skipped;
        Ok(found)
    }

    /// The calls of the original in the blocks that were unrolled.
    fn callees(&self, from: &[usize]) -> Vec<String> {
        let blocks: BTreeSet<usize> = from.iter().copied().collect();
        let name = |b: usize| match &self.f[0].blocks[b].term {
            Some(firefly_ir::Term::Call(e, _)) => Some(format!("the callee of bb{b} ({e})")),
            _ => None,
        };
        blocks.into_iter().filter_map(name).collect()
    }

    /// First without any claim about the arguments that the function has got on the stack. If that fails, they belong to
    /// the function, provided that this can make a difference: somebody writes to them, or could.
    fn prove(&mut self) -> Result<Verdict, Error> {
        self.args = 0;
        let own = self.eyes.args;
        if own == 0 || !self.f.iter().any(|f| cover::writes(f, self.clock)) {
            return self.prove_with_args();
        }
        let whole = self.clock;
        self.clock = Clock::new(u64::try_from(whole.left().as_millis()).unwrap_or(u64::MAX) / 2);
        let v = self.prove_with_args()?;
        self.clock = whole;
        if !matches!(v, Verdict::Unknown { .. }) {
            return Ok(v);
        }
        self.args = own;
        self.prove_with_args()
    }

    fn prove_with_args(&mut self) -> Result<Verdict, Error> {
        // Tables make questions large. Where they decide what is executed, nothing goes without them; elsewhere it
        // is mostly enough that both sides read the same places.
        let decides = |f: &Function| f.blocks.iter().any(|b| matches!(b.term, Some(firefly_ir::Term::Switch(..))));
        self.tables = self.f.iter().any(|f| decides(f));
        if self.tables || self.constants().is_empty() {
            return self.prove_once();
        }
        let whole = self.clock;
        self.clock = Clock::new(u64::try_from(whole.left().as_millis()).unwrap_or(u64::MAX) / 3 * 2);
        let v = self.prove_once()?;
        self.clock = whole;
        self.tables = true;
        let Verdict::Unknown { why } = &v else { return Ok(v) };
        match self.prove_once()? {
            // The first reason was found with more time.
            Verdict::Unknown { .. } => Ok(Verdict::Unknown { why: why.clone() }),
            v => Ok(v),
        }
    }

    /// What matters where in the functions. This takes a while for large ones, and it does not change.
    fn facts(&mut self) -> Option<Rc<[Facts; 2]>> {
        if let Some(f) = self.known.get(&self.args) {
            return Some(f.clone());
        }
        let finer = Clock::new(u64::try_from(self.clock.left().as_millis()).unwrap_or(u64::MAX) / 5);
        let of = |f| cover::facts(f, self.args, self.clock, finer);
        let facts = Rc::new([of(self.f[0])?, of(self.f[1])?]);
        self.known.insert(self.args, facts.clone());
        Some(facts)
    }

    fn prove_once(&mut self) -> Result<Verdict, Error> {
        let Some(facts) = self.facts() else {
            let why = if self.clock.over() { "out of time" } else { "the functions are too large" };
            return Ok(Verdict::Unknown { why: why.into() });
        };
        let facts: &[Facts; 2] = &facts;
        // The simplest pairs of covers first.
        let all = |f: &Facts| std::iter::once(&f.plain).chain(&f.finer).cloned().collect::<Vec<_>>();
        let (of0, of1) = (all(&facts[0]), all(&facts[1]));
        let mut order: Vec<[usize; 2]> = (0..of0.len()).flat_map(|n| (0..of1.len()).map(move |m| [n, m])).collect();
        order.sort_by_key(|[n, m]| (n.max(m).to_owned(), n.abs_diff(*m), n + m));
        let plans: Vec<[Cover; 2]> = order.iter().map(|[n, m]| [of0[*n].clone(), of1[*m].clone()]).collect();
        let mut models = vec![Memory::Split, Memory::Private, Memory::Flat];
        if !self.o.private_frame {
            models = vec![Memory::Flat];
        }
        if facts.iter().any(|f| f.open) {
            // The other two would refuse the call.
            models = vec![Memory::Flat];
        }
        let mut why = String::new();
        'plans: for covers in &plans {
            if !self.alive()? {
                why = late(&why);
                break;
            }
            let meetings = match self.align(covers, facts) {
                Ok(m) => m,
                Err(e) => {
                    if why.is_empty() {
                        why = e;
                    }
                    continue;
                }
            };
            for meeting in &meetings {
                let mut first = true;
                for memory in models.iter().copied() {
                    match self.attempt(facts, covers, meeting, memory)? {
                        Attempt::Proven(v) => return Ok(v),
                        Attempt::Refuted(c) => return Ok(Verdict::Refuted(c)),
                        Attempt::Frame(w) => {
                            if first {
                                why = w;
                            }
                        }
                        Attempt::Stuck(w) => {
                            why = w;
                            break;
                        }
                    }
                    first = false;
                }
                if self.clock.over() {
                    why = late(&why);
                    break 'plans;
                }
            }
        }
        if let Some(w) = &self.witness {
            why = format!("{w}; {why}");
        }
        Ok(Verdict::Unknown { why })
    }

    /// Calls that no run came to: where only one call can come next on each side, it is the same one. A wrong pair
    /// costs time and nothing else.
    fn calls_in_step(
        &self,
        covers: &[Cover; 2],
        next: &[Vec<Vec<usize>>; 2],
        known: &BTreeSet<[usize; 2]>,
    ) -> BTreeSet<[usize; 2]> {
        let is_call = |s: usize, n: usize| {
            let b = &self.f[s].blocks[covers[s].nodes[n].block];
            matches!(b.term, Some(firefly_ir::Term::Call(..)))
        };
        let following = |s: usize, from: usize| {
            let (mut calls, mut seen, mut todo) = (vec![], BTreeSet::new(), vec![from]);
            while let Some(n) = todo.pop() {
                if !seen.insert(n) {
                    continue;
                }
                if is_call(s, n) {
                    calls.push(n);
                } else {
                    todo.extend(&next[s][n]);
                }
            }
            calls
        };
        let mut paired: [BTreeSet<usize>; 2] = [0, 1].map(|s: usize| known.iter().map(|c| c[s]).collect());
        let mut out = BTreeSet::new();
        let mut todo: Vec<[usize; 2]> = known.iter().copied().collect();
        // From the entry and from behind each call.
        let mut starts = vec![[0, 0]];
        loop {
            while let Some([a, b]) = todo.pop() {
                starts.extend(next[0][a].iter().zip(&next[1][b]).map(|(a, b)| [*a, *b]));
            }
            let Some([a, b]) = starts.pop() else { return out };
            if let ([a], [b]) = (&following(0, a)[..], &following(1, b)[..])
                && !paired[0].contains(a)
                && !paired[1].contains(b)
            {
                paired[0].insert(*a);
                paired[1].insert(*b);
                out.insert([*a, *b]);
                todo.push([*a, *b]);
            }
        }
    }

    /// The nodes that the runs of both sides pass, for one input.
    fn trace(&self, covers: &[Cover; 2], input: &Input, keep: Option<&[BTreeSet<usize>; 2]>) -> [Trace; 2] {
        let mut input = input.clone();
        let sp = input.sp();
        let mut out = [vec![], vec![]];
        let mut calls: Option<Run> = None;
        for s in Side::BOTH {
            let i = s as usize;
            let (cover, trace) = (&covers[i], &mut out[i]);
            let mut at: Option<usize> = None;
            let r = concrete::run(
                self.f[i],
                i,
                &mut input,
                calls.as_ref().map(|r| r.calls.as_slice()),
                self.o.steps,
                |b, state| {
                    let next = match at {
                        None => Some(0),
                        Some(n) => cover.nodes[n]
                            .next
                            .iter()
                            .filter_map(|e| way(e, state, sp))
                            .find(|m| cover.nodes[*m].block == b),
                    };
                    let Some(n) = next else { return false };
                    at = Some(n);
                    match keep {
                        None => trace.push((n, State::default())),
                        Some(k) if k[i].contains(&n) && trace.len() < VISITS => trace.push((n, state.clone())),
                        Some(_) => {}
                    }
                    true
                },
            );
            calls = Some(r);
        }
        out
    }

    /// Points at which the sides meet, the best choice first.
    fn align(&self, covers: &[Cover; 2], facts: &[Facts; 2]) -> Result<Vec<Meeting>, String> {
        let next = [successors(&covers[0]), successors(&covers[1])];
        let mut traces: Vec<[Vec<usize>; 2]> = self
            .inputs
            .iter()
            .take(TRACES * 2)
            .map(|i| self.trace(covers, i, None).map(|t| t.into_iter().map(|x| x.0).collect()))
            .collect();
        traces.sort_by_key(|t| t[0].len() + t[1].len());
        let short = traces.partition_point(|t| t[0].len() + t[1].len() <= LONG);
        traces.truncate(short.max(8));
        let is_call = |s: usize, n: usize| {
            let b = &self.f[s].blocks[covers[s].nodes[n].block];
            matches!(b.term, Some(firefly_ir::Term::Call(..)))
        };
        let mut calls: BTreeSet<[usize; 2]> = BTreeSet::new();
        let mut cuts: [BTreeSet<usize>; 2] = Default::default();
        for s in [0, 1] {
            for (n, node) in covers[s].nodes.iter().enumerate() {
                if is_call(s, n) {
                    node.next.iter().for_each(|e| {
                        targets(e, &mut |t| {
                            cuts[s].insert(t);
                        })
                    });
                }
            }
        }
        for t in &traces {
            let of = |s: usize| t[s].iter().copied().filter(move |n| is_call(s, *n));
            calls.extend(of(0).zip(of(1)).map(|(a, b)| [a, b]));
        }
        let pairs = self.calls_in_step(covers, &next, &calls);
        calls.extend(&pairs);
        // Where each run comes to a node, told by the number of meeting points it has passed. Two nodes can become a
        // meeting point exactly if this is the same for both.
        let visits = |s: usize, inside: &BTreeSet<usize>, cuts: &BTreeSet<usize>| {
            let mut m: BTreeMap<usize, Vec<(usize, u32)>> = inside.iter().map(|n| (*n, vec![])).collect();
            let mut passed = vec![];
            for (k, t) in traces.iter().enumerate() {
                let mut before = 0;
                for n in &t[s] {
                    if cuts.contains(n) {
                        before += 1;
                    } else if let Some(v) = m.get_mut(n) {
                        v.push((k, before));
                    }
                }
                passed.push(before);
            }
            (m, passed)
        };
        // The states at the nodes inside of loops, to see where the sides have the same values.
        let mut seen: Vec<(u64, [Trace; 2])> = vec![];
        let mut alike = Alike { covers, facts, nodes: HashMap::new(), counts: HashMap::new() };
        let start = cuts;
        let mut out: Vec<Meeting> = vec![];
        let mut why = String::new();
        'choice: for choice in 0..CHOICES {
            let mut cuts = start.clone();
            let mut chosen: BTreeSet<[usize; 2]> = BTreeSet::new();
            loop {
                let (in0, heads0) = cyclic(&next[0], &cuts[0]);
                let (in1, heads1) = cyclic(&next[1], &cuts[1]);
                if in0.is_empty() && in1.is_empty() {
                    break;
                }
                if in0.is_empty() || in1.is_empty() {
                    let who = if in0.is_empty() { "the candidate" } else { "the original" };
                    why = format!("{who} has a loop that the other side has not");
                    continue 'choice;
                }
                let ((c0, passed0), (c1, passed1)) = (visits(0, &in0, &cuts[0]), visits(1, &in1, &cuts[1]));
                if passed0 != passed1 {
                    why = "the two functions do not go the same way through their loops and calls".into();
                    continue 'choice;
                }
                let mut by: HashMap<&Vec<(usize, u32)>, Vec<usize>> = HashMap::new();
                for (n, v) in &c1 {
                    by.entry(v).or_default().push(*n);
                }
                let mut pairs = vec![];
                for (a, v) in &c0 {
                    let visited = !v.is_empty();
                    for b in by.get(v).into_iter().flatten() {
                        let kind = |s: usize, n: usize| next[s][n].len();
                        let score = 8 * i32::from(visited)
                            + 4 * i32::from(heads0.contains(a))
                            + 4 * i32::from(heads1.contains(b))
                            + i32::from(kind(0, *a) == kind(1, *b));
                        pairs.push((-score, *a, *b));
                    }
                }
                pairs.sort_unstable();
                if seen.is_empty() {
                    let keep = [in0.clone(), in1.clone()];
                    seen =
                        self.inputs.iter().take(LIKE).map(|i| (i.sp(), self.trace(covers, i, Some(&keep)))).collect();
                }
                let mut good = pairs;
                good.truncate(PAIRS);
                if choice != 2 {
                    // The sort is stable, so the simple score decides between equals.
                    good.sort_by_key(|(_, a, b)| std::cmp::Reverse(alike.count(&seen, [*a, *b])));
                }
                if choice == 0 {
                    // A rewrite often keeps what is left of the original's blocks where it was.
                    let addr = |s: usize, n: usize| self.f[s].blocks[covers[s].nodes[n].block].addr;
                    good.sort_by_key(|(_, a, b)| addr(0, *a).is_none() || addr(0, *a) != addr(1, *b));
                }
                match good.get(choice / 3).or(good.first()) {
                    Some((_, a, b)) => {
                        cuts[0].insert(*a);
                        cuts[1].insert(*b);
                        chosen.insert([*a, *b]);
                    }
                    None => {
                        why = "the loops of the two functions do not run in step".into();
                        continue 'choice;
                    }
                }
            }
            let mut meet: BTreeSet<[usize; 2]> = chosen;
            for t in &traces {
                let of = |s: usize| t[s].iter().skip(1).copied().filter(|n| cuts[s].contains(n)).collect::<Vec<_>>();
                let (x, y) = (of(0), of(1));
                if x.len() != y.len() {
                    why = "the two functions do not go the same way through their loops and calls".into();
                    continue 'choice;
                }
                meet.extend(x.into_iter().zip(y).map(|(a, b)| [a, b]));
            }
            for [a, b] in &pairs {
                meet.extend(next[0][*a].iter().zip(&next[1][*b]).map(|(a, b)| [*a, *b]));
            }
            meet.remove(&[0, 0]);
            let m = Meeting { cuts: meet.into_iter().collect(), calls: calls.iter().copied().collect() };
            if !out.contains(&m) {
                out.push(m);
            }
        }
        // One head for a loop says more than cuts on each of the ways through it.
        out.sort_by_key(|m| m.cuts.len());
        if out.is_empty() { Err(why) } else { Ok(out) }
    }

    /// Undefined values that are used afterwards, paired in the order of the nodes.
    fn undefined(&self, covers: &[Cover; 2], facts: &[Facts; 2]) -> Vec<(Site, Site)> {
        let sites = [0, 1].map(|s: usize| {
            let mut by: BTreeMap<Loc, Vec<Site>> = BTreeMap::new();
            for (n, node) in covers[s].nodes.iter().enumerate() {
                let b = &self.f[s].blocks[node.block];
                for (k, st) in b.stmts.iter().enumerate() {
                    if let Stmt::Havoc(l) = st
                        && used(self.f[s], node.block, k, *l, &facts[s])
                    {
                        by.entry(*l).or_default().push((n, k));
                    }
                }
            }
            by
        });
        sites[0].iter().flat_map(|(l, a)| a.iter().copied().zip(sites[1].get(l).cloned().unwrap_or_default())).collect()
    }

    fn attempt(
        &mut self,
        facts: &[Facts; 2],
        covers: &[Cover; 2],
        meeting: &Meeting,
        memory: Memory,
    ) -> Result<Attempt, Error> {
        let first = self.attempt_with(facts, covers, meeting, memory, false)?;
        let Attempt::Stuck(why) = first else { return Ok(first) };
        // With the assumption that callees leave their arguments alone it may go better.
        let calls = |keep| meeting.calls.iter().map(|c| self.call(covers, facts, *c, keep)).collect::<Vec<_>>();
        let (now, more) = (calls(false), calls(true));
        if memory != Memory::Flat
            && now != more
            && self.alive()?
            && let second = self.attempt_with(facts, covers, meeting, memory, true)?
            && !matches!(second, Attempt::Stuck(_))
        {
            return Ok(second);
        }
        let bad = now.iter().find(|c| c.1 && c.0.args.is_none()).map(|c| covers[1].nodes[c.0.at[1]].block);
        Ok(Attempt::Stuck(match bad {
            Some(b) => format!(
                "the candidate keeps something on the stack during the call in bb{b} where an argument of the callee \
                 could be, and the original does not; {why}"
            ),
            None => why,
        }))
    }

    fn attempt_with(
        &mut self,
        facts: &[Facts; 2],
        covers: &[Cover; 2],
        meeting: &Meeting,
        memory: Memory,
        keep: bool,
    ) -> Result<Attempt, Error> {
        let mut w = Work {
            facts,
            compared: Side::BOTH.iter().flat_map(|s| facts[*s as usize].compared.iter().map(|i| (*s, *i))).collect(),
            numbers: facts.iter().flat_map(|f| f.numbers.iter().copied()).collect(),
            exprs: Side::BOTH
                .iter()
                .flat_map(|s| facts[*s as usize].exprs.iter().filter_map(|e| Value::from_expr(*s, e)))
                .collect(),
            covers,
            memory,
            places: vec![Place { at: [0, 0], ..Place::default() }],
            calls: meeting.calls.iter().map(|c| self.call(covers, facts, *c, keep).0).collect(),
            keep,
            havoc: self.undefined(covers, facts),
            written: [0, 1].map(|s: usize| facts[s].written.clone()),
            args: self.args,
            ways: BTreeMap::new(),
            constants: if self.tables { self.constants() } else { vec![] },
            states: vec![vec![]],
            hard: BTreeSet::new(),
        };
        for at in &meeting.cuts {
            w.add_place(*at);
        }
        let keep = [0, 1].map(|s: usize| w.places[1..].iter().map(|p| p.at[s]).collect::<BTreeSet<_>>());
        if w.places.len() > 1 {
            for input in self.inputs.iter().take(TRACES * 2) {
                let sp = input.sp();
                let [a, b] = self.trace(covers, input, Some(&keep));
                for ((n, s), (m, t)) in a.into_iter().zip(b) {
                    if let Some(p) = w.places.iter().position(|p| p.at == [n, m])
                        && w.states[p].len() < 300
                    {
                        w.states[p].push((sp, s, t));
                    }
                }
            }
        }
        for p in 1..w.places.len() {
            w.open_differing(p);
            w.loaded(p);
            w.sample(p);
        }
        self.weaken(w)
    }

    /// The constant memory that one of the functions names. The rest would only have to be shown untouched.
    fn constants(&self) -> Vec<Constant> {
        let named = concrete::bases(self.f);
        self.o.constants.iter().filter(|c| named.iter().any(|a| c.holds(*a))).cloned().collect()
    }

    /// How a call is treated. The second part says that the candidate reads something after it where the arguments of
    /// the callee could be, and the original does not. This is no place to keep a value.
    fn call(&self, covers: &[Cover; 2], facts: &[Facts; 2], at: [usize; 2], keep: bool) -> (Call, bool) {
        let rsp = [0, 1].map(|s: usize| facts[s].rsp[covers[s].nodes[at[s]].block]);
        let dead = rsp.iter().flatten().map(|o| o.saturating_add(home(self.f[0].abi))).max();
        let mut c = Call { at, args: self.known_args(covers, at), kept: false, dead };
        // The bytes that are read after the call, by their distance from the first argument.
        let read = |s: usize| -> Option<BTreeSet<i64>> {
            let b = covers[s].nodes[at[s]].block;
            let first = rsp[s]?.saturating_add(home(self.f[s].abi));
            let next = self.f[s].blocks[b].term.as_ref()?.targets();
            let slot = |i: &Item| match i {
                // What is at the return address or above it is no argument while the function has a frame.
                Item::Slot(off, n) if *off < 0 || rsp[s] > Some(0) => Some((off - first..).take(usize::from(*n))),
                Item::Slot(..) | Item::Loc(_) | Item::At(..) => None,
            };
            let all = next.iter().flat_map(|t| &facts[s].read[*t]).filter_map(slot).flatten();
            Some(all.filter(|k| *k >= 0).collect())
        };
        let (None, Some(a), Some(b)) = (c.args, read(0), read(1)) else { return (c, false) };
        // The original does not read arguments of a callee that it has given away, and what lies above a byte that is
        // none is none either.
        let bad = b.first().is_some_and(|k| a.first().is_none_or(|m| k < m));
        if bad && self.o.stack_args == StackArgs::AssumeNone {
            c.args = Some(0);
        }
        c.kept = !bad && (keep || a != b);
        (c, bad)
    }

    fn known_args(&self, covers: &[Cover; 2], call: [usize; 2]) -> Option<u32> {
        let b = covers[0].nodes[call[0]].block;
        match &self.f[0].blocks[b].term {
            Some(firefly_ir::Term::Call(firefly_ir::Expr::Const(_, a), _)) => {
                self.o.callee_args.get(&(*a as u64)).copied()
            }
            _ => None,
        }
    }

    /// Takes away what does not hold until the rest follows from itself.
    fn weaken(&mut self, mut w: Work) -> Result<Attempt, Error> {
        // For each cut that was shown: what it rests on. These are its own relation and those of the cuts that it leads
        // to. New cuts and cuts with nothing to ask are not looked for, so the last round goes through all of them again.
        let mut done: [HashMap<usize, Vec<(usize, Relation)>>; 2] = Default::default();
        let mut frame = None;
        // While the relations still say what is not so, a hard question is a waste of time: first come the easy ones
        // about the relations, and once these are quiet, all of them.
        let mut easy = true;
        for _ in 0..ROUNDS {
            if !self.alive()? {
                return Ok(Attempt::Stuck("out of time".into()));
            }
            let proof = w.proof(self.o);
            if let Err(e) = crate::kernel::check_shape(self.f, &proof) {
                return Ok(Attempt::Stuck(e.to_string()));
            }
            // What is known of the frame is the same for all, and where more is claimed than before, all that leads there
            // has to be looked at again.
            let far = proof.cuts.iter().map(|c| c.relation.far.len()).collect::<Vec<_>>();
            let dead = proof.calls.iter().map(|c| c.dead).collect::<Vec<_>>();
            let claims = (proof.written.clone(), dead, far);
            if frame.as_ref() != Some(&claims) {
                done = Default::default();
                frame = Some(claims);
            }
            let (mut changed, mut skipped) = (false, false);
            for cut in 0..proof.cuts.len() {
                let same = |(c, r): &(usize, Relation)| proof.cuts[*c].relation == *r;
                let shown =
                    |d: &HashMap<usize, Vec<(usize, Relation)>>| d.get(&cut).is_some_and(|d| d.iter().all(same));
                if shown(&done[1]) || easy && shown(&done[0]) {
                    skipped = true;
                    continue;
                }
                w.ways.retain(|w, _| w.0 != cut);
                let mut k = Kernel::new(self.f, &proof, self.o.max_terms).bounded(self.bound);
                let obligations = match k.obligations(cut) {
                    Ok(o) => o,
                    Err(Refusal::Frame(s)) => return Ok(Attempt::Frame(s)),
                    Err(Refusal::Taint(c, t)) => {
                        if !w.taint(c, t, &proof) {
                            return Ok(Attempt::Stuck("the taint of a value cannot be followed".into()));
                        }
                        changed = true;
                        break;
                    }
                    Err(Refusal::Unwritten(s, off, n)) => {
                        w.written[s as usize].push((off, n));
                        changed = true;
                        break;
                    }
                    Err(Refusal::Dead(call, off)) => {
                        w.calls[call].dead = w.calls[call].dead.max(Some(off));
                        changed = true;
                        break;
                    }
                    Err(e) => return Ok(Attempt::Stuck(e.to_string())),
                };
                let about = |o: &Obligation| matches!(o.to, To::Cut(_) | To::Far(_) | To::Nowhere);
                let mut order: Vec<(usize, &Obligation)> =
                    obligations.iter().enumerate().filter(|(_, o)| !matches!(o.to, To::Extra(_))).collect();
                order.retain(|(_, o)| !easy || about(o));
                order.sort_by_key(|(_, o)| !about(o));
                for (n, o) in order {
                    match self.settle(&mut k, [cut, n], o, &mut w, easy)? {
                        Step::Holds => {}
                        Step::Weaker => {
                            changed = true;
                            if !easy {
                                break;
                            }
                        }
                        Step::Refuted(c) => return Ok(Attempt::Refuted(c)),
                        Step::Stuck(s) => {
                            return Ok(Attempt::Stuck(s));
                        }
                    }
                }
                if changed {
                    // What was found may have made other relations weaker, this one included.
                    break;
                }
                let mut rests = BTreeSet::from([cut]);
                rests.extend(obligations.iter().filter_map(|o| match o.to {
                    To::Cut(c) | To::Far(c) => Some(c),
                    _ => None,
                }));
                done[usize::from(!easy)]
                    .insert(cut, rests.into_iter().map(|c| (c, proof.cuts[c].relation.clone())).collect());
            }
            if changed || easy {
                easy = changed;
                continue;
            }
            if skipped {
                done = Default::default();
                continue;
            }
            let way = |((cut, question, goal), how): (&(usize, usize, Option<usize>), &How)| Way {
                cut: *cut,
                question: *question,
                goal: *goal,
                how: *how,
            };
            let ways = w.ways.iter().map(way).collect();
            return self.finish(Proof { ways, ..proof });
        }
        Ok(Attempt::Stuck("no invariant was found".into()))
    }

    fn settle(
        &mut self,
        k: &mut Kernel,
        [cut, n]: [usize; 2],
        o: &Obligation,
        w: &mut Work,
        easy: bool,
    ) -> Result<Step, Error> {
        // What was hard once is hard the next time. It is asked again when the relations are quiet.
        let open: Vec<(usize, &Goal)> =
            o.goals.iter().enumerate().filter(|(_, g)| !easy || !w.is_hard(cut, o, g)).collect();
        if open.is_empty() {
            return Ok(Step::Holds);
        }
        let all: Vec<&Goal> = open.iter().map(|g| g.1).collect();
        let (answer, how) = self.ask_goals(k, o, &all, easy)?;
        match answer {
            Sat::No => {
                if how != How::default() {
                    w.ways.insert((cut, n, None), how);
                }
                Ok(Step::Holds)
            }
            Sat::Yes => self.violated(k, cut, o, &all, w),
            Sat::Unknown => {
                // One hard goal hides the others.
                let mut weaker = false;
                for (number, g) in open {
                    let one = [g];
                    let (answer, how) = self.ask_goals(k, o, &one, easy)?;
                    match answer {
                        Sat::No => {
                            w.ways.insert((cut, n, Some(number)), how);
                        }
                        Sat::Yes => match self.violated(k, cut, o, &one, w)? {
                            Step::Holds => {}
                            Step::Weaker => weaker = true,
                            s => return Ok(s),
                        },
                        Sat::Unknown if easy => w.set_hard(cut, o, g),
                        Sat::Unknown => match (o.to, g.tag) {
                            (To::Cut(c), Tag::Def(_) | Tag::Fact(_)) => {
                                w.ban(c, g.tag, self.o);
                                weaker = true;
                            }
                            _ if w.outside(k, cut, o, &one) => weaker = true,
                            _ => {
                                return Ok(Step::Stuck(format!("the solver finds no answer in time for {}", g.what)));
                            }
                        },
                    }
                }
                Ok(if weaker { Step::Weaker } else { Step::Holds })
            }
        }
    }

    /// The goals fail for some state in which the relation holds.
    fn violated(
        &mut self,
        k: &mut Kernel,
        cut: usize,
        o: &Obligation,
        goals: &[&Goal],
        w: &mut Work,
    ) -> Result<Step, Error> {
        let mut want: Vec<T> = o.values.clone();
        want.push(k.t.sp());
        want.extend(o.goals.iter().map(|g| g.term));
        want.extend(o.goals.iter().filter_map(|g| g.at));
        want.extend(o.ways.iter().map(|x| x.1));
        let to_cut = matches!(o.to, To::Cut(_));
        let roots: Vec<T> = o.given.iter().chain(&o.values).copied().collect();
        let (vars, bytes) = if to_cut { variables(k, &roots) } else { (vec![], vec![]) };
        want.extend(&vars);
        want.extend(bytes.iter().flat_map(|(b, a)| [*b, *a]));
        // From the entry a violation may be a real one. Then the assumption about the frame has to hold too.
        if cut == 0
            && !matches!(o.to, To::Cut(_))
            && let Some(c) = self.refute(k, o, goals)?
        {
            return Ok(Step::Refuted(c));
        }
        let Some(value) = self.values(k, o, goals, Extra { assume: false, also: &want })? else {
            return Ok(Step::Stuck(format!("the solver finds no answer in time for {}", o.what)));
        };
        let value = |t: T| value.get(&t).copied().unwrap_or(0);
        let failed: Vec<&&Goal> = goals.iter().filter(|g| value(g.term) == 0).collect();
        let first = failed.first().copied().or(goals.first()).map_or(String::new(), |g| g.what.clone());
        let sp = value(k.t.sp()) as u64;
        match o.to {
            To::Cut(c) => {
                let mut weaker = false;
                for g in failed.iter().filter(|g| g.tag == Tag::Must) {
                    let off = g.at.map(|a| (value(a) as u64).wrapping_sub(sp) as i64);
                    if !off.is_some_and(|off| w.open(c, off)) {
                        return Ok(Step::Stuck(format!("{} is not the same on both sides", g.what)));
                    }
                    weaker = true;
                }
                if weaker {
                    w.sample(c);
                    return Ok(Step::Weaker);
                }
                let sample = Sample { sp, values: o.values.iter().map(|t| value(*t)).collect() };
                let fits = w.places[c].items.len() == sample.values.len();
                if fits && w.places[c].add(sample) {
                    // One violation at a time would need a question for each value that is not the same.
                    let numbers: Vec<u128> = w.numbers.iter().copied().chain([0, u128::MAX]).collect();
                    let found = Found {
                        sp,
                        vars: vars.iter().map(|v| (*v, value(*v))).collect(),
                        bytes: bytes.iter().map(|(b, a)| (value(*a) as u64, value(*b) as u8)).collect(),
                    };
                    for values in vary(k, o, &found, &numbers, self.questions as u64) {
                        w.places[c].add(Sample { sp, values });
                    }
                    self.sift(k, o, c, w)?;
                    return Ok(Step::Weaker);
                }
                // The sample is known, and yet something fails: take it away by name.
                for g in &failed {
                    w.ban(c, g.tag, self.o);
                }
                Ok(if failed.is_empty() { Step::Stuck(first) } else { Step::Weaker })
            }
            To::Nowhere => {
                for (m, g) in &o.ways {
                    if value(*g) == 1 {
                        match m {
                            Meet::Cuts(at) if w.places.len() < 400 && !w.places.iter().any(|p| p.at == *at) => {
                                w.add_place(*at);
                                return Ok(Step::Weaker);
                            }
                            Meet::Calls(at) if w.calls.len() < 400 => {
                                w.calls.push(self.call(w.covers, w.facts, *at, w.keep).0);
                                // Both go on behind it, and there they have to meet.
                                let next = [0, 1].map(|s: usize| w.covers[s].nodes[at[s]].next.first());
                                if let [Some(Edge::To(a)), Some(Edge::To(b))] = next
                                    && !w.places.iter().any(|p| p.at == [*a, *b])
                                {
                                    w.add_place([*a, *b]);
                                }
                                return Ok(Step::Weaker);
                            }
                            _ => {}
                        }
                    }
                }
                Ok(Step::Stuck(format!("it is not shown that {first}")))
            }
            To::Call(c) => {
                let only_stack = failed.iter().all(|g| matches!(g.tag, Tag::StackArg(_)));
                if only_stack && !failed.is_empty() && w.calls[c].args.is_none() {
                    if self.o.stack_args == StackArgs::AssumeNone {
                        w.calls[c].args = Some(0);
                        return Ok(Step::Weaker);
                    }
                    return Ok(Step::Stuck(format!("{first}: it is not the same, and the callee is not known")));
                }
                Ok(Step::Stuck(format!("{first} is not shown to be the same")))
            }
            To::Frame | To::Far(_) => {
                let failed: Vec<&Goal> = failed.into_iter().copied().collect();
                if w.outside(k, cut, o, if failed.is_empty() { goals } else { &failed }) {
                    return Ok(Step::Weaker);
                }
                Ok(Step::Stuck(format!("it is not shown {first}")))
            }
            _ => Ok(Step::Stuck(format!("{first} is not shown to be the same"))),
        }
    }

    /// Takes away all facts that need not hold. There may be one for each number of the functions, and a sample refutes
    /// only some of them.
    fn sift(&mut self, k: &Kernel, o: &Obligation, cut: usize, w: &mut Work) -> Result<(), Error> {
        let facts: Vec<&Goal> = o.goals.iter().filter(|g| matches!(g.tag, Tag::Fact(_))).collect();
        if facts.len() < 2 || !self.alive()? {
            return Ok(());
        }
        self.questions += 1;
        let mut solver = self.solver();
        solver.timeout_ms = solver.timeout_ms.min(FIRST_MS);
        let answers = solver.hints(&k.each(o, &facts))?;
        // The numbers of the facts are those of the relation as it was when the question was made.
        let relation = &k.relation(cut).facts;
        for (g, a) in facts.iter().zip(answers) {
            if let (Tag::Fact(n), Sat::Yes) = (g.tag, a)
                && let Some(f) = relation.get(n)
            {
                w.places[cut].banned_facts.insert(f.to_string());
            }
        }
        Ok(())
    }

    /// Makes an input from a model of a violation on the way from the entry, and runs it.
    fn refute(
        &mut self,
        k: &mut Kernel,
        o: &Obligation,
        goals: &[&Goal],
    ) -> Result<Option<Box<Counterexample>>, Error> {
        let Some(mem) = k.entry_mem else { return Ok(None) };
        let mut roots = o.given.clone();
        roots.extend(goals.iter().map(|g| g.term));
        roots.extend(&k.assumed);
        let mut places: BTreeSet<T> = BTreeSet::new();
        for t in k.t.reachable(&roots) {
            match k.t.node(t) {
                Node::Select(_, a) | Node::Store(_, a, _) => {
                    places.insert(a);
                }
                _ => {}
            }
        }
        let bytes: Vec<(T, T)> = places.into_iter().take(1500).map(|a| (a, k.t.select(mem, a, false))).collect();
        let inputs = k.inputs.clone();
        let mut want: Vec<T> = inputs.iter().map(|x| x.1).collect();
        want.extend(bytes.iter().flat_map(|(a, b)| [*a, *b]));
        // An input with a pointer into the frame may not count, so the first one is asked to have none.
        let mut far = o.clone();
        far.given.extend(inputs.iter().filter(|(l, _)| l.width() == 64).filter_map(|(_, t)| k.far(*t)));
        for o in [&far, o] {
            if let Some(value) = self.values(k, o, goals, Extra { assume: true, also: &want })?
                && let Some(c) = self.try_values(&inputs, &bytes, &value)
            {
                return Ok(Some(c));
            }
        }
        Ok(None)
    }

    /// Runs both sides on the input of a model.
    fn try_values(
        &mut self,
        inputs: &[(Loc, T)],
        bytes: &[(T, T)],
        value: &HashMap<T, u128>,
    ) -> Option<Box<Counterexample>> {
        let value = |t: T| value.get(&t).copied().unwrap_or(0);
        let mut memory: BTreeMap<u64, u8> = BTreeMap::new();
        for (a, b) in bytes {
            memory.insert(value(*a) as u64, value(*b) as u8);
        }
        for seed in 1..4 {
            let input = Input {
                regs: inputs.iter().map(|(l, t)| concrete::Val { loc: *l, value: value(*t) }).collect(),
                constants: self.o.constants.clone(),
                callee_args: self.o.callee_args.clone(),
                args: self.eyes.args,
                memory: memory.iter().map(|(a, b)| (*a, *b)).collect(),
                fill: seed,
                seed,
                ..Input::default()
            };
            if let Some(c) = self.try_input(&input) {
                return Some(c);
            }
        }
        None
    }

    /// Everything was shown. Now the kernel makes the questions again, and only what it asks counts.
    fn finish(&mut self, proof: Proof) -> Result<Attempt, Error> {
        let made = match certificate::questions(self.f, &proof, self.o.max_terms, self.bound) {
            Ok(m) => m,
            Err(e) => return Ok(Attempt::Stuck(e.to_string())),
        };
        for q in &made.questions {
            if self.ask(&q.text, u64::MAX)? != Sat::No {
                return Ok(Attempt::Stuck(format!("not confirmed: {}", q.what)));
            }
        }
        let mut open = BTreeSet::new();
        for (c, q) in &made.extras {
            if !open.contains(c) && self.ask(&q.text, u64::MAX)? != Sat::No {
                open.insert(*c);
            }
        }
        let mut questions = made.questions;
        questions.extend(made.extras.into_iter().filter(|(c, _)| !open.contains(c)).map(|e| e.1));
        let assumptions = with_open(made.assumptions, &open);
        if self.bound.is_some() {
            // `bounded` says what was left out.
            return Ok(Attempt::Proven(Verdict::Bounded { limit: String::new(), why: String::new(), assumptions }));
        }
        let certificate = Certificate {
            version: 1,
            original: self.f[0].to_string(),
            candidate: self.f[1].to_string(),
            proof,
            open,
            questions,
            merges: made.merges,
            solver: self.o.solver.version()?,
            max_terms: self.o.max_terms,
        };
        Ok(Attempt::Proven(Verdict::Proven { assumptions, certificate: Box::new(certificate) }))
    }
}

/// The variables of terms but for the stack pointer, and the bytes that they read from a memory as it was given, each
/// with its address.
fn variables(k: &Kernel, roots: &[T]) -> (Vec<T>, Vec<(T, T)>) {
    let (mut vars, mut bytes) = (vec![], vec![]);
    for t in k.t.reachable(roots) {
        match k.t.node(t) {
            Node::Var(..) if t != k.t.sp() => vars.push(t),
            Node::Select(m, a) if matches!(k.t.node(m), Node::Mem(_)) => bytes.push((t, a)),
            _ => {}
        }
    }
    (vars, bytes)
}

/// A state in which the conditions of an obligation hold, as the solver found it.
struct Found {
    sp: u64,
    vars: HashMap<T, u128>,
    /// What was read from memory as it was given.
    bytes: HashMap<u64, u8>,
}

/// Other states for which the conditions of an obligation hold, made from one by changing whatever may change. Returns
/// the values that the obligation leads to.
fn vary(k: &Kernel, o: &Obligation, start: &Found, numbers: &[u128], seed: u64) -> Vec<Vec<u128>> {
    let roots: Vec<T> = o.given.iter().chain(&o.values).copied().collect();
    let mut names: Vec<T> = start.vars.keys().copied().collect();
    names.sort_unstable();
    let run = |vars: &HashMap<T, u128>, byte: &dyn Fn(u64) -> u8| {
        let var = |t: T| vars.get(&t).copied().unwrap_or(start.sp.into());
        let got = k.t.eval(&roots, &var, &|_, a| byte(a));
        let (given, values) = got.split_at(o.given.len());
        given.iter().all(|g| *g == 1).then(|| values.to_vec())
    };
    let mut out = vec![];
    for round in 0..VARIED {
        let seed = mix(seed << 8 | u64::from(round));
        let other = |a: u64| mix(seed ^ mix(a)) as u8;
        let same = |a: u64| start.bytes.get(&a).copied().unwrap_or(0);
        // Memory with other contents, if no condition speaks of it.
        let free = run(&start.vars, &other).is_some();
        let byte: &dyn Fn(u64) -> u8 = if free { &other } else { &same };
        let mut now = start.vars.clone();
        let mut last = None;
        // All variables at once, and where that breaks a condition, each half for itself.
        let mut todo = vec![&names[..]];
        let mut tries = 0;
        while let Some(part) = todo.pop() {
            tries += 1;
            if tries > TRIES {
                break;
            }
            let mut next = now.clone();
            for v in part {
                let r = mix(seed ^ mix(u64::from(*v)));
                // The numbers of the functions are where comparisons change.
                let r = match round % 4 {
                    0 => u128::from(r) << 64 | u128::from(mix(!r)),
                    1 => u128::from(r & 0xff),
                    _ => {
                        let n = numbers.get((r >> 8) as usize % numbers.len().max(1)).copied().unwrap_or(0);
                        n.wrapping_add([0, 0, 1, u128::MAX][r as usize % 4])
                    }
                };
                next.insert(*v, r & firefly_ir::mask(k.t.width(*v)));
            }
            match run(&next, byte) {
                Some(values) => (now, last) = (next, Some(values)),
                None if part.len() > 1 => {
                    let (a, b) = part.split_at(part.len() / 2);
                    todo.extend([a, b]);
                }
                None => {}
            }
        }
        out.extend(last);
    }
    out
}

/// Compares the values that the sides have at two nodes.
struct Alike<'a> {
    covers: &'a [Cover; 2],
    facts: &'a [Facts; 2],
    /// For each node its items, and their values by input and visit.
    nodes: HashMap<(usize, usize), Values>,
    counts: HashMap<[usize; 2], usize>,
}

type Values = (Vec<Item>, Vec<Vec<Vec<u128>>>);

impl Alike<'_> {
    fn node(&mut self, seen: &[(u64, [Trace; 2])], s: usize, n: usize) {
        self.nodes.entry((s, n)).or_insert_with(|| {
            let live = &self.facts[s].live[self.covers[s].nodes[n].block];
            let items: Vec<Item> = live.iter().copied().filter(|i| i.width() >= 8).collect();
            let of = |(sp, t): &(u64, [Trace; 2])| {
                let states = t[s].iter().filter(|x| x.0 == n);
                states.map(|x| items.iter().map(|i| item(&x.1, *sp, *i)).collect()).collect()
            };
            let values = seen.iter().map(of).collect();
            (items, values)
        });
    }

    /// How many values of the original at one node are also held by the candidate at the other, whenever they meet
    /// there.
    fn count(&mut self, seen: &[(u64, [Trace; 2])], at: [usize; 2]) -> usize {
        if let Some(n) = self.counts.get(&at) {
            return *n;
        }
        self.node(seen, 0, at[0]);
        self.node(seen, 1, at[1]);
        let ((a, x), (b, y)) = (&self.nodes[&(0, at[0])], &self.nodes[&(1, at[1])]);
        let visits: Vec<(&Vec<u128>, &Vec<u128>)> = x.iter().zip(y).flat_map(|(x, y)| x.iter().zip(y)).collect();
        let same = |i: usize| {
            visits.iter().any(|v| v.0[i] != visits[0].0[i])
                && (0..b.len()).any(|j| {
                    let m = firefly_ir::mask(a[i].width().min(b[j].width()));
                    visits.iter().all(|(x, y)| x[i] & m == y[j] & m)
                })
        };
        let n = (0..a.len()).filter(|i| same(*i)).count();
        self.counts.insert(at, n);
        n
    }
}

enum Step {
    Holds,
    Weaker,
    Refuted(Box<Counterexample>),
    Stuck(String),
}

#[derive(PartialEq, Eq)]
struct Meeting {
    cuts: Vec<[usize; 2]>,
    calls: Vec<[usize; 2]>,
}

/// Where an edge leads in a state.
fn way(e: &Edge, s: &State, sp: u64) -> Option<usize> {
    let mut e = e;
    loop {
        match e {
            Edge::Never => return None,
            Edge::To(n) => return Some(*n),
            Edge::By(i, cases, rest) => {
                let v = item(s, sp, *i);
                match cases.iter().find(|c| c.value == v) {
                    Some(c) => return Some(c.to),
                    None => e = rest,
                }
            }
        }
    }
}

fn item(s: &State, sp: u64, i: Item) -> u128 {
    match i {
        Item::Loc(l) => s.get(l),
        Item::Slot(off, n) => s.load(sp.wrapping_add(off as u64), n),
        Item::At(p, off, n) => s.load((item(s, sp, p.item()) as u64).wrapping_add(i64::from(off) as u64), n),
    }
}

/// Whether the value that a statement gives to a location is read.
fn used(f: &Function, b: usize, at: usize, l: Loc, facts: &Facts) -> bool {
    let block = &f.blocks[b];
    let reads = |e: &firefly_ir::Expr| {
        let mut yes = false;
        e.visit(&mut |e| yes |= *e == firefly_ir::Expr::Loc(l));
        yes
    };
    for s in &block.stmts[at + 1..] {
        match s {
            Stmt::Set(m, e) => {
                if reads(e) {
                    return true;
                }
                if *m == l {
                    return false;
                }
            }
            Stmt::Store { addr, value, .. } => {
                if reads(addr) || reads(value) {
                    return true;
                }
            }
            Stmt::Havoc(m) => {
                if *m == l {
                    return false;
                }
            }
        }
    }
    use firefly_ir::Term::{Call, Goto, If, Ret, Switch, Trap};
    match &block.term {
        Some(If(e, ..) | Switch(e, ..) | Call(e, _) | Ret(e)) if reads(e) => true,
        Some(Ret(_)) => !matches!(l, Loc::Tmp(..)),
        Some(t @ (Goto(_) | If(..) | Switch(..) | Call(..))) => {
            t.targets().iter().any(|t| facts.live[*t].contains(&Item::Loc(l)))
        }
        Some(Trap(_)) | None => false,
    }
}

/// The state of one attempt.
struct Work<'a> {
    facts: &'a [Facts; 2],
    compared: BTreeSet<(Side, Item)>,
    numbers: BTreeSet<u128>,
    exprs: Vec<Value>,
    covers: &'a [Cover; 2],
    memory: Memory,
    places: Vec<Place>,
    calls: Vec<Call>,
    /// Whether callees are taken to leave their arguments as they were, wherever that may be assumed.
    keep: bool,
    havoc: Vec<(Site, Site)>,
    written: [Vec<(i64, u8)>; 2],
    /// See [`Proof::args`].
    args: u32,
    /// How each question was answered, if not in the plain way.
    ways: BTreeMap<(usize, usize, Option<usize>), How>,
    constants: Vec<Constant>,
    /// The states that the runs had at each place: the entry stack pointer and both sides.
    states: Vec<Vec<(u64, State, State)>>,
    /// Goals that got no answer in a short time: the cut, and what they are about.
    hard: BTreeSet<(usize, String, String)>,
}

impl Work<'_> {
    fn is_hard(&self, cut: usize, o: &Obligation, g: &Goal) -> bool {
        self.hard.contains(&(cut, o.what.clone(), g.what.clone()))
    }

    fn set_hard(&mut self, cut: usize, o: &Obligation, g: &Goal) {
        self.hard.insert((cut, o.what.clone(), g.what.clone()));
    }

    fn add_place(&mut self, at: [usize; 2]) {
        let mut items = vec![];
        for s in Side::BOTH {
            let b = self.covers[s as usize].nodes[at[s as usize]].block;
            for i in &self.facts[s as usize].live[b] {
                // In one memory, what is not listed is the same on both sides.
                if self.memory == Memory::Split || matches!(i, Item::Loc(_)) {
                    items.push((s, *i));
                }
            }
        }
        sort(&mut items);
        self.places.push(Place { at, items, ..Place::default() });
        self.states.push(vec![]);
    }

    /// Lists places in memory whose contents a side holds in a register or in its frame.
    fn loaded(&mut self, p: usize) {
        let states = &self.states[p];
        if states.len() < 3 {
            return;
        }
        let place = &self.places[p];
        let of = |(sp, a, b): &(u64, State, State), (s, i): (Side, Item)| {
            item(if s == Side::Original { a } else { b }, *sp, i)
        };
        let shapes: BTreeSet<(u8, i32)> = self.facts.iter().flat_map(|f| f.loads.iter().copied()).collect();
        let pointers: Vec<(Side, Pointer)> = place
            .items
            .iter()
            .filter(|(s, i)| i.width() == 64 && states.iter().any(|x| of(x, (*s, *i)) != of(&states[0], (*s, *i))))
            .filter_map(|(s, i)| match i {
                Item::Loc(l) => Some((*s, Pointer::Loc(*l))),
                Item::Slot(off, 8) => Some((*s, Pointer::Slot(*off))),
                _ => None,
            })
            .collect();
        // The frame has items of its own.
        let own = |p: &(Side, Pointer)| {
            let at = |s: &(u64, State, State)| of(s, (p.0, p.1.item())) as u64;
            states.iter().all(|s| (at(s).wrapping_sub(s.0) as i64).unsigned_abs() <= crate::proof::STACK)
        };
        let pointers: Vec<(Side, Pointer)> = pointers.into_iter().filter(|p| !own(p)).collect();
        let mut found: Vec<(Side, Item)> = vec![];
        for x in place.items.iter().filter(|x| x.1.width() >= 8) {
            let values: Vec<u128> = states.iter().map(|s| of(s, *x)).collect();
            if values.iter().all(|v| *v == values[0]) {
                continue;
            }
            let hit = pointers.iter().flat_map(|p| shapes.iter().map(move |s| (p, s))).find(|((s, p), (n, off))| {
                let at = Item::At(*p, *off, *n);
                // An address that is held is not what stands there.
                n * 8 <= x.1.width()
                    && states.iter().zip(&values).all(|(st, v)| {
                        let m = of(st, (*s, at));
                        let w = x.1.width();
                        *v == m || *v == firefly_ir::eval::signed(n * 8, m) as u128 & firefly_ir::mask(w)
                    })
            });
            if let Some(((s, p), (n, off))) = hit {
                let at = (*s, Item::At(*p, *off, *n));
                if !found.contains(&at) && found.len() < 12 {
                    found.push(at);
                }
            }
        }
        let place = &mut self.places[p];
        place.items.extend(found);
        sort(&mut place.items);
    }

    /// Lists the pieces of the frame in which the runs differ.
    fn open_differing(&mut self, p: usize) {
        if self.memory == Memory::Split {
            return;
        }
        let mut offs = BTreeSet::new();
        for f in self.facts {
            for (off, n) in &f.pieces {
                for k in 0..i64::from(*n) {
                    let differs = |(sp, a, b): &(u64, State, State)| {
                        let at = sp.wrapping_add((off + k) as u64);
                        a.byte(at) != b.byte(at)
                    };
                    if self.states[p].iter().any(differs) {
                        offs.insert(off + k);
                    }
                }
            }
        }
        for off in offs {
            self.open(p, off);
        }
    }

    /// Lets the sides differ in the pieces of the frame around an offset.
    fn open(&mut self, p: usize, off: i64) -> bool {
        if self.memory == Memory::Split || p == 0 {
            return false;
        }
        let mut new = false;
        for s in Side::BOTH {
            let f = &self.facts[s as usize];
            let Some((o, n)) = f.pieces.iter().find(|(o, n)| (*o..*o + i64::from(*n)).contains(&off)) else {
                continue;
            };
            let item = (s, Item::Slot(*o, *n));
            let place = &mut self.places[p];
            if !place.items.contains(&item) {
                place.items.push(item);
                let b = self.covers[s as usize].nodes[place.at[s as usize]].block;
                if !f.live[b].contains(&item.1) {
                    place.idle.insert(item);
                }
                new = true;
            }
        }
        sort(&mut self.places[p].items);
        new
    }

    /// Takes the samples of a place from the runs again.
    fn sample(&mut self, p: usize) {
        let place = &mut self.places[p];
        place.samples.clear();
        for (sp, a, b) in &self.states[p] {
            let of = |(s, i): &(Side, Item)| item(if *s == Side::Original { a } else { b }, *sp, *i);
            let values = place.items.iter().map(of).collect();
            place.add(Sample { sp: *sp, values });
        }
    }

    /// These addresses have to be outside of the frame, and that was not shown. If it can be said in terms of the cut
    /// where the segment begins, it becomes a part of what is known there, and those before have to show it. Returns
    /// whether anything has changed.
    fn outside(&mut self, k: &Kernel, cut: usize, o: &Obligation, goals: &[&Goal]) -> bool {
        let mut changed = false;
        for g in goals {
            let mut new = false;
            if let (Some(at), true) = (g.at, cut > 0)
                && let Some(v) = k.value_of(at)
            {
                new = self.places[cut].need_far(v);
            }
            if let (To::Far(to), Tag::Far(n), false) = (o.to, g.tag, new)
                && let Some(v) = k.relation(to).far.get(n)
            {
                let place = &mut self.places[to];
                place.far.retain(|x| x != v);
                new = place.banned_far.insert(v.clone());
            }
            changed |= new;
        }
        changed
    }

    fn proof(&self, o: &Options) -> Proof {
        let mut outputs = o.outputs.clone();
        outputs.sort_unstable();
        outputs.dedup();
        Proof {
            memory: self.memory,
            aligned: o.aligned_stack,
            covers: self.covers.clone(),
            cuts: self
                .places
                .iter()
                .map(|p| Cut { at: p.at, relation: p.relation(&self.compared, &self.numbers, &self.exprs) })
                .collect(),
            calls: self.calls.clone(),
            havoc: self.havoc.clone(),
            outputs,
            constants: self.constants.clone(),
            ways: vec![],
            args: self.args,
            written: self.written.clone(),
        }
    }

    /// Admits that a value depends on the stack pointer.
    fn taint(&mut self, cut: usize, t: Tainted, proof: &Proof) -> bool {
        let place = &mut self.places[cut];
        match t {
            Tainted::Frame(s) => !std::mem::replace(&mut place.frame_tainted[s as usize], true),
            Tainted::Def(n) => {
                let r = &proof.cuts[cut].relation;
                let mut todo = vec![(r.defs[n].side, r.defs[n].item)];
                let mut new = false;
                // The items that this one is defined by carry it.
                while let Some(i) = todo.pop() {
                    match r.defs.iter().find(|d| (d.side, d.item) == i).and_then(|d| d.is.as_ref()) {
                        None => new |= place.tainted.insert(i),
                        Some(v) => v.items(&mut |s, i| todo.push((s, i))),
                    }
                }
                new
            }
        }
    }

    fn ban(&mut self, cut: usize, tag: Tag, o: &Options) {
        let r = self.proof(o).cuts.swap_remove(cut).relation;
        match tag {
            Tag::Def(n) => {
                if let Some(d) = r.defs.get(n)
                    && let Some(v) = d.is.clone()
                {
                    let v: Value = v;
                    self.places[cut].banned.insert((d.side, d.item, v));
                }
            }
            Tag::Fact(n) => {
                if let Some(f) = r.facts.get(n) {
                    self.places[cut].banned_facts.insert(f.to_string());
                }
            }
            Tag::Must | Tag::StackArg(_) | Tag::Far(_) => {}
        }
    }
}
