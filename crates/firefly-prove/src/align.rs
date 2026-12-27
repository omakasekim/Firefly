//! Finds where two functions are at the same time, from runs on the same inputs.
//!
//! Every loop needs a point where the sides meet. Two nodes can be one if all runs pass both of them equally often
//! between the points that are known already. If one side does in one round of a loop what takes the other several rounds,
//! the nodes of the other are copied, one set for each round. If only one side has a loop, all rounds of it are copied.
//! A wrong choice costs time and nothing else: the kernel checks whatever comes out.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;

use firefly_ir::interp::State;
use firefly_ir::{Function, Term, mask};

use crate::concrete::{self, Input, Run};
use crate::cover::{Facts, components, successors};
use crate::proof::{Cover, Edge, Item};
use crate::solver::Clock;

/// So many runs are looked at.
pub const TRACES: usize = 48;
/// Runs with more steps than this do not help to find where the loops meet, if there are others.
const LONG: usize = 1200;
/// So many runs show where two loops are alike, for so many pairs of nodes.
const LIKE: usize = 12;
const PAIRS: usize = 100;
/// So many states inside of loops are kept of each of these runs, and so many where the sides meet of every run.
const STATES: usize = 320;
const VISITS: usize = 64;
/// So many choices of meeting points are tried: blocks with the same address, those at which most is the same, the
/// simplest, and the second best.
pub const CHOICES: usize = 4;
/// So many rounds of a loop may belong to one of the other side, if that has one, two or three loops there.
const STRIDES: [usize; 3] = [64, 32, 16];
/// So many rounds may always come before the first one of the other side.
const SKIP: usize = 3;
/// A loop that has no counterpart although the other side has loops too is copied at first only if it was never seen to go
/// more rounds than this.
const SHORT: usize = 8;
/// So many nodes are made at most when a loop is copied.
const COPIES: usize = 1200;
/// So many nodes of a part are tried in its place, and so many of those that are visited equally often are compared.
const NODES: usize = 8;
const EQUALS: usize = 4;
/// So many ways in which two loops may go together are looked at closely, the simplest ones.
const WAYS: usize = 32;

/// Where both sides meet, and the covers in which these places are.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Meeting {
    pub covers: [Cover; 2],
    /// For each node the one that it stands for in the covers with which this began.
    of: [Vec<usize>; 2],
    pub cuts: Vec<[usize; 2]>,
    /// The copies from which both sides go on, where these are not the ones that they came to.
    pub on: BTreeMap<[usize; 2], [usize; 2]>,
    pub calls: Vec<[usize; 2]>,
    /// A side with a loop that the other one has not, and how many rounds of it there are at most, as is hoped.
    pub alone: Option<(usize, usize)>,
}

/// The stack pointer at the entry, and the states of both sides at one time.
pub type Pair = (u64, State, State);

/// The runs that show how the functions go.
pub struct Runs<'a> {
    pub f: [&'a Function; 2],
    pub facts: &'a [Facts; 2],
    pub inputs: &'a [Input],
    pub steps: usize,
    /// When to give up.
    pub until: Clock,
}

/// The nodes that both sides pass in one run.
type Path = [Vec<usize>; 2];
/// A loop: where it is entered, and all of its nodes.
type Part = (usize, BTreeSet<usize>);

impl Runs<'_> {
    /// The nodes that a run on this input passes.
    fn path(&self, covers: &[Cover; 2], input: &Input) -> Path {
        let mut input = input.clone();
        let sp = input.sp();
        let mut out: Path = Default::default();
        let mut calls: Option<Run> = None;
        for s in [0, 1] {
            let (cover, path) = (&covers[s], &mut out[s]);
            let others = calls.as_ref().map(|r| r.calls.as_slice());
            let r = concrete::run(self.f[s], s, &mut input, others, self.steps, |b, state| {
                let next = match path.last() {
                    None => Some(0),
                    Some(n) => cover.nodes[*n]
                        .next
                        .iter()
                        .filter_map(|e| way(e, state, sp))
                        .find(|m| cover.nodes[*m].block == b),
                };
                path.extend(next);
                next.is_some()
            });
            calls = Some(r);
        }
        out
    }

    /// The states of both sides before these steps, which are in order.
    fn states(&self, input: &Input, steps: [&[usize]; 2]) -> [Vec<State>; 2] {
        let mut input = input.clone();
        let mut out = [vec![], vec![]];
        let mut calls: Option<Run> = None;
        for s in [0, 1] {
            let (mut step, mut want) = (0, steps[s].iter().copied().peekable());
            let others = calls.as_ref().map(|r| r.calls.as_slice());
            let r = concrete::run(self.f[s], s, &mut input, others, self.steps, |_, state| {
                if want.next_if_eq(&step).is_some() {
                    out[s].push(state.clone());
                }
                step += 1;
                // What the first side calls matters to the second one.
                s == 0 || want.peek().is_some()
            });
            calls = Some(r);
        }
        out
    }

    /// The states of both sides where they meet.
    pub fn samples(&self, m: &Meeting) -> HashMap<[usize; 2], Vec<Pair>> {
        let mut out: HashMap<[usize; 2], Vec<Pair>> = HashMap::new();
        if m.cuts.is_empty() {
            return out;
        }
        let first = m.first();
        let next = m.next();
        let stops = [0, 1].map(|s: usize| m.cuts.iter().map(|c| c[s]).collect::<BTreeSet<_>>());
        for input in self.inputs.iter().take(TRACES * 2) {
            if self.until.over() {
                break;
            }
            let Some(path) = m.follow(&next, &stops, &self.path(&first, input)) else { continue };
            let steps = [0, 1].map(|s: usize| {
                let at = path[s].iter().enumerate().skip(1).filter(|(_, n)| stops[s].contains(n));
                at.map(|x| x.0).take(VISITS).collect::<Vec<_>>()
            });
            let [a, b] = self.states(input, [&steps[0], &steps[1]]);
            for (((i, j), a), b) in steps[0].iter().zip(&steps[1]).zip(a).zip(b) {
                out.entry([path[0][*i], path[1][*j]]).or_default().push((input.sp(), a, b));
            }
        }
        out
    }

    fn is_call(&self, covers: &[Cover; 2], s: usize, n: usize) -> bool {
        matches!(self.f[s].blocks[covers[s].nodes[n].block].term, Some(Term::Call(..)))
    }

    /// Calls that no run came to: where only one call can come next on each side, it is the same one. A wrong pair
    /// costs time and nothing else.
    fn calls_in_step(
        &self,
        covers: &[Cover; 2],
        next: &[Vec<Vec<usize>>; 2],
        known: &BTreeSet<[usize; 2]>,
    ) -> BTreeSet<[usize; 2]> {
        let following = |s: usize, from: usize| {
            let (mut calls, mut seen, mut todo) = (vec![], BTreeSet::new(), vec![from]);
            while let Some(n) = todo.pop() {
                if !seen.insert(n) {
                    continue;
                }
                if self.is_call(covers, s, n) {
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

    /// Points at which the sides meet, for some of the choices (there are `CHOICES`), the best one first.
    pub fn align(&self, covers: &[Cover; 2], choices: Range<usize>) -> Result<Vec<Meeting>, String> {
        let next = [successors(&covers[0]), successors(&covers[1])];
        let mut runs: Vec<(usize, Path)> =
            self.inputs.iter().take(TRACES * 2).map(|i| self.path(covers, i)).enumerate().collect();
        runs.sort_by_key(|(_, p)| p[0].len() + p[1].len());
        let short = runs.partition_point(|(_, p)| p[0].len() + p[1].len() <= LONG);
        runs.truncate(short.max(8));
        let mut stops: [BTreeSet<usize>; 2] = Default::default();
        for s in [0, 1] {
            let calls = (0..covers[s].nodes.len()).filter(|n| self.is_call(covers, s, *n));
            stops[s] = calls.flat_map(|n| next[s][n].iter().copied()).collect();
        }
        let mut calls: BTreeSet<[usize; 2]> = BTreeSet::new();
        for (_, p) in &runs {
            let of = |s: usize| p[s].iter().copied().filter(move |n| self.is_call(covers, s, *n));
            calls.extend(of(0).zip(of(1)).map(|(a, b)| [a, b]));
        }
        let guessed = self.calls_in_step(covers, &next, &calls);
        calls.extend(&guessed);
        // Both go on behind a call, and there they have to meet.
        let behind: BTreeSet<[usize; 2]> =
            guessed.iter().flat_map(|[a, b]| next[0][*a].iter().zip(&next[1][*b]).map(|(a, b)| [*a, *b])).collect();
        let mut like = Like { runs: self, paths: &runs, covers, states: None, values: HashMap::new() };
        let mut out: Vec<Meeting> = vec![];
        let mut why = String::new();
        for choice in choices {
            let mut m = Meeting {
                covers: covers.clone(),
                of: [0, 1].map(|s: usize| (0..covers[s].nodes.len()).collect()),
                cuts: vec![],
                on: BTreeMap::new(),
                calls: calls.iter().copied().collect(),
                alone: None,
            };
            match self.meet(&mut m, stops.clone(), behind.clone(), &mut like, choice) {
                Ok(()) if !out.contains(&m) => out.push(m),
                Ok(()) => {}
                Err(e) => why = e,
            }
        }
        // One head for a loop says more than cuts on each of the ways through it, and copies make questions large.
        out.sort_by_key(|m| (m.covers.iter().map(|c| c.nodes.len()).sum::<usize>() > 2 * COPIES, m.cuts.len()));
        if out.is_empty() { Err(why) } else { Ok(out) }
    }

    /// Finds a point for each loop.
    fn meet(
        &self,
        m: &mut Meeting,
        mut stops: [BTreeSet<usize>; 2],
        mut cuts: BTreeSet<[usize; 2]>,
        like: &mut Like,
        choice: usize,
    ) -> Result<(), String> {
        // Each round takes at least one loop away.
        for _ in 0..200 {
            if self.until.over() {
                return Err("out of time".into());
            }
            let next = m.next();
            let Some(paths) = like.paths.iter().map(|(_, p)| m.follow(&next, &stops, p)).collect::<Option<Vec<_>>>()
            else {
                return Err("the two functions do not go the same way through their loops and calls".into());
            };
            let parts = [0, 1].map(|s: usize| components(&next[s], &stops[s]));
            if parts.iter().all(Vec::is_empty) {
                let stops = &stops;
                for p in &paths {
                    let of = |s: usize| p[s].iter().skip(1).copied().filter(move |n| stops[s].contains(n));
                    cuts.extend(of(0).zip(of(1)).map(|(a, b)| [a, b]));
                }
                m.unseen(&next, stops, &mut cuts);
                cuts.remove(&[0, 0]);
                m.cuts = cuts.into_iter().collect();
                return Ok(());
            }
            let now = Now::new(&next, &stops, &paths, &parts);
            let pair = self.together(m, &now, like, choice);
            // Nodes that are passed equally often may still be a round apart.
            let group = if choice == 2 && pair.is_some() { None } else { like.group(m, &now, choice, pair.is_none()) };
            let better = group.filter(|g| pair.is_none_or(|p| g.0 > p.0));
            if let (Some((_, at)), None) = (pair, &better) {
                stops[0].insert(at[0]);
                stops[1].insert(at[1]);
                cuts.insert(at);
            } else if let Some((_, g)) = better {
                stops[g.side].extend(m.copy_rounds(&g));
                stops[1 - g.side].extend(g.pace.heads.iter().map(|h| h.0));
            } else if !m.unroll(&now, &stops, &paths, choice) && !m.unvisited(&now, &mut stops, choice) {
                return Err(match parts.iter().position(Vec::is_empty) {
                    Some(0) => "the candidate has a loop that the other side has not".into(),
                    Some(_) => "the original has a loop that the other side has not".into(),
                    None => "the loops of the two functions do not run in step".into(),
                });
            }
        }
        Err("the functions have too many loops".into())
    }

    /// Two nodes that all runs pass equally often between the points that are there already, and how much is the same
    /// there.
    fn together(&self, m: &Meeting, now: &Now, like: &mut Like, choice: usize) -> Option<(usize, [usize; 2])> {
        let [x, y] = [0, 1].map(|s: usize| {
            let nodes: BTreeSet<usize> = now.parts[s].iter().flat_map(|p| p.1.iter().copied()).collect();
            nodes.into_iter().filter(|n| now.seen(s, *n)).map(|n| (n, now.when(s, n))).collect::<Vec<_>>()
        });
        let mut by: HashMap<&[When], Vec<usize>> = HashMap::new();
        for (n, v) in &y {
            by.entry(v).or_default().push(*n);
        }
        let heads = [0, 1].map(|s: usize| now.parts[s].iter().map(|p| p.0).collect::<BTreeSet<_>>());
        let mut pairs: Vec<(i32, usize, usize)> = vec![];
        for (a, v) in &x {
            for b in by.get(&v[..]).into_iter().flatten() {
                let score = 4 * i32::from(heads[0].contains(a))
                    + 4 * i32::from(heads[1].contains(b))
                    + i32::from(now.next[0][*a].len() == now.next[1][*b].len());
                pairs.push((-score, *a, *b));
            }
        }
        pairs.sort_unstable();
        pairs.truncate(PAIRS);
        let mut same = |a: usize, b: usize| like.count(m, now, 0, &[a], &Pace { skip: 0, heads: vec![(b, 1)] });
        if choice != 2 {
            // The sort is stable, so the simple score decides between equals.
            pairs.sort_by_cached_key(|(_, a, b)| std::cmp::Reverse(same(*a, *b)));
        }
        if choice == 0 {
            // A rewrite often keeps what is left of the original's blocks where it was.
            let addr = |s: usize, n: usize| self.f[s].blocks[m.covers[s].nodes[n].block].addr;
            pairs.sort_by_key(|(_, a, b)| addr(0, *a).is_none() || addr(0, *a) != addr(1, *b));
        }
        pairs.get(choice / 3).or(pairs.first()).map(|(_, a, b)| (same(*a, *b), [*a, *b]))
    }
}

/// How far the search for meeting points has come.
struct Now<'a> {
    next: &'a [Vec<Vec<usize>>; 2],
    /// The loops without a meeting point.
    parts: &'a [Vec<Part>; 2],
    /// When the runs come to each node that is no meeting point, in order.
    visits: [BTreeMap<usize, Vec<Visit>>; 2],
}

/// A run comes to a node: the number of the run, how many meeting points it has passed before, and the step.
type Visit = (usize, usize, usize);
/// The number of a run and of the meeting points that it has passed.
type When = (usize, usize);

impl Now<'_> {
    fn new<'a>(
        next: &'a [Vec<Vec<usize>>; 2],
        stops: &[BTreeSet<usize>; 2],
        paths: &[Path],
        parts: &'a [Vec<Part>; 2],
    ) -> Now<'a> {
        let visits = [0, 1].map(|s: usize| {
            let nodes = (0..next[s].len()).filter(|n| !stops[s].contains(n));
            let mut out: BTreeMap<usize, Vec<Visit>> = nodes.map(|n| (n, vec![])).collect();
            for (k, p) in paths.iter().enumerate() {
                let mut before = 0;
                for (step, n) in p[s].iter().enumerate() {
                    match out.get_mut(n) {
                        Some(v) => v.push((k, before, step)),
                        None => before += 1,
                    }
                }
            }
            out
        });
        Now { next, parts, visits }
    }

    /// When the runs come to a node, without the steps.
    fn when(&self, s: usize, n: usize) -> Vec<When> {
        self.visits[s].get(&n).into_iter().flatten().map(|v| (v.0, v.1)).collect()
    }

    fn seen(&self, s: usize, n: usize) -> bool {
        self.visits[s].get(&n).is_some_and(|v| !v.is_empty())
    }

    /// Nodes of a loop that the runs visit equally often, the entry of the loop first. Nodes that are not visited are left
    /// out.
    fn classes(&self, s: usize, head: usize, part: &BTreeSet<usize>) -> Vec<Vec<usize>> {
        let mut by: BTreeMap<Vec<When>, Vec<usize>> = BTreeMap::new();
        for n in std::iter::once(&head).chain(part.iter().filter(|n| **n != head)) {
            if self.seen(s, *n) {
                by.entry(self.when(s, *n)).or_default().push(*n);
            }
        }
        let mut out: Vec<Vec<usize>> = by.into_values().collect();
        out.sort_by_key(|c| (c[0] != head, c[0]));
        out.truncate(NODES);
        out
    }

    /// In which order the runs come to some nodes, told by their place in the list, with the steps.
    fn order(&self, s: usize, nodes: &[usize]) -> BTreeMap<When, Vec<(usize, usize)>> {
        let of = |(i, n): (usize, &usize)| self.visits[s].get(n).into_iter().flatten().map(move |v| (*v, i));
        let mut all: Vec<(Visit, usize)> = nodes.iter().enumerate().flat_map(of).collect();
        all.sort_unstable();
        let mut out: BTreeMap<When, Vec<(usize, usize)>> = BTreeMap::new();
        for ((k, before, step), i) in all {
            out.entry((k, before)).or_default().push((i, step));
        }
        out
    }
}

/// A loop of one side that does not go in step with the other side.
struct Group {
    side: usize,
    /// The nodes that have to be copied.
    part: BTreeSet<usize>,
    /// Where the sides can meet: a node of the loop, and perhaps those behind it.
    nodes: Vec<usize>,
    pace: Pace,
}

/// How the visits of some nodes go with those of some nodes of the other side.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Pace {
    /// So many visits come before the other side is at one of its nodes: it does the first rounds outside of a loop.
    skip: usize,
    /// Nodes of the other side, one of each loop there, and how many visits belong to each.
    heads: Vec<(usize, usize)>,
}

impl Meeting {
    pub fn next(&self) -> [Vec<Vec<usize>>; 2] {
        [successors(&self.covers[0]), successors(&self.covers[1])]
    }

    /// The covers with which this began. Copies have higher numbers than all others.
    fn first(&self) -> [Cover; 2] {
        [0, 1].map(|s: usize| {
            let of = &self.of[s];
            let nodes = self.covers[s].nodes.iter().enumerate().take_while(|(n, _)| of[*n] == *n);
            let back = |t: usize| Some(of[t]);
            Cover { nodes: nodes.map(|(_, n)| copy(n, &back)).collect() }
        })
    }

    /// Follows both runs from one meeting point to the next, and tells the copies apart. Nothing if they do not meet in
    /// step, or if a run goes where these covers do not.
    fn follow(&self, next: &[Vec<Vec<usize>>; 2], stops: &[BTreeSet<usize>; 2], runs: &Path) -> Option<Path> {
        let mut at = [0, 0];
        let mut out = [vec![0], vec![0]];
        loop {
            let mut met = [false; 2];
            for s in [0, 1] {
                while let Some(first) = runs[s].get(out[s].len()) {
                    at[s] = next[s][at[s]].iter().copied().find(|n| self.of[s][*n] == *first)?;
                    out[s].push(at[s]);
                    if stops[s].contains(&at[s]) {
                        met[s] = true;
                        break;
                    }
                }
            }
            match met {
                [false, false] => return Some(out),
                [true, true] => at = self.on.get(&at).copied().unwrap_or(at),
                _ => return None,
            }
        }
    }

    /// Copies a loop for as many rounds as belong together, once for each such number, and before that for the rounds that
    /// the other side does somewhere else. Returns the copies at which the sides meet.
    fn copy_rounds(&mut self, g: &Group) -> Vec<usize> {
        let (s, Pace { skip, heads }) = (g.side, &g.pace);
        let strides: BTreeSet<usize> = heads.iter().map(|h| h.1).collect();
        let first = strides.first().copied().unwrap_or(1);
        // The copies are told by the number of rounds that belong together, nothing for those before, and the round.
        let mut all: Vec<(usize, usize)> = (0..*skip).map(|round| (0, round)).collect();
        all.extend(strides.iter().flat_map(|d| (0..*d).map(move |round| (*d, round))));
        let mut ids: HashMap<(usize, usize, usize), usize> = HashMap::new();
        let mut last = self.covers[s].nodes.len();
        for (k, (d, round)) in all.into_iter().enumerate() {
            for n in &g.part {
                // The first copy takes the place of the nodes themselves: here the loop is entered.
                let id = if k == 0 {
                    *n
                } else {
                    last += 1;
                    last - 1
                };
                ids.insert((*n, d, round), id);
            }
        }
        let mut made: BTreeMap<usize, (usize, crate::proof::Node)> = BTreeMap::new();
        for ((n, d, round), id) in &ids {
            // The number of a round grows when the node is left.
            let (d, round) = match (g.nodes.contains(n), *d) {
                (false, d) => (d, *round),
                (true, 0) if round + 1 == *skip => (first, 0),
                (true, 0) => (0, round + 1),
                (true, d) => (d, (round + 1) % d),
            };
            let to = |t: usize| Some(ids.get(&(t, d, round)).copied().unwrap_or(t));
            made.insert(*id, (self.of[s][*n], copy(&self.covers[s].nodes[*n], &to)));
        }
        for (id, (of, node)) in made {
            if id < self.covers[s].nodes.len() {
                self.covers[s].nodes[id] = node;
            } else {
                self.covers[s].nodes.push(node);
                self.of[s].push(of);
            }
        }
        for (n, came) in g.nodes.iter().flat_map(|n| strides.iter().map(move |d| (n, d))) {
            for (b, d) in heads.iter().filter(|h| h.1 != *came) {
                let pair = |d: usize| if s == 0 { [ids[&(*n, d, 0)], *b] } else { [*b, ids[&(*n, d, 0)]] };
                self.on.insert(pair(*came), pair(*d));
            }
        }
        g.nodes.iter().flat_map(|n| strides.iter().map(|d| ids[&(*n, *d, 0)])).collect()
    }

    /// Copies all rounds of a loop that only one side has. That there are no more has to be shown.
    fn unroll(&mut self, now: &Now, stops: &[BTreeSet<usize>; 2], paths: &[Path], choice: usize) -> bool {
        let mut best: Option<(usize, usize, usize, usize, BTreeSet<usize>)> = None;
        for s in [0, 1] {
            let mut todo: Vec<Part> = now.parts[s].clone();
            while let Some((head, part)) = todo.pop() {
                let mut without = stops[s].clone();
                without.insert(head);
                let inner: Vec<Part> =
                    components(&now.next[s], &without).into_iter().filter(|p| part.contains(&p.0)).collect();
                if !inner.is_empty() {
                    // First the loops inside.
                    todo.extend(inner);
                    continue;
                }
                let mut most = 0;
                for p in paths {
                    let mut rounds = 0;
                    for n in &p[s] {
                        rounds = if part.contains(n) { rounds + usize::from(*n == head) } else { 0 };
                        most = most.max(rounds);
                    }
                }
                if most > 0 && best.as_ref().is_none_or(|b| most * part.len() < b.1 * b.4.len()) {
                    best = Some((s, most, head, part.len(), part));
                }
            }
        }
        let Some((s, most, head, size, part)) = best else { return false };
        if choice < 2 && most > SHORT && now.parts.iter().all(|p| !p.is_empty()) {
            // Two loops that have nothing to do with each other: only what is left over from a longer one is worth it.
            return false;
        }
        // The longest run that was seen is often not the longest one. A loop over bits has up to 65.
        let two = most.next_power_of_two();
        let rounds = [most, two, two + 1, (2 * two).max(65)][choice.min(3)];
        if rounds * size > COPIES {
            return false;
        }
        self.alone = Some((s, rounds));
        let first = self.covers[s].nodes.len();
        let of: Vec<usize> = part.iter().copied().collect();
        let id = |t: usize, round: usize| match of.binary_search(&t) {
            Err(_) => Some(t),
            Ok(_) if t == head && round == rounds => None,
            Ok(_) if round == 0 => Some(t),
            Ok(k) => Some(first + (round - 1) * of.len() + k),
        };
        let mut made = vec![];
        for round in 0..=rounds {
            for n in &of {
                let after = round + usize::from(*n == head);
                // The last copy of the head is never reached and leads nowhere.
                let to = |t: usize| if after > rounds { None } else { id(t, after) };
                made.push((*n, copy(&self.covers[s].nodes[*n], &to)));
            }
        }
        for (k, (n, node)) in made.into_iter().enumerate() {
            if k < of.len() {
                self.covers[s].nodes[n] = node;
            } else {
                self.covers[s].nodes.push(node);
                let old = self.of[s][n];
                self.of[s].push(old);
            }
        }
        true
    }

    /// A loop that no run came to: it may be that none can. Otherwise its counterpart is unknown.
    fn unvisited(&mut self, now: &Now, stops: &mut [BTreeSet<usize>; 2], choice: usize) -> bool {
        let new = |s: usize| now.parts[s].iter().find(|p| !p.1.iter().any(|n| now.seen(s, *n)));
        let (a, b) = (new(0), new(1));
        for (s, part) in [(0, a), (1, b)] {
            let Some((head, part)) = part else { continue };
            if choice > 0 {
                stops[s].insert(*head);
                continue;
            }
            for n in (0..self.covers[s].nodes.len()).filter(|n| !part.contains(n)) {
                let to = |t: usize| (!part.contains(&t)).then_some(t);
                self.covers[s].nodes[n] = copy(&self.covers[s].nodes[n], &to);
            }
            // What is left of the loop cannot be reached any more, so it needs no meeting point.
            for n in part {
                self.covers[s].nodes[*n].next.iter_mut().for_each(|e| *e = Edge::Never);
            }
        }
        a.is_some() || b.is_some()
    }

    /// Meeting points that no run came to: those that can be the next on both sides.
    fn unseen(&self, next: &[Vec<Vec<usize>>; 2], stops: &[BTreeSet<usize>; 2], cuts: &mut BTreeSet<[usize; 2]>) {
        let following = |s: usize, from: usize| {
            let (mut found, mut seen, mut todo) = (vec![], BTreeSet::new(), next[s][from].clone());
            while let Some(n) = todo.pop() {
                if !seen.insert(n) {
                    continue;
                }
                if stops[s].contains(&n) {
                    found.push(n);
                } else {
                    todo.extend(&next[s][n]);
                }
            }
            found
        };
        let mut todo: Vec<[usize; 2]> = cuts.iter().copied().chain([[0, 0]]).collect();
        while let Some(at) = todo.pop() {
            let [a, b] = self.on.get(&at).copied().unwrap_or(at);
            let (xs, ys) = (following(0, a), following(1, b));
            for (s, own, other) in [(0, &xs, &ys), (1, &ys, &xs)] {
                for n in own {
                    if cuts.iter().any(|c| c[s] == *n) {
                        continue;
                    }
                    // A partner that has none either, or else any.
                    let free = other.iter().find(|m| !cuts.iter().any(|c| c[1 - s] == **m));
                    if let Some(m) = free.or(other.first()) {
                        let at = if s == 0 { [*n, *m] } else { [*m, *n] };
                        cuts.insert(at);
                        todo.push(at);
                    }
                }
            }
        }
    }
}

/// The states in some runs, to see where the sides have the same values.
struct Like<'a> {
    runs: &'a Runs<'a>,
    /// The runs, told by the nodes of the first covers.
    paths: &'a [(usize, Path)],
    covers: &'a [Cover; 2],
    /// For some of the paths: which it is, and for both sides the steps inside of loops with the states there.
    states: Option<Vec<Seen>>,
    /// The values of the items of a node of the first covers: for each of these runs by step.
    values: HashMap<(usize, usize), Values>,
}

type Seen = (usize, [Vec<(usize, State)>; 2]);
type Values = (Vec<Item>, Vec<BTreeMap<usize, Vec<u128>>>);

impl Like<'_> {
    fn collect(&mut self) {
        let next = [successors(&self.covers[0]), successors(&self.covers[1])];
        let inside = [0, 1].map(|s: usize| {
            components(&next[s], &BTreeSet::new()).into_iter().flat_map(|p| p.1).collect::<BTreeSet<usize>>()
        });
        // Long runs tell more, but not only the longest.
        let every = (self.paths.len() / LIKE).max(1);
        let some = (0..self.paths.len()).rev().step_by(every).take(LIKE);
        let of = |k: usize| -> Seen {
            let (input, path) = &self.paths[k];
            let steps = [0, 1].map(|s: usize| {
                let at = path[s].iter().enumerate().filter(|(_, n)| inside[s].contains(n)).map(|x| x.0);
                at.take(STATES).collect::<Vec<_>>()
            });
            let states = self.runs.states(&self.runs.inputs[*input], [&steps[0], &steps[1]]);
            let mut steps = steps.into_iter();
            (k, states.map(|v| steps.next().unwrap_or_default().into_iter().zip(v).collect()))
        };
        self.states = Some(some.map(of).collect());
    }

    fn values(&mut self, s: usize, n: usize) {
        if self.states.is_none() {
            self.collect();
        }
        if self.values.contains_key(&(s, n)) {
            return;
        }
        let live = &self.runs.facts[s].live[self.covers[s].nodes[n].block];
        let items: Vec<Item> = live.iter().copied().filter(|i| i.width() >= 8).collect();
        let of = |(k, t): &Seen| {
            let (input, path) = &self.paths[*k];
            let sp = self.runs.inputs[*input].sp();
            let here = t[s].iter().filter(|(step, _)| path[s][*step] == n);
            here.map(|(step, x)| (*step, items.iter().map(|i| item(x, sp, *i)).collect())).collect()
        };
        let values = self.states.iter().flatten().map(of).collect();
        self.values.insert((s, n), (items, values));
    }

    /// How many of the values that change from round to round at the first of one side's nodes the other side has at its
    /// nodes at the same time.
    fn count(&mut self, m: &Meeting, now: &Now, side: usize, nodes: &[usize], pace: &Pace) -> usize {
        let heads: Vec<usize> = pace.heads.iter().map(|h| h.0).collect();
        self.values(side, m.of[side][nodes[0]]);
        heads.iter().for_each(|h| self.values(1 - side, m.of[1 - side][*h]));
        // The runs whose states were kept.
        let kept: HashMap<usize, usize> = self.states.iter().flatten().enumerate().map(|(i, s)| (s.0, i)).collect();
        // For each of the heads the steps of both sides at the same times.
        let mut times: Vec<Vec<(usize, usize, usize)>> = vec![vec![]; heads.len()];
        let (mine, theirs) = (now.order(side, nodes), now.order(1 - side, &heads));
        for ((k, before), visits) in &theirs {
            let (Some(i), Some(own)) = (kept.get(k), mine.get(&(*k, *before))) else { continue };
            let mut round = pace.skip;
            for (h, step) in visits {
                if let Some((0, other)) = own.get(round) {
                    times[*h].push((*i, *other, *step));
                }
                round += pace.heads[*h].1;
            }
        }
        let mut total = 0;
        let (xs, x) = &self.values[&(side, m.of[side][nodes[0]])];
        for (h, times) in heads.iter().zip(times) {
            let (ys, y) = &self.values[&(1 - side, m.of[1 - side][*h])];
            let pairs: Vec<(usize, &Vec<u128>, &Vec<u128>)> =
                times.iter().filter_map(|(i, a, b)| Some((*i, x[*i].get(a)?, y[*i].get(b)?))).collect();
            // What never changes in a loop is the same on both sides however far they are apart.
            let moves = |i: usize| pairs.windows(2).any(|p| p[0].0 == p[1].0 && p[0].1[i] != p[1].1[i]);
            let same = |i: usize| {
                moves(i)
                    && (0..ys.len()).any(|j| {
                        let m = mask(xs[i].width().min(ys[j].width()));
                        pairs.iter().all(|(_, x, y)| x[i] & m == y[j] & m)
                    })
            };
            total += (0..xs.len()).filter(|i| same(*i)).count();
        }
        total
    }

    /// Looks for a loop that does not go in step with the other side, but in another way that all runs have in common.
    /// Says how much is the same then on both sides. Where nothing else is known (`all`), the sides may also meet behind
    /// their loops.
    fn group(&mut self, m: &Meeting, now: &Now, choice: usize, all: bool) -> Option<(usize, Group)> {
        let mut best: Vec<(usize, Group)> = vec![];
        for behind in [[false; 2], [false, true], [true, false], [true; 2]] {
            // All runs may fit although the sides are a round apart all the time. Then nothing is the same.
            if behind != [false; 2] && (!all || best.iter().any(|b| b.0 > 0)) {
                break;
            }
            let mut found: Vec<Way> = [0, 1].into_iter().flat_map(|s| self.ways(now, s, behind, all)).collect();
            found.sort_by_key(|w| w.pace.skip + w.pace.heads.iter().map(|h| h.1).sum::<usize>());
            for w in found.into_iter().take(WAYS) {
                if self.runs.until.over() {
                    break;
                }
                best.extend(self.closest(m, now, w));
            }
        }
        // The sort is stable, so that of equals the simplest comes first.
        best.sort_by_key(|b| std::cmp::Reverse(b.0));
        let n = if choice < best.len() { choice } else { 0 };
        best.into_iter().nth(n)
    }

    /// The ways in which the loops of one side go with those of the other one in all runs. `behind` says for this side and
    /// the other one whether they may also meet behind the loop.
    fn ways(&self, now: &Now, side: usize, behind: [bool; 2], all: bool) -> Vec<Way> {
        let mut found = vec![];
        for (head, part) in &now.parts[side] {
            let when: BTreeSet<When> = part.iter().flat_map(|n| now.when(side, *n)).collect();
            let met = |p: &&Part| p.1.iter().any(|n| now.when(1 - side, *n).iter().any(|v| when.contains(v)));
            let mut others: Vec<Part> = now.parts[1 - side].iter().filter(met).cloned().collect();
            if behind[1] {
                // The other side may do the last rounds behind its loop, one after the other.
                let mut todo: Vec<usize> = others.iter().flat_map(|p| p.1.iter().copied()).collect();
                let mut ends = BTreeSet::new();
                while let Some(n) = todo.pop() {
                    for t in &now.next[1 - side][n] {
                        let out = now.visits[1 - side].contains_key(t) && !others.iter().any(|p| p.1.contains(t));
                        if out && ends.insert(*t) {
                            todo.push(*t);
                        }
                    }
                }
                let Some(first) = ends.first() else { continue };
                others.push((*first, ends));
            }
            // This side may be at the end of its loop while the other one still looks whether there is a next round.
            let mut part = part.clone();
            let own = now.classes(side, *head, &part);
            let mut ends = vec![];
            if behind[0] {
                let next: BTreeSet<usize> = part.iter().flat_map(|n| now.next[side][*n].iter().copied()).collect();
                let inside = |n: &usize| now.parts[side].iter().any(|p| p.1.contains(n));
                ends = next.into_iter().filter(|n| now.visits[side].contains_key(n) && !inside(n)).collect();
                part.extend(&ends);
            }
            let Some(most) = others.len().checked_sub(1).and_then(|n| STRIDES.get(n)) else { continue };
            // Where the sides can go in step, they are at most a few rounds apart.
            let most = if all { (*most).min(COPIES / 2 / part.len()) } else { usize::from(others.len() == 1) };
            if most == 0 || behind[0] && ends.is_empty() {
                continue;
            }
            // One node of each loop on the other side.
            let mut heads: Vec<Vec<Vec<usize>>> = vec![vec![]];
            for (head, part) in &others {
                let ways = now.classes(1 - side, *head, part);
                let with = |h: &Vec<Vec<usize>>| {
                    let h = h.clone();
                    ways.iter().map(move |w| [&h[..], std::slice::from_ref(w)].concat()).collect::<Vec<_>>()
                };
                heads = heads.iter().flat_map(with).take(PAIRS).collect();
            }
            for a in &own {
                let mine = now.order(side, &[&a[..1], &ends].concat());
                for b in &heads {
                    if self.runs.until.over() {
                        return found;
                    }
                    let first: Vec<usize> = b.iter().map(|c| c[0]).collect();
                    let theirs = now.order(1 - side, &first);
                    found.extend(paces(&mine, &theirs, &first, most).into_iter().map(|pace| Way {
                        side,
                        part: part.clone(),
                        own: a.clone(),
                        ends: ends.clone(),
                        heads: b.clone(),
                        pace,
                    }));
                }
            }
        }
        found
    }

    /// Of nodes that are visited equally often those at which most is the same.
    fn closest(&mut self, m: &Meeting, now: &Now, w: Way) -> Option<(usize, Group)> {
        let mut best: Option<(usize, Group)> = None;
        for a in w.own.iter().take(EQUALS) {
            let nodes = [&[*a][..], &w.ends].concat();
            let mut pace = w.pace.clone();
            for (k, class) in w.heads.iter().enumerate() {
                let mut most: Option<(usize, usize)> = None;
                for n in class.iter().take(EQUALS) {
                    pace.heads[k].0 = *n;
                    let same = self.count(m, now, w.side, &nodes, &pace);
                    if most.is_none_or(|m| same > m.0) {
                        most = Some((same, *n));
                    }
                }
                pace.heads[k].0 = most.map_or(class[0], |m| m.1);
            }
            let score = self.count(m, now, w.side, &nodes, &pace) / pace.heads.len();
            if best.as_ref().is_none_or(|b| score > b.0) {
                best = Some((score, Group { side: w.side, part: w.part.clone(), nodes, pace }));
            }
        }
        best
    }
}

/// A way in which a loop goes with those of the other side. Nodes that cannot be told apart by their visits are together.
struct Way {
    side: usize,
    part: BTreeSet<usize>,
    own: Vec<usize>,
    ends: Vec<usize>,
    heads: Vec<Vec<usize>>,
    pace: Pace,
}

/// The ways in which every run fits: how many rounds of one side belong to one round of each of the loops of the other
/// side, where all rounds but the last are whole ones, and how many come before.
fn paces(
    mine: &BTreeMap<When, Vec<(usize, usize)>>,
    theirs: &BTreeMap<When, Vec<(usize, usize)>>,
    nodes: &[usize],
    most: usize,
) -> Vec<Pace> {
    if mine.is_empty() || theirs.is_empty() || theirs.keys().any(|k| !mine.contains_key(k)) {
        return vec![];
    }
    // How many visits there are, and which nodes the other side comes to meanwhile. The runs that say most come first.
    let meanwhile = |k: &When| theirs.get(k).into_iter().flatten().map(|v| v.0).collect::<Vec<_>>();
    let mut runs: Vec<(usize, Vec<usize>)> = mine.iter().map(|(k, a)| (a.len(), meanwhile(k))).collect();
    runs.sort_unstable_by(|a, b| b.cmp(a));
    runs.dedup();
    let skip = |d: &[usize]| {
        // The number of visits before the first meeting is in this range.
        let (mut low, mut high) = (0, most.max(SKIP));
        for (n, b) in &runs {
            match b.split_last() {
                None => low = low.max(*n),
                Some((last, rest)) => {
                    let before: usize = rest.iter().map(|i| d[*i]).sum();
                    high = high.min(n.checked_sub(before + 1)?);
                    low = low.max(n.saturating_sub(before + d[*last]));
                }
            }
            if low > high {
                return None;
            }
        }
        Some(low)
    };
    let mut out: Vec<Pace> = vec![];
    let mut d = vec![1; nodes.len()];
    loop {
        // One loop on each side with the same number of rounds is no news.
        if let Some(skip) = skip(&d).filter(|s| nodes.len() > 1 || d[0] > 1 || *s > 0) {
            out.push(Pace { skip, heads: nodes.iter().copied().zip(d.iter().copied()).collect() });
        }
        // The next one, like a counter.
        let Some(k) = d.iter().position(|x| *x < most) else { break };
        d[k] += 1;
        d[..k].fill(1);
    }
    out.sort_by_key(|p| p.skip + p.heads.iter().map(|h| h.1).sum::<usize>());
    out.truncate(6);
    out
}

/// A node with other targets. Where there is none, the edge is never taken.
fn copy(n: &crate::proof::Node, to: &dyn Fn(usize) -> Option<usize>) -> crate::proof::Node {
    fn edge(e: &Edge, to: &dyn Fn(usize) -> Option<usize>) -> Edge {
        match e {
            Edge::Never => Edge::Never,
            Edge::To(t) => to(*t).map_or(Edge::Never, Edge::To),
            Edge::By(i, cases, rest) => {
                let case = |c: &crate::proof::Case| Some(crate::proof::Case { value: c.value, to: to(c.to)? });
                Edge::By(*i, cases.iter().filter_map(case).collect(), Box::new(edge(rest, to)))
            }
        }
    }
    crate::proof::Node { block: n.block, next: n.next.iter().map(|e| edge(e, to)).collect() }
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

pub fn item(s: &State, sp: u64, i: Item) -> u128 {
    match i {
        Item::Loc(l) => s.get(l),
        Item::Slot(off, n) => s.load(sp.wrapping_add(off as u64), n),
        Item::At(p, off, n) => s.load((item(s, sp, p.item()) as u64).wrapping_add(i64::from(off) as u64), n),
    }
}
