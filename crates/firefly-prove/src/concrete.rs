//! Tier 1: runs both functions on the same inputs and compares what a caller and the callees can see.
//!
//! A difference that is reported from here was seen in two runs of the reference interpreter. Nothing is ever
//! accepted here.

use std::collections::{BTreeMap, BTreeSet};

use firefly_ir::interp::{self, State, World, mix};
use firefly_ir::{Abi, Expr, Flag, Function, Loc, RSP, Seg, Stmt, Term, eval, mask};
use serde::{Deserialize, Serialize};

use crate::HOLE;
use crate::kernel::{arguments, frame_end, home, kept, preserved, results};
use crate::proof::{Constant, STACK, hex, none};

/// The value of a register, a flag or an undefined value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Val {
    pub loc: Loc,
    #[serde(with = "hex")]
    pub value: u128,
}

/// What a callee does. Both sides get the same.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Effect {
    pub after: Vec<Val>,
    /// For a register that is no result and was not the same on both sides before: what the candidate finds.
    pub other: Vec<Val>,
    /// All memory but the caller's frame is new: see [`State::fill`]. Without it, memory stays as it was.
    pub fill: Option<u64>,
    pub bytes: Vec<(u64, u8)>,
}

/// Everything that two runs start from and get from outside.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Input {
    /// What is not listed is 0.
    pub regs: Vec<Val>,
    pub memory: Vec<(u64, u8)>,
    /// Memory that never changes.
    #[serde(default)]
    pub constants: Vec<Constant>,
    /// How many bytes of arguments callees take from the stack, where it is known. They write to all of them.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub callee_args: BTreeMap<u64, u32>,
    /// So many bytes of arguments on the stack belong to the functions themselves, so no callee writes there.
    #[serde(default, skip_serializing_if = "none")]
    pub args: u32,
    /// Makes the other bytes of memory: see [`State::fill`].
    pub fill: u64,
    /// The callees, in the order of the calls. If there are more calls, `seed` makes up what they do.
    pub calls: Vec<Effect>,
    pub seed: u64,
    /// The undefined values that each side meets, in order. Without them `seed` chooses.
    pub undefined: [Option<Vec<Val>>; 2],
}

fn put(constants: &[Constant], s: &mut State) {
    for c in constants {
        s.mem.extend(c.bytes.iter().enumerate().map(|(k, b)| (c.addr.wrapping_add(k as u64), *b)));
    }
}

impl Input {
    pub fn state(&self) -> State {
        let mut s = State { fill: self.fill, mem: self.memory.iter().copied().collect(), ..State::default() };
        put(&self.constants, &mut s);
        for v in &self.regs {
            s.set(v.loc, v.value);
        }
        s
    }

    pub fn sp(&self) -> u64 {
        self.regs.iter().find(|v| v.loc == Loc::Reg(RSP)).map_or(0, |v| v.value as u64)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Stop {
    Returned(u64),
    Trapped(u8),
    /// The same state came again at the same block, with nothing from outside in between: it runs for ever.
    Loops,
    /// Not known: more steps than allowed.
    Limit,
}

/// The state at a call: the caller can be told apart by it.
#[derive(Clone, Debug)]
pub struct Event {
    pub target: u64,
    pub state: State,
}

#[derive(Clone, Debug)]
pub struct Run {
    pub stop: Stop,
    pub calls: Vec<Event>,
    pub state: State,
    pub undefined: Vec<Val>,
}

/// A run that calls more often is cut off.
const CALLS: usize = 200;
/// So many bytes of arguments on the stack are looked at.
const ARGUMENTS: u32 = 4096;

struct Outside<'a, W> {
    side: usize,
    sp: u64,
    input: &'a mut Input,
    abi: Abi,
    /// The registers of the other side before each call, if it ran already.
    others: Option<&'a [Event]>,
    calls: Vec<Event>,
    undefined: Vec<Val>,
    counts: BTreeMap<Loc, u64>,
    watch: W,
    steps: u64,
    seen: Option<(usize, State)>,
    loops: bool,
    /// Something came from outside, which could be different the next time.
    open: bool,
}

/// The volatile registers and flags.
fn volatile(abi: Abi) -> impl Iterator<Item = Loc> {
    (0..16).flat_map(|r| [Loc::Reg(r), Loc::Xmm(r)]).chain(Flag::ALL.map(Loc::Flag)).filter(move |l| !kept(abi, *l))
}

fn wide(seed: u64) -> u128 {
    u128::from(mix(seed)) << 64 | u128::from(mix(seed ^ 0xabcd))
}

/// What the callee number `n` does if nobody says.
fn effect(seed: u64, n: usize, abi: Abi) -> Effect {
    let s = mix(seed ^ mix(n as u64 + 1));
    let val = |k: u64| {
        volatile(abi)
            .enumerate()
            .map(|(i, loc)| {
                let r = wide(s ^ mix(k + i as u64));
                // Results are often small, and often tested for 0.
                let value = if s >> 8 & 3 == 0 { r % 3 } else { r } & mask(loc.width());
                Val { loc, value }
            })
            .collect()
    };
    Effect { after: val(100), other: val(1000), fill: (s & 1 == 1).then(|| mix(s)), bytes: vec![] }
}

impl<W: FnMut(usize, &State) -> bool> World for Outside<'_, W> {
    fn block(&mut self, block: usize, s: &State) -> bool {
        if !(self.watch)(block, s) {
            return false;
        }
        if self.open {
            return true;
        }
        if self.seen.as_ref().is_some_and(|(b, t)| *b == block && t == s) {
            self.loops = true;
            return false;
        }
        self.steps += 1;
        // Brent: compare with the state at the last power of two.
        if self.steps > 32 && self.steps.is_power_of_two() {
            self.seen = Some((block, s.clone()));
        }
        true
    }

    fn havoc(&mut self, l: Loc) -> u128 {
        self.open = true;
        let n = self.counts.entry(l).or_default();
        *n += 1;
        let i = self.undefined.len();
        let value = match &self.input.undefined[self.side] {
            Some(v) => v.get(i).map_or(0, |v| v.value),
            None => {
                let name = l.to_string().bytes().fold(7, |h, b| mix(h ^ u64::from(b)));
                wide(self.input.seed ^ name ^ mix(*n))
            }
        } & mask(l.width());
        self.undefined.push(Val { loc: l, value });
        value
    }

    fn call(&mut self, target: u64, s: &mut State) -> bool {
        self.open = true;
        let n = self.calls.len();
        if n >= CALLS {
            return false;
        }
        self.calls.push(Event { target, state: s.clone() });
        while self.input.calls.len() <= n {
            let e = effect(self.input.seed, self.input.calls.len(), self.abi);
            self.input.calls.push(e);
        }
        let e = &self.input.calls[n];
        let before = self.others.and_then(|o| o.get(n)).map(|o| &o.state);
        for (k, v) in e.after.iter().enumerate() {
            let same = results().contains(&v.loc) || before.is_none_or(|b| b.get(v.loc) == s.get(v.loc));
            // Both lists have the same order when they were made here, but not when they came from a file.
            let other = || e.other.get(k).filter(|o| o.loc == v.loc).or(e.other.iter().find(|o| o.loc == v.loc));
            let v = if same { Some(v) } else { other() };
            if let Some(v) = v {
                s.set(v.loc, v.value);
            }
        }
        // The first byte of the stack that is still the caller's. What is below it was the callee's.
        let own = (s.get(Loc::Reg(RSP)) as u64).wrapping_add(home(self.abi) as u64);
        let low = self.sp.wrapping_sub(STACK);
        s.mem.retain(|a, _| a.wrapping_sub(low) >= own.wrapping_sub(low));
        // Nothing of the frame is left if the callee's part of the stack goes beyond it.
        let end = self.sp.wrapping_add(frame_end(self.abi, self.input.args) as u64);
        let frame = u64::try_from(end.wrapping_sub(own) as i64).unwrap_or(0);
        if let Some(f) = e.fill
            && frame <= 1 << 16
        {
            let mine: BTreeMap<u64, u8> = (0..frame).map(|k| own.wrapping_add(k)).map(|a| (a, s.byte(a))).collect();
            s.mem = mine;
            s.fill = f;
        }
        s.mem.extend(e.bytes.iter().copied());
        // Its arguments on the stack belong to the callee.
        let args = self.input.callee_args.get(&target).map_or(0, |n| (*n).min(ARGUMENTS));
        let seed = mix(self.input.seed ^ mix(n as u64));
        s.mem.extend((0..u64::from(args)).map(|k| (own.wrapping_add(k), mix(seed ^ k) as u8)));
        put(&self.input.constants, s);
        true
    }
}

/// Runs one side. `others` are the calls of the original, if this is the candidate. `watch` sees the state before
/// each block and may stop the run.
pub fn run(
    f: &Function,
    side: usize,
    input: &mut Input,
    others: Option<&[Event]>,
    steps: usize,
    watch: impl FnMut(usize, &State) -> bool,
) -> Run {
    let mut state = input.state();
    let sp = input.sp();
    let mut w = Outside {
        side,
        sp,
        input,
        abi: f.abi,
        others,
        calls: vec![],
        undefined: vec![],
        counts: BTreeMap::new(),
        watch,
        steps: 0,
        seen: None,
        loops: false,
        open: false,
    };
    let end = interp::run(f, &mut state, &mut w, steps);
    let stop = match end {
        interp::End::Ret(a) => Stop::Returned(a),
        interp::End::Trap(n) => Stop::Trapped(n),
        interp::End::Stopped if w.loops => Stop::Loops,
        interp::End::Stopped | interp::End::Steps => Stop::Limit,
    };
    Run { stop, calls: w.calls, state, undefined: w.undefined }
}

/// What is compared.
#[derive(Clone, Debug)]
pub struct View {
    pub abi: Abi,
    pub outputs: Vec<Loc>,
    /// Bytes on the stack that a callee certainly takes, by its address.
    pub callee_args: BTreeMap<u64, u32>,
    /// Memory that never changes. A run of the original that writes other bytes there does not count.
    pub constants: Vec<Constant>,
    /// So many bytes of arguments on the stack belong to the functions. A caller has no use for them afterwards.
    pub args: u32,
}

fn memory(a: &State, b: &State, hidden: impl Fn(u64) -> bool) -> Option<String> {
    let all: BTreeSet<u64> = a.mem.keys().chain(b.mem.keys()).copied().collect();
    let at = all.into_iter().find(|x| !hidden(*x) && a.byte(*x) != b.byte(*x))?;
    Some(format!("mem8[{at:#x}] is {:#x} and {:#x}", a.byte(at), b.byte(at)))
}

fn loc(l: Loc, a: &State, b: &State) -> Option<String> {
    let (x, y) = (a.get(l), b.get(l));
    (x != y).then(|| format!("{l} is {x:#x} and {y:#x}"))
}

/// The first difference that somebody outside can see, if there certainly is one.
pub fn difference(view: &View, sp: u64, a: &Run, b: &Run) -> Option<String> {
    let kept = |s: &State| {
        let same = |c: &Constant| (0..).zip(&c.bytes).all(|(k, b)| s.byte(c.addr.wrapping_add(k)) == *b);
        view.constants.iter().all(same)
    };
    if !a.calls.iter().map(|e| &e.state).chain([&a.state]).all(kept) {
        return None;
    }
    // Nobody else looks into the frame.
    let frame = |a: u64| a.wrapping_sub(sp.wrapping_sub(STACK)) < STACK + frame_end(view.abi, view.args) as u64;
    for (n, (x, y)) in a.calls.iter().zip(&b.calls).enumerate() {
        let n = n + 1;
        if x.target != y.target {
            return Some(format!("call {n} goes to {:#x} and {:#x}", x.target, y.target));
        }
        let (s, t) = (&x.state, &y.state);
        let d = arguments(view.abi).into_iter().find_map(|l| loc(l, s, t));
        let d = d.or_else(|| memory(s, t, frame)).or_else(|| {
            let bytes = *view.callee_args.get(&x.target)?;
            let at = |s: &State, k: u32| {
                s.byte((s.get(Loc::Reg(RSP)) as u64).wrapping_add(home(view.abi) as u64).wrapping_add(k.into()))
            };
            let k = (0..bytes.min(ARGUMENTS)).find(|k| at(s, *k) != at(t, *k))?;
            Some(format!("the stack argument at byte {k} is {:#x} and {:#x}", at(s, k), at(t, k)))
        });
        if let Some(d) = d {
            return Some(format!("at call {n}, {d}"));
        }
    }
    // Behind a hole anything may happen.
    let ended = |r: &Run| !matches!(r.stop, Stop::Limit | Stop::Trapped(HOLE));
    let text = |r: &Run| match r.stop {
        Stop::Returned(_) => "returns".to_string(),
        Stop::Trapped(n) => format!("stops with trap {n}"),
        Stop::Loops => "never ends".into(),
        Stop::Limit => "goes on".into(),
    };
    if a.calls.len() != b.calls.len() {
        // The one that made fewer calls must have ended for this to be certain.
        let few = if a.calls.len() < b.calls.len() { a } else { b };
        return ended(few).then(|| {
            let who = if a.calls.len() < b.calls.len() { "the candidate" } else { "the original" };
            format!("{who} makes call {} where the other {}", few.calls.len() + 1, text(few))
        });
    }
    let (s, t) = (&a.state, &b.state);
    match (&a.stop, &b.stop) {
        _ if !ended(a) || !ended(b) => None,
        (Stop::Returned(x), Stop::Returned(y)) => {
            if x != y {
                return Some(format!("it returns to {x:#x} and {y:#x}"));
            }
            let mut locs = vec![Loc::Reg(0)];
            locs.extend(&view.outputs);
            locs.extend(preserved(view.abi));
            locs.into_iter()
                .find_map(|l| loc(l, s, t))
                .or_else(|| memory(s, t, frame))
                .map(|d| format!("at the return, {d}"))
        }
        (Stop::Trapped(x), Stop::Trapped(y)) if x == y => memory(s, t, frame).map(|d| format!("at the trap, {d}")),
        (Stop::Loops, Stop::Loops) => None,
        _ => Some(format!("the original {}, the candidate {}", text(a), text(b))),
    }
}

/// Whether the original, on this input, touches its frame by an address that it did not compute from the stack
/// pointer, although the frame's address has not left it. Such an input does not count where the frame is private.
pub fn meets_frame(f: &Function, input: &mut Input, steps: usize) -> bool {
    let size = STACK + frame_end(f.abi, input.args) as u64;
    let mut t =
        Taints { sp: input.sp(), size, locs: BTreeSet::from([Loc::Reg(RSP)]), mem: BTreeSet::new(), hit: false };
    let mut escaped = false;
    run(f, 0, input, None, steps, |b, s| {
        let b = &f.blocks[b];
        let mut s = s.clone();
        for st in &b.stmts {
            match st {
                Stmt::Set(l, e) => {
                    let (_, v, dirty) = t.eval(&s, e);
                    s.set(*l, v);
                    t.mark(*l, dirty);
                }
                // The value does not matter here: the next block starts from the real state again.
                Stmt::Havoc(l) => t.mark(*l, false),
                Stmt::Store { bytes, addr, value } => {
                    let ((_, a, da), (_, v, dv)) = (t.eval(&s, addr), t.eval(&s, value));
                    t.access(a as u64, *bytes, da);
                    s.store(a as u64, *bytes, v);
                    for k in 0..u64::from(*bytes) {
                        let a = (a as u64).wrapping_add(k);
                        if dv {
                            t.mem.insert(a);
                            escaped |= !t.inside(a);
                        } else {
                            t.mem.remove(&a);
                        }
                    }
                }
            }
        }
        match &b.term {
            Some(Term::If(e, ..) | Term::Switch(e, ..) | Term::Ret(e)) => {
                t.eval(&s, e);
            }
            Some(Term::Call(e, _)) => {
                t.eval(&s, e);
                escaped |= arguments(f.abi).iter().any(|l| t.locs.contains(l));
                for l in volatile(f.abi) {
                    t.mark(l, false);
                }
            }
            _ => {}
        }
        !t.hit
    });
    t.hit && !escaped
}

struct Taints {
    sp: u64,
    /// Of the frame.
    size: u64,
    locs: BTreeSet<Loc>,
    mem: BTreeSet<u64>,
    hit: bool,
}

impl Taints {
    fn inside(&self, a: u64) -> bool {
        a.wrapping_sub(self.sp.wrapping_sub(STACK)) < self.size
    }

    fn mark(&mut self, l: Loc, dirty: bool) {
        if dirty {
            self.locs.insert(l);
        } else {
            self.locs.remove(&l);
        }
    }

    fn access(&mut self, a: u64, n: u8, dirty: bool) {
        self.hit |= !dirty && (0..n).any(|k| self.inside(a.wrapping_add(k.into())));
    }

    /// Width, value, and whether it was computed from the stack pointer.
    fn eval(&mut self, s: &State, e: &Expr) -> (u8, u128, bool) {
        match e {
            Expr::Const(w, v) => (*w, *v, false),
            Expr::Loc(l) => (l.width(), s.get(*l), self.locs.contains(l)),
            Expr::Load(n, a) => {
                let (_, a, dirty) = self.eval(s, a);
                let a = a as u64;
                self.access(a, *n, dirty);
                (n * 8, s.load(a, *n), (0..*n).any(|k| self.mem.contains(&a.wrapping_add(k.into()))))
            }
            Expr::Un(op, a) => {
                let (w, a, d) = self.eval(s, a);
                (w, eval::un(*op, w, a), d)
            }
            Expr::Bin(op, a, b) => {
                let ((w, a, d), (_, b, e)) = (self.eval(s, a), self.eval(s, b));
                (w, eval::bin(*op, w, a, b), d || e)
            }
            Expr::Cmp(op, a, b) => {
                let ((w, a, d), (_, b, e)) = (self.eval(s, a), self.eval(s, b));
                (1, eval::cmp(*op, w, a, b).into(), d || e)
            }
            Expr::Ite(c, a, b) => {
                let c = self.eval(s, c).1;
                self.eval(s, if c == 1 { a } else { b })
            }
            Expr::Zext(w, a) => {
                let (_, a, d) = self.eval(s, a);
                (*w, a, d)
            }
            Expr::Sext(w, a) => {
                let (from, a, d) = self.eval(s, a);
                (*w, eval::signed(from, a) as u128 & mask(*w), d)
            }
            Expr::Extract(hi, lo, a) => {
                let (_, a, d) = self.eval(s, a);
                (hi - lo + 1, a >> lo & mask(hi - lo + 1), d)
            }
            Expr::Concat(a, b) => {
                let ((x, a, d), (y, b, e)) = (self.eval(s, a), self.eval(s, b));
                (x + y, a << y | b, d || e)
            }
        }
    }
}

/// Whether two sides differ on an input for every choice of undefined values, seen from one of them.
pub enum Differ {
    No,
    Yes(Box<(Input, Run, Run, String)>),
    /// The input says nothing, and why. They may differ for one choice, and there are too many choices to try them all,
    /// or a run comes to a place that nobody knows.
    Perhaps(String),
}

/// More runs than this to try out undefined values are not made.
const CHOICES: usize = 512;

/// Runs both sides on an input and compares.
pub fn compare(f: [&Function; 2], view: &View, input: &Input, steps: usize) -> Differ {
    let mut input = input.clone();
    let both = |input: &mut Input| {
        let a = run(f[0], 0, input, None, steps, |_, _| true);
        let b = run(f[1], 1, input, Some(&a.calls), steps, |_, _| true);
        (a, b)
    };
    let sp = input.sp();
    let (a, b) = both(&mut input);
    let Some(d) = difference(view, sp, &a, &b) else {
        let hole = [&a, &b].iter().any(|r| r.stop == Stop::Trapped(HOLE));
        let why = format!("an input leads to a place that could not be lifted (trap {HOLE})");
        return if hole { Differ::Perhaps(why) } else { Differ::No };
    };
    let done = |mut input: Input, a: Run, b: Run, d: String| {
        input.undefined = [Some(a.undefined.clone()), Some(b.undefined.clone())];
        input.calls.truncate(a.calls.len().max(b.calls.len()));
        Differ::Yes(Box::new((input, a, b, d)))
    };
    if a.undefined.is_empty() && b.undefined.is_empty() {
        return done(input, a, b, d);
    }
    // An undefined value may be anything, so the two are only different if one can do what the other never does.
    // With calls, what the candidate finds in a register after a call depends on the original's run, which would
    // have to be tried out in pairs. That is not worth it.
    let perhaps = |d: String| Differ::Perhaps(format!("the functions differ for some undefined values ({d})"));
    if a.calls.len() + b.calls.len() > 0 {
        return perhaps(d);
    }
    let (Some(xs), Some(ys)) = (choices(f[0], 0, &mut input, steps), choices(f[1], 1, &mut input, steps)) else {
        return perhaps(d);
    };
    for (from, to, flip) in [(&ys, &xs, true), (&xs, &ys, false)] {
        for x in from {
            let ds: Vec<Option<String>> =
                to.iter().map(|y| if flip { difference(view, sp, y, x) } else { difference(view, sp, x, y) }).collect();
            // `None` can also mean that a run was cut off.
            if let Some(Some(d)) = ds.first()
                && ds.iter().all(Option::is_some)
            {
                let y = to[0].clone();
                let (a, b) = if flip { (y, x.clone()) } else { (x.clone(), y) };
                return done(input, a, b, format!("whatever the undefined values are: {d}"));
            }
        }
    }
    // The sets of results are the same, or a run was cut off.
    if xs.iter().chain(&ys).any(|r| matches!(r.stop, Stop::Limit | Stop::Trapped(HOLE))) {
        perhaps(d)
    } else {
        Differ::No
    }
}

/// The runs for all choices of undefined values, if there are not too many.
fn choices(f: &Function, side: usize, input: &mut Input, steps: usize) -> Option<Vec<Run>> {
    let old = input.undefined[side].take();
    let mut out = vec![];
    // Prefixes that are still to be tried. A run that asks for more gets zeros and adds the other values.
    let mut todo: Vec<Vec<Val>> = vec![vec![]];
    let mut ok = true;
    while let Some(prefix) = todo.pop() {
        input.undefined[side] = Some(prefix.clone());
        let r = run(f, side, input, None, steps, |_, _| true);
        for (n, v) in r.undefined.iter().enumerate().skip(prefix.len()) {
            if v.loc.width() > 8 {
                ok = false;
                break;
            }
            for x in 1..=mask(v.loc.width()) {
                let mut p = r.undefined[..n].to_vec();
                p.push(Val { loc: v.loc, value: x });
                todo.push(p);
            }
        }
        out.push(r);
        if out.len() + todo.len() > CHOICES {
            ok = false;
        }
        if !ok {
            break;
        }
    }
    input.undefined[side] = old;
    ok.then_some(out)
}

/// Every number in the functions, with its width.
fn numbers(f: [&Function; 2]) -> BTreeSet<(u8, u128)> {
    let mut out = BTreeSet::new();
    let mut see = |e: &Expr| {
        e.visit(&mut |e| {
            if let Expr::Const(w, v) = e {
                out.insert((*w, *v));
            }
        });
    };
    for f in f {
        for b in &f.blocks {
            for s in &b.stmts {
                match s {
                    Stmt::Set(_, e) => see(e),
                    Stmt::Store { addr, value, .. } => {
                        see(addr);
                        see(value);
                    }
                    Stmt::Havoc(_) => {}
                }
            }
            match &b.term {
                Some(Term::If(e, ..) | Term::Call(e, _) | Term::Ret(e)) => see(e),
                Some(Term::Switch(e, cases, _)) => {
                    see(e);
                    cases.iter().for_each(|c| see(&Expr::Const(64, c.0.into())));
                }
                _ => {}
            }
        }
    }
    out
}

/// Numbers that the functions compare with or compute with, and their neighbours.
pub fn dictionary(f: [&Function; 2]) -> Vec<u128> {
    let near =
        |(w, v): (u8, u128)| [v.wrapping_sub(1), v, v.wrapping_add(1), v.wrapping_neg(), !v].map(|d| d & mask(w));
    let all: BTreeSet<u128> = numbers(f).into_iter().flat_map(near).collect();
    all.into_iter().take(4096).collect()
}

/// Numbers that may be addresses of data: what a caller of the gate could look up for [`crate::Options::constants`].
pub fn bases(f: [&Function; 2]) -> Vec<u64> {
    let mut out: Vec<u64> = numbers(f).into_iter().filter_map(|(_, v)| u64::try_from(v).ok()).collect();
    out.retain(|v| (0x100..1 << 48).contains(v));
    out
}

struct Dice(u64);

impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(1);
        mix(self.0)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

/// Input number `n`: a mixture of corners, numbers from the functions, pointers that may be near each other, and
/// random values.
/// `args` is where the function finds arguments on the stack, as distances from the stack pointer.
pub fn input(seed: u64, n: u64, words: &[u128], aligned: bool, args: std::ops::Range<i64>) -> Input {
    let mut d = Dice(mix(seed ^ mix(n)));
    let mut sp = 0x7ffc_0000_0000 + (d.next() & 0xf_ffff_fff0) + 8;
    if !aligned {
        sp += d.next() & 7;
    }
    let bases = [0, 1, 2].map(|k| (k + 1) * 0x1_0000_0000 + (d.next() & 0xff_fff8));
    let small = n.is_multiple_of(3);
    let mut memory = BTreeMap::new();
    let text = d.below(3);
    for b in bases {
        for k in 0..96 {
            let v = match text {
                0 => some_byte(&mut d, words),
                1 if d.below(12) > 0 => 0x20 + d.below(0x5f) as u8,
                1 => 0,
                _ => d.next() as u8 & 3,
            };
            memory.insert(b + k, v);
        }
    }
    let value = |w: u8, d: &mut Dice| -> u128 {
        let r = match if small { d.below(4) } else { d.below(10) } {
            0 => d.below(4) as u128,
            // A length: often a few, sometimes enough for a loop that does sixteen or more at once.
            1 => {
                let most = 8 << d.below(6);
                d.below(most) as u128
            }
            2 | 4 if !words.is_empty() => words[d.below(words.len())],
            2 | 4 => u128::MAX,
            3 | 5 => u128::from(bases[d.below(3)]) + d.below(24) as u128,
            6 => 1 << d.below(w.into()),
            7 => (1 << d.below(w.into())) - 1,
            8 => u128::from(d.next() as u32),
            _ => u128::from(d.next()) << 64 | u128::from(d.next()),
        };
        (if d.below(16) == 0 { !r } else { r }) & mask(w)
    };
    let mut regs = vec![];
    for l in (0..16)
        .map(Loc::Reg)
        .chain((0..16).map(Loc::Xmm))
        .chain(Flag::ALL.map(Loc::Flag))
        .chain(Seg::ALL.map(Loc::Base))
    {
        let value = if l == Loc::Reg(RSP) { sp.into() } else { value(l.width(), &mut d) };
        regs.push(Val { loc: l, value });
    }
    for at in args.step_by(8).take(16) {
        let bytes = (value(64, &mut d) as u64).to_le_bytes();
        memory.extend((0..).zip(bytes).map(|(k, b)| (sp.wrapping_add(at as u64).wrapping_add(k), b)));
    }
    let (fill, seed) = (d.next(), d.next());
    Input { regs, memory: memory.into_iter().collect(), fill, seed, ..Input::default() }
}

fn some_byte(d: &mut Dice, words: &[u128]) -> u8 {
    if words.is_empty() || d.below(2) == 0 {
        return d.next() as u8;
    }
    (words[d.below(words.len())] >> (8 * d.below(8))) as u8
}
