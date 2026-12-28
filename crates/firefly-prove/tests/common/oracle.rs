//! Runs two functions with nothing but the interpreter and says whether somebody outside can tell them apart. The
//! first stage of the gate uses the same interpreter; the kernel does not, and the comparison here is code of its own.

use std::collections::{BTreeMap, BTreeSet};

use firefly_ir::interp::{End, State, World, mix, run};
use firefly_ir::{Abi, Expr, Function, Loc, Stmt, Term};
use firefly_prove::Assumption;

use super::random::Rng;

const SP: u64 = 0x7fff_0000_1000;
/// Where pointers point to: far from the stack.
const DATA: u64 = 0x5000_0000;

/// What a result takes for granted. What it does not name, callees do and callers look at.
#[derive(Clone, Copy, Default)]
pub struct Granted {
    /// See [`Assumption::DeadStack`]: nobody looks at bytes of the stack that hold nothing for him. Otherwise a callee
    /// leaves the registers that it has saved on the stack, where a caller could read them.
    pub dead: bool,
    /// No callee changes an argument that it has got on the stack.
    pub kept: bool,
    /// Callees take no arguments from the stack.
    pub none: bool,
    /// So many bytes of arguments on the stack belong to the function: callees do not look at them.
    pub own: u32,
    /// The caller does not look at so many of them after the return.
    pub spent: u32,
}

impl Granted {
    pub fn by(assumptions: &[Assumption]) -> Granted {
        let mut g = Granted::default();
        for a in assumptions {
            match a {
                Assumption::DeadStack => g.dead = true,
                Assumption::KeptArgs(_) => g.kept = true,
                Assumption::NoStackArgs(_) => g.none = true,
                Assumption::OwnArgs(n) => g.own = *n,
                Assumption::SpentArgs(n) => g.spent = *n,
                _ => {}
            }
        }
        g
    }
}

struct Outside<'a> {
    f: &'a Function,
    /// What each callee was given.
    calls: Vec<Vec<u128>>,
    granted: Granted,
    used: Used,
    blocks: usize,
}

/// The bytes outside of the frame that were read, and those that were written.
struct Used {
    /// So many bytes from the stack pointer at the entry on belong to the function.
    above: u64,
    read: BTreeSet<u64>,
    written: BTreeSet<u64>,
    /// Each store that is not into the frame alone: the address, the number of bytes and the value.
    stores: Vec<(u64, u8, u128)>,
}

impl Used {
    fn bytes(&self, a: u64, n: u8) -> impl Iterator<Item = u64> + use<> {
        let stack = SP - (1 << 20)..SP + self.above;
        (0..n).map(move |k| a.wrapping_add(k.into())).filter(move |a| !stack.contains(a))
    }

    /// Takes the bytes that an expression reads from `whole`, unless the block has changed them before.
    fn eval(&mut self, whole: &State, s: &mut State, e: &Expr) {
        match e {
            Expr::Load(n, a) => {
                self.eval(whole, s, a);
                let at = s.eval(a).1 as u64;
                for a in (0..*n).map(|k| at.wrapping_add(k.into())) {
                    if let Some(b) = whole.mem.get(&a) {
                        s.mem.entry(a).or_insert(*b);
                    }
                }
                self.read.extend(self.bytes(at, *n));
            }
            // The other arm is not executed.
            Expr::Ite(c, a, b) => {
                self.eval(whole, s, c);
                self.eval(whole, s, if s.eval(c).1 == 1 { a } else { b });
            }
            Expr::Bin(_, a, b) | Expr::Cmp(_, a, b) | Expr::Concat(a, b) => {
                self.eval(whole, s, a);
                self.eval(whole, s, b);
            }
            Expr::Un(_, a) | Expr::Zext(_, a) | Expr::Sext(_, a) | Expr::Extract(_, _, a) => self.eval(whole, s, a),
            Expr::Const(..) | Expr::Loc(_) => {}
        }
    }

    /// Goes through a block once more to see where it leads. The value of a `havoc` is 0 as below. All of the memory
    /// would be too much to copy for each block.
    fn block(&mut self, f: &Function, at: usize, whole: &State) {
        let mut s = State { locs: whole.locs.clone(), mem: BTreeMap::new(), fill: whole.fill };
        for stmt in &f.blocks[at].stmts {
            match stmt {
                Stmt::Set(l, e) => {
                    self.eval(whole, &mut s, e);
                    s.set(*l, s.eval(e).1);
                }
                Stmt::Store { bytes, addr, value } => {
                    self.eval(whole, &mut s, addr);
                    self.eval(whole, &mut s, value);
                    let (a, v) = (s.eval(addr).1 as u64, s.eval(value).1);
                    let outside: Vec<u64> = self.bytes(a, *bytes).collect();
                    if !outside.is_empty() {
                        self.stores.push((a, *bytes, v));
                    }
                    self.written.extend(outside);
                    s.store(a, *bytes, v);
                }
                Stmt::Havoc(l) => s.set(*l, 0),
            }
        }
        if let Some(Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e)) = &f.blocks[at].term {
            self.eval(whole, &mut s, e);
        }
    }
}

/// The registers that a callee gives back.
fn kept(abi: Abi) -> Vec<Loc> {
    let (regs, xmm) = match abi {
        Abi::SysV => (vec![4, 3, 5, 12, 13, 14, 15], 16..16),
        Abi::Windows => (vec![4, 3, 5, 12, 13, 14, 15, 6, 7], 6..16),
    };
    regs.into_iter().map(Loc::Reg).chain(xmm.map(Loc::Xmm)).collect()
}

/// The return address, and on Windows the space that a callee gets.
fn above(abi: Abi) -> u64 {
    if abi == Abi::Windows { 40 } else { 8 }
}

/// Memory without the frame and so many bytes of the arguments above it.
fn outer(s: &State, abi: Abi, args: u32) -> BTreeMap<u64, u8> {
    // Only what differs from the memory at the entry counts.
    let plain = State { fill: s.fill, ..State::default() };
    let stack = SP - (1 << 20)..SP + above(abi) + u64::from(args);
    s.mem.iter().map(|(a, b)| (*a, *b)).filter(|(a, b)| !stack.contains(a) && plain.byte(*a) != *b).collect()
}

fn digest(v: &[u128], m: &BTreeMap<u64, u8>) -> u64 {
    let h = v.iter().fold(1, |h, x| mix(h ^ mix(*x as u64) ^ (*x >> 64) as u64));
    m.iter().fold(h, |h, (a, b)| mix(h ^ mix(*a) ^ u64::from(*b)))
}

impl World for Outside<'_> {
    fn block(&mut self, at: usize, s: &State) -> bool {
        self.used.block(self.f, at, s);
        self.blocks += 1;
        true
    }

    fn havoc(&mut self, _: Loc) -> u128 {
        0
    }

    fn call(&mut self, target: u64, s: &mut State) -> bool {
        let abi = self.f.abi;
        let windows = abi == Abi::Windows;
        let home = if windows { 32 } else { 0 };
        let args: &[u8] = if windows { &[1, 2, 8, 9] } else { &[7, 6, 2, 1, 8, 9] };
        let mut given = vec![u128::from(target)];
        given.extend(args.iter().chain(&[0, 10]).map(|r| s.get(Loc::Reg(*r))));
        given.extend((0..if windows { 4 } else { 8 }).map(|r| s.get(Loc::Xmm(r))));
        // The stack pointer of a changed candidate can be anything.
        let rsp = s.get(Loc::Reg(4)) as u64;
        let own = rsp.wrapping_add(home);
        // An argument on the stack, if there is a place for it below the return address or that is off the stack.
        let given_none = self.granted.dead || self.granted.none;
        let place = (!given_none && (own.wrapping_add(8) <= SP || rsp >= SP + 8)).then_some(own);
        given.extend(place.map(|a| s.load(a, 8)));
        // What it can reach in the frame of its caller.
        let locals: Vec<u64> =
            args.iter().map(|r| s.get(Loc::Reg(*r)) as u64).filter(|a| (own..SP - 8).contains(a)).collect();
        given.extend(locals.iter().map(|a| s.load(*a, 8)));
        let h = digest(&given, &outer(s, abi, self.granted.own));
        given.push(h.into());
        self.calls.push(given);
        // The callee changes everything that it may.
        let n = self.calls.len() as u64;
        let kept = kept(abi);
        let saved = kept.iter().fold(0, |x, l| mix(x ^ s.get(*l) as u64));
        for l in (0..16).map(Loc::Reg).filter(|l| !kept.contains(l)) {
            let old = s.get(l) as u64;
            let result = matches!(l, Loc::Reg(0 | 2));
            s.set(l, if result { mix(h ^ u64::from(l == Loc::Reg(2))) & 0xff } else { mix(old ^ n) }.into());
        }
        for l in (0..16).map(Loc::Xmm).filter(|l| !kept.contains(l)) {
            let old = s.get(l) as u64;
            s.set(l, if matches!(l, Loc::Xmm(0 | 1)) { mix(h ^ 77) } else { mix(old ^ n) }.into());
        }
        for (k, a) in (0..).zip(locals.iter().chain(place.iter().filter(|_| !self.granted.kept))) {
            s.store(*a, 8, mix(h ^ k ^ 0x100).into());
        }
        for f in firefly_ir::Flag::ALL {
            let old = s.get(Loc::Flag(f)) as u64;
            s.set(Loc::Flag(f), (mix(old ^ n) & 1).into());
        }
        s.store(DATA + (h & 0x1f8), 8, mix(h).into());
        for k in 1..=64 + home / 8 {
            let a = own.wrapping_sub(8 * k);
            s.store(a, 8, mix(a ^ n ^ if self.granted.dead { 0 } else { saved }).into());
        }
        self.calls.len() < 60
    }
}

type Seen = (End, Vec<Vec<u128>>, Vec<u128>, BTreeMap<u64, u8>);

/// So many blocks are run at most. For many inputs a loop goes on nearly for ever, so only some of the runs may take so
/// long.
fn steps(run: usize) -> usize {
    if run.is_multiple_of(8) { 3000 } else { 400 }
}

fn go<'a>(f: &'a Function, s: &mut State, granted: Granted, steps: usize) -> (End, Outside<'a>) {
    let above = above(f.abi) + u64::from(granted.own);
    let used = Used { above, read: BTreeSet::new(), written: BTreeSet::new(), stores: vec![] };
    let mut w = Outside { f, calls: vec![], granted, used, blocks: 0 };
    (run(f, s, &mut w, steps), w)
}

fn see(f: &Function, start: &State, results: &[Loc], granted: Granted, steps: usize) -> Option<(Seen, Used)> {
    let mut s = start.clone();
    let (end, w) = go(f, &mut s, granted, steps);
    let regs: Vec<u128> = match end {
        // rax, what a callee preserves, rsp among it, and the results.
        End::Ret(_) => [Loc::Reg(0)].iter().chain(&kept(f.abi)).chain(results).map(|l| s.get(*l)).collect(),
        End::Trap(_) => vec![],
        _ => return None,
    };
    let mem = outer(&s, f.abi, granted.spent);
    Some(((end, w.calls, regs, mem), w.used))
}

/// A difference that one of `n` inputs shows. `fixed` registers always have the given values.
pub fn difference(
    a: &Function,
    b: &Function,
    fixed: &[(Loc, u128)],
    results: &[Loc],
    r: &mut Rng,
    n: usize,
) -> Option<String> {
    differ(a, b, fixed, results, r, n, Granted::default())
}

/// The same, if something is taken for granted.
pub fn differ(
    a: &Function,
    b: &Function,
    fixed: &[(Loc, u128)],
    results: &[Loc],
    r: &mut Rng,
    n: usize,
    granted: Granted,
) -> Option<String> {
    for k in 0..n {
        let s = input(fixed, r);
        let see = |f: &Function| see(f, &s, results, granted, steps(k));
        // A side that does not end in time is no witness.
        if let (Some((x, _)), Some((y, _))) = (see(a), see(b))
            && x != y
        {
            return Some(format!("{:x?}\n{:x?}\n{:x?}", s.locs, (&x.0, &x.1, &x.2), (&y.0, &y.1, &y.2)));
        }
    }
    None
}

/// An input for which one side ends and the other one goes on for longer than a proof allows. Both sides come to their
/// cuts together, and between two of them a side passes no node of its cover twice; `nodes` says how many there are.
pub fn longer(
    f: [&Function; 2],
    nodes: [usize; 2],
    fixed: &[(Loc, u128)],
    r: &mut Rng,
    n: usize,
    granted: Granted,
) -> Option<String> {
    for k in 0..n {
        let s = input(fixed, r);
        let runs = f.map(|f| go(f, &mut s.clone(), granted, steps(k)));
        for (side, other) in [(0, 1), (1, 0)] {
            let ends = |s: usize| matches!(runs[s].0, End::Ret(_) | End::Trap(_));
            let took = runs[side].1.blocks;
            if ends(side) && !ends(other) && (took + 1) * nodes[other] < steps(k) {
                return Some(format!("{took} blocks against more than {}, with {:x?}", runs[other].1.blocks, s.locs));
            }
        }
    }
    None
}

/// A byte outside of the frame that the second function reads and the first one does not use, or that only the second one
/// writes, for one of `n` inputs.
pub fn more(a: &Function, b: &Function, r: &mut Rng, n: usize) -> Option<String> {
    more_with(a, b, &[], r, n, Granted { dead: true, ..Granted::default() })
}

pub fn more_with(
    a: &Function,
    b: &Function,
    fixed: &[(Loc, u128)],
    r: &mut Rng,
    n: usize,
    granted: Granted,
) -> Option<String> {
    for k in 0..n {
        let s = input(fixed, r);
        let see = |f: &Function| see(f, &s, &[], granted, steps(k));
        if let (Some((_, x)), Some((_, y))) = (see(a), see(b)) {
            let read = y.read.iter().find(|a| !x.read.contains(a) && !x.written.contains(a));
            if let Some(a) = read.or(y.written.difference(&x.written).next()) {
                return Some(format!("{a:#x} is used by one only, with {:x?}", s.locs));
            }
        }
    }
    None
}

/// What one of `n` inputs shows and the result of a proof should name, but does not: a register that differs at the return,
/// a trap, or that the stores outside of the frame are not the same in the same order.
pub fn unnamed(
    a: &Function,
    b: &Function,
    fixed: &[(Loc, u128)],
    r: &mut Rng,
    n: usize,
    assumptions: &[Assumption],
) -> Option<String> {
    let granted = Granted::by(assumptions);
    let (mut regs, mut traps, mut stores) = (vec![], vec![], false);
    for a in assumptions {
        match a {
            Assumption::NotCompared(l) => regs.extend(l),
            Assumption::Traps(c) => traps.extend(c),
            Assumption::OtherStores => stores = true,
            _ => {}
        }
    }
    let flags = firefly_ir::Flag::ALL.map(Loc::Flag);
    let all: Vec<Loc> = (0..16).map(Loc::Reg).chain((0..16).map(Loc::Xmm)).chain(flags).collect();
    for k in 0..n {
        let start = input(fixed, r);
        let [(x, xs, xw), (y, ys, yw)] = [a, b].map(|f| {
            let mut s = start.clone();
            let (end, w) = go(f, &mut s, granted, steps(k));
            (end, s, w.used.stores)
        });
        let with = |s: String| Some(format!("{s}, with {:x?}", start.locs));
        match (x, y) {
            (End::Ret(_), End::Ret(_)) => {
                let differs = |l: &&Loc| !regs.contains(*l) && xs.get(**l) != ys.get(**l);
                if let Some(l) = all.iter().find(differs) {
                    return with(format!("{l} is {:#x} and {:#x}", xs.get(*l), ys.get(*l)));
                }
            }
            (End::Trap(firefly_prove::HOLE), _) | (_, End::Trap(firefly_prove::HOLE)) => continue,
            (End::Trap(c), End::Trap(_)) if traps.contains(&c) || c == firefly_prove::GONE => {}
            (End::Trap(c), End::Trap(_)) => return with(format!("trap {c}")),
            _ => continue,
        }
        if !stores && xw != yw {
            return with(format!("the stores are {xw:x?} and {yw:x?}"));
        }
    }
    None
}

fn input(fixed: &[(Loc, u128)], r: &mut Rng) -> State {
    let mut s = State { fill: r.next(), ..State::default() };
    for l in (0..16).map(Loc::Reg).chain((0..16).map(Loc::Xmm)) {
        let v = match r.below(8) {
            0 | 1 => r.below(6) as u128,
            2 => r.number(l.width()),
            3 => u128::from(r.next()),
            4 => r.below(300) as u128,
            _ => u128::from(DATA + 8 * r.below(40) as u64),
        };
        s.set(l, v);
    }
    s.set(Loc::Reg(4), SP.into());
    for f in firefly_ir::Flag::ALL {
        s.set(Loc::Flag(f), r.below(2) as u128);
    }
    // Small numbers in memory, so that loops over it end.
    for k in 0..64 {
        let v = if r.below(3) == 0 { 0 } else { r.next() };
        s.store(DATA + 8 * k, 8, v.into());
    }
    fixed.iter().for_each(|(l, v)| s.set(*l, *v));
    s
}
