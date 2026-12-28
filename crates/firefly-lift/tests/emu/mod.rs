//! Runs a program one instruction after the other, each lifted for itself, which `semantics.rs` compares with a
//! processor. Nothing of what the lifter finds out about whole functions is used, so the two can be compared.

use firefly_ir::interp::{self, State, World, mix};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use firefly_ir::{Abi, Expr, Flag, Function, Loc, RSP, Stmt, Term};
use firefly_lift::{Image, Lifted, TRAP_HOLE, lift_one};
use iced_x86::{Decoder, Instruction, Mnemonic, OpKind};

pub const BACK: u64 = 0x1234_5678_9000;
pub const STACK: u64 = 0x7fff_0000_1000;
pub const ARENA: u64 = 0x6000_0000_0000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    Back,
    Trap(u8),
    Steps,
    /// Something the emulator cannot run: an instruction that is not lifted.
    Cannot,
    /// The lifted function came to one of the places that it names as not modelled, and the emulator went on.
    Hole,
}

/// How a call ends of which the lifted function says that it does not return.
const GONE: u8 = 254;
/// How [`cut`] marks the way of a switch that is said to be impossible.
const NEVER: u8 = 253;

/// Where a function calls others: at these instructions, and by a jump to the start of these functions.
#[derive(Default)]
struct Sites {
    calls: BTreeSet<u64>,
    tails: BTreeSet<u64>,
}

pub struct Emulator<'a> {
    pub image: &'a Image,
    pub havoc: u128,
    pub steps: usize,
    /// Addresses at which an instruction was run.
    pub seen: BTreeSet<u64>,
    /// Calls that end the run, because the callee does not return.
    gone: BTreeSet<u64>,
    /// How many functions outside of the file were called.
    outside: u64,
    /// What this run has read from the file, because the state had nothing there.
    read: BTreeMap<u64, u8>,
    /// Where on the stack the return addresses are of the calls that have not come back yet.
    returns: BTreeSet<u64>,
    /// Where the function that runs calls others.
    sites: Sites,
    /// Whether a stranger runs in place of each function that it calls.
    strange: bool,
    /// The return addresses of these calls, one after the other. The language does not say what a callee finds there, so
    /// that both runs have to have the same: some callees read what an earlier call has left on the stack.
    backs: VecDeque<u64>,
    /// How the second run of [`both`] ended, if there was one.
    pub second: Option<Stop>,
    cache: HashMap<(u64, bool), Option<Vec<firefly_ir::Block>>>,
}

impl<'a> Emulator<'a> {
    pub fn new(image: &'a Image, havoc: u128, steps: usize) -> Emulator<'a> {
        Emulator {
            image,
            havoc,
            steps,
            seen: BTreeSet::new(),
            gone: BTreeSet::new(),
            outside: 0,
            read: BTreeMap::new(),
            returns: BTreeSet::new(),
            sites: Sites::default(),
            strange: false,
            backs: VecDeque::new(),
            second: None,
            cache: HashMap::new(),
        }
    }

    /// Forgets the return addresses below the stack pointer. Those calls have come back, and their places are memory like any
    /// other: a function keeps a variable where its stack probe had returned to.
    fn settle(&mut self, sp: u64) {
        while self.returns.first().is_some_and(|slot| *slot < sp) {
            self.returns.pop_first();
        }
    }

    /// A stranger, such as a function that is not in the file, does all that the calling convention allows: it changes the
    /// registers that are not preserved, the flags, what is below the stack pointer, what it owns above it, and a byte
    /// where each of its arguments may point to. Then it returns.
    fn elsewhere(&mut self, at: u64, s: &mut State) -> u64 {
        self.outside += 1;
        let mut n = mix(at ^ mix(self.outside));
        let mut next = || {
            n = mix(n);
            n
        };
        let abi = self.image.abi;
        let sp = s.get(Loc::Reg(RSP)) as u64;
        let args: &[u8] = if abi == Abi::Windows { &[1, 2, 8, 9] } else { &[7, 6, 2, 1, 8, 9] };
        self.settle(sp);
        self.returns.insert(sp);
        for r in args {
            let a = s.get(Loc::Reg(*r)) as u64;
            // A pointer to the end of a buffer may be one to a return address, and nobody writes there.
            let back = self.returns.range(..=a).next_back().is_some_and(|b| a - b < 8);
            if !back && self.image.constant(a, 1).is_none() {
                s.store(a, 1, next().into());
            }
        }
        for r in (0..16).filter(|r| *r != RSP && !abi.preserved().contains(r)) {
            s.set(Loc::Reg(r), next().into());
        }
        let result = match next() % 4 {
            0 => 0,
            1 => next() % 4,
            2 => ARENA + 256 * (next() % 8),
            _ => next(),
        };
        s.set(Loc::Reg(0), result.into());
        for x in 0..if abi == Abi::Windows { 6 } else { 16 } {
            s.set(Loc::Xmm(x), u128::from(next()) << 64 | u128::from(next()));
        }
        for f in Flag::ALL {
            s.set(Loc::Flag(f), (next() & 1).into());
        }
        // The auxiliary carry is not a flag of the language: what the callee leaves there is havoc.
        s.set(Loc::Tmp(0, 1), self.havoc);
        let back = s.load(sp, 8) as u64;
        for k in 0..16 {
            s.store(sp.wrapping_sub(8 * k), 8, next().into());
        }
        for k in 0..u64::from(abi.home() / 8) {
            s.store(sp.wrapping_add(8 + 8 * k), 8, next().into());
        }
        s.set(Loc::Reg(RSP), sp.wrapping_add(8).into());
        back
    }

    /// From `at` until the function there returns to `back` with the stack above `floor`.
    pub fn run(&mut self, mut at: u64, back: u64, s: &mut State) -> Stop {
        let floor = s.get(Loc::Reg(RSP)) as u64;
        let mut down = false;
        // The return address of the function that is called by this one and has not come back yet.
        let mut open: Option<u64> = None;
        loop {
            let sp = s.get(Loc::Reg(RSP)) as u64;
            self.settle(sp);
            if at == back && sp > floor {
                return Stop::Back;
            }
            open = open.filter(|slot| sp <= *slot);
            if self.steps == 0 {
                return Stop::Steps;
            }
            if self.gone.contains(&at) {
                return Stop::Trap(GONE);
            }
            self.seen.insert(at);
            let here = instruction(self.image, at);
            let jumped = open.is_none() && sp == floor && self.sites.tails.contains(&at);
            if jumped {
                self.backs.push_back(s.load(sp, 8) as u64);
                open = Some(sp);
            }
            let Some(insn) = here.filter(|_| !(jumped && self.strange)) else {
                self.steps -= 1;
                at = self.elsewhere(at, s);
                continue;
            };
            match insn.mnemonic() {
                Mnemonic::Cld => down = false,
                Mnemonic::Std => down = true,
                _ => {}
            }
            let image = self.image;
            let lift = || lift_one(image, at, down).ok().map(|o| o.blocks);
            let Some(blocks) = self.cache.entry((at, down)).or_insert_with(lift) else { return Stop::Cannot };
            let mut b = 0;
            at = loop {
                // `rep` is a loop inside of one instruction, and may write to all of the memory there is.
                if self.steps == 0 {
                    return Stop::Steps;
                }
                self.steps -= 1;
                for st in &blocks[b].stmts {
                    match st {
                        Stmt::Set(l, e) => {
                            fetch(image, &mut self.read, e, s);
                            let v = s.eval(e).1;
                            s.set(*l, v);
                        }
                        Stmt::Store { bytes, addr, value } => {
                            fetch(image, &mut self.read, addr, s);
                            fetch(image, &mut self.read, value, s);
                            let (a, v) = (s.eval(addr).1 as u64, s.eval(value).1);
                            s.store(a, *bytes, v);
                        }
                        Stmt::Havoc(l) => s.set(*l, self.havoc),
                    }
                }
                if let Some(Term::If(e, ..) | Term::Ret(e)) = &blocks[b].term {
                    fetch(image, &mut self.read, e, s);
                }
                b = match blocks[b].term.as_ref().unwrap() {
                    Term::Goto(t) => *t,
                    Term::If(c, x, y) => {
                        if s.eval(c).1 == 1 {
                            *x
                        } else {
                            *y
                        }
                    }
                    Term::Trap(n) => return Stop::Trap(*n),
                    Term::Ret(e) => break s.eval(e).1 as u64,
                    t => panic!("{t}"),
                };
            };
            if insn.mnemonic() == Mnemonic::Call {
                let sp = (s.get(Loc::Reg(RSP)) as u64).wrapping_sub(8);
                s.set(Loc::Reg(RSP), sp.into());
                s.store(sp, 8, insn.next_ip().into());
                self.returns.insert(sp);
            }
            if open.is_none() && self.sites.calls.contains(&insn.ip()) {
                let sp = s.get(Loc::Reg(RSP)) as u64;
                self.backs.push_back(s.load(sp, 8) as u64);
                open = Some(sp);
                if self.strange {
                    at = self.elsewhere(at, s);
                }
            }
        }
    }
}

fn instruction(image: &Image, at: u64) -> Option<Instruction> {
    let mut code = [0u8; 15];
    let n = (1..=15).rev().find(|n| image.read(at, &mut code[..*n]).is_some())?;
    Some(Decoder::with_ip(64, &code[..n], at, 0).decode())
}

/// Where a function calls others, and whether strangers can take their place. Not if it calls one through code that only
/// goes on to it: that looks like the callee here.
fn sites(image: &Image, l: &Lifted) -> (Sites, bool) {
    let (mut w, mut plain) = (Sites::default(), !l.calls.is_empty());
    for c in &l.calls {
        if c.tail && c.target == Some(c.addr) {
            w.tails.insert(c.addr);
            continue;
        }
        let i = instruction(image, c.addr).expect("a call is an instruction");
        let near = i.op_count() > 0 && i.op0_kind() == OpKind::NearBranch64;
        plain &= !near || c.target == Some(i.near_branch_target());
        w.calls.insert(c.addr);
    }
    (w, plain)
}

/// Brings the bytes that an expression loads from the file into the state. They are not there from the start, because a
/// large file would make every copy of a state slow.
fn fetch(image: &Image, read: &mut BTreeMap<u64, u8>, e: &Expr, s: &mut State) {
    match e {
        Expr::Const(..) | Expr::Loc(_) => {}
        Expr::Load(n, a) => {
            // From the inside out: the address may be loaded itself.
            fetch(image, read, a, s);
            let a = s.eval(a).1 as u64;
            for at in (0..u64::from(*n)).map(|k| a.wrapping_add(k)) {
                let mut b = [0];
                if !s.mem.contains_key(&at) && image.read(at, &mut b).is_some() {
                    s.mem.insert(at, b[0]);
                    read.insert(at, b[0]);
                }
            }
        }
        Expr::Un(_, a) | Expr::Zext(_, a) | Expr::Sext(_, a) | Expr::Extract(_, _, a) => fetch(image, read, a, s),
        Expr::Bin(_, a, b) | Expr::Cmp(_, a, b) | Expr::Concat(a, b) => {
            fetch(image, read, a, s);
            fetch(image, read, b, s);
        }
        Expr::Ite(c, a, b) => [c, a, b].into_iter().for_each(|e| fetch(image, read, e, s)),
    }
}

/// Calls of the lifted function are done by the emulator.
struct Calls<'a, 'b> {
    emu: &'b mut Emulator<'a>,
    failed: Option<Stop>,
}

impl World for Calls<'_, '_> {
    fn havoc(&mut self, _: Loc) -> u128 {
        self.emu.havoc
    }

    fn call(&mut self, target: u64, s: &mut State) -> bool {
        let sp = (s.get(Loc::Reg(RSP)) as u64).wrapping_sub(8);
        s.set(Loc::Reg(RSP), sp.into());
        // One that the other run has not made is wrong anyway.
        let back = self.emu.backs.pop_front().unwrap_or(BACK + 1);
        s.store(sp, 8, back.into());
        self.emu.returns.insert(sp);
        if self.emu.strange {
            self.emu.elsewhere(target, s);
            self.emu.settle(sp.wrapping_add(8));
            return true;
        }
        // Temporaries are of one function. Number 0 is the auxiliary carry flag.
        let own = |l: &Loc| matches!(l, Loc::Tmp(1.., _));
        let mine: Vec<(Loc, u128)> = s.locs.iter().filter(|(l, _)| own(l)).map(|(l, v)| (*l, *v)).collect();
        let end = self.emu.run(target, back, s);
        s.locs.retain(|l, _| !own(l));
        s.locs.extend(mine);
        if end == Stop::Back {
            s.set(Loc::Reg(RSP), u128::from(sp.wrapping_add(8)));
            self.emu.settle(sp.wrapping_add(8));
        } else {
            // It stopped somewhere in the callee, and is compared as it was there.
            self.failed = Some(end);
        }
        end == Stop::Back
    }
}

/// A state as a caller could make it, with what is in the file.
// Not every test that has this module needs it.
#[allow(dead_code)]
pub fn start(image: &Image, seed: u64) -> State {
    let mut s = bare(seed);
    for a in image.segments.iter().flat_map(|s| s.addr..s.addr.saturating_add(s.size.min(1 << 20))) {
        let mut b = [0];
        if image.read(a, &mut b).is_some() {
            s.mem.entry(a).or_insert(b[0]);
        }
    }
    s
}

/// The same without what is in the file: [`both`] brings in what is needed of it.
pub fn bare(seed: u64) -> State {
    let mut n = seed;
    let mut next = || {
        n = mix(n);
        n
    };
    let mut s = State { fill: mix(seed ^ 99), ..State::default() };
    for r in 0..16 {
        let v = match next() % 5 {
            0 => next(),
            1 => next() % 12,
            2 => (next() % 100).wrapping_neg(),
            3 => next() % 300,
            _ => ARENA + 256 * (next() % 8),
        };
        s.set(Loc::Reg(r), v.into());
    }
    for x in 0..16 {
        s.set(Loc::Xmm(x), u128::from(next()) << 64 | u128::from(next()));
    }
    for f in Flag::ALL {
        s.set(Loc::Flag(f), (next() & 1).into());
    }
    s.set(Loc::Tmp(0, 1), (next() & 1).into());
    s.set(Loc::Reg(RSP), STACK.into());
    s.store(STACK, 8, BACK.into());
    s
}

/// The function with an end in place of every call that does not return, and where these calls are. What a switch does
/// with a value that it cannot have gets an end of its own: unlike a place that is not modelled, nobody may come there.
fn cut(l: &Lifted) -> (Function, BTreeSet<u64>) {
    let mut f = l.function.clone();
    for b in f.blocks.iter_mut().filter(|b| b.addr.is_none() && b.term == Some(Term::Trap(TRAP_HOLE))) {
        b.term = Some(Term::Trap(NEVER));
    }
    let gone = |k: usize| f.blocks[k].term == Some(Term::Trap(GONE));
    // Between the call and its end there may be a block in which the auxiliary carry flag gets any value.
    let on = |b: &firefly_ir::Block| matches!(b.term, Some(Term::Goto(k)) if b.addr.is_none() && gone(k));
    let ends: Vec<bool> = f.blocks.iter().enumerate().map(|(k, b)| gone(k) || on(b)).collect();
    for b in &mut f.blocks {
        if matches!(b.term, Some(Term::Call(_, k)) if ends[k]) {
            b.term = Some(Term::Trap(GONE));
        }
    }
    let said = l.assumptions.iter().find_map(|a| a.strip_prefix("These functions do not return: ")).unwrap_or("");
    // Either the name alone or with the import that it goes on to.
    let names: BTreeSet<&str> =
        said.trim_end_matches('.').split(", ").filter_map(|n| n.split(" (goes on to ").next()).collect();
    let here = |c: &&firefly_lift::CallSite| {
        said.contains(&format!("behind the call at {:#x})", c.addr))
            || c.name.as_deref().is_some_and(|n| names.contains(n))
    };
    let sites = l.calls.iter().filter(here).map(|c| c.addr).collect();
    (f, sites)
}

/// The addresses where one of two memories has a byte that the other one has not. Both are in order.
fn either<'a>(a: &'a State, b: &'a State) -> impl Iterator<Item = u64> + 'a {
    let (mut x, mut y) = (a.mem.iter().peekable(), b.mem.iter().peekable());
    std::iter::from_fn(move || {
        loop {
            let (first, second) = (x.peek().map(|p| *p.0), y.peek().map(|p| *p.0));
            let at = first.into_iter().chain(second).min()?;
            let p = x.next_if(|p| *p.0 == at).map(|p| p.1);
            let q = y.next_if(|p| *p.0 == at).map(|p| p.1);
            if p != q {
                return Some(at);
            }
        }
    })
}

/// Runs a function both ways, with the functions that it calls and then with strangers in their place. Tells how the
/// first run ended, or what is different.
pub fn both(emu: &mut Emulator, l: &Lifted, s: &State, steps: usize) -> Result<Stop, String> {
    (emu.strange, emu.second) = (false, None);
    let end = compare(emu, l, s, steps)?;
    if sites(emu.image, l).1 {
        emu.strange = true;
        let got = compare(emu, l, s, steps).map_err(|e| format!("with strangers in place of the callees: {e}"));
        emu.second = Some(got?);
    }
    Ok(end)
}

fn compare(emu: &mut Emulator, l: &Lifted, s: &State, steps: usize) -> Result<Stop, String> {
    let (function, gone) = cut(l);
    (emu.steps, emu.outside, emu.gone) = (steps, 0, gone);
    emu.read.clear();
    let entry = s.get(Loc::Reg(RSP)) as u64;
    emu.returns = BTreeSet::from([entry]);
    emu.sites = sites(emu.image, l).0;
    emu.backs.clear();
    let mut real = s.clone();
    let end = emu.run(l.function.addr, BACK, &mut real);
    emu.sites = Sites::default();
    // Nothing to compare with, but the lifted function may have come to a place that it does not model.
    let open = matches!(end, Stop::Steps | Stop::Cannot);
    if open && l.holes.is_empty() {
        return Ok(end);
    }
    let mut ours = s.clone();
    // If it reads anything else of the file it finds something wrong there.
    for (a, b) in &emu.read {
        ours.mem.entry(*a).or_insert(*b);
    }
    (emu.steps, emu.outside) = (steps * 2, 0);
    emu.returns = BTreeSet::from([entry]);
    let image = emu.image;
    let mut w = Calls { emu, failed: None };
    let got = match interp::run(&function, &mut ours, &mut w, steps * 2) {
        interp::End::Trap(TRAP_HOLE) if !l.holes.is_empty() => return Ok(Stop::Hole),
        _ if open => return Ok(end),
        interp::End::Ret(BACK) => Stop::Back,
        interp::End::Ret(a) => return Err(format!("returns to {a:#x}")),
        interp::End::Trap(n) => Stop::Trap(n),
        interp::End::Stopped => w.failed.unwrap_or(Stop::Cannot),
        interp::End::Steps => return Err("does not end".into()),
    };
    if got != end {
        return Err(format!("ends with {got:?}, really with {end:?}"));
    }
    if matches!(end, Stop::Trap(n) if n != GONE) {
        return Ok(end);
    }
    let locs = (0..16).flat_map(|n| [Loc::Reg(n), Loc::Xmm(n)]).chain(Flag::ALL.map(Loc::Flag));
    for l in locs {
        if ours.get(l) != real.get(l) {
            return Err(format!("{}: {:x}, really {:x}", Expr::Loc(l), ours.get(l), real.get(l)));
        }
    }
    let sp = real.get(Loc::Reg(RSP)) as u64;
    let byte = |s: &State, a: u64| {
        let mut b = [0];
        let there = s.mem.get(&a).copied().or_else(|| image.read(a, &mut b).map(|()| b[0]));
        there.unwrap_or_else(|| s.byte(a))
    };
    for a in either(&ours, &real) {
        // Return addresses of calls stay below the stack pointer.
        let (x, y) = (byte(&ours, a), byte(&real, a));
        if x != y && !(sp - 0x10_0000..sp).contains(&a) {
            return Err(format!("memory at {a:#x}: {x:x}, really {y:x}"));
        }
    }
    Ok(end)
}
