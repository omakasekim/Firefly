//! Runs a program one instruction after the other, each lifted for itself, which `semantics.rs` compares with a
//! processor. Nothing of what the lifter finds out about whole functions is used, so the two can be compared.

use firefly_ir::interp::{self, State, World, mix};
use firefly_ir::{Expr, Flag, Loc, RSP, Stmt, Term};
use firefly_lift::{Image, Lifted, lift_one};

pub const BACK: u64 = 0x1234_5678_9000;
pub const STACK: u64 = 0x7fff_0000_1000;
pub const ARENA: u64 = 0x6000_0000_0000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    Back,
    Trap(u8),
    Steps,
    /// Something the emulator cannot run: an import, an instruction that is not lifted.
    Cannot,
}

pub struct Emulator<'a> {
    pub image: &'a Image,
    pub havoc: u128,
    pub steps: usize,
    /// Addresses at which an instruction was run.
    pub seen: std::collections::BTreeSet<u64>,
    cache: std::collections::HashMap<(u64, bool), Option<Vec<firefly_ir::Block>>>,
}

impl<'a> Emulator<'a> {
    pub fn new(image: &'a Image, havoc: u128, steps: usize) -> Emulator<'a> {
        Emulator { image, havoc, steps, seen: Default::default(), cache: Default::default() }
    }

    /// From `at` until the function there returns to `back` with the stack above `floor`.
    pub fn run(&mut self, mut at: u64, back: u64, s: &mut State) -> Stop {
        let floor = s.get(Loc::Reg(RSP)) as u64;
        let mut down = false;
        loop {
            if at == back && s.get(Loc::Reg(RSP)) as u64 > floor {
                return Stop::Back;
            }
            if self.steps == 0 {
                return Stop::Steps;
            }
            self.steps -= 1;
            self.seen.insert(at);
            let mut code = [0u8; 15];
            let n = (1..=15).rev().find(|n| self.image.read(at, &mut code[..*n]).is_some()).unwrap_or(0);
            let insn = iced_x86::Decoder::with_ip(64, &code[..n], at, 0).decode();
            use iced_x86::Mnemonic::*;
            match insn.mnemonic() {
                Cld => down = false,
                Std => down = true,
                _ => {}
            }
            let image = self.image;
            let lift = || lift_one(image, at, down).ok().map(|o| o.blocks);
            let Some(blocks) = self.cache.entry((at, down)).or_insert_with(lift) else { return Stop::Cannot };
            let mut b = 0;
            at = loop {
                for st in &blocks[b].stmts {
                    match st {
                        Stmt::Set(l, e) => {
                            let v = s.eval(e).1;
                            s.set(*l, v);
                        }
                        Stmt::Store { bytes, addr, value } => {
                            let (a, v) = (s.eval(addr).1 as u64, s.eval(value).1);
                            s.store(a, *bytes, v);
                        }
                        Stmt::Havoc(l) => s.set(*l, self.havoc),
                    }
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
            if insn.mnemonic() == Call {
                let sp = (s.get(Loc::Reg(RSP)) as u64).wrapping_sub(8);
                s.set(Loc::Reg(RSP), sp.into());
                s.store(sp, 8, insn.next_ip().into());
            }
        }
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
        // The language does not say what return address the callee finds.
        s.store(sp, 8, BACK.wrapping_add(1).into());
        let end = self.emu.run(target, BACK.wrapping_add(1), s);
        s.set(Loc::Reg(RSP), u128::from(sp.wrapping_add(8)));
        self.failed = (end != Stop::Back).then_some(end);
        end == Stop::Back
    }
}

/// A state as a caller could make it.
pub fn start(image: &Image, seed: u64) -> State {
    let mut n = seed;
    let mut next = || {
        n = mix(n);
        n
    };
    let mut s = State { fill: mix(seed ^ 99), ..State::default() };
    for seg in &image.segments {
        for a in seg.addr..seg.addr.saturating_add(seg.size.min(1 << 20)) {
            let mut b = [0];
            if image.read(a, &mut b).is_some() {
                s.store(a, 1, b[0].into());
            }
        }
    }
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

/// Runs a function both ways. Tells how it ended, or what is different.
pub fn both(emu: &mut Emulator, l: &Lifted, s: &State, steps: usize) -> Result<Stop, String> {
    emu.steps = steps;
    let mut real = s.clone();
    let end = emu.run(l.function.addr, BACK, &mut real);
    if matches!(end, Stop::Steps | Stop::Cannot) {
        return Ok(end);
    }
    let mut ours = s.clone();
    emu.steps = steps * 2;
    let mut w = Calls { emu, failed: None };
    let got = match interp::run(&l.function, &mut ours, &mut w, steps * 2) {
        interp::End::Ret(BACK) => Stop::Back,
        interp::End::Ret(a) => return Err(format!("returns to {a:#x}")),
        interp::End::Trap(n) => Stop::Trap(n),
        interp::End::Stopped => w.failed.unwrap_or(Stop::Cannot),
        interp::End::Steps => return Err("does not end".into()),
    };
    if got != end {
        return Err(format!("ends with {got:?}, really with {end:?}"));
    }
    if let Stop::Trap(_) = end {
        return Ok(end);
    }
    let locs = (0..16).flat_map(|n| [Loc::Reg(n), Loc::Xmm(n)]).chain(Flag::ALL.map(Loc::Flag));
    for l in locs {
        if ours.get(l) != real.get(l) {
            return Err(format!("{}: {:x}, really {:x}", Expr::Loc(l), ours.get(l), real.get(l)));
        }
    }
    let sp = real.get(Loc::Reg(RSP)) as u64;
    for a in ours.mem.keys().chain(real.mem.keys()) {
        // Return addresses of calls stay below the stack pointer.
        if ours.byte(*a) != real.byte(*a) && !(sp - 0x10_0000..sp).contains(a) {
            return Err(format!("memory at {a:#x}: {:x}, really {:x}", ours.byte(*a), real.byte(*a)));
        }
    }
    Ok(end)
}
