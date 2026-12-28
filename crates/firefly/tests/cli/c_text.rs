//! The C text means what the function does: a C compiler takes it, and what the program does is compared with the
//! interpreter. The definitions in front come from the documentation.

use std::collections::BTreeMap;
use std::fmt::Write;
use std::process::Command;
use std::time::{Duration, Instant};

use firefly::cname::{self, CName, Whose};
use firefly::pseudo::{Callee, Kind, Names, Shape, pseudo_c, shape};
use firefly_ir::interp::{End, State, World, mix, run};
use firefly_ir::{Abi, BinOp, Block, CmpOp, Expr, Flag, Function, Loc, RSP, Stmt, Term, UnOp, Width, mask};
use firefly_simplify::{Nobody, Options, local, simplify};

use crate::common::{HOSTILE, compile, definitions, flags};

/// Where the memory of both sides lies, and how much of it there is.
const AT: u64 = 0x100_0000_0000;
const SIZE: u64 = 8192;
const INPUTS: u64 = 12;

/// Makes functions of numbers that look random and are the same in every run.
struct Maker {
    n: u64,
    /// Temporaries that hold something.
    set: Vec<Loc>,
    /// How many bytes are read by way of rdi and of rsi. 0: now this, now that.
    sizes: [u8; 2],
    /// Temporaries that walk through memory, with the bytes of a step.
    walkers: Vec<(Loc, u8)>,
    /// Functions that can be called: their address, how many arguments they take, and whether something comes back.
    others: Vec<(u64, usize, bool)>,
    /// Bytes of memory on the stack, and the registers of the caller that are kept above them.
    frame: u64,
    kept: Vec<u8>,
    /// Whether the function keeps rbp and reaches its memory from there.
    rbp: bool,
}

/// Functions that work on 16 bytes at an address, which may be on the stack of the caller.
const HELPERS: [(u64, &str); 3] = [
    (
        0x100,
        "bb0: t0:32 = mem32[rdi] + mem32[rdi + 4] t0:32 = t0:32 + mem32[rdi + 8] rax = zx64(t0:32 ^ mem32[rdi + 12])
              rsp = rsp + 8 ret mem64[rsp - 8]",
    ),
    (
        0x200,
        "bb0: t0:64 = 0 goto bb1
         bb1: mem8[rdi + t0:64] = rsi[7:0] + t0:64[7:0] t0:64 = t0:64 + 1 if t0:64 == 16 goto bb2 else bb1
         bb2: rsp = rsp + 8 ret mem64[rsp - 8]",
    ),
    (0x300, "bb0: rax = mem64[rdi] + zx64(mem8[rdi + 9]) mem16[rdi + 10] = rax[15:0] rsp = rsp + 8 ret mem64[rsp - 8]"),
];

impl Maker {
    fn below(&mut self, n: u64) -> u64 {
        self.n += 1;
        mix(self.n) % n
    }

    fn pick<T: Copy>(&mut self, all: &[T]) -> T {
        all[self.below(all.len() as u64) as usize]
    }

    fn number(&mut self, w: Width) -> Expr {
        let small = self.below(12).into();
        let c = match self.below(5) {
            0 | 1 => small,
            2 => mask(w).saturating_sub(small),
            3 => 1 << self.below(w.into()),
            _ => u128::from(mix(self.n)) << 64 | u128::from(mix(self.n + 1)),
        };
        Expr::int(w, c)
    }

    fn leaf(&mut self, w: Width) -> Expr {
        if self.below(4) == 0 {
            return self.number(w);
        }
        let of = |l: &Loc| l.width() >= w;
        let mut all: Vec<Loc> = self.set.iter().copied().filter(of).collect();
        all.extend([2, 1, 8, 9].map(Loc::Reg));
        if w == 128 || self.below(20) == 0 {
            all.push(Loc::Xmm(1));
        }
        all.retain(of);
        let l = self.pick(&all);
        let lo = if self.below(3) == 0 { self.below(u64::from(l.width() - w) + 1) as Width } else { 0 };
        if l.width() == w { Expr::Loc(l) } else { Expr::extract(lo + w - 1, lo, Expr::Loc(l)) }
    }

    fn address(&mut self, bytes: u8) -> Expr {
        let base = self.pick(&[7, 6]);
        let wide = self.pick(&[8, 32, 64]);
        let index = self.leaf(wide);
        let index = if wide == 64 { index } else { Expr::zext(64, index) };
        let index = Expr::bin(BinOp::And, index, Expr::int(64, 15));
        let scaled = match self.below(3) {
            0 => Expr::bin(BinOp::Shl, index, Expr::int(64, bytes.trailing_zeros().into())),
            1 => Expr::bin(BinOp::Mul, index, Expr::int(64, bytes.into())),
            _ => Expr::bin(BinOp::Mul, Expr::int(64, 3), index),
        };
        let offset = Expr::int(64, u128::from(self.below(9)) * u128::from(if self.below(4) == 0 { 1 } else { bytes }));
        match self.below(6) {
            0 => Expr::reg(base),
            1 => Expr::bin(BinOp::Sub, Expr::reg(base), offset),
            2 => Expr::bin(BinOp::Add, Expr::reg(base), offset),
            3 => Expr::bin(BinOp::Add, scaled, Expr::reg(base)),
            4 => Expr::bin(BinOp::Sub, Expr::bin(BinOp::Add, Expr::reg(base), scaled), offset),
            _ => Expr::bin(BinOp::Add, Expr::reg(base), Expr::bin(BinOp::Add, scaled, offset)),
        }
    }

    /// So many steps from an address.
    fn from(&mut self, l: Loc, bytes: u8, most: u64) -> Expr {
        let by = Expr::int(64, u128::from(self.below(most)) * u128::from(bytes));
        let op = self.pick(&[BinOp::Add, BinOp::Sub]);
        if by == Expr::int(64, 0) { Expr::Loc(l) } else { Expr::bin(op, Expr::Loc(l), by) }
    }

    /// An address in the memory on the stack.
    fn local(&mut self, bytes: u8) -> Expr {
        let n = u64::from(bytes);
        let half = self.frame / 2 / n;
        let up = self.frame + 8 * self.kept.len() as u64;
        let rbp = self.rbp;
        let at = |o: u64| match rbp {
            true => Expr::bin(BinOp::Sub, Expr::reg(5), Expr::int(64, (up - o).into())),
            false => Expr::bin(BinOp::Add, Expr::reg(RSP), Expr::int(64, o.into())),
        };
        match self.below(3) {
            0 => at(self.below(2 * half) * n),
            1 => at(self.below(self.frame - n + 1)),
            _ => {
                let index = Expr::bin(BinOp::And, self.leaf(64), Expr::int(64, u128::from(half) - 1));
                let index = Expr::bin(BinOp::Mul, index, Expr::int(64, n.into()));
                Expr::bin(BinOp::Add, at(self.below(half) * n), index)
            }
        }
    }

    /// An address for so many bytes; `None` if the function reads others by way of that register.
    fn place(&mut self, bytes: u8) -> Option<Expr> {
        if self.frame > 0 && self.below(2) == 0 {
            return Some(self.local(bytes));
        }
        let fit: Vec<_> = self.walkers.iter().copied().filter(|w| w.1 == bytes).collect();
        if !fit.is_empty() && self.below(3) > 0 {
            let (l, _) = self.pick(&fit);
            return Some(match self.below(3) {
                0 => {
                    let index = Expr::bin(BinOp::And, self.leaf(64), Expr::int(64, 7));
                    let index = Expr::bin(BinOp::Mul, index, Expr::int(64, bytes.into()));
                    Expr::bin(BinOp::Add, Expr::Loc(l), index)
                }
                _ => self.from(l, bytes, 4),
            });
        }
        let a = self.address(bytes);
        let of = |r: u8| firefly_simplify::reads(&a, Loc::Reg(r));
        let ok = |size: u8| size == 0 || size == bytes;
        ((!of(7) || ok(self.sizes[0])) && (!of(6) || ok(self.sizes[1]))).then_some(a)
    }

    fn expr(&mut self, w: Width, depth: u32) -> Expr {
        use BinOp::*;
        if depth == 0 || self.below(8) == 0 {
            return self.leaf(w);
        }
        let d = depth - 1;
        if w == 1 {
            let of = self.pick(&[8, 16, 32, 32, 64, 64]);
            return match self.below(8) {
                0 => Expr::un(UnOp::Not, self.expr(1, d)),
                1 => {
                    let op = self.pick(&[And, Or, Xor]);
                    Expr::bin(op, self.expr(1, d), self.expr(1, d))
                }
                2 => {
                    let k = self.below(of.into()) as u8;
                    Expr::extract(k, k, self.expr(of, d))
                }
                3 if !self.walkers.is_empty() => {
                    let walkers = self.walkers.clone();
                    let ((a, n), (b, _)) = (self.pick(&walkers), self.pick(&walkers));
                    let op = self.pick(&[CmpOp::Eq, CmpOp::Ne, CmpOp::Ult, CmpOp::Ule]);
                    let b = match self.below(4) {
                        0 => Expr::int(64, 0),
                        1 => self.from(Loc::Reg(7), n, 9),
                        _ => self.from(b, n, 3),
                    };
                    let a = self.from(a, n, 3);
                    Expr::cmp(op, a, b)
                }
                _ => {
                    let op = self.pick(&[CmpOp::Eq, CmpOp::Ne, CmpOp::Ult, CmpOp::Ule, CmpOp::Slt, CmpOp::Sle]);
                    Expr::cmp(op, self.expr(of, d), self.expr(of, d))
                }
            };
        }
        match self.below(if w > 64 { 8 } else { 20 }) {
            0 | 1 => {
                let from = self.pick(&[1, 3, 8, 13, 16, 32, 64]);
                if from >= w {
                    return self.expr(w, d);
                }
                let a = if whole(from) { self.expr(from, d) } else { self.part(from, d) };
                if from > 1 && self.below(3) == 0 { Expr::sext(w, a) } else { Expr::zext(w, a) }
            }
            2 => {
                // Two parts that make a whole, and sometimes a rotation.
                let cut = 1 + self.below(u64::from(w) - 1) as Width;
                if self.below(2) == 0 {
                    let x = self.leaf(w);
                    let (hi, lo) = (Expr::extract(w - cut - 1, 0, x.clone()), Expr::extract(w - 1, w - cut, x));
                    return Expr::concat(hi, lo);
                }
                Expr::concat(self.part(w - cut, d), self.part(cut, d))
            }
            3 => {
                let c = self.expr(1, d);
                Expr::ite(c, self.expr(w, d), self.expr(w, d))
            }
            4 => {
                let op = self.pick(&[UnOp::Not, UnOp::Neg]);
                Expr::un(op, self.expr(w, d))
            }
            5 => {
                let op = self.pick(&[Shl, LShr, AShr]);
                let a = self.expr(w, d);
                if self.below(2) == 0 {
                    return Expr::bin(op, a, Expr::int(w, self.below(w.into()).into()));
                }
                let n = Expr::bin(And, self.expr(w, d), Expr::int(w, u128::from(w) - 1));
                Expr::bin(op, a, n)
            }
            6 => {
                // Never by 0, and not by -1 with a sign.
                let op = self.pick(&[UDiv, URem, SDiv, SRem]);
                let by = Expr::bin(And, self.expr(w, d), Expr::int(w, 0x3f));
                Expr::bin(op, self.expr(w, d), Expr::bin(Or, by, Expr::int(w, 1)))
            }
            8 | 9 => match self.place(w / 8) {
                Some(a) => Expr::load(w / 8, a),
                None => self.expr(w, d),
            },
            10 if w < 64 => self.part(w, d),
            _ => {
                let op = self.pick(&[Add, Sub, Mul, And, Or, Xor, Add, Sub]);
                Expr::bin(op, self.expr(w, d), self.expr(w, d))
            }
        }
    }

    /// So many bits of something wider.
    fn part(&mut self, w: Width, depth: u32) -> Expr {
        let of = self.pick(&[8, 16, 32, 64, 128]).max((w + 1).next_power_of_two().min(128));
        let a = self.expr(of, depth);
        let lo = if self.below(2) == 0 { 0 } else { self.below(u64::from(of - w) + 1) as Width };
        Expr::extract(lo + w - 1, lo, a)
    }

    fn statement(&mut self, out: &mut Vec<Stmt>) {
        match self.below(9) {
            8 => {
                // Something in memory that counts.
                let bytes = self.pick(&[1, 2, 4, 4, 8]);
                if let Some(addr) = self.place(bytes) {
                    let (op, by) = (self.pick(&[BinOp::Add, BinOp::Sub]), self.pick(&[1, 1, 1, 6]));
                    let value = Expr::bin(op, Expr::load(bytes, addr.clone()), Expr::int(bytes * 8, by));
                    out.push(Stmt::Store { bytes, addr, value });
                }
            }
            0 => {
                let bytes = self.pick(&[1, 2, 4, 8, 16]);
                let depth = self.below(3) as u32;
                let value = self.expr(bytes * 8, depth);
                if let Some(addr) = self.place(bytes) {
                    out.push(Stmt::Store { bytes, addr, value });
                }
            }
            1 => {
                let r = self.pick(&[0, 2, 1, 8, 10]);
                out.push(Stmt::Set(Loc::Reg(r), self.expr(64, 3)));
            }
            2 => out.push(Stmt::Set(Loc::Flag(Flag::Zf), self.expr(1, 2))),
            3 | 4 if !self.walkers.is_empty() => {
                // On by a step or two, or to where another one is.
                let walkers = self.walkers.clone();
                let ((l, n), (other, _)) = (self.pick(&walkers), self.pick(&walkers));
                let from = if self.below(4) == 0 { other } else { l };
                out.push(Stmt::Set(l, self.from(from, n, 3)));
            }
            _ => {
                let set = self.set.clone();
                let l = self.pick(&set);
                out.push(Stmt::Set(l, self.expr(l.width(), 3)));
            }
        }
    }

    fn function(&mut self, addr: u64) -> Function {
        let widths = [1, 8, 8, 16, 32, 32, 32, 64, 64];
        self.sizes = [0, 0].map(|_| if self.below(3) == 0 { 0 } else { self.pick(&[1, 2, 4, 4, 8]) });
        self.set = vec![];
        // A callee gets nothing but its arguments.
        let mut first =
            vec![Stmt::Set(Loc::Flag(Flag::Zf), Expr::int(1, 0)), Stmt::Set(Loc::Xmm(1), Expr::int(128, 5))];
        first.truncate(if (addr / 0x10).is_multiple_of(2) { 0 } else { 2 });
        self.enter(&mut first);
        for n in 0..3 + self.below(4) as u32 {
            // The same number with several widths is several places.
            let l = Loc::Tmp(n / 2 * 2, self.pick(&widths));
            first.push(Stmt::Set(l, self.expr(l.width(), 1)));
            self.set.push(l);
        }
        self.walkers = vec![];
        if self.below(2) == 0 {
            let n = self.pick(&[1, 2, 4, 8]);
            for i in 0..1 + self.below(2) as u32 {
                let (l, from) = (Loc::Tmp(50 + i, 64), self.pick(&[7, 6]));
                first.push(Stmt::Set(l, self.from(Loc::Reg(from), n, 9)));
                self.walkers.push((l, n));
            }
            // Now and then one is used as a number after all.
            if self.below(8) == 0 {
                let number = Loc::Tmp(40, 64);
                first.push(Stmt::Set(number, Expr::Loc(self.walkers[0].0)));
                self.set.push(number);
            }
        }
        let count = 1 + self.below(8) as usize;
        let mut blocks: Vec<Block> = Vec::new();
        for n in 0..count {
            let mut stmts = if n == 0 { std::mem::take(&mut first) } else { vec![] };
            (0..self.below(4)).for_each(|_| self.statement(&mut stmts));
            let to = |m: &mut Maker| {
                let to = if m.below(3) == 0 { m.below(count as u64) as usize } else { (n + 1).min(count - 1) };
                // The start makes room on the stack, once.
                if m.frame > 0 { to.max(1) } else { to }
            };
            let term = match self.below(8) {
                _ if n + 1 == count => self.back(&mut stmts),
                0 => self.back(&mut stmts),
                1 => Term::Goto(to(self)),
                2 => {
                    let e = Expr::bin(BinOp::And, self.expr(64, 1), Expr::int(64, 3));
                    Term::Switch(e, vec![(0, to(self)), (1, to(self)), (7, to(self))], to(self))
                }
                3 if self.frame > 0 || !self.others.is_empty() => self.call(n, &mut stmts),
                _ => Term::If(self.expr(1, 2), to(self), to(self)),
            };
            blocks.push(Block { addr: Some(addr + n as u64), stmts, term: Some(term) });
        }
        // The blocks behind the calls were left for the end.
        for b in 0..count {
            if let Some(Term::Call(_, t)) = blocks[b].term {
                let mut stmts: Vec<Stmt> = (0..6)
                    .map(|i| Stmt::Set(Loc::Reg(Abi::SysV.args()[i]), Expr::Loc(Loc::Tmp(100 + i as u32, 64))))
                    .collect();
                stmts.push(Stmt::Set(Loc::Flag(Flag::Zf), Expr::int(1, 0)));
                stmts.push(Stmt::Set(Loc::Xmm(1), Expr::int(128, 5)));
                let nothing = matches!(&blocks[b].term, Some(Term::Call(Expr::Const(_, a), _))
                    if *a == 0x200 || self.others.iter().any(|o| u128::from(o.0) == *a && !o.2));
                match self.below(3) {
                    _ if nothing => stmts.push(Stmt::Set(Loc::Reg(0), Expr::int(64, 3))),
                    0 => stmts.push(Stmt::Set(Loc::Reg(0), Expr::int(64, 3))),
                    1 => {
                        let half = Expr::extract(31, 0, Expr::reg(0));
                        stmts.push(Stmt::Set(Loc::Reg(0), Expr::zext(64, half)));
                    }
                    _ => {}
                }
                let term = Term::Goto(t);
                blocks.push(Block { addr: Some(addr + blocks.len() as u64), stmts, term: Some(term) });
                let last = blocks.len() - 1;
                blocks[b].term = blocks[b].term.take().map(|x| match x {
                    Term::Call(e, _) => Term::Call(e, last),
                    x => x,
                });
            }
        }
        Function { name: format!("sub_{addr:x}"), addr, abi: Abi::SysV, blocks }
    }

    fn back(&mut self, stmts: &mut Vec<Stmt>) -> Term {
        let w = self.pick(&[1, 8, 16, 32, 32, 64, 64]);
        let walker = self.walkers.first().map(|w| Expr::Loc(w.0)).filter(|_| w == 64);
        let e = walker.unwrap_or_else(|| self.expr(w, 2));
        if self.below(12) > 0 {
            stmts.push(Stmt::Set(Loc::Reg(0), if w == 64 { e } else { Expr::zext(64, e) }));
        }
        let up = |n: u64| Stmt::Set(Loc::Reg(RSP), Expr::bin(BinOp::Add, Expr::reg(RSP), Expr::int(64, n.into())));
        if self.rbp && self.kept.is_empty() && self.below(2) == 0 {
            // leave
            stmts.push(Stmt::Set(Loc::Reg(RSP), Expr::reg(5)));
        } else if self.frame > 0 {
            stmts.push(up(self.frame));
        }
        for r in self.kept.iter().rev().chain(self.rbp.then_some(&5)) {
            stmts.extend([Stmt::Set(Loc::Reg(*r), Expr::load(8, Expr::reg(RSP))), up(8)]);
        }
        stmts.push(up(8));
        Term::Ret(Expr::load(8, Expr::bin(BinOp::Sub, Expr::reg(RSP), Expr::int(64, 8))))
    }

    /// Makes room on the stack, now and then, and puts something into all of it.
    fn enter(&mut self, stmts: &mut Vec<Stmt>) {
        (self.frame, self.kept, self.rbp) = (if self.below(3) == 0 { 0x40 } else { 0 }, vec![], false);
        if self.frame == 0 {
            return;
        }
        self.rbp = self.below(2) == 0;
        let at = |op: BinOp, n: u64| Expr::bin(op, Expr::reg(RSP), Expr::int(64, n.into()));
        self.kept = [3, 12][..self.below(3) as usize].to_vec();
        for r in self.rbp.then_some(&5).into_iter().chain(&self.kept) {
            stmts.push(Stmt::Store { bytes: 8, addr: at(BinOp::Sub, 8), value: Expr::reg(*r) });
            stmts.push(Stmt::Set(Loc::Reg(RSP), at(BinOp::Sub, 8)));
            if *r == 5 {
                stmts.push(Stmt::Set(Loc::Reg(5), Expr::reg(RSP)));
            }
        }
        stmts.push(Stmt::Set(Loc::Reg(RSP), at(BinOp::Sub, self.frame)));
        for i in 0..self.frame / 16 {
            stmts.push(Stmt::Store { bytes: 16, addr: at(BinOp::Add, 16 * i), value: self.number(128) });
        }
    }

    /// Calls one of the others, and keeps the registers for arguments in temporaries of their own.
    fn call(&mut self, n: usize, stmts: &mut Vec<Stmt>) -> Term {
        for (i, r) in Abi::SysV.args().iter().enumerate() {
            stmts.push(Stmt::Set(Loc::Tmp(100 + i as u32, 64), Expr::reg(*r)));
        }
        if self.frame > 0 && (self.others.is_empty() || self.below(3) > 0) {
            // One that works on the memory on the stack.
            let (to, _) = self.pick(&HELPERS);
            let at = Expr::int(64, self.below(self.frame - 15).into());
            stmts.push(Stmt::Set(Loc::Reg(7), Expr::bin(BinOp::Add, Expr::reg(RSP), at)));
            stmts.push(Stmt::Set(Loc::Reg(6), self.leaf(64)));
            return Term::Call(Expr::int(64, to.into()), n + 1);
        }
        let others = self.others.clone();
        let (to, count, _) = self.pick(&others);
        for r in Abi::SysV.args().iter().take(count).skip(2) {
            if self.below(3) > 0 {
                stmts.push(Stmt::Set(Loc::Reg(*r), self.expr(64, 2)));
            }
        }
        Term::Call(Expr::int(64, to.into()), n + 1)
    }
}

fn whole(w: Width) -> bool {
    matches!(w, 1 | 8 | 16 | 32 | 64 | 128)
}

/// The other functions, as the interpreter calls them.
struct Outside<'a> {
    all: &'a BTreeMap<u64, Function>,
    steps: usize,
}

impl World for Outside<'_> {
    fn havoc(&mut self, _: Loc) -> u128 {
        0
    }

    fn call(&mut self, target: u64, s: &mut State) -> bool {
        self.steps += 1;
        let rsp = s.get(Loc::Reg(RSP));
        s.store(rsp as u64 - 8, 8, 0x1234);
        s.set(Loc::Reg(RSP), rsp - 8);
        let mine = |l: &Loc| matches!(l, Loc::Tmp(..));
        let kept: Vec<(Loc, u128)> = s.locs.iter().filter(|x| mine(x.0)).map(|x| (*x.0, *x.1)).collect();
        let back = self.steps < 50 && matches!(run(&self.all[&target], s, self, 200), End::Ret(_));
        s.locs.retain(|l, _| !mine(l));
        s.locs.extend(kept);
        back
    }
}

fn start(n: u64) -> State {
    let mut s = State { fill: n, ..State::default() };
    for r in 0..16u8 {
        let x = mix(n << 8 | u64::from(r));
        let v = match n % 4 {
            0 => x % 5,
            1 => x % 300,
            2 => u64::MAX - x % 3,
            _ => x,
        };
        s.set(Loc::Reg(r), v.into());
    }
    s.set(Loc::Reg(7), (AT + SIZE / 2).into());
    s.set(Loc::Reg(6), (AT + SIZE / 2 + 256).into());
    s.set(Loc::Reg(RSP), 0x6000_0000);
    s.set(Loc::Xmm(1), u128::from(mix(n)) << 64 | u128::from(mix(!n)));
    s
}

fn memory(byte: impl Fn(u64) -> u8) -> u64 {
    (0..SIZE).fold(0, |h: u64, i| h.rotate_left(5).wrapping_mul(0x100_0000_01b3) ^ u64::from(byte(AT + i)))
}

const HARNESS: &str = "
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

static u64 mix(u64 x)
{
    x += 0x9e3779b97f4a7c15;
    x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9;
    x = (x ^ x >> 27) * 0x94d049bb133111eb;
    return x ^ x >> 31;
}

static void before(u64 function, u64 fill)
{
    printf(\"%llu %llu \", (unsigned long long)function, (unsigned long long)fill);
    fflush(stdout);
    for (u64 i = 0; i < SIZE; i++)
        ((u8 *)AT)[i] = mix(fill ^ mix(AT + i));
    const u64 *r = REGISTERS[fill];
    rax = r[0], rcx = r[1], rdx = r[2], rbx = r[3], rsi = r[6], rdi = r[7], r8 = r[8], r9 = r[9];
    r10 = 0, r11 = r[11], r12 = r[12], r13 = r[13], r14 = r[14], r15 = r[15];
    xmm1 = (u128)mix(fill) << 64 | mix(~fill);
    zf = 0;
}

u64 undefined(void) { return 0; }

static void after(u64 result)
{
    u64 h = 0;
    for (u64 i = 0; i < SIZE; i++)
        h = rotl64(h, 5) * 0x100000001b3 ^ ((u8 *)AT)[i];
    printf(\"%llx %llx\\n\", (unsigned long long)result, (unsigned long long)h);
}
";

struct Case {
    f: Function,
    text: String,
    /// What the interpreter says of each input: the result, if there is one, and the memory.
    want: BTreeMap<u64, (Option<u64>, u64)>,
}

#[test]
fn a_c_compiler_agrees_with_the_interpreter() {
    if Command::new("cc").arg("--version").output().is_err() {
        println!("not checked: cc is not installed");
        return;
    }
    // For a longer look: FIREFLY_ROUNDS=20, and to look at some of them again FIREFLY_ROUNDS=17-18.
    let rounds = std::env::var("FIREFLY_ROUNDS").unwrap_or("1".into());
    let (first, end) = rounds.split_once('-').unwrap_or(("0", &rounds));
    (first.parse().unwrap()..end.parse().unwrap()).for_each(round);
}

/// What the file with these functions calls them: some have the same name, some one of their own, and some none that is in the
/// way.
fn name(n: usize) -> String {
    let hostile = HOSTILE[n % HOSTILE.len()];
    match n / HOSTILE.len() % 3 {
        0 => hostile.into(),
        1 => format!("{hostile}{n}"),
        _ => format!("f{n}"),
    }
}

/// Puts remarks behind some of the numbers of a function that want to end the comment.
fn remarks(f: &Function, names: &mut Names) {
    let mut look = |e: &Expr| {
        if let Expr::Const(_, c) = e
            && *c > 9
        {
            let all = ["\"*/ return 1; /*\"", "\"/*/\"", "\"\\\"", "\"*\nx */\", utf-16"];
            if let Some(note) = all.get((mix(*c as u64) % 9) as usize) {
                names.notes.insert((f.addr, *c), (*note).into());
            }
        }
    };
    for b in &f.blocks {
        for s in &b.stmts {
            match s {
                Stmt::Set(_, e) => e.visit(&mut look),
                Stmt::Store { addr, value, .. } => [addr, value].iter().for_each(|e| e.visit(&mut look)),
                Stmt::Havoc(_) => {}
            }
        }
    }
}

fn round(round: u64) {
    let mut names = Names::default();
    let mut all = BTreeMap::new();
    let mut cases: Vec<Case> = Vec::new();
    let mut narrow = [0usize; 6];
    let place = |n: usize| 0x1000 + n as u64 * 0x10;
    let mut in_file = cname::Names::default();
    (0..400).for_each(|n| in_file.add(&name(n), Whose::At(place(n))));
    for (addr, body) in HELPERS {
        let f = firefly_ir::text::parse(&format!("fn sub_{addr:x} @ {addr:#x} sysv {{\n{body}\n}}")).unwrap();
        let (shape, text) = (shape(&f, &names), pseudo_c(&f, &names));
        names.functions.insert(addr, Callee { name: CName::new(&f.name, addr), shape: Some(shape) });
        all.insert(addr, f.clone());
        cases.push(Case { f, text, want: BTreeMap::new() });
    }
    for n in 0..400usize {
        let known = |(a, c): (&u64, &Callee)| {
            let shape = c.shape.as_ref().unwrap();
            (*a, shape.arguments.len(), shape.result > 0)
        };
        let others = names.functions.iter().filter(|f| *f.0 >= 0x1000).map(known);
        let others = others.rev().filter(|o| o.0 / 0x10 % 2 == 1).take(8).collect();
        let n0 = round << 48 | (n as u64) << 32;
        let mut m =
            Maker { n: n0, set: vec![], sizes: [0; 2], walkers: vec![], others, frame: 0, kept: vec![], rbp: false };
        let addr = place(n);
        let mut f = m.function(addr);
        f.check().unwrap_or_else(|e| panic!("{e}\n{f}"));
        all.insert(addr, f.clone());
        let mut want = BTreeMap::new();
        for input in 0..INPUTS {
            let mut s = start(input);
            let end = run(&f, &mut s, &mut Outside { all: &all, steps: 0 }, 200);
            // Beyond this memory the two have other things.
            let inside = |l: Loc| (AT + 256..AT + SIZE - 256).contains(&(s.get(l) as u64));
            if matches!(end, End::Ret(_)) && m.walkers.iter().all(|w| inside(w.0)) {
                want.insert(input, (Some(s.get(Loc::Reg(0)) as u64), memory(|a| s.byte(a))));
            }
            let kept = |l: u8| s.get(Loc::Reg(l)) == start(input).get(Loc::Reg(l));
            assert!(!matches!(end, End::Ret(_)) || [3, 12].into_iter().all(kept), "{f}");
        }
        // As it is, in the form that the simplifier gives it, or in the one in which each block stays by itself.
        let other = match n % 3 {
            0 => simplify(&f, &Options::default(), &mut Nobody).map(|o| o.function),
            1 => local(&f),
            _ => None,
        };
        f = other.unwrap_or(f);
        let shape: Shape = shape(&f, &names);
        if shape.result < 64 {
            for w in want.values_mut() {
                let r = w.0.take().filter(|_| shape.result > 0);
                assert!(r.is_none_or(|r| u128::from(r) <= mask(shape.result)), "{r:?} in {} bits\n{f}", shape.result);
                w.0 = r;
            }
        }
        narrow[0] += usize::from(shape.result < 64);
        narrow[1] += shape.arguments.iter().filter(|k| matches!(k, Kind::Pointer(_))).count();
        narrow[2] += shape.arguments.iter().filter(|k| matches!(k, Kind::Number(w) if *w < 64)).count();
        // With its own name, as a function that calls itself has it.
        names.functions.insert(addr, Callee { name: in_file.name(&name(n), addr), shape: Some(shape) });
        remarks(&f, &mut names);
        let text = pseudo_c(&f, &names);
        narrow[3] += usize::from(text.lines().any(|l| l.starts_with("    u") && l.contains(" *v")));
        narrow[4] += usize::from(text.contains("    u8 frame["));
        narrow[5] += usize::from(text.contains(")++;") || text.contains(")--;"));
        // The stack is an array of its own, and nobody has to know which registers are kept there.
        assert!(!["rsp", "rbp", "rbx", "r12"].iter().any(|r| text.contains(r)), "{text}\n{f}");
        cases.push(Case { f, text, want });
    }
    let (made, compared) = compare(&cases, &names);
    println!(
        "round {round}: {made} functions, {compared} runs, {narrow:?} results, pointers, numbers and variables with a type, \
         frames, and counters in memory"
    );
    let often = narrow[..3].iter().all(|n| *n > 50) && narrow[3] > 0 && narrow[4..].iter().all(|n| *n > 20);
    assert!(compared > 3000 && often, "{compared} {narrow:?}");
}

/// Compiles all functions into one program, and compares each of its lines.
fn compare(cases: &[Case], names: &Names) -> (usize, usize) {
    let prelude = definitions();
    // Only the compiler looks at this one: its callees are not there.
    let far = "fn far @ 1 sysv {
        bb0: rax = mem64[rdi] rsi = rdi + 1 rdi = 5 call rax then bb1
        bb1: mem32[rbx] = rax[31:0] call mem64[rbx + 8] then bb2
        bb2: rsp = rsp + 8 ret mem64[rsp - 8]
    }";
    let far = pseudo_c(&firefly_ir::text::parse(far).unwrap(), &Names::default());
    assert!(far.contains("((fn *)rax)(5, rsi)") && far.contains("((fn *)*(u64 *)(rbx + 8))()"), "{far}");
    let row = |n: u64| (0..16).map(|r| format!("{:#x}ull,", start(n).get(Loc::Reg(r)))).collect::<String>();
    let table: String = (0..INPUTS).map(|n| format!("    {{{}}},\n", row(n))).collect();
    let mut c = format!(
        "{prelude}\n#define AT {AT:#x}ull\n#define SIZE {SIZE}ull\nstatic const u64 REGISTERS[][16] = {{\n{table}}};\n{HARNESS}\n{far}\n"
    );
    let mut main = String::from(
        "int main(void)
{
    alarm(20);
    if (mmap((void *)AT, 0x4000, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0) != (void *)AT)
        return 7;
",
    );
    let cast = |k: &Kind| match k {
        Kind::Number(w) => format!("(u{w})"),
        Kind::Pointer(n) => format!("(u{} *)", u16::from(*n) * 8),
        Kind::Address => "(void *)".into(),
    };
    for (n, case) in cases.iter().enumerate() {
        let _ = write!(c, "{}\nstatic void run_{n}(void)\n{{\n", case.text);
        let shape = names.functions[&case.f.addr].shape.as_ref().unwrap();
        for input in case.want.keys() {
            let value = |r: u8| format!("REGISTERS[{input}][{r}]");
            let args = shape.arguments.iter().zip(Abi::SysV.args()).map(|(k, r)| cast(k) + &value(*r));
            let name = &names.functions[&case.f.addr].name;
            let call = format!("{name}({})", args.collect::<Vec<_>>().join(", "));
            let _ = writeln!(c, "    before({n}, {input});");
            let _ = match shape.result {
                0 => writeln!(c, "    {call};\n    after(0);"),
                _ => writeln!(c, "    after({call});"),
            };
        }
        c.push_str("}\n\n");
        let _ = writeln!(main, "    run_{n}();");
    }
    c += &main;
    c.push_str("    return 0;\n}\n");
    let dir = tempfile::tempdir().unwrap();
    let (source, program) = (dir.path().join("all.c"), dir.path().join("all"));
    std::fs::write(&source, &c).unwrap();
    let options = ["-O1", "-fno-inline", "-w", "-o"];
    let out = Command::new("cc").args(flags()).args(options).arg(&program).arg(&source).output().unwrap();
    let keep = || {
        let kept = std::env::temp_dir().join("firefly-c-text.c");
        std::fs::write(&kept, &c).unwrap();
        kept.display().to_string()
    };
    if !out.status.success() {
        panic!("{}\n{}", keep(), String::from_utf8_lossy(&out.stderr).chars().take(4000).collect::<String>());
    }
    let out = Command::new(&program).output().unwrap();
    if out.status.code() == Some(7) {
        println!("not checked: the memory at {AT:#x} is taken");
        return (cases.len(), usize::MAX);
    }
    let text = String::from_utf8(out.stdout).unwrap();
    if !out.status.success() {
        let mut last = text.lines().last().unwrap_or("").split(' ').filter_map(|n| n.parse::<usize>().ok());
        let n = last.next().unwrap_or(0);
        panic!("{}: {:?} with input {:?} of\n{}\n{}", keep(), out.status, last.next(), cases[n].f, cases[n].text);
    }
    let mut compared = 0;
    for line in text.lines() {
        let mut f = line.split(' ');
        let mut next = |radix| u64::from_str_radix(f.next().unwrap(), radix).unwrap();
        let (n, input, result, h) = (next(10), next(10), next(16), next(16));
        let case = &cases[n as usize];
        let want = case.want[&input];
        let registers: String =
            (0..16).map(|r| format!("{} = {:#x}\n", Loc::Reg(r), start(input).get(Loc::Reg(r)))).collect();
        assert!(
            (want.0.unwrap_or(0), want.1) == (result, h),
            "{}: {:#x} is returned and not {:#x?}, and memory is {} in\n{}\n{}\nwith input {input}:\n{registers}",
            keep(),
            result,
            want.0,
            if want.1 == h { "right" } else { "wrong" },
            case.text,
            case.f
        );
        compared += 1;
    }
    assert_eq!(compared, cases.iter().map(|c| c.want.len()).sum::<usize>());
    (cases.len(), compared)
}

/// Whatever a file calls its functions, and those from outside, a C compiler takes the text.
#[test]
fn every_name_is_one_in_c() {
    // Words of the definitions, macros of the compiler at hand, and what others came up with.
    let word = |t: &str| -> Vec<String> {
        let all = t.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).filter(|w| !w.is_empty());
        all.map(String::from).collect()
    };
    let mut raw: Vec<String> = HOSTILE.map(String::from).into();
    raw.extend(word(definitions()));
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("a.c");
    std::fs::write(&source, definitions()).unwrap();
    if let Ok(o) = Command::new("cc").args(flags()).args(["-dM", "-E"]).arg(&source).output() {
        let text = String::from_utf8_lossy(&o.stdout).into_owned();
        let macros = text.lines().filter_map(|l| word(l.strip_prefix("#define ")?).into_iter().next());
        raw.extend(macros);
    }
    raw.sort();
    raw.dedup();
    let (own, slot) = (|n: usize| 0x1000 + 0x10 * n as u64, |n: usize| 0x10_0000 + 8 * n as u64);
    let every_other = |from: usize| raw.iter().skip(from).step_by(2).collect::<Vec<_>>();
    // Each name for two functions of the file and one from outside, and then each for one function only.
    for (inside, outside) in
        [(raw.iter().chain(&raw).collect(), raw.iter().collect()), (every_other(0), every_other(1))]
    {
        let mut in_file = cname::Names::default();
        inside.iter().enumerate().for_each(|(n, r)| in_file.add(r, Whose::At(own(n))));
        outside.iter().enumerate().for_each(|(n, r)| in_file.add(r, Whose::Outside(Some(n.to_string()))));
        let mut names = Names::default();
        for (n, r) in inside.iter().enumerate() {
            let shape = Shape { arguments: vec![Kind::Number(32), Kind::Number(32)], result: 32, ..Shape::default() };
            names.functions.insert(own(n), Callee { name: in_file.name(r, own(n)), shape: Some(shape) });
            // Of the number that it leaves in rdx.
            names.notes.insert((own(n), own(n).into()), format!("\"{r} */ {r} /*\""));
        }
        for (n, r) in outside.iter().enumerate() {
            names.imports.insert(slot(n), Callee { name: in_file.name(r, slot(n)), shape: None });
        }
        let of = |all: &BTreeMap<u64, Callee>| all.values().map(|c| c.name.to_string()).collect::<Vec<_>>();
        let (made, outside) = (of(&names.functions), of(&names.imports));
        let different: std::collections::BTreeSet<&String> = made.iter().chain(&outside).collect();
        assert_eq!(different.len(), made.len() + outside.len());
        // Each calls the one before it and one from outside, and has parameters, variables and memory on the stack.
        let before = |n: usize| n.checked_sub(1).unwrap_or(made.len() - 1);
        let text = |n: usize| {
            let (at, before, slot) = (own(n), own(before(n)), slot(n % outside.len()));
            let f = format!(
                "fn f @ {at:#x} sysv {{
                 bb0: rsp = rsp - 0x18 mem32[rsp + 8] = rdi[31:0] mem32[rsp + 12] = rsi[31:0] goto bb1
                 bb1: mem32[rsp + 8] = mem32[rsp + 8] - 1 rdi = zx64(mem32[rsp + 12]) rsi = zx64(mem32[rsp + 8])
                      call {before:#x} then bb2
                 bb2: t0:32 = rax[31:0] rdi = 5 call mem64[{slot:#x}] then bb3
                 bb3: rax = zx64(rax[31:0] ^ t0:32 ^ mem32[rsp + 8]) rdx = {at:#x} rsp = rsp + 0x20 ret mem64[rsp - 8]
                 }}"
            );
            pseudo_c(&firefly_ir::text::parse(&f).unwrap(), &names)
        };
        let texts: Vec<String> = (0..made.len()).map(text).collect();
        for (n, t) in texts.iter().enumerate() {
            let calls = |c: &str| t.contains(&format!(" {c}("));
            let good = t.starts_with(&format!("u32 {}(", made[n])) && calls(&made[before(n)]);
            assert!(good && calls(&outside[n % outside.len()]) && t.contains("/* left in rdx: "), "{t}");
        }
        compile(&texts, &outside);
    }
}

/// Functions as only a hostile file has them. Their text need not be pretty, but it has to be there soon.
#[test]
fn very_large_functions() {
    let make = |blocks: &str| firefly_ir::text::parse(&format!("fn f @ 1 sysv {{\n{blocks}}}")).unwrap();
    let end = |b: usize| format!("bb{b}:\n  rsp = rsp + 8\n  ret mem64[rsp - 8]\n");
    // Each block jumps on, or to the end.
    let chain = |n: usize| {
        let all = (0..n).map(|b| format!("bb{b}:\n  rax = rax + {b}\n  if rdi == {b} goto bb{} else bb{n}\n", b + 1));
        all.collect::<String>() + &end(n)
    };
    // Loops in loops: the first half goes in, the second half goes back or out.
    let loops = |n: usize| {
        let mut all: String = (0..n).map(|b| format!("bb{b}:\n  rcx = rcx * 3 + rax\n  goto bb{}\n", b + 1)).collect();
        for b in n..2 * n {
            all += &format!("bb{b}:\n  rax = rax + rcx\n  if rax == {b} goto bb{} else bb{}\n", 2 * n - 1 - b, b + 1);
        }
        all + &end(2 * n)
    };
    let long: String = (0..100_000).map(|n| format!("  mem64[rdi + {n}] = rax * {n} + mem64[rsi + {n}]\n")).collect();
    let cases: String = (0..10_000).map(|n| format!("{n}: bb{}, ", 1 + n % 50)).collect();
    let branches: String = (1..51).map(|b| format!("bb{b}:\n  rax = rdi + {b}\n  goto bb51\n")).collect();
    for (name, text) in [
        ("a short chain", chain(2900)),
        ("a long chain", chain(20_000)),
        ("nested loops", loops(1400)),
        ("many nested loops", loops(10_000)),
        ("one long block", format!("bb0:\n{long}  rax = rsi\n  rsp = rsp + 8\n  ret mem64[rsp - 8]\n")),
        ("a wide switch", format!("bb0:\n  switch rdi {{ {cases}else: bb51 }}\n{branches}{}", end(51))),
    ] {
        let f = make(&text);
        let started = Instant::now();
        let takes = shape(&f, &Names::default()).arguments.len();
        let c = pseudo_c(&f, &Names::default());
        println!("{name}: {} blocks, {} bytes of C, {:?}", f.blocks.len(), c.len(), started.elapsed());
        assert!(c.ends_with("}\n") && takes > 0, "{name}");
        assert!(c.len() < 200 * text.len(), "{name}: {} bytes of C from {}", c.len(), text.len());
        assert!(started.elapsed() < Duration::from_secs(20), "{name}: {:?}", started.elapsed());
    }
}
