//! Random functions without loops, for tests of the encoding.

use firefly_ir::interp::mix;
use firefly_ir::{Abi, BinOp, Block, CmpOp, Expr, Flag, Function, Loc, Stmt, Term, UnOp, Width, mask};

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(1);
        mix(self.0)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    pub fn one<X: Copy>(&mut self, of: &[X]) -> X {
        of[self.below(of.len())]
    }

    fn width(&mut self) -> Width {
        match self.below(3) {
            0 => 1 + self.below(128) as u8,
            _ => self.one(&[1, 8, 16, 32, 64, 128]),
        }
    }

    pub fn number(&mut self, w: Width) -> u128 {
        let v = u128::from(self.next()) << 64 | u128::from(self.next());
        mask(w)
            & match self.below(6) {
                0 => v % 5,
                1 => u128::MAX - v % 3,
                2 => 1 << self.below(w.into()),
                3 => (1 << self.below(w.into())) - 1,
                4 => u128::from(w) + v % 3,
                _ => v,
            }
    }

    pub fn loc(&mut self, w: Width) -> Loc {
        match w {
            // Not rsp: what is computed from it makes addresses.
            64 if self.below(4) > 0 => Loc::Reg(self.one(&[0, 1, 2, 3, 6, 7])),
            1 if self.below(4) > 0 => Loc::Flag(self.one(&Flag::ALL)),
            128 if self.below(4) > 0 => Loc::Xmm(self.below(3) as u8),
            _ => Loc::Tmp(self.below(3) as u32, w),
        }
    }

    pub fn address(&mut self) -> Expr {
        let small = Expr::int(64, self.below(12) as u128);
        match self.below(4) {
            0 => Expr::bin(BinOp::Sub, Expr::reg(4), Expr::int(64, 1 + self.below(24) as u128)),
            1 => Expr::bin(BinOp::Add, Expr::reg(4), small),
            _ => Expr::bin(BinOp::Add, Expr::reg(self.one(&[6, 7])), small),
        }
    }

    /// `memory`: whether it may load.
    pub fn expr(&mut self, w: Width, deep: u8, memory: bool) -> Expr {
        if deep == 0 {
            return if self.below(3) > 0 { Expr::Loc(self.loc(w)) } else { Expr::Const(w, self.number(w)) };
        }
        let d = deep - 1;
        let any = self.width();
        match self.below(13) {
            // A division of extended values, as processors make it.
            12 if any < w => {
                use BinOp::*;
                let op = self.one(&[UDiv, URem, SDiv, SRem]);
                let mut side = || {
                    let a = if self.below(4) == 0 {
                        Expr::Const(any, self.number(any))
                    } else {
                        self.expr(any, d.min(1), memory)
                    };
                    if self.below(2) == 0 { Expr::zext(w, a) } else { Expr::sext(w, a) }
                };
                let e = Expr::bin(op, side(), side());
                let low = Expr::extract(any - 1, 0, e.clone());
                if w > 1 && self.below(3) == 0 { Expr::zext(w, low) } else { e }
            }
            0 => Expr::Const(w, self.number(w)),
            1 => Expr::un(self.one(&[UnOp::Not, UnOp::Neg]), self.expr(w, d, memory)),
            2 if w == 1 => {
                let op = self.one(&[CmpOp::Eq, CmpOp::Ne, CmpOp::Ult, CmpOp::Ule, CmpOp::Slt, CmpOp::Sle]);
                Expr::cmp(op, self.expr(any, d, memory), self.expr(any, d, memory))
            }
            3 => Expr::ite(self.expr(1, d, memory), self.expr(w, d, memory), self.expr(w, d, memory)),
            4 if any <= w => Expr::zext(w, self.expr(any, d, memory)),
            5 if any <= w => Expr::sext(w, self.expr(any, d, memory)),
            6 | 7 if any >= w => {
                let lo = self.below(usize::from(any - w) + 1) as u8;
                Expr::extract(lo + w - 1, lo, self.expr(any, d, memory))
            }
            8 if any < w => Expr::concat(self.expr(any, d, memory), self.expr(w - any, d, memory)),
            9 if memory && matches!(w, 8 | 16 | 32 | 64 | 128) => Expr::load(w / 8, self.address()),
            _ => {
                use BinOp::*;
                let op = self.one(&[Add, Sub, Mul, UDiv, URem, SDiv, SRem, And, Or, Xor, Shl, LShr, AShr]);
                let a = self.expr(w, d, memory);
                // Operands that share something meet more of the simplifications.
                let b = match self.below(6) {
                    0 => a.clone(),
                    1 => Expr::bin(self.one(&[Add, Sub, And, Or, Xor]), a.clone(), self.expr(w, 0, memory)),
                    2 => Expr::Const(w, self.number(w)),
                    _ => self.expr(w, d, memory),
                };
                if self.below(2) == 0 { Expr::bin(op, a, b) } else { Expr::bin(op, b, a) }
            }
        }
    }

    pub fn function(&mut self, havoc: bool) -> Function {
        let n = 1 + self.below(6);
        let mut blocks = vec![];
        for i in 0..n {
            let mut b = Block::default();
            for _ in 0..self.below(5) {
                b.stmts.push(match self.below(5) {
                    0 | 1 => {
                        let bytes = self.one(&[1, 2, 4, 8, 16]);
                        Stmt::Store { bytes, addr: self.address(), value: self.expr(bytes * 8, 2, true) }
                    }
                    2 if havoc => Stmt::Havoc(self.loc(1)),
                    _ => {
                        let w = self.width();
                        // The addresses stay where the runs can compare them.
                        let l = match self.loc(w) {
                            Loc::Reg(6 | 7) => Loc::Reg(0),
                            l => l,
                        };
                        Stmt::Set(l, self.expr(w, 3, true))
                    }
                });
            }
            let later = |r: &mut Rng| i + 1 + r.below(n - i - 1);
            b.term = Some(match self.below(6) {
                _ if i + 1 == n => Term::Ret(Expr::load(8, Expr::reg(4))),
                0 => Term::Trap(3),
                1 => Term::Goto(later(self)),
                2 => {
                    let cases = (0..3).map(|v| (v, later(self))).collect();
                    Term::Switch(Expr::bin(BinOp::And, Expr::reg(0), Expr::int(64, 3)), cases, later(self))
                }
                _ => Term::If(self.expr(1, 3, true), later(self), later(self)),
            });
            blocks.push(b);
        }
        let f = Function { name: "f".into(), addr: 0, abi: Abi::SysV, blocks };
        assert_eq!(f.check(), Ok(()));
        f
    }
}
