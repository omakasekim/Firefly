//! Random expressions and states for the tests.

use firefly_ir::interp::{State, mix};
use firefly_ir::{BinOp, CmpOp, Expr, Flag, Loc, UnOp, Width};

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(1);
        mix(self.0)
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    pub fn number(&mut self) -> u128 {
        match self.below(4) {
            0 => self.below(4).into(),
            1 => u128::MAX - u128::from(self.below(3)),
            2 => 1u128 << self.below(128),
            _ => u128::from(self.next()) << 64 | u128::from(self.next()),
        }
    }

    /// Few places, so that they meet again.
    pub fn expr(&mut self, w: Width, deep: u8) -> Expr {
        if deep == 0 || self.below(12) == 0 {
            if self.below(3) == 0 {
                return Expr::int(w, self.number());
            }
            return match w {
                64 => Expr::reg([7, 6, 0][self.below(3) as usize]),
                1 => Expr::Loc(Loc::Flag(Flag::ALL[self.below(2) as usize])),
                128 => Expr::Loc(Loc::Xmm(self.below(2) as u8)),
                8 | 16 | 32 if self.below(2) == 0 => Expr::extract(w - 1, 0, Expr::reg(7)),
                _ => Expr::Loc(Loc::Tmp(self.below(3) as u32, w)),
            };
        }
        let d = deep - 1;
        match self.below(13) {
            0 => Expr::un(if self.below(2) == 0 { UnOp::Not } else { UnOp::Neg }, self.expr(w, d)),
            1 | 2 if w == 1 => {
                let ops = [CmpOp::Eq, CmpOp::Ne, CmpOp::Ult, CmpOp::Ule, CmpOp::Slt, CmpOp::Sle];
                let v = [8, 32, 64][self.below(3) as usize];
                Expr::cmp(ops[self.below(6) as usize], self.expr(v, d), self.expr(v, d))
            }
            1 => Expr::ite(self.expr(1, d), self.expr(w, d), self.expr(w, d)),
            2 if w > 8 => Expr::zext(w, self.expr(8, d)),
            3 if w > 8 => Expr::sext(w, self.expr(8, d)),
            4 if w > 1 => Expr::zext(w, self.expr(1, d)),
            5 if w < 64 => {
                let lo = self.below(3) as u8 * 4;
                Expr::extract(w - 1 + lo.min(64 - w), lo.min(64 - w), self.expr(64, d))
            }
            5 if w == 64 => Expr::extract(64 + 31, 32, self.expr(128, d)),
            6 if w == 64 => Expr::concat(self.expr(32, d), self.expr(32, d)),
            6 if w == 32 => Expr::concat(self.expr(16, d), self.expr(16, d)),
            7 if w >= 8 => Expr::load(w / 8, self.expr(64, d.min(1))),
            _ => {
                use BinOp::*;
                let ops =
                    [Add, Sub, Add, Sub, Mul, And, Or, Xor, And, Or, Xor, UDiv, URem, SDiv, SRem, Shl, LShr, AShr];
                Expr::bin(ops[self.below(18) as usize], self.expr(w, d), self.expr(w, d))
            }
        }
    }

    pub fn state(&mut self) -> State {
        let mut s = State { fill: self.next(), ..State::default() };
        for r in 0..16 {
            let v = self.number();
            s.set(Loc::Reg(r), v);
        }
        for x in Flag::ALL {
            let v = self.number();
            s.set(Loc::Flag(x), v);
        }
        for n in 0..3 {
            for w in [8, 16, 32] {
                let v = self.number();
                s.set(Loc::Tmp(n, w), v);
            }
            let v = self.number();
            s.set(Loc::Xmm(n as u8), v);
        }
        s
    }
}
