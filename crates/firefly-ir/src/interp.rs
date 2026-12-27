//! Runs a function on concrete values. This is the reference: the prover's encoding and the lifter are tested
//! against it.

use std::collections::BTreeMap;

use crate::{Expr, Function, Loc, Stmt, Term, eval, mask};

/// Registers and memory. Memory that was never written reads as what `fill` makes of the address.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct State {
    pub locs: BTreeMap<Loc, u128>,
    pub mem: BTreeMap<u64, u8>,
    pub fill: u64,
}

/// A 64-bit mixing function (splitmix64), for memory and for havoc.
pub fn mix(x: u64) -> u64 {
    let x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

impl State {
    /// A location that was never set is 0.
    pub fn get(&self, l: Loc) -> u128 {
        self.locs.get(&l).copied().unwrap_or(0)
    }

    pub fn set(&mut self, l: Loc, v: u128) {
        self.locs.insert(l, v & mask(l.width()));
    }

    pub fn byte(&self, a: u64) -> u8 {
        self.mem.get(&a).copied().unwrap_or_else(|| mix(self.fill ^ mix(a)) as u8)
    }

    pub fn load(&self, a: u64, bytes: u8) -> u128 {
        (0..bytes).rev().fold(0, |v, i| v << 8 | u128::from(self.byte(a.wrapping_add(i.into()))))
    }

    pub fn store(&mut self, a: u64, bytes: u8, v: u128) {
        for i in 0..bytes {
            self.mem.insert(a.wrapping_add(i.into()), (v >> (8 * i)) as u8);
        }
    }

    /// The value of an expression that passes [`Expr::width`], and its width.
    pub fn eval(&self, e: &Expr) -> (u8, u128) {
        match e {
            Expr::Const(w, v) => (*w, *v),
            Expr::Loc(l) => (l.width(), self.get(*l)),
            Expr::Load(n, a) => (n * 8, self.load(self.eval(a).1 as u64, *n)),
            Expr::Un(op, a) => {
                let (w, a) = self.eval(a);
                (w, eval::un(*op, w, a))
            }
            Expr::Bin(op, a, b) => {
                let (w, a) = self.eval(a);
                (w, eval::bin(*op, w, a, self.eval(b).1))
            }
            Expr::Cmp(op, a, b) => {
                let (w, a) = self.eval(a);
                (1, eval::cmp(*op, w, a, self.eval(b).1).into())
            }
            Expr::Ite(c, a, b) => self.eval(if self.eval(c).1 == 1 { a } else { b }),
            Expr::Zext(w, a) => (*w, self.eval(a).1),
            Expr::Sext(w, a) => {
                let (from, a) = self.eval(a);
                (*w, eval::signed(from, a) as u128 & mask(*w))
            }
            Expr::Extract(hi, lo, a) => (hi - lo + 1, self.eval(a).1 >> lo & mask(hi - lo + 1)),
            Expr::Concat(a, b) => {
                let ((x, a), (y, b)) = (self.eval(a), self.eval(b));
                (x + y, a << y | b)
            }
        }
    }
}

/// How a run ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    Ret(u64),
    Trap(u8),
    /// The hook did not want to go on.
    Stopped,
    /// More blocks than allowed.
    Steps,
}

/// What a run asks for from outside.
pub trait World {
    /// Before the statements of a block.
    fn block(&mut self, _block: usize, _s: &State) -> bool {
        true
    }
    /// The value for a [`Stmt::Havoc`].
    fn havoc(&mut self, l: Loc) -> u128;
    /// Does what the callee does. `false` stops the run.
    fn call(&mut self, target: u64, s: &mut State) -> bool;
}

/// Runs a function that passes [`Function::check`] over at most `steps` blocks.
pub fn run(f: &Function, s: &mut State, world: &mut impl World, steps: usize) -> End {
    let mut at = 0;
    for _ in 0..steps {
        if !world.block(at, s) {
            return End::Stopped;
        }
        let b = &f.blocks[at];
        for stmt in &b.stmts {
            match stmt {
                Stmt::Set(l, e) => {
                    let v = s.eval(e).1;
                    s.set(*l, v);
                }
                Stmt::Store { bytes, addr, value } => {
                    let (a, v) = (s.eval(addr).1 as u64, s.eval(value).1);
                    s.store(a, *bytes, v);
                }
                Stmt::Havoc(l) => {
                    let v = world.havoc(*l);
                    s.set(*l, v);
                }
            }
        }
        at = match b.term.as_ref() {
            None => return End::Stopped,
            Some(Term::Goto(t)) => *t,
            Some(Term::If(c, a, b)) => {
                if s.eval(c).1 == 1 {
                    *a
                } else {
                    *b
                }
            }
            Some(Term::Switch(e, cases, other)) => {
                let v = s.eval(e).1 as u64;
                cases.iter().find(|c| c.0 == v).map_or(*other, |c| c.1)
            }
            Some(Term::Call(e, next)) => {
                let target = s.eval(e).1 as u64;
                if !world.call(target, s) {
                    return End::Stopped;
                }
                *next
            }
            Some(Term::Ret(e)) => return End::Ret(s.eval(e).1 as u64),
            Some(Term::Trap(n)) => return End::Trap(*n),
        };
    }
    End::Steps
}
