//! Small changes to a function, as a careless rewrite or a model that guesses would make them.

use firefly_ir::{BinOp, Block, CmpOp, Expr, Function, Loc, Stmt, Term, mask};

use super::random::Rng;

fn change(e: &Expr, at: &mut isize, r: &mut Rng) -> Expr {
    let here = *at == 0;
    *at -= 1;
    if here {
        return other(e, r);
    }
    let mut go = |e: &Expr| change(e, at, r);
    match e {
        Expr::Const(..) | Expr::Loc(_) => e.clone(),
        Expr::Load(n, a) => Expr::load(*n, go(a)),
        Expr::Un(op, a) => Expr::un(*op, go(a)),
        Expr::Bin(op, a, b) => Expr::bin(*op, go(a), go(b)),
        Expr::Cmp(op, a, b) => Expr::cmp(*op, go(a), go(b)),
        Expr::Ite(c, a, b) => Expr::ite(go(c), go(a), go(b)),
        Expr::Zext(w, a) => Expr::zext(*w, go(a)),
        Expr::Sext(w, a) => Expr::sext(*w, go(a)),
        Expr::Extract(h, l, a) => Expr::extract(*h, *l, go(a)),
        Expr::Concat(a, b) => Expr::concat(go(a), go(b)),
    }
}

fn other(e: &Expr, r: &mut Rng) -> Expr {
    use BinOp::*;
    let w = e.width().unwrap();
    match (e, r.below(5)) {
        (Expr::Const(w, v), 0 | 1) => Expr::Const(*w, v.wrapping_add(1) & mask(*w)),
        (Expr::Const(w, v), 2) => Expr::Const(*w, v ^ 1 << r.below(usize::from(*w))),
        (Expr::Const(w, v), _) => Expr::Const(*w, v.wrapping_neg() & mask(*w)),
        (Expr::Loc(Loc::Reg(_)), 0..=3) => Expr::reg(r.below(16) as u8),
        (Expr::Bin(_, a, b), 0..=2) => {
            let op = r.one(&[Add, Sub, Mul, UDiv, URem, SDiv, SRem, And, Or, Xor, Shl, LShr, AShr]);
            Expr::Bin(op, a.clone(), b.clone())
        }
        (Expr::Bin(op, a, b), 3) => Expr::Bin(*op, b.clone(), a.clone()),
        (Expr::Bin(_, a, _), _) => (**a).clone(),
        (Expr::Cmp(_, a, b), 0..=3) => {
            let op = r.one(&[CmpOp::Eq, CmpOp::Ne, CmpOp::Ult, CmpOp::Ule, CmpOp::Slt, CmpOp::Sle]);
            Expr::Cmp(op, a.clone(), b.clone())
        }
        (Expr::Ite(c, a, b), _) => Expr::Ite(c.clone(), b.clone(), a.clone()),
        (Expr::Zext(w, a), _) => Expr::Sext(*w, a.clone()),
        (Expr::Sext(w, a), _) => Expr::Zext(*w, a.clone()),
        (Expr::Load(n, a), 0..=3) => Expr::load(*n, Expr::bin(Add, (**a).clone(), Expr::int(64, 1))),
        _ => match r.below(3) {
            0 => Expr::Const(w, r.number(w)),
            1 => Expr::bin(Xor, e.clone(), Expr::Const(w, 1 << r.below(usize::from(w)))),
            _ => Expr::bin(Add, e.clone(), Expr::Const(w, 1)),
        },
    }
}

fn change_in(e: &Expr, r: &mut Rng) -> Expr {
    let mut nodes = 0;
    e.visit(&mut |_| nodes += 1);
    change(e, &mut (r.below(nodes) as isize), r)
}

/// One change to one block.
fn block(b: &Block, blocks: usize, r: &mut Rng) -> Block {
    let mut b = b.clone();
    let n = b.stmts.len();
    match r.below(10) {
        0 if n > 0 => {
            b.stmts.remove(r.below(n));
        }
        1 if n > 1 => {
            let k = r.below(n - 1);
            b.stmts.swap(k, k + 1);
        }
        2 if n > 0 => {
            let k = r.below(n);
            b.stmts.insert(k, b.stmts[k].clone());
        }
        3 | 4 => {
            let t = r.below(blocks);
            match b.term.as_mut().unwrap() {
                Term::Goto(a) | Term::Call(_, a) => *a = t,
                Term::If(_, x, y) => match r.below(3) {
                    0 => *x = t,
                    1 => *y = t,
                    _ => std::mem::swap(x, y),
                },
                Term::Switch(_, cases, other) => match r.below(cases.len() + 1) {
                    k if k < cases.len() => cases[k].1 = t,
                    _ => *other = t,
                },
                Term::Trap(n) => *n ^= 1,
                Term::Ret(e) => *e = change_in(e, r),
            }
        }
        5 => match b.term.as_mut().unwrap() {
            Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e) => *e = change_in(e, r),
            Term::Goto(_) | Term::Trap(_) => {}
        },
        _ if n > 0 => match &mut b.stmts[r.below(n)] {
            Stmt::Set(l, e) => match (r.below(6), &l) {
                (0, Loc::Reg(_)) => *l = Loc::Reg(r.below(16) as u8),
                _ => *e = change_in(e, r),
            },
            Stmt::Store { addr, value, .. } => {
                let e = if r.below(2) == 0 { addr } else { value };
                *e = change_in(e, r);
            }
            Stmt::Havoc(_) => {}
        },
        _ => {}
    }
    b
}

/// The function with one change, or `None` if the change does nothing or makes no function.
pub fn mutant(f: &Function, r: &mut Rng) -> Option<Function> {
    let mut g = f.clone();
    let k = r.below(f.blocks.len());
    g.blocks[k] = block(&f.blocks[k], f.blocks.len(), r);
    (g != *f && g.check().is_ok()).then_some(g)
}

/// Gives the ways out of a block other targets.
fn lead(b: &mut Block, to: &dyn Fn(usize) -> usize) {
    b.term = b.term.take().map(|t| match t {
        Term::Goto(a) => Term::Goto(to(a)),
        Term::Call(e, a) => Term::Call(e, to(a)),
        Term::If(c, x, y) => Term::If(c, to(x), to(y)),
        Term::Switch(e, cases, o) => Term::Switch(e, cases.into_iter().map(|(v, t)| (v, to(t))).collect(), to(o)),
        t => t,
    });
}

/// The same function with `k` copies of each block, where each step back leads to the next copy. From the last one it
/// goes to the first, so a loop does `k` rounds at once; or, if `peel`, to the last one again, so the first rounds come
/// before the loop.
pub fn copies(f: &Function, k: usize, peel: bool) -> Function {
    let n = f.blocks.len();
    let mut g = Function { blocks: vec![], ..f.clone() };
    for copy in 0..k {
        for (at, b) in f.blocks.iter().enumerate() {
            let next = if peel { (copy + 1).min(k - 1) } else { (copy + 1) % k };
            let mut b = Block { addr: None, ..b.clone() };
            lead(&mut b, &|t| t + n * if t <= at { next } else { copy });
            g.blocks.push(b);
        }
    }
    assert_eq!(g.check(), Ok(()));
    g
}

/// The register, its value and the test for the one input on which a hidden change shows.
pub const KEY: (Loc, u128) = (Loc::Reg(9), 0x1d0c_5a11_0f33_7e29);
const FACTOR: u128 = 0x9e37_79b9_7f4a_7c15;

/// The function with one change that only shows if `r9` has one value of 2^64. No run finds it by chance.
pub fn hidden(f: &Function, r: &mut Rng) -> Option<Function> {
    let k = r.below(f.blocks.len());
    let changed = block(&f.blocks[k], f.blocks.len(), r);
    if changed == f.blocks[k] {
        return None;
    }
    let mut g = f.clone();
    let n = g.blocks.len();
    // The value of r9 may change in the function, so the test is made at the entry, and kept.
    let flag = Loc::Tmp(9000, 1);
    let product = Expr::bin(BinOp::Mul, Expr::Loc(KEY.0), Expr::int(64, FACTOR));
    let is = Expr::cmp(CmpOp::Eq, product, Expr::int(64, KEY.1.wrapping_mul(FACTOR) & mask(64)));
    let old = std::mem::replace(
        &mut g.blocks[k],
        Block { addr: None, stmts: vec![], term: Some(Term::If(Expr::Loc(flag), n, n + 1)) },
    );
    g.blocks.extend([changed, old]);
    // The entry moves behind all others and gets the test in front.
    let entry = g.blocks[0].clone();
    g.blocks.push(entry);
    for b in &mut g.blocks {
        lead(b, &|t| if t == 0 { n + 2 } else { t });
    }
    g.blocks[0] = Block { addr: None, stmts: vec![Stmt::Set(flag, is)], term: Some(Term::Goto(n + 2)) };
    g.check().is_ok().then_some(g)
}
