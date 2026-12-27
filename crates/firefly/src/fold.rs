//! Code as it was lifted has a statement for every small step of every instruction. For its text a value that is read once,
//! later in the same block, is put to where it is read, unless something in between changes what it is made of.

use std::collections::HashSet;

use firefly_ir::{BinOp, Block, CmpOp, Expr, Function, Loc, RSP, Stmt, Term, mask};
use firefly_simplify::{over, reads, with};

/// Longer than that no expression becomes.
const NODES: usize = 40;
/// So many statements lie between the two at most.
const NEAR: usize = 200;

/// `after`: for each block the places that are read behind it.
pub fn fold(f: &mut Function, after: &[HashSet<Loc>]) {
    for (b, after) in f.blocks.iter_mut().zip(after) {
        for e in b.stmts.iter_mut().flat_map(all) {
            *e = neat(e);
        }
        // The first time shows how far rsp moves, where that is computed in a step of its own.
        for _ in 0..2 {
            settle(b);
            block(b, after);
        }
    }
}

fn block(b: &mut Block, after: &HashSet<Loc>) {
    let mut gone = vec![false; b.stmts.len()];
    for n in 0..b.stmts.len() {
        let Stmt::Set(l, e) = &b.stmts[n] else { continue };
        if *l == Loc::Reg(RSP) {
            continue;
        }
        let (l, e) = (*l, e.clone());
        let Some(m) = once(b, &gone, n, l, &e, after) else { continue };
        let put = |x: &Expr| neat(&with(x, &[(l, e.clone())]));
        if let Some(s) = b.stmts.get_mut(m) {
            all(s).into_iter().for_each(|x| *x = put(x));
        } else if let Some(Term::If(x, ..) | Term::Switch(x, ..) | Term::Call(x, _) | Term::Ret(x)) = &mut b.term {
            *x = put(x);
        }
        gone[n] = true;
    }
    let mut gone = gone.into_iter();
    b.stmts.retain(|_| gone.next() == Some(false));
}

/// What a statement computes.
fn all(s: &mut Stmt) -> Vec<&mut Expr> {
    match s {
        Stmt::Set(_, x) => vec![x],
        Stmt::Store { addr, value, .. } => vec![addr, value],
        Stmt::Havoc(_) => vec![],
    }
}

/// Moves `rsp` once, at the end of the block, if the block only adds numbers to it.
fn settle(b: &mut Block) {
    let mut moved = Vec::new();
    for s in &b.stmts {
        match s {
            Stmt::Set(Loc::Reg(RSP), e) => match by(e) {
                Some(d) => moved.push(d),
                None => return,
            },
            Stmt::Havoc(Loc::Reg(RSP)) => return,
            _ => {}
        }
    }
    if moved.is_empty() {
        return;
    }
    let (mut now, mut left) = (0i64, moved.into_iter());
    b.stmts.retain_mut(|s| {
        if matches!(s, Stmt::Set(Loc::Reg(RSP), _)) {
            now = now.wrapping_add(left.next().unwrap_or(0));
            return false;
        }
        all(s).into_iter().for_each(|e| *e = shifted(e, now));
        true
    });
    if now != 0 {
        b.stmts.push(Stmt::Set(Loc::Reg(RSP), shifted(&Expr::reg(RSP), now)));
    }
}

/// How much is added to `rsp`, if the expression does nothing else.
fn by(e: &Expr) -> Option<i64> {
    match e {
        Expr::Loc(Loc::Reg(RSP)) => Some(0),
        Expr::Bin(op @ (BinOp::Add | BinOp::Sub), a, c) if **a == Expr::reg(RSP) => match (op, &**c) {
            (BinOp::Add, Expr::Const(_, c)) => Some(*c as u64 as i64),
            (_, Expr::Const(_, c)) => Some((*c as u64 as i64).wrapping_neg()),
            _ => None,
        },
        _ => None,
    }
}

/// The same expression if `rsp` has not moved so far yet.
fn shifted(e: &Expr, d: i64) -> Expr {
    if d == 0 {
        return e.clone();
    }
    match by(e).map(|own| own.wrapping_add(d)) {
        Some(0) => Expr::reg(RSP),
        Some(n) if n > 0 => Expr::bin(BinOp::Add, Expr::reg(RSP), Expr::int(64, n as u128)),
        Some(n) => Expr::bin(BinOp::Sub, Expr::reg(RSP), Expr::int(64, n.unsigned_abs().into())),
        None => over(e, &mut |x| Some(shifted(x, d))).unwrap_or_else(|| e.clone()),
    }
}

fn count(e: &Expr, l: Loc) -> usize {
    let mut n = 0;
    e.visit(&mut |e| n += usize::from(*e == Expr::Loc(l)));
    n
}

fn nodes(e: &Expr) -> usize {
    let mut n = 0;
    e.visit(&mut |_| n += 1);
    n
}

/// The statement that reads what statement `n` puts into `l`, or the number of statements if it is the end of the block:
/// only if nobody else reads it, and if `e` has the same value there.
fn once(b: &Block, gone: &[bool], n: usize, l: Loc, e: &Expr, after: &HashSet<Loc>) -> Option<usize> {
    let mut loads = false;
    e.visit(&mut |e| loads |= matches!(e, Expr::Load(..)));
    let mut found = None;
    let mut changed = false;
    let mut look = |at: usize, all: &[&Expr], changed: bool| {
        match all.iter().map(|x| count(x, l)).sum::<usize>() {
            0 => return true,
            1 if found.is_none() && !changed && nodes(e) + all.iter().map(|x| nodes(x)).sum::<usize>() <= NODES => {
                found = Some(at);
                return true;
            }
            _ => {}
        }
        false
    };
    for (m, s) in b.stmts.iter().enumerate().skip(n + 1) {
        if m > n + NEAR {
            return None;
        }
        if gone[m] {
            continue;
        }
        let set = match s {
            Stmt::Set(x, v) => {
                if !look(m, &[v], changed) {
                    return None;
                }
                Some(*x)
            }
            Stmt::Store { addr, value, .. } => {
                if !look(m, &[addr, value], changed) {
                    return None;
                }
                changed |= loads;
                None
            }
            Stmt::Havoc(x) => Some(*x),
        };
        if set == Some(l) {
            return found;
        }
        changed |= set.is_some_and(|x| reads(e, x));
    }
    let end = match &b.term {
        Some(Term::If(x, ..) | Term::Switch(x, ..) | Term::Call(x, _) | Term::Ret(x)) => vec![x],
        _ => vec![],
    };
    (look(b.stmts.len(), &end, changed) && !after.contains(&l)).then_some(found).flatten()
}

/// The same value without the steps that cancel each other out where two instructions meet: the lower half of what was
/// just widened, a register that was just cleared, a difference that is compared with 0.
fn neat(e: &Expr) -> Expr {
    neat_root(over(e, &mut |x| Some(neat(x))).unwrap_or_else(|| e.clone()))
}

/// The same for an expression whose parts are done.
fn neat_root(e: Expr) -> Expr {
    let width = |x: &Expr| x.width().unwrap_or(128);
    match &e {
        Expr::Extract(hi, lo, a) => match &**a {
            a if *lo == 0 && *hi + 1 == width(a) => a.clone(),
            Expr::Zext(_, x) if *hi < width(x) => neat_root(Expr::extract(*hi, *lo, (**x).clone())),
            Expr::Zext(_, x) if *lo == 0 => Expr::zext(*hi + 1, (**x).clone()),
            Expr::Extract(_, from, x) => Expr::extract(hi + from, lo + from, (**x).clone()),
            Expr::Const(_, c) => Expr::int(hi - lo + 1, (c >> lo) & mask(hi - lo + 1)),
            _ => e,
        },
        Expr::Concat(z, x) if matches!(**z, Expr::Const(_, 0)) => neat_root(Expr::zext(width(&e), (**x).clone())),
        // An address that was computed for its value: 3, 5 or 9 times something.
        Expr::Bin(BinOp::Add, x, m) => match &**m {
            Expr::Bin(BinOp::Mul, y, c) if x == y => match **c {
                Expr::Const(w, c @ 2..=8) => Expr::bin(BinOp::Mul, (**x).clone(), Expr::int(w, c + 1)),
                _ => e,
            },
            _ => e,
        },
        Expr::Zext(w, a) => match &**a {
            a if width(a) == *w => a.clone(),
            Expr::Zext(_, x) => Expr::zext(*w, (**x).clone()),
            _ => e,
        },
        Expr::Cmp(op @ (CmpOp::Eq | CmpOp::Ne), a, z) if matches!(**z, Expr::Const(_, 0)) => match &**a {
            Expr::Bin(BinOp::Sub, x, y) => Expr::cmp(*op, (**x).clone(), (**y).clone()),
            _ => e,
        },
        _ => e,
    }
}

#[cfg(test)]
mod tests {
    use firefly_ir::text::parse;

    use super::*;

    fn folded(stmts: &str, after: &[Loc]) -> String {
        let mut f = parse(&format!("fn f @ 0x1000 sysv {{\nbb0: {stmts}\n}}")).unwrap();
        fold(&mut f, &[after.iter().copied().collect()]);
        f.check().unwrap();
        let text = f.to_string();
        let body = text.split_once("bb0:").unwrap().1;
        body.lines().skip(1).map(str::trim).filter(|l| *l != "}").collect::<Vec<_>>().join("; ")
    }

    #[test]
    fn what_is_read_once_goes_there() {
        let rax = [Loc::Reg(0)];
        for (stmts, want) in [
            // The steps of a comparison, and of a stack that moves.
            (
                "t0:32 = rax[31:0] - 0xc zf = t0:32 == 0 if zf goto bb0 else bb0",
                "if rax[31:0] == 0xc goto bb0 else bb0",
            ),
            ("t0:64 = rsp - 0x28 rsp = t0:64 goto bb0", "rsp = rsp - 0x28; goto bb0"),
            (
                "mem64[rsp - 8] = rbx rsp = rsp - 8 t0:64 = mem64[rsp + 0x10] rsp = rsp + 0x18 rax = t0:64 mem8[rsp] = 1 goto bb0",
                "mem64[rsp - 8] = rbx; rax = mem64[rsp + 8]; mem8[rsp + 0x10] = 1; rsp = rsp + 0x10; goto bb0",
            ),
            (
                "mem64[rsp - 8] = 1 rsp = rsp - 8 rsp = rsp & -16 goto bb0",
                "mem64[rsp - 8] = 1; rsp = rsp - 8; rsp = rsp & -0x10; goto bb0",
            ),
            (
                "t0:64 = rsp + 0x168 rsp = t0:64 t1:64 = mem64[rsp] rsp = rsp + 8 rax = t1:64 goto bb0",
                "rax = mem64[rsp + 0x168]; rsp = rsp + 0x170; goto bb0",
            ),
            ("rcx = 0 rcx = cat(rcx[63:8], zx8(zf)) rax = rcx + rcx * 4 goto bb0", "rax = zx64(zf) * 5; goto bb0"),
            (
                "rcx = zx64(mem8[rdi]) t0:32 = rcx[31:0] + 1 rax = zx64(t0:32) goto bb0",
                "rax = zx64(zx32(mem8[rdi]) + 1); goto bb0",
            ),
            // Read twice, read behind the block, and what it is made of has changed.
            ("t0:64 = rdi * 3 rax = t0:64 + t0:64 goto bb0", "t0:64 = rdi * 3; rax = t0:64 + t0:64; goto bb0"),
            ("rax = rdi * 3 mem64[rsi] = rax goto bb0", "rax = rdi * 3; mem64[rsi] = rax; goto bb0"),
            (
                "t0:64 = rdi rdi = rsi mem64[rsi] = rdi rax = t0:64 + rdi goto bb0",
                "t0:64 = rdi; rdi = rsi; mem64[rsi] = rdi; rax = t0:64 + rdi; goto bb0",
            ),
            (
                "t0:64 = mem64[rdi] mem64[rsi] = 1 rax = t0:64 goto bb0",
                "t0:64 = mem64[rdi]; mem64[rsi] = 1; rax = t0:64; goto bb0",
            ),
            // The place is used again for something else.
            (
                "rcx = rdi * 3 mem64[rsi] = rcx rcx = 1 mem64[rsi + 8] = rcx goto bb0",
                "mem64[rsi] = rdi * 3; mem64[rsi + 8] = 1; goto bb0",
            ),
        ] {
            assert_eq!(folded(stmts, &rax), want, "{stmts}");
        }
    }

    /// Every layer is taken off once, so that this takes no time.
    #[test]
    fn many_layers() {
        let mut e = Expr::reg(7);
        for _ in 0..100 {
            e = Expr::zext(64, Expr::extract(31, 0, e));
        }
        assert_eq!(neat(&e), Expr::zext(64, Expr::extract(31, 0, Expr::reg(7))));
        assert_eq!(neat(&Expr::extract(7, 0, e)), Expr::extract(7, 0, Expr::reg(7)));
    }

    #[test]
    fn long_ones_stay_apart() {
        let sum: String = (0..200).map(|n| format!("t{n}:64 = mem64[rdi + {}] rax = rax + t{n}:64 ", 8 * n)).collect();
        let text = folded(&format!("{sum}goto bb0"), &[Loc::Reg(0)]);
        assert!(
            text.split("; ").all(|s| s.matches("mem64").count() < 20) && text.matches("mem64").count() == 200,
            "{text}"
        );
    }
}
