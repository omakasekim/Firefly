//! What is known about a value while a function is explored: a set that is never too small.

use firefly_ir::{BinOp, CmpOp, Expr, Width, eval, mask};

/// Sets with more elements become ranges. It is also the largest jump table that is resolved.
pub(crate) const MANY: usize = 1024;

/// What an address can be relative to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Base {
    /// The value of a register at the entry.
    Entry(u8),
    /// The return address.
    Return,
    /// `rsp` rounded down, by the instruction with this number.
    Aligned(u32),
}

impl Base {
    pub fn is_stack(self) -> bool {
        matches!(self, Base::Entry(firefly_ir::RSP) | Base::Aligned(_))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Val {
    Any,
    /// Sorted, not empty.
    Set(Vec<u64>),
    /// Both ends included.
    Range(u64, u64),
    /// Bits known to be zero and to be one.
    Bits(u64, u64),
    /// So many bytes above a base.
    Base(Base, u64),
    /// This base, if nothing has overwritten it where it was saved on the stack. As that is not known, any value: it
    /// may show that a function is at its end, but nothing else follows from it.
    Saved(Base),
}

pub(crate) fn full(w: Width) -> u64 {
    mask(w.min(64)) as u64
}

pub(crate) fn top(w: Width) -> Val {
    if w >= 64 { Val::Any } else { Val::Range(0, full(w)) }
}

impl Val {
    /// Whether this is the base itself, or was when it was saved.
    pub fn stands_for(&self, b: Base) -> bool {
        *self == Val::Base(b, 0) || *self == Val::Saved(b)
    }

    pub fn one(v: u64) -> Val {
        Val::Set(vec![v])
    }

    fn set(mut v: Vec<u64>) -> Val {
        v.sort_unstable();
        v.dedup();
        match (v.first(), v.last()) {
            (Some(a), Some(b)) if v.len() > MANY => Val::Range(*a, *b),
            (Some(_), _) => Val::Set(v),
            _ => Val::Any,
        }
    }

    pub fn range(lo: u64, hi: u64) -> Val {
        if lo == hi { Val::one(lo) } else { Val::Range(lo, hi) }
    }

    fn bits(w: Width, zero: u64, one: u64) -> Val {
        let m = full(w);
        let open = m & !(zero | one);
        if open.count_ones() <= 10 {
            // Every number with these bits: the subsets of the open ones.
            let mut v = vec![one & m];
            let mut s = open;
            while s != 0 {
                v.push(one & m | s);
                s = (s - 1) & open;
            }
            return Val::set(v);
        }
        if one & m == 0 && open & open.wrapping_add(1) == 0 {
            return if open == u64::MAX { Val::Any } else { Val::Range(0, open) };
        }
        Val::Bits(zero | !m, one & m)
    }

    fn known(&self) -> (u64, u64) {
        match self {
            Val::Set(v) => (!v.iter().fold(0, |a, b| a | b), v.iter().fold(u64::MAX, |a, b| a & b)),
            Val::Range(_, hi) => (u64::MAX.checked_shl(64 - hi.leading_zeros()).unwrap_or(0), 0),
            Val::Bits(z, o) => (*z, *o),
            _ => (0, 0),
        }
    }

    /// The smallest and the largest value.
    pub fn bounds(&self) -> (u64, u64) {
        match self {
            Val::Set(v) => (v[0], v[v.len() - 1]),
            Val::Range(a, b) => (*a, *b),
            Val::Bits(z, o) => (*o, !*z),
            _ => (0, u64::MAX),
        }
    }

    pub fn single(&self) -> Option<u64> {
        match self {
            Val::Set(v) if v.len() == 1 => Some(v[0]),
            _ => None,
        }
    }

    /// All values, if they are few.
    pub fn list(&self) -> Option<Vec<u64>> {
        match self {
            Val::Set(v) => Some(v.clone()),
            Val::Range(a, b) if b - a < MANY as u64 => Some((*a..=*b).collect()),
            _ => None,
        }
    }

    pub fn has(&self, x: u64) -> bool {
        match self {
            Val::Set(v) => v.binary_search(&x).is_ok(),
            Val::Range(a, b) => (*a..=*b).contains(&x),
            Val::Bits(z, o) => x & z == 0 && x & o == *o,
            _ => true,
        }
    }

    /// Whether this leaves fewer numbers than the other one, as far as it is easy to see.
    pub fn is_less(&self, o: &Val) -> bool {
        let span = |v: &Val| match v.list() {
            Some(l) => l.len() as u64 - 1,
            None => v.bounds().1 - v.bounds().0,
        };
        span(self) < span(o)
    }

    /// What is in one of them.
    pub fn join(&self, o: &Val) -> Val {
        match (self, o) {
            (a, b) if a == b => a.clone(),
            (Val::Set(a), Val::Set(b)) => Val::set(a.iter().chain(b).copied().collect()),
            (Val::Saved(a), Val::Base(b, 0)) | (Val::Base(b, 0), Val::Saved(a)) if a == b => Val::Saved(*a),
            (Val::Any | Val::Base(..) | Val::Saved(_), _) | (_, Val::Any | Val::Base(..) | Val::Saved(_)) => Val::Any,
            (Val::Bits(..), _) | (_, Val::Bits(..)) => {
                let ((z, o1), (y, p)) = (self.known(), o.known());
                Val::bits(64, z & y, o1 & p)
            }
            _ => {
                let ((a, b), (c, d)) = (self.bounds(), o.bounds());
                Val::range(a.min(c), b.max(d))
            }
        }
    }

    /// Only the bits that are known, for a value that keeps growing: that comes to an end after 64 steps.
    pub fn widen(&self, w: Width) -> Val {
        if w > 64 {
            return Val::Any;
        }
        if matches!(self, Val::Saved(_)) {
            return self.clone();
        }
        let (zero, one) = self.known();
        Val::bits(w, zero, one)
    }

    /// What is in both, or a bit more. None if there is nothing.
    pub fn meet(&self, o: &Val) -> Option<Val> {
        match (self, o) {
            (Val::Any, x) | (x, Val::Any) => Some(x.clone()),
            // Both are true. A place on the stack is worth more: a write to it is seen.
            (Val::Base(b, _), Val::Base(c, _)) if c.is_stack() && !b.is_stack() => Some(o.clone()),
            (b @ Val::Base(..), _) | (_, b @ Val::Base(..)) => Some(b.clone()),
            (s @ Val::Saved(_), _) | (_, s @ Val::Saved(_)) => Some(s.clone()),
            (Val::Set(v), x) | (x, Val::Set(v)) => {
                let v: Vec<u64> = v.iter().copied().filter(|v| x.has(*v)).collect();
                if v.is_empty() { None } else { Some(Val::Set(v)) }
            }
            (Val::Range(a, b), Val::Range(c, d)) => {
                let (lo, hi) = (*a.max(c), *b.min(d));
                if lo > hi { None } else { Some(Val::range(lo, hi)) }
            }
            (r @ Val::Range(..), _) | (_, r @ Val::Range(..)) => Some(r.clone()),
            (Val::Bits(a, b), Val::Bits(c, d)) => {
                if (a | c) & (b | d) != 0 {
                    None
                } else {
                    Some(Val::bits(64, a | c, b | d))
                }
            }
        }
    }

    /// Every element through a function.
    fn map(&self, f: impl Fn(u64) -> u64) -> Option<Val> {
        self.list().map(|v| Val::set(v.into_iter().map(f).collect()))
    }

    pub fn zext(&self) -> Val {
        self.clone()
    }

    pub fn sext(&self, from: Width, to: Width) -> Val {
        if from == to {
            return self.clone();
        }
        if let Some(v) = self.map(|v| (eval::signed(from, v.into()) as u128 & mask(to)) as u64) {
            return v;
        }
        let (lo, hi) = self.bounds();
        if hi >> (from - 1) == 0 { Val::range(lo, hi) } else { top(to) }
    }

    /// Bits `hi` to `lo` of a value of `w` bits.
    pub fn extract(&self, hi: u8, lo: u8, w: Width) -> Val {
        let n = hi - lo + 1;
        if w > 64 {
            return top(n);
        }
        if n == w {
            return self.clone();
        }
        if matches!(self, Val::Base(..) | Val::Saved(_)) {
            return top(n);
        }
        if let Some(v) = self.map(|v| v >> lo & full(n)) {
            return v;
        }
        if lo == 0 && self.bounds().1 <= full(n) {
            return self.clone();
        }
        let (z, o) = self.known();
        Val::bits(n, z >> lo, o >> lo)
    }

    pub fn concat(&self, low: &Val, w_low: Width, w: Width) -> Val {
        if w > 64 {
            return top(w);
        }
        if self.single() == Some(0) {
            return low.clone();
        }
        let ((z, o), (y, p)) = (self.known(), low.known());
        let m = full(w_low);
        Val::bits(w, z << w_low | y & m, o << w_low | p & m)
    }

    pub fn not(&self, w: Width) -> Val {
        if let Some(v) = self.map(|v| !v & full(w)) {
            return v;
        }
        let (z, o) = self.known();
        Val::bits(w, o, z & full(w))
    }

    pub fn neg(&self, w: Width) -> Val {
        self.map(|v| v.wrapping_neg() & full(w)).unwrap_or(top(w))
    }

    pub fn bin(op: BinOp, w: Width, a: &Val, b: &Val) -> Val {
        if w > 64 {
            return top(w);
        }
        let m = full(w);
        match (op, a, b) {
            (BinOp::Add, Val::Base(s, n), x) | (BinOp::Add, x, Val::Base(s, n)) if w == 64 => {
                return x.single().map_or(Val::Any, |x| Val::Base(*s, n.wrapping_add(x)));
            }
            (BinOp::Sub, Val::Base(s, n), Val::Base(t, k)) if s == t && w == 64 => {
                return Val::one(n.wrapping_sub(*k));
            }
            (BinOp::Sub, Val::Base(s, n), x) if w == 64 => {
                return x.single().map_or(Val::Any, |x| Val::Base(*s, n.wrapping_sub(x)));
            }
            _ => {}
        }
        if let (Some(x), Some(y)) = (a.list(), b.list())
            && x.len() * y.len() <= 4 * MANY
        {
            let all =
                x.iter().flat_map(|x| y.iter().map(move |y| eval::bin(op, w, u128::from(*x), u128::from(*y)) as u64));
            return Val::set(all.collect());
        }
        let ((al, ah), (bl, bh)) = (a.bounds(), b.bounds());
        let ((z, o), (y, p)) = (a.known(), b.known());
        let shift = b.single().filter(|n| *n < u64::from(w)).map(|n| n as u32);
        match op {
            BinOp::Add if ah.checked_add(bh).is_some_and(|h| h <= m) => Val::range(al + bl, ah + bh),
            BinOp::Sub if al >= bh => Val::range(al - bh, ah - bl),
            BinOp::Mul if ah.checked_mul(bh).is_some_and(|h| h <= m) => Val::range(al * bl, ah * bh),
            BinOp::And => {
                let v = Val::bits(w, z | y, o & p);
                v.meet(&Val::Range(0, ah.min(bh))).unwrap_or(v)
            }
            BinOp::Or => Val::bits(w, z & y, o | p),
            BinOp::Xor => Val::bits(w, z & y | o & p, z & p | o & y),
            BinOp::URem if bl > 0 => Val::range(0, ah.min(bh - 1)),
            BinOp::UDiv if bl > 0 => Val::range(al / bh, ah / bl),
            BinOp::LShr => match shift {
                Some(n) => Val::range(al >> n, ah >> n),
                None => Val::range(0, ah),
            },
            BinOp::Shl => match shift {
                Some(n) if ah <= m >> n => Val::range(al << n, ah << n),
                Some(n) => Val::bits(w, z << n | ((1 << n) - 1), o << n),
                None => top(w),
            },
            _ => top(w),
        }
    }

    pub fn cmp(op: CmpOp, w: Width, a: &Val, b: &Val) -> Val {
        let either = Val::Set(vec![0, 1]);
        if w > 64 {
            return either;
        }
        let sure = |x: bool| Val::one(x.into());
        if let (Val::Base(s, n), Val::Base(t, k)) = (a, b) {
            return match op {
                CmpOp::Eq if s == t => sure(n == k),
                CmpOp::Ne if s == t => sure(n != k),
                _ => either,
            };
        }
        if matches!(a, Val::Base(..)) || matches!(b, Val::Base(..)) {
            return either;
        }
        if let (Some(x), Some(y)) = (a.list(), b.list())
            && x.len() * y.len() <= 4 * MANY
        {
            let all = x
                .iter()
                .flat_map(|x| y.iter().map(move |y| u64::from(eval::cmp(op, w, u128::from(*x), u128::from(*y)))));
            return Val::set(all.collect());
        }
        let ((al, ah), (bl, bh)) = (a.bounds(), b.bounds());
        let apart = a.meet(b).is_none();
        match op {
            CmpOp::Eq if apart => sure(false),
            CmpOp::Ne if apart => sure(true),
            CmpOp::Ult if ah < bl => sure(true),
            CmpOp::Ult if al >= bh => sure(false),
            CmpOp::Ule if ah <= bl => sure(true),
            CmpOp::Ule if al > bh => sure(false),
            _ => either,
        }
    }
}

// ----- expressions over symbols -----
//
// The explorer writes values as expressions whose only locations are temporaries that stand for unknown values.
// These constructors keep them short, so that the same value is the same expression.

pub(crate) fn bin(op: BinOp, a: Expr, b: Expr) -> Expr {
    use BinOp::*;
    match (op, &a, &b) {
        (_, Expr::Const(w, x), Expr::Const(_, y)) => Expr::int(*w, eval::bin(op, *w, *x, *y)),
        (Sub, _, Expr::Const(w, y)) => bin(Add, a, Expr::int(*w, y.wrapping_neg())),
        (Add | And | Or | Xor, Expr::Const(..), _) => bin(op, b, a),
        (Add | Or | Xor | Shl | LShr | AShr, _, Expr::Const(_, 0)) => a,
        (Mul, _, Expr::Const(_, 1)) => a,
        // The lowest bits, which are the same whether they are taken from a byte or from the whole register.
        (And, _, Expr::Const(w, m)) if m & m.wrapping_add(1) == 0 => match m.count_ones() as Width {
            0 => b,
            n if n == *w => a,
            n => zext(*w, extract(n - 1, 0, a)),
        },
        (Add, Expr::Bin(Add, x, y), Expr::Const(w, k)) if matches!(**y, Expr::Const(..)) => {
            let Expr::Const(_, j) = **y else { return Expr::bin(op, a, b) };
            bin(Add, (**x).clone(), Expr::int(*w, j.wrapping_add(*k)))
        }
        (Sub | Xor, _, _) if a == b => Expr::int(a.width().unwrap_or(64), 0),
        (And | Or, _, _) if a == b => a,
        _ => Expr::bin(op, a, b),
    }
}

pub(crate) fn extract(hi: u8, lo: u8, a: Expr) -> Expr {
    let w = a.width().unwrap_or(128);
    if lo == 0 && hi + 1 == w {
        return a;
    }
    match &a {
        Expr::Const(_, v) => Expr::int(hi - lo + 1, v >> lo),
        Expr::Zext(_, x) => {
            let n = x.width().unwrap_or(128);
            if hi < n {
                extract(hi, lo, (**x).clone())
            } else if lo >= n {
                Expr::int(hi - lo + 1, 0)
            } else if lo == 0 {
                zext(hi + 1, (**x).clone())
            } else {
                Expr::extract(hi, lo, a)
            }
        }
        Expr::Sext(_, x) if hi < x.width().unwrap_or(0) => extract(hi, lo, (**x).clone()),
        Expr::Extract(_, l, x) => extract(hi + l, lo + l, (**x).clone()),
        Expr::Concat(x, y) => {
            let n = y.width().unwrap_or(128);
            if hi < n {
                extract(hi, lo, (**y).clone())
            } else if lo >= n {
                extract(hi - n, lo - n, (**x).clone())
            } else {
                Expr::extract(hi, lo, a)
            }
        }
        _ => Expr::extract(hi, lo, a),
    }
}

pub(crate) fn zext(w: Width, a: Expr) -> Expr {
    match &a {
        _ if a.width() == Ok(w) => a,
        Expr::Const(_, v) => Expr::int(w, *v),
        Expr::Zext(_, x) => Expr::Zext(w, x.clone()),
        _ => Expr::zext(w, a),
    }
}

pub(crate) fn sext(w: Width, a: Expr) -> Expr {
    match &a {
        _ if a.width() == Ok(w) => a,
        Expr::Const(n, v) => Expr::int(w, eval::signed(*n, *v) as u128),
        _ => Expr::sext(w, a),
    }
}

pub(crate) fn concat(a: Expr, b: Expr) -> Expr {
    let n = b.width().unwrap_or(0);
    match (&a, &b) {
        (Expr::Const(w, x), Expr::Const(_, y)) => Expr::int(w + n, x << n | y),
        (Expr::Const(w, 0), _) => zext(w + n, b),
        // Two neighbouring parts of one value.
        (Expr::Extract(h, l, x), Expr::Extract(k, m, y)) if x == y && *l == k + 1 => extract(*h, *m, (**x).clone()),
        _ => Expr::concat(a, b),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use firefly_ir::Loc;
    use firefly_ir::interp::mix;

    /// A random expression of a width, once as it is written and once as the constructors shorten it.
    fn some(n: &mut u64, w: Width, deep: u32) -> (Expr, Expr) {
        let mut rnd = |k: u64| {
            *n += 1;
            mix(*n) % k
        };
        let kind = if deep == 0 { rnd(2) } else { rnd(8) };
        let (small, large) = (1 + rnd(u64::from(w)) as u8, w + rnd(129 - u64::from(w)) as u8);
        let (pick, twice, half) = (rnd(1 << 20), rnd(4) == 0, rnd(2) == 0);
        match kind {
            0 => {
                let lowest = mask((pick >> 3) as Width % w);
                let v = [0, 1, u128::MAX, u128::from(pick), u128::from(mix(pick)) << 32, lowest][pick as usize % 6];
                (Expr::int(w, v), Expr::int(w, v))
            }
            1 => (Expr::Loc(Loc::Tmp(pick as u32 % 3, w)), Expr::Loc(Loc::Tmp(pick as u32 % 3, w))),
            2..=4 => {
                use BinOp::*;
                let op = [Add, Sub, Mul, UDiv, URem, SDiv, SRem, And, Or, Xor, Shl, LShr, AShr][pick as usize % 13];
                let (a, x) = some(n, w, deep - 1);
                let (b, y) = if twice { (a.clone(), x.clone()) } else { some(n, w, deep - 1) };
                (Expr::bin(op, a, b), bin(op, x, y))
            }
            5 => {
                let (a, x) = some(n, large, deep - 1);
                let lo = (pick % u64::from(large - w + 1)) as u8;
                (Expr::extract(lo + w - 1, lo, a), extract(lo + w - 1, lo, x))
            }
            6 => {
                let (a, x) = some(n, small, deep - 1);
                match (small == w, half) {
                    (true, _) => (a, zext(w, x)),
                    (_, true) => (Expr::zext(w, a), zext(w, x)),
                    (_, false) => (Expr::sext(w, a), sext(w, x)),
                }
            }
            _ if small == w => some(n, w, deep - 1),
            // Two parts, sometimes neighbours in the same value.
            _ if twice => {
                let (a, x) = some(n, large, deep - 1);
                let (lo, cut) = ((pick % u64::from(large - w + 1)) as u8, w - small);
                let high = |e: Expr, f: fn(u8, u8, Expr) -> Expr| f(lo + w - 1, lo + cut, e);
                let low = |e: Expr, f: fn(u8, u8, Expr) -> Expr| f(lo + cut - 1, lo, e);
                (
                    Expr::concat(high(a.clone(), Expr::extract), low(a, Expr::extract)),
                    concat(high(x.clone(), extract), low(x, extract)),
                )
            }
            _ => {
                let ((a, x), (b, y)) = (some(n, small, deep - 1), some(n, w - small, deep - 1));
                (Expr::concat(a, b), concat(x, y))
            }
        }
    }

    /// The explorer calls two values the same, and decides branches, by what these constructors make.
    #[test]
    fn shorter_is_the_same() {
        let (mut n, mut shorter) = (0, 0);
        let count = |e: &Expr| {
            let mut k = 0;
            e.visit(&mut |_| k += 1);
            k
        };
        for round in 0..40_000u64 {
            let w = [1, 8, 16, 32, 64, 128, 24, 7][round as usize % 8];
            let (plain, short) = some(&mut n, w, 1 + (round % 4) as u32);
            assert_eq!((plain.width(), short.width()), (Ok(w), Ok(w)), "{plain}\n{short}");
            shorter += u32::from(count(&short) < count(&plain));
            for seed in 0..4 {
                let mut s = firefly_ir::interp::State::default();
                plain.visit(&mut |e| {
                    if let Expr::Loc(l) = e {
                        let v = mix(mix(seed) ^ u64::from(l.width()) << 8 ^ mix(round));
                        s.set(*l, [u128::from(v) << 64 | u128::from(mix(v)), 0, u128::MAX, 1][seed as usize]);
                    }
                });
                assert_eq!(s.eval(&plain), s.eval(&short), "{plain}\n{short}");
            }
        }
        assert!(shorter > 5_000, "{shorter}");
    }

    /// Random sets of small numbers, as all kinds of knowledge: whatever an operator makes of the elements has to
    /// be in what it makes of the sets.
    #[test]
    fn nothing_is_lost() {
        use BinOp::*;
        let mut n = 0u64;
        let mut rnd = |k: u64| {
            n += 1;
            mix(n) % k
        };
        for round in 0..3_000 {
            let w = [4, 8, 16, 64][round % 4];
            let mut some = || {
                let m = full(w);
                let near = |r: u64, v: u64| if r == 0 { m - (v % 40).min(m) } else { v & m };
                let x = near(rnd(3), rnd(1 << 20));
                let v = match rnd(5) {
                    0 => Val::set((0..1 + rnd(5)).map(|_| rnd(1 << 18) & m).chain([x]).collect()),
                    1 => Val::range(x.saturating_sub(rnd(3000)), x.saturating_add(rnd(3000)).min(m)),
                    2 => {
                        let k = rnd(u64::MAX);
                        Val::bits(w, !x & k, x & k)
                    }
                    3 if w == 64 => Val::Saved(Base::Return),
                    _ => top(w),
                };
                assert!(v.has(x), "{v:?} {x:#x}");
                (v, x)
            };
            let ((a, x), (b, y)) = (some(), some());
            for op in [Add, Sub, Mul, UDiv, URem, SDiv, SRem, And, Or, Xor, Shl, LShr, AShr] {
                let r = eval::bin(op, w, x.into(), y.into()) as u64;
                let v = Val::bin(op, w, &a, &b);
                assert!(v.has(r), "{w} {op:?} {a:?} {b:?}: {x:#x} {y:#x} gives {r:#x}, not in {v:?}");
            }
            for op in [CmpOp::Eq, CmpOp::Ne, CmpOp::Ult, CmpOp::Ule, CmpOp::Slt, CmpOp::Sle] {
                let r = eval::cmp(op, w, x.into(), y.into()).into();
                let v = Val::cmp(op, w, &a, &b);
                assert!(v.has(r), "{w} {op:?} {a:?} {b:?}: {x:#x} {y:#x}");
            }
            assert!(a.join(&b).has(x) && a.join(&b).has(y));
            if x == y {
                assert!(a.meet(&b).unwrap().has(x));
            }
            if b.has(x) {
                assert!(a.meet(&b).is_some_and(|m| m.has(x)), "{a:?} {b:?} {x:#x}");
            }
            assert!(a.not(w).has(!x & full(w)));
            assert!(a.neg(w).has(x.wrapping_neg() & full(w)));
            if w < 64 {
                assert!(a.sext(w, 64).has(eval::signed(w, x.into()) as u64));
                assert!(a.concat(&b, w, 2 * w).has(x << w | y));
            }
            for (hi, lo) in [(3, 0), (2, 1), (w - 1, 1), (w - 1, w - 1)] {
                let r = x >> lo & full(hi - lo + 1);
                assert!(a.extract(hi, lo, w).has(r), "{a:?}[{hi}:{lo}] {x:#x}");
            }
        }
    }
}
