//! Guesses what holds at a cut from values that were seen there. The solver finds out whether it is true.

use std::collections::{BTreeMap, BTreeSet};

use firefly_ir::interp::mix;
use firefly_ir::{CmpOp, eval, mask};

use crate::proof::{Def, Fact, Item, Op, Relation, STACK, Side, Value};

/// The values of all items at one moment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sample {
    pub sp: u64,
    pub values: Vec<u128>,
}

/// What the search knows of one cut.
#[derive(Clone, Debug, Default)]
pub struct Place {
    pub at: [usize; 2],
    pub items: Vec<(Side, Item)>,
    /// Items that need no definition: they are listed because the sides may differ there.
    pub idle: BTreeSet<(Side, Item)>,
    pub samples: Vec<Sample>,
    pub tainted: BTreeSet<(Side, Item)>,
    pub frame_tainted: [bool; 2],
    /// What the solver could not decide in time.
    pub banned: BTreeSet<(Side, Item, Value)>,
    pub banned_facts: BTreeSet<String>,
    /// Addresses that a proof of one of the next segments needs to be outside of the frame.
    pub far: Vec<Value>,
    /// Those of which it is not so.
    pub banned_far: BTreeSet<Value>,
}

/// So many facts are tried at one cut.
const FACTS: usize = 48;
/// So many addresses are told to be outside of the frame at one cut. In a loop each may lead to a next one.
const FAR: usize = 32;
/// So many samples are looked at. Later ones come from the solver and tell more than the first.
const SAMPLES: usize = 400;

fn bin(op: Op, a: Value, b: Value) -> Value {
    Value::bin(op, a, b)
}

/// Orders the items so that a definition can point backwards: wide ones first, the original's first, registers
/// before the frame.
pub fn sort(items: &mut [(Side, Item)]) {
    items.sort_by_key(|(s, i)| (u8::MAX - i.width(), *s, !matches!(i, Item::Loc(..)), *i));
}

impl Place {
    pub fn add(&mut self, s: Sample) -> bool {
        if self.samples.contains(&s) {
            return false;
        }
        if self.samples.len() >= SAMPLES {
            self.samples.remove(0);
        }
        self.samples.push(s);
        true
    }

    /// Adds an address that should not be in the frame. Returns whether it is a new one.
    pub fn need_far(&mut self, v: Value) -> bool {
        let new = self.far.len() < FAR && !self.far.contains(&v) && !self.banned_far.contains(&v);
        if new {
            self.far.push(v);
        }
        new
    }

    /// The strongest relation of the known kind that all samples have.
    pub fn relation(&self, compared: &BTreeSet<(Side, Item)>, numbers: &BTreeSet<u128>, exprs: &[Value]) -> Relation {
        let far = self.far.clone();
        let mut r = Relation { frame_tainted: self.frame_tainted, far, ..Relation::default() };
        let column = |n: usize| self.samples.iter().map(move |s| s.values[n]);
        // The items without a definition: the others are defined by them.
        let mut free: Vec<usize> = vec![];
        for (n, (side, item)) in self.items.iter().enumerate() {
            let me = (*side, *item);
            let ok = |v: &Value| !self.banned.contains(&(*side, *item, v.clone()));
            let is = if self.idle.contains(&me) { None } else { self.define(n, &free, &column).into_iter().find(ok) };
            if is.is_none() {
                free.push(n);
            }
            r.defs.push(Def { side: *side, item: *item, tainted: is.is_none() && self.tainted.contains(&me), is });
        }
        self.facts(&free, compared, numbers, exprs, &mut r);
        r
    }

    /// Definitions of item `n` that fit all samples, the best first.
    fn define<'a, I: Iterator<Item = u128> + 'a>(
        &'a self,
        n: usize,
        free: &[usize],
        column: &impl Fn(usize) -> I,
    ) -> Vec<Value> {
        let w = self.items[n].1.width();
        let m = mask(w);
        let xs: Vec<u128> = column(n).collect();
        let Some(first) = xs.first().copied() else { return vec![] };
        let mut out = vec![];
        if w == 64 {
            let off = |s: &Sample| (s.values[n] as u64).wrapping_sub(s.sp) as i64;
            let c = off(&self.samples[0]);
            if c.unsigned_abs() <= STACK && self.samples.iter().all(|s| off(s) == c) {
                out.push(Value::Sp(c));
            }
        }
        if xs.iter().all(|x| *x == first) {
            out.push(Value::Const(w, first));
        }
        let mut plain = vec![];
        let mut moved = vec![];
        let mut scaled = vec![];
        for b in free {
            let (side, item) = self.items[*b];
            let y = || Value::Item(side, item);
            let ys: Vec<u128> = column(*b).collect();
            let v = item.width();
            let all = |f: &dyn Fn(u128, u128) -> bool| xs.iter().zip(&ys).all(|(x, y)| f(*x, *y));
            // A value that was always the same says nothing about how the two hang together.
            if ys.iter().all(|x| *x == ys[0]) && !all(&|x, y| x == y & m) {
                continue;
            }
            if v > w {
                for lo in (0..=v - w).step_by(8) {
                    if all(&|x, y| x == y >> lo & m) {
                        plain.push(Value::Extract(lo + w - 1, lo, Box::new(y())));
                        break;
                    }
                }
                continue;
            }
            if v < w {
                if all(&|x, y| x == y) {
                    plain.push(Value::Zext(w, Box::new(y())));
                } else if all(&|x, y| x == eval::signed(v, y) as u128 & m) {
                    plain.push(Value::Sext(w, Box::new(y())));
                }
                continue;
            }
            if all(&|x, y| x == y) {
                plain.push(y());
                continue;
            }
            let (c, d) = (first.wrapping_sub(ys[0]) & m, first ^ ys[0]);
            if w == 1 {
                if all(&|x, y| x != y) {
                    moved.push(bin(Op::Xor, y(), Value::Const(1, 1)));
                }
                continue;
            }
            if all(&|x, y| x.wrapping_sub(y) & m == c) {
                moved.push(bin(Op::Add, y(), Value::Const(w, c)));
            } else if all(&|x, y| x ^ y == d) {
                moved.push(bin(Op::Xor, y(), Value::Const(w, d)));
            } else if let Some((k, c)) = affine(&xs, &ys, w) {
                let y = bin(Op::Mul, y(), Value::Const(w, k));
                scaled.push(if c == 0 { y } else { bin(Op::Add, y, Value::Const(w, c)) });
            }
        }
        out.extend(plain);
        out.extend(moved);
        out.extend(scaled);
        if out.is_empty() && matches!(w, 32 | 64) && self.samples.len() >= 4 {
            out.extend(self.sums(&xs, free, w, column));
        }
        out
    }

    /// `x = y + k * z + c`, as when a pointer runs along with a counter.
    fn sums<I: Iterator<Item = u128>>(
        &self,
        xs: &[u128],
        free: &[usize],
        w: u8,
        column: &impl Fn(usize) -> I,
    ) -> Vec<Value> {
        let m = mask(w);
        let same: Vec<(usize, Vec<u128>)> = free
            .iter()
            .filter(|b| self.items[**b].1.width() == w)
            .map(|b| (*b, column(*b).collect::<Vec<_>>()))
            .filter(|(_, c)| c.iter().any(|x| *x != c[0]))
            .take(14)
            .collect();
        let item = |b: usize| Value::Item(self.items[b].0, self.items[b].1);
        let mut out = vec![];
        for (b, ys) in &same {
            for (c, zs) in &same {
                if b == c {
                    continue;
                }
                for k in [1u128, 2, 4, 8, 16, 1u128.wrapping_neg(), 4u128.wrapping_neg(), 8u128.wrapping_neg()] {
                    if k == 1 && b > c {
                        continue;
                    }
                    let left = |i: usize| xs[i].wrapping_sub(ys[i]).wrapping_sub(zs[i].wrapping_mul(k)) & m;
                    let d = left(0);
                    if (1..xs.len()).all(|i| left(i) == d) {
                        let z = if k == 1 { item(*c) } else { bin(Op::Mul, item(*c), Value::Const(w, k & m)) };
                        let s = bin(Op::Add, item(*b), z);
                        out.push(if d == 0 { s } else { bin(Op::Add, s, Value::Const(w, d)) });
                    }
                }
            }
        }
        out
    }

    /// Values that fit the definitions and have nothing else in common. What holds for these as well is no news.
    fn any(&self, defs: &[Def], seed: u64) -> Sample {
        let sp = mix(seed) & !15;
        let mut values: Vec<u128> = vec![];
        let mut at: BTreeMap<(Side, Item), usize> = BTreeMap::new();
        for (n, d) in defs.iter().enumerate() {
            let known = d.is.as_ref().and_then(|v| v.eval(sp, &|s, i| at.get(&(s, i)).map(|n| values[*n])));
            let r = mix(seed << 32 | n as u64);
            values.push(known.unwrap_or(u128::from(r) << 64 | u128::from(mix(r))) & mask(d.item.width()));
            at.insert((d.side, d.item), n);
        }
        Sample { sp, values }
    }

    fn facts(
        &self,
        free: &[usize],
        compared: &BTreeSet<(Side, Item)>,
        numbers: &BTreeSet<u128>,
        exprs: &[Value],
        r: &mut Relation,
    ) {
        let item = |n: usize| Value::Item(self.items[n].0, self.items[n].1);
        let mut facts: Vec<Fact> = vec![];
        let mut push = |f: Fact| {
            if facts.len() < FACTS && !self.banned_facts.contains(&f.to_string()) {
                facts.push(f);
            }
        };
        let live: Vec<usize> = free.iter().copied().filter(|n| !self.idle.contains(&self.items[*n])).collect();
        // Which items are compared: directly, or as what defines one that is.
        let mut roots: BTreeSet<(Side, Item)> = compared.clone();
        for d in &r.defs {
            if let (true, Some(v)) = (compared.contains(&(d.side, d.item)), &d.is) {
                v.items(&mut |s, i| {
                    roots.insert((s, i));
                });
            }
        }
        for n in &live {
            let w = self.items[*n].1.width();
            for half in [8, 16, 32, 64].into_iter().filter(|h| *h < w) {
                let low = || Box::new(Value::Extract(half - 1, 0, Box::new(item(*n))));
                let all = |f: &dyn Fn(u128) -> bool| self.samples.iter().all(|s| f(s.values[*n]));
                let unsigned = all(&|x| x >> half == 0);
                let signed = all(&|x| eval::signed(half, x & mask(half)) as u128 & mask(w) == x);
                if unsigned {
                    push(Fact(CmpOp::Eq, item(*n), Value::Zext(w, low())));
                }
                // Both together say that the number is not negative.
                if signed {
                    push(Fact(CmpOp::Eq, item(*n), Value::Sext(w, low())));
                }
                if unsigned || signed {
                    break;
                }
            }
        }
        // What one side keeps, the other may compute anew each time.
        let index: BTreeMap<(Side, Item), usize> = self.items.iter().enumerate().map(|(n, i)| (*i, n)).collect();
        let value = |v: &Value, s: &Sample| v.eval(s.sp, &|side, i| index.get(&(side, i)).map(|n| s.values[*n]));
        let any: Vec<Sample> = (1..4).map(|k| self.any(&r.defs, k)).collect();
        let sides: Vec<Option<Side>> = exprs
            .iter()
            .map(|v| {
                let mut of = None;
                v.items(&mut |s, _| of = Some(s));
                of
            })
            .collect();
        for (n, d) in r.defs.iter().enumerate() {
            let w = d.item.width();
            let first = self.samples.first().map(|s| s.values[n]);
            // Of a copy there is nothing to say that is not said of what it is a copy of.
            let copy = matches!(d.is, Some(Value::Item(..) | Value::Const(..) | Value::Sp(_)));
            if w < 8
                || copy
                || self.idle.contains(&self.items[n])
                || self.samples.iter().all(|s| Some(s.values[n]) == first)
            {
                continue;
            }
            let holds =
                |v: &Value, h: u8, all: &[Sample]| all.iter().all(|s| value(v, s) == Some(s.values[n] & mask(h)));
            // All of the item, or its lower half: a value of 64 bits in a vector register, one of 32 in another.
            let fits = |v: &Value, h: u8| {
                let mut own = false;
                v.items(&mut |s, i| own |= (s, i) == self.items[n]);
                !own && v.width() == Some(h) && holds(v, h, &self.samples) && !holds(v, h, &any)
            };
            for side in Side::BOTH {
                let find = |h: u8| exprs.iter().zip(&sides).find(|(v, s)| **s == Some(side) && fits(v, h));
                if let Some((v, _)) = find(w) {
                    push(Fact(CmpOp::Eq, item(n), v.clone()));
                } else if w >= 64
                    && let Some((v, _)) = find(w / 2)
                {
                    push(Fact(CmpOp::Eq, Value::Extract(w / 2 - 1, 0, Box::new(item(n))), v.clone()));
                }
            }
        }
        // Values that differ, but not in their low bits: one side has cut off what the other still carries.
        let low = |n: usize, h: u8| Value::Extract(h - 1, 0, Box::new(item(n)));
        for (k, a) in live.iter().enumerate() {
            let w = self.items[*a].1.width();
            for b in &live[k + 1..] {
                if self.items[*b].1.width() != w || w > 64 {
                    continue;
                }
                let varies = |h: u8| {
                    let first = self.samples.first().map(|s| s.values[*a] & mask(h));
                    self.samples.iter().any(|s| Some(s.values[*a] & mask(h)) != first)
                };
                let same = |h: u8| self.samples.iter().all(|s| (s.values[*a] ^ s.values[*b]) & mask(h) == 0);
                if let Some(h) = [32, 16, 8].into_iter().find(|h| *h < w && same(*h) && varies(*h)) {
                    push(Fact(CmpOp::Eq, low(*a, h), low(*b, h)));
                }
            }
        }
        let used: Vec<usize> = live.iter().copied().filter(|n| roots.contains(&self.items[*n])).collect();
        let ops = [CmpOp::Ult, CmpOp::Ule, CmpOp::Slt, CmpOp::Sle];
        for a in &used {
            let w = self.items[*a].1.width();
            if w == 1 {
                continue;
            }
            for b in &used {
                if a == b || self.items[*b].1.width() != w {
                    continue;
                }
                let holds = |op: &CmpOp| self.samples.iter().all(|s| eval::cmp(*op, w, s.values[*a], s.values[*b]));
                // The strict one implies the other.
                for pair in ops.chunks(2) {
                    if let Some(op) = pair.iter().find(|op| holds(op)) {
                        push(Fact(*op, item(*a), item(*b)));
                    }
                }
            }
            for k in numbers.iter().filter(|k| **k <= mask(w)).take(24) {
                let k = *k;
                // The ends of the ranges say nothing: every number is on the same side of them.
                if k == mask(w) || k == 1 << (w - 1) || k == mask(w) >> 1 {
                    continue;
                }
                let holds = |op: CmpOp, flip: bool| {
                    self.samples.iter().all(|s| {
                        let (x, y) = if flip { (k, s.values[*a]) } else { (s.values[*a], k) };
                        eval::cmp(op, w, x, y)
                    })
                };
                for pair in ops.chunks(2) {
                    if let Some(op) = pair.iter().find(|op| holds(**op, false)) {
                        push(Fact(*op, item(*a), Value::Const(w, k)));
                    }
                    if k != 0
                        && let Some(op) = pair.iter().find(|op| holds(**op, true))
                    {
                        push(Fact(*op, Value::Const(w, k), item(*a)));
                    }
                }
                if holds(CmpOp::Ne, false) {
                    push(Fact(CmpOp::Ne, item(*a), Value::Const(w, k)));
                }
            }
        }
        r.facts = facts;
    }
}

/// `x = k * y + c` with an odd or even `k` that is not 0 or 1, if two samples tell `k`.
fn affine(xs: &[u128], ys: &[u128], w: u8) -> Option<(u128, u128)> {
    let m = mask(w);
    // Two samples whose `y` differ by an odd number determine `k`.
    let mut by = BTreeMap::new();
    for (x, y) in xs.iter().zip(ys) {
        by.insert(*y, *x);
    }
    if by.len() < 3 {
        return None;
    }
    let (y0, x0) = by.first_key_value()?;
    let (y1, x1) = by.iter().find(|(y, _)| y.wrapping_sub(*y0) & 1 == 1)?;
    let k = x1.wrapping_sub(*x0).wrapping_mul(inverse(y1.wrapping_sub(*y0) & m)) & m;
    let c = x0.wrapping_sub(k.wrapping_mul(*y0)) & m;
    (k > 1 && by.iter().all(|(y, x)| k.wrapping_mul(*y).wrapping_add(c) & m == *x)).then_some((k, c))
}

/// The inverse of an odd number modulo 2^128.
fn inverse(a: u128) -> u128 {
    // Each step doubles the number of right bits; an odd number is its own inverse modulo 8.
    (0..6).fold(a, |x, _| x.wrapping_mul(2u128.wrapping_sub(a.wrapping_mul(x))))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inverses() {
        for a in [1u128, 3, 0xdead_beef_1235, u128::MAX] {
            assert_eq!(a.wrapping_mul(inverse(a)), 1);
        }
    }

    #[test]
    fn affine_maps_are_found() {
        let ys: Vec<u128> = (0..9).map(|x| x * 5 + 2).collect();
        let xs: Vec<u128> = ys.iter().map(|y| y.wrapping_mul(0x37).wrapping_sub(9) & 0xffff_ffff).collect();
        assert_eq!(affine(&xs, &ys, 32), Some((0x37, 0xffff_fff7)));
    }
}
