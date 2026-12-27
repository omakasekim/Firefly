//! Guesses what holds at a cut from values that were seen there. The solver finds out whether it is true.

use std::collections::{BTreeMap, BTreeSet};

use firefly_ir::interp::mix;
use firefly_ir::{CmpOp, eval, mask};

use crate::cover::Facts;
use crate::proof::{Def, Fact, Item, Op, Relation, STACK, Side, Value};

/// The values of all items at one moment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sample {
    pub sp: u64,
    pub values: Vec<u128>,
}

/// What the functions compute and compare, as it may matter for what holds at a cut.
#[derive(Clone, Debug, Default)]
pub struct Hints {
    /// Items that are compared somewhere, and the numbers they are compared with.
    pub compared: BTreeSet<(Side, Item)>,
    pub numbers: BTreeSet<u128>,
    /// Values that a function computes.
    pub exprs: Vec<Value>,
    /// Those of them that mask or shift a single item, with its width: `n & -4` of an unrolled loop. The item itself
    /// may be overwritten by then, but the other side still has it somewhere.
    masks: Vec<(u8, Value)>,
    /// Pairs that are compared, where one of the two is computed.
    tests: Vec<[Value; 2]>,
}

impl Hints {
    pub fn new(facts: &[Facts; 2]) -> Hints {
        let mut h = Hints::default();
        let mut known = BTreeSet::new();
        for (s, f) in Side::BOTH.into_iter().zip(facts) {
            h.compared.extend(f.compared.iter().map(|i| (s, *i)));
            h.numbers.extend(&f.numbers);
            for v in f.exprs.iter().filter_map(|e| Value::from_expr(s, e)) {
                if let Some(w) = masked(&v)
                    && h.masks.len() < 24
                    && known.insert(with(&v, &Value::Const(w, 0)))
                {
                    h.masks.push((w, v.clone()));
                }
                h.exprs.push(v);
            }
            let both = |[a, b]: &[_; 2]| Some([Value::from_expr(s, a)?, Value::from_expr(s, b)?]);
            h.tests.extend(f.tests.iter().filter_map(both));
        }
        h
    }
}

/// The width of the only item in a value that masks or shifts it.
fn masked(v: &Value) -> Option<u8> {
    fn cuts(v: &Value) -> bool {
        match v {
            Value::Bin(Op::And | Op::Or | Op::LShr | Op::AShr, ..) => true,
            Value::Bin(_, a, b) | Value::Concat(a, b) => cuts(a) || cuts(b),
            Value::Zext(_, a) | Value::Sext(_, a) | Value::Extract(_, _, a) => cuts(a),
            Value::Const(..) | Value::Sp(_) | Value::Item(..) => false,
        }
    }
    let mut items = BTreeSet::new();
    v.items(&mut |s, i| {
        items.insert((s, i));
    });
    let one = items.first().filter(|_| items.len() == 1);
    one.map(|(_, i)| i.width()).filter(|w| *w >= 8 && cuts(v))
}

/// A value with something else in the place of its items.
fn with(v: &Value, y: &Value) -> Value {
    let of = |v: &Value| Box::new(with(v, y));
    match v {
        Value::Item(..) => y.clone(),
        Value::Const(..) | Value::Sp(_) => v.clone(),
        Value::Bin(op, a, b) => Value::Bin(*op, of(a), of(b)),
        Value::Zext(w, a) => Value::Zext(*w, of(a)),
        Value::Sext(w, a) => Value::Sext(*w, of(a)),
        Value::Extract(h, l, a) => Value::Extract(*h, *l, of(a)),
        Value::Concat(a, b) => Value::Concat(of(a), of(b)),
    }
}

/// What the search knows of one cut.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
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
const FACTS: usize = 64;
/// So many values may be in a sum, and so many are tried. As many of the last samples are looked at for that.
const SUMMANDS: usize = 4;
const COLUMNS: usize = 24;
const ROWS: usize = 64;
/// So many addresses are told to be outside of the frame at one cut. In a loop each may lead to a next one.
const FAR: usize = 32;
/// So many samples are looked at. Later ones come from the solver and tell more than the first.
const SAMPLES: usize = 400;

/// A value in all samples. Plain is what is an item or the lower half of one.
struct Column {
    value: Value,
    xs: Vec<u128>,
    plain: bool,
}

/// Two values that are always the same, and what is in them that is not plain.
struct Linear {
    left: Value,
    right: Value,
    made: Vec<Value>,
}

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
    pub fn relation(&self, hints: &Hints) -> Relation {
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
        self.facts(&free, hints, &mut r);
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
                let c = first.wrapping_sub(ys[0]) & m;
                if let Some(lo) = (0..=v - w).step_by(8).find(|lo| all(&|x, y| x == y >> *lo & m)) {
                    plain.push(Value::Extract(lo + w - 1, lo, Box::new(y())));
                } else if w >= 8 && all(&|x, y| x.wrapping_sub(y) & m == c) {
                    // The same counter from another start, in a wider register.
                    moved.push(bin(Op::Add, Value::Extract(w - 1, 0, Box::new(y())), Value::Const(w, c)));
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
            out.extend(self.pairs(&xs, free, w, column));
        }
        out
    }

    /// Sums that all samples have in common, modulo `2^w`: `n = i + 4 * k + (n & 3)` where one side counts down what is
    /// left in fours. In the place of an item there may be something that a function computes from one.
    fn linear(&self, free: &[usize], masks: &[(u8, Value)], w: u8) -> Vec<Linear> {
        let of = |v: Value, plain: bool| {
            let index = |side, i| self.items.iter().position(|x| *x == (side, i));
            let xs = self.samples.iter().map(|s| v.eval(s.sp, &|side, i| index(side, i).map(|n| s.values[n])));
            Some(Column { xs: xs.collect::<Option<Vec<_>>>()?, value: v, plain })
        };
        let varies = |c: &Column| c.xs.iter().any(|x| *x != c.xs[0]);
        let item = |n: usize| Value::Item(self.items[n].0, self.items[n].1);
        let own = free.iter().filter_map(|n| match self.items[*n].1.width() {
            v if v == w => Some(item(*n)),
            64 if w < 64 => Some(Value::Extract(w - 1, 0, Box::new(item(*n)))),
            _ => None,
        });
        let mut columns: Vec<Column> = own.filter_map(|v| of(v, true)).filter(varies).take(COLUMNS).collect();
        let made = masks.iter().filter(|(_, v)| v.width() == Some(w)).flat_map(|(width, v)| {
            let fits = free.iter().filter(|n| self.items[**n].1.width() == *width);
            fits.map(|n| with(v, &item(*n)))
        });
        for c in made.filter_map(|v| of(v, false)).filter(varies).take(COLUMNS) {
            // What an item already is says nothing new here.
            if !columns.iter().any(|x| x.xs == c.xs) {
                columns.push(c);
            }
        }
        // The first samples are from runs, and the last ones from the solver.
        let n = self.samples.len();
        let some = (0..n).filter(|k| *k < 16 || *k + ROWS >= n);
        let rows: Vec<Vec<u128>> =
            some.map(|k| columns.iter().map(|c| c.xs[k].wrapping_sub(c.xs[0]) & mask(w)).collect()).collect();
        let mut out = vec![];
        for (k, terms) in sums(rows, w) {
            let all = || terms.iter().map(|t| &columns[t.0]).chain([&columns[k]]);
            if !(1..=SUMMANDS).contains(&terms.len()) || !all().any(|c| c.plain) {
                continue;
            }
            let mut left = columns[k].xs[0];
            let mut sum: Option<Value> = None;
            for (c, f) in &terms {
                left = left.wrapping_sub(columns[*c].xs[0].wrapping_mul(*f));
                let y = columns[*c].value.clone();
                let y = if *f == 1 { y } else { bin(Op::Mul, y, Value::Const(w, *f)) };
                sum = Some(match sum {
                    None => y,
                    Some(x) => bin(Op::Add, x, y),
                });
            }
            let c = left & mask(w);
            let right = sum.map(|x| if c == 0 { x } else { bin(Op::Add, x, Value::Const(w, c)) });
            let made = all().filter(|c| !c.plain).map(|c| c.value.clone()).collect();
            out.extend(right.map(|right| Linear { left: columns[k].value.clone(), right, made }));
        }
        out
    }

    /// `x = y + k * z + c`, as when a pointer runs along with a counter.
    fn pairs<I: Iterator<Item = u128>>(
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

    /// Values that fit the definitions and have nothing else in common, large ones or small ones. What holds for these as
    /// well is no news. That there are at least four left, `4 <= n - i`, is so for most large numbers.
    fn any(&self, defs: &[Def], seed: u64, small: bool) -> Sample {
        let sp = mix(seed) & !15;
        let mut values: Vec<u128> = vec![];
        let mut at: BTreeMap<(Side, Item), usize> = BTreeMap::new();
        for (n, d) in defs.iter().enumerate() {
            let known = d.is.as_ref().and_then(|v| v.eval(sp, &|s, i| at.get(&(s, i)).map(|n| values[*n])));
            let r = mix(seed << 32 | n as u64);
            let free = if small { u128::from(r % 8) } else { u128::from(r) << 64 | u128::from(mix(r)) };
            values.push(known.unwrap_or(free) & mask(d.item.width()));
            at.insert((d.side, d.item), n);
        }
        Sample { sp, values }
    }

    fn facts(&self, free: &[usize], hints: &Hints, r: &mut Relation) {
        let Hints { compared, numbers, exprs, masks, tests } = hints;
        let item = |n: usize| Value::Item(self.items[n].0, self.items[n].1);
        let mut facts: Vec<Fact> = vec![];
        let mut push = |f: Fact| {
            if facts.len() < FACTS && !self.banned_facts.contains(&f.to_string()) {
                facts.push(f);
            }
        };
        if self.samples.is_empty() && self.at != [0, 0] {
            // Perhaps nothing ever comes here. If the solver finds a way, that is the first sample.
            push(Fact(CmpOp::Ne, Value::Const(1, 0), Value::Const(1, 0)));
            r.facts = facts;
            return;
        }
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
        let any: Vec<Sample> = (1..32).map(|k| self.any(&r.defs, k, k > 15)).collect();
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
            // All of the item, or a lower part: a value of 64 bits in a vector register, a byte in another.
            let fits = |v: &Value, h: u8| {
                let mut own = false;
                v.items(&mut |s, i| own |= (s, i) == self.items[n]);
                !own && v.width() == Some(h) && holds(v, h, &self.samples) && !holds(v, h, &any)
            };
            let part = |h: u8| if h == w { item(n) } else { Value::Extract(h - 1, 0, Box::new(item(n))) };
            let parts = || [128, 64, 32, 16, 8].into_iter().filter(|h| *h <= w && (w >= 64 || *h == w));
            let mut found = false;
            for side in Side::BOTH {
                let find = |h: u8| {
                    let hit = exprs.iter().zip(&sides).find(|(v, s)| **s == Some(side) && fits(v, h));
                    hit.map(|(v, _)| (h, v))
                };
                if let Some((h, v)) = parts().find_map(find) {
                    push(Fact(CmpOp::Eq, part(h), v.clone()));
                    found = true;
                }
            }
            if found || w > 64 {
                continue;
            }
            // The same of an item that is not the one in the code.
            let over = |h: u8| {
                let of = |b: &usize, (w, v): &(u8, Value)| {
                    let y = (*b != n && self.items[*b].1.width() == *w).then(|| with(v, &item(*b)))?;
                    fits(&y, h).then_some(y)
                };
                free.iter().find_map(|b| masks.iter().find_map(|v| of(b, v)))
            };
            if let Some(v) = over(w) {
                push(Fact(CmpOp::Eq, item(n), v));
            } else if w == 64
                && d.is.is_none()
                && let Some(v) = over(32)
            {
                // Numbers of 32 bits, whatever stands above them.
                push(Fact(CmpOp::Eq, part(32), v));
            }
        }
        // Sums, and the values in them that are not items: `n >> 2`, from which a counter goes down.
        let mut bounds: Vec<Value> = vec![];
        if self.samples.len() >= 4 {
            for w in [64, 32] {
                for Linear { left, right, made } in self.linear(&live, masks, w) {
                    let holds = |all: &[Sample]| all.iter().all(|s| value(&left, s) == value(&right, s));
                    if holds(&self.samples) && !holds(&any) {
                        push(Fact(CmpOp::Eq, left.clone(), right.clone()));
                        for v in made {
                            if !bounds.contains(&v) {
                                bounds.push(v);
                            }
                        }
                    }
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
                let apart = |h: u8| {
                    let of = |s: &Sample| s.values[*a].wrapping_sub(s.values[*b]) & mask(h);
                    let c = self.samples.first().map(of)?;
                    self.samples.iter().all(|s| of(s) == c).then_some((h, c))
                };
                let halves = [32, 16, 8].into_iter().filter(|h| *h < w && varies(*h));
                if let Some((h, c)) = halves.into_iter().find_map(apart) {
                    let b = if c == 0 { low(*b, h) } else { bin(Op::Add, low(*b, h), Value::Const(h, c)) };
                    push(Fact(CmpOp::Eq, low(*a, h), b));
                }
            }
        }
        // A counter that goes up in fours, or a pointer to words.
        for n in live.iter().copied().filter(|n| (8..=64).contains(&self.items[*n].1.width())) {
            let differ = self.samples.iter().fold(0, |d, s| d | s.values[n] ^ self.samples[0].values[n]);
            let bits = u8::try_from(differ.trailing_zeros()).unwrap_or(u8::MAX);
            if (1..self.items[n].1.width()).contains(&bits) {
                push(Fact(CmpOp::Eq, low(n, bits), Value::Const(bits, self.samples[0].values[n] & mask(bits))));
            }
        }
        let used: Vec<usize> = live.iter().copied().filter(|n| roots.contains(&self.items[*n])).collect();
        // An item that is compared may always be the same number here, such as a counter before the first round.
        let constant = |d: &Def| match d.is {
            Some(Value::Const(_, c)) if compared.contains(&(d.side, d.item)) => Some(c),
            _ => None,
        };
        let numbers: BTreeSet<u128> = r.defs.iter().filter_map(constant).chain(numbers.iter().copied()).collect();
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
                    if (k != 0 || pair[0] == CmpOp::Slt)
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
        let mut more: Vec<[Value; 2]> = vec![];
        for v in bounds.iter().take(4) {
            let fits = used.iter().filter(|n| Some(self.items[**n].1.width()) == v.width());
            more.extend(fits.map(|n| [item(*n), v.clone()]));
        }
        for [a, b] in tests.iter().chain(&more) {
            let Some(w) = a.width() else { continue };
            let both = |s: &Sample| Some([value(a, s)?, value(b, s)?]);
            let (Some(seen), Some(other)) = (
                self.samples.iter().map(both).collect::<Option<Vec<_>>>(),
                any.iter().map(both).collect::<Option<Vec<_>>>(),
            ) else {
                continue;
            };
            let news = |op: CmpOp, flip: bool| {
                let holds = |[x, y]: &[u128; 2]| if flip { eval::cmp(op, w, *y, *x) } else { eval::cmp(op, w, *x, *y) };
                seen.iter().all(holds) && !other.iter().all(holds)
            };
            if news(CmpOp::Eq, false) {
                push(Fact(CmpOp::Eq, a.clone(), b.clone()));
                continue;
            }
            for pair in ops.chunks(2) {
                if let Some(op) = pair.iter().find(|op| news(**op, false)) {
                    push(Fact(*op, a.clone(), b.clone()));
                }
                if let Some(op) = pair.iter().find(|op| news(**op, true)) {
                    push(Fact(*op, b.clone(), a.clone()));
                }
            }
            if news(CmpOp::Ne, false) {
                push(Fact(CmpOp::Ne, a.clone(), b.clone()));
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

/// For columns that are sums of others modulo `2^w` in all rows: the number of the column, and the others with their
/// factors. Nothing if there are too few rows to tell that this is no accident.
fn sums(mut left: Vec<Vec<u128>>, w: u8) -> Vec<(usize, Vec<(usize, u128)>)> {
    let m = mask(w);
    let zeros = |x: u128| u8::try_from(x.trailing_zeros()).unwrap_or(w).min(w);
    left.sort_unstable();
    left.dedup();
    left.retain(|r| r.iter().any(|x| *x != 0));
    let (total, n) = (left.len(), left.first().map_or(0, Vec::len));
    // Each step takes the number that divides most others, so that all of what is left is divided by it. A column that
    // comes first is preferred.
    let mut pivots: Vec<(usize, Vec<u128>)> = vec![];
    while let Some((_, c, k)) = (0..left.len())
        .flat_map(|k| (0..n).map(move |c| (c, k)))
        .filter(|(c, k)| left[*k][*c] != 0)
        .map(|(c, k)| (zeros(left[k][c]), c, k))
        .min()
    {
        let p = left.swap_remove(k);
        let z = zeros(p[c]);
        let odd = inverse(p[c] >> z);
        for r in &mut left {
            let f = (r[c] >> z).wrapping_mul(odd);
            for (x, y) in r.iter_mut().zip(&p) {
                *x = x.wrapping_sub(f.wrapping_mul(*y)) & m;
            }
        }
        left.retain(|r| r.iter().any(|x| *x != 0));
        pivots.push((c, p));
    }
    if total < pivots.len() + 2 {
        return vec![];
    }
    let mut out = vec![];
    for k in (0..n).filter(|k| !pivots.iter().any(|p| p.0 == *k)) {
        let mut factors = vec![0u128; n];
        for (c, p) in pivots.iter().rev() {
            let others = (0..n).filter(|i| i != c);
            let rest = others.fold(p[k], |x, i| x.wrapping_sub(p[i].wrapping_mul(factors[i]))) & m;
            let z = zeros(p[*c]);
            let known = w - z;
            let f = (rest >> z).wrapping_mul(inverse(p[*c] >> z)) & mask(known);
            // Minus four rather than a large number, where the upper bits do not matter.
            factors[*c] = eval::signed(known, f) as u128 & m;
        }
        out.push((k, factors.into_iter().enumerate().filter(|f| f.1 != 0).collect()));
    }
    out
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
    fn sums_are_found() {
        let m = mask(64);
        // n = i + 4 * k + r, with a column that has nothing to do with it, and one that is twice another.
        let row = |s: u64| {
            let [i, k, r, x] = [1, 2, 3, 4].map(|n| u128::from(mix(s << 8 | n)));
            let (i, k) = (i << 2 & m, k >> 40);
            vec![x, i.wrapping_add(k * 4).wrapping_add(r & 3) & m, k, r & 3, i, (x * 2) & m]
        };
        let rows: Vec<Vec<u128>> = (0..12).map(row).collect();
        let minus = |x: u128| x.wrapping_neg() & m;
        let found = vec![(4, vec![(1, 1), (2, minus(4)), (3, minus(1))]), (5, vec![(0, 2)])];
        assert_eq!(sums(rows.clone(), 64), found);
        // Not enough rows.
        assert_eq!(sums(rows[..5].to_vec(), 64), vec![]);
        assert_eq!(sums(vec![], 64), vec![]);
        // One row does not fit.
        let mut bad = rows;
        bad[7][4] ^= 1 << 63;
        assert_eq!(sums(bad, 64), vec![(5, vec![(0, 2)])]);
    }

    #[test]
    fn a_sum_with_even_numbers_only() {
        // x = 2 * a - 6 * b where a and b go in fours: the factors are known but for their upper bits.
        let row = |s: u64| {
            let (a, b) = (u128::from(mix(s)) << 2 & mask(32), u128::from(mix(!s)) << 2 & mask(32));
            vec![a, b, a.wrapping_mul(2).wrapping_sub(b.wrapping_mul(6)) & mask(32)]
        };
        let rows: Vec<Vec<u128>> = (1..9).map(row).collect();
        assert_eq!(sums(rows, 32), vec![(2, vec![(0, 2), (1, 6u128.wrapping_neg() & mask(32))])]);
    }

    #[test]
    fn a_place_that_nothing_came_to() {
        let p = Place { at: [1, 1], ..Place::default() };
        assert_eq!(p.relation(&Hints::default()).facts.len(), 1);
        let entry = Place { at: [0, 0], ..Place::default() };
        assert_eq!(entry.relation(&Hints::default()), Relation::default());
    }

    #[test]
    fn affine_maps_are_found() {
        let ys: Vec<u128> = (0..9).map(|x| x * 5 + 2).collect();
        let xs: Vec<u128> = ys.iter().map(|y| y.wrapping_mul(0x37).wrapping_sub(9) & 0xffff_ffff).collect();
        assert_eq!(affine(&xs, &ys, 32), Some((0x37, 0xffff_fff7)));
    }
}
