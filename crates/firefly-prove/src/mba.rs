//! A normal form for expressions that mix arithmetic and bitwise operations (MBA).
//!
//! A solver turns a multiplication into thousands of gates and then cannot see that two of them are the same. Here a
//! term of width `w` becomes a polynomial modulo 2^w. Its indeterminates are conjunctions `a & b & .. & mask` of atoms
//! (variables, and everything that is neither arithmetic nor bitwise). A bitwise function works on each bit position
//! alone, and on one position it is an integer polynomial in the bits: `~p = 1 - p`, `p & q = p*q`,
//! `p | q = p + q - p*q`, `p ^ q = p + q - 2*p*q`. Taken 2^i times for position i and summed up, this is a linear
//! combination of the indeterminates. Sums and products are those of polynomials. Arithmetic inside a bitwise operation
//! becomes an atom that is named by its own normal form.
//!
//! Every step is an identity for all values, so two terms with the same normal form are equal. Two terms with different
//! normal forms may be equal as well.

use std::collections::{BTreeMap, HashMap};

use firefly_ir::{BinOp, CmpOp, UnOp, Width, eval, mask};

use crate::term::{MEM, Node, T, Terms};

/// Conjunctions of more atoms are not looked into: a table has two to this many entries.
const ATOMS: usize = 6;
const MONOMIALS: usize = 256;
const DEGREE: usize = 8;
/// So many quotients in a sum are looked at to find out whether it is a remainder.
const QUOTIENTS: usize = 4;
/// So many nodes are brought into normal form for one question, and so much is done for that, counted in steps of about
/// a nanosecond. No clock may decide here: the same question has to come out the next time.
const STEPS: usize = 60_000;
const WORK: usize = 1_000_000_000;
/// So many layers of sums inside of bitwise operations are cut or extended at once.
const NESTED: usize = 150;

/// A conjunction of atoms (sorted, none twice) and a mask.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Gen {
    atoms: Vec<T>,
    mask: u128,
}

/// Coefficients by monomial, none of them 0. A monomial is a sorted product; the empty one is the constant.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Poly {
    w: Width,
    terms: BTreeMap<Vec<Gen>, u128>,
}

/// A bitwise function of some atoms: for each choice of all zeros or all ones for the atoms (bit `i` of the index for
/// atom `i`) its value.
#[derive(Clone, Debug)]
struct Table {
    atoms: Vec<T>,
    rows: Vec<u128>,
}

impl Poly {
    fn int(w: Width, v: u128) -> Poly {
        let mut p = Poly { w, terms: BTreeMap::new() };
        p.add(vec![], v);
        p
    }

    fn add(&mut self, m: Vec<Gen>, c: u128) {
        let old = self.terms.get(&m).copied().unwrap_or(0);
        let new = old.wrapping_add(c) & mask(self.w);
        if new == 0 {
            self.terms.remove(&m);
        } else {
            self.terms.insert(m, new);
        }
    }

    fn plus(&self, o: &Poly, k: u128) -> Poly {
        let mut p = self.clone();
        for (m, c) in &o.terms {
            p.add(m.clone(), c.wrapping_mul(k));
        }
        p
    }

    fn scale(&self, k: u128) -> Poly {
        Poly { w: self.w, terms: BTreeMap::new() }.plus(self, k)
    }

    fn constant(&self) -> u128 {
        self.terms.get(&vec![]).copied().unwrap_or(0)
    }
}

/// Brings terms of one graph into normal form.
#[derive(Default)]
pub struct Normal {
    polys: HashMap<T, Poly>,
    /// The term that is made of the normal form.
    canon: HashMap<T, T>,
    steps: usize,
    work: usize,
    /// Questions inside of questions.
    depth: u8,
    /// How deep small terms are unfolded just now.
    nested: usize,
}

/// Two terms that the normal form found to be equal: what was there, and what took its place.
pub type Merge = (T, T);

impl Normal {
    pub fn new() -> Normal {
        Normal::default()
    }

    /// A new question, with all steps to spend.
    pub fn begin(&mut self) {
        (self.steps, self.work) = (0, 0);
    }

    /// Whether the two terms have the same normal form. Then they are equal for all values.
    pub fn equal(&mut self, t: &mut Terms, a: T, b: T) -> bool {
        a == b || (t.width(a) == t.width(b) && self.of(t, a) == self.of(t, b))
    }

    /// The same terms, with every subterm replaced by the cheapest one seen that has its normal form; and the
    /// replacements that were made.
    pub fn shrink(&mut self, t: &mut Terms, roots: &[T]) -> (Vec<T>, Vec<Merge>) {
        let mut best: HashMap<T, (u64, T)> = HashMap::new();
        let mut cost: HashMap<T, u64> = HashMap::new();
        let mut new: HashMap<T, T> = HashMap::new();
        let mut merges = vec![];
        for x in t.reachable(roots) {
            let one: HashMap<T, T> = t.children_of(x).iter().map(|c| (*c, new[c])).collect();
            let y = t.replace_children(x, &one);
            let mut put = y;
            if t.width(x) != MEM && t.width(x) > 0 && !matches!(t.node(y), Node::Const(..) | Node::Var(..)) {
                let c = self.of(t, y);
                let (mine, other) = (price(t, y, &mut cost), price(t, c, &mut cost));
                let (p, r) = best.entry(c).or_insert((other, c));
                if mine < *p {
                    (*p, *r) = (mine, y);
                }
                if *r != y {
                    merges.push((y, *r));
                }
                put = *r;
            }
            new.insert(x, put);
        }
        (roots.iter().map(|r| new[r]).collect(), merges)
    }

    /// Two addresses with the same lower half are mostly the same: one side counts in 32 bits and the other one in 64, and
    /// no run comes to where that matters. Here one takes the place of the other, and that they are the same becomes a
    /// part of the goal. So the goal holds wherever the result does.
    pub fn addresses(&mut self, t: &mut Terms, goal: T) -> T {
        let mut first: HashMap<T, T> = HashMap::new();
        let mut new: HashMap<T, T> = HashMap::new();
        let mut all = t.bool(true);
        for x in t.reachable(&[goal]) {
            let mut y = t.replace_children(x, &new);
            if let Node::Select(_, a) | Node::Store(_, a, _) = t.node(y) {
                let low = t.extract(31, 0, a);
                let b = *first.entry(self.form(t, low)).or_insert(a);
                if a != b {
                    let same = t.eq(a, b);
                    all = t.and(all, same);
                    y = t.replace_children(y, &HashMap::from([(a, b)]));
                }
            }
            new.insert(x, y);
        }
        t.and(all, new[&goal])
    }

    /// The term made of the normal form. It is equal to the given one.
    pub fn form(&mut self, t: &mut Terms, x: T) -> T {
        self.of(t, x)
    }

    fn of(&mut self, t: &mut Terms, x: T) -> T {
        // Without recursion: a term waits until its parts are done.
        let mut todo = vec![x];
        while let Some(y) = todo.last().copied() {
            if self.canon.contains_key(&y) {
                todo.pop();
                continue;
            }
            self.steps += 1;
            if self.steps > STEPS || self.work > WORK || t.width(y) == MEM {
                self.canon.insert(y, y);
                todo.pop();
                continue;
            }
            let missing: Vec<T> = t.children_of(y).into_iter().filter(|c| !self.canon.contains_key(c)).collect();
            if !missing.is_empty() {
                todo.extend(missing);
                continue;
            }
            todo.pop();
            let kids: HashMap<T, T> = t.children_of(y).iter().map(|c| (*c, self.canon[c])).collect();
            let r = match self.arithmetic(t, y, &kids) {
                Some(p) => self.build(t, p),
                None => {
                    // The operator with its operands in normal form. If a simplification makes something else of
                    // it, that may be arithmetic again, but it is equal, and that is enough.
                    let r = if let Node::Cmp(CmpOp::Eq, a, b) = t.node(y) {
                        self.equation(t, kids[&a], kids[&b])
                    } else {
                        None
                    };
                    let r = r.unwrap_or_else(|| t.replace_children(y, &kids));
                    self.canon.get(&r).copied().unwrap_or(r)
                }
            };
            self.canon.insert(y, r);
            self.canon.entry(r).or_insert(r);
        }
        self.canon[&x]
    }

    /// The polynomial of a term that is in normal form already.
    fn poly(&mut self, t: &mut Terms, x: T) -> Poly {
        if let Some(p) = self.polys.get(&x) {
            self.work += 50 * p.terms.len();
            return p.clone();
        }
        let w = t.width(x);
        if let Some(c) = t.as_int(x) {
            return Poly::int(w, c);
        }
        let g = Gen { atoms: vec![x], mask: possible(t, x) };
        Poly { w, terms: BTreeMap::from([(vec![g], 1)]) }
    }

    fn arithmetic(&mut self, t: &mut Terms, x: T, kids: &HashMap<T, T>) -> Option<Poly> {
        let w = t.width(x);
        let p = match t.node(x) {
            Node::Un(UnOp::Neg, a) => self.poly(t, kids[&a]).scale(u128::MAX),
            Node::Un(UnOp::Not, a) => {
                let a = self.poly(t, kids[&a]);
                Poly::int(w, u128::MAX).plus(&a, u128::MAX)
            }
            Node::Bin(op, a, b) => {
                let (a, b) = (kids[&a], kids[&b]);
                match op {
                    BinOp::Add | BinOp::Sub => {
                        let (a, b) = (self.poly(t, a), self.poly(t, b));
                        a.plus(&b, if op == BinOp::Add { 1 } else { u128::MAX })
                    }
                    BinOp::Mul => {
                        let (a, b) = (self.poly(t, a), self.poly(t, b));
                        product(&a, &b, &mut self.work)?
                    }
                    BinOp::Shl => {
                        let k = t.as_int(b)?;
                        self.poly(t, a).scale(if k < u128::from(w) { 1 << k } else { 0 })
                    }
                    BinOp::And | BinOp::Or | BinOp::Xor => {
                        let (a, b) = (self.table(t, a), self.table(t, b));
                        let c = combine([&a, &b], &mut self.work, |x, y| eval::bin(op, w, x, y))?;
                        self.sum(t, &c, w)
                    }
                    BinOp::UDiv => self.divided(t, a, t.as_int(b)?, w)?,
                    BinOp::URem => match t.as_int(b) {
                        Some(d) => {
                            let q = self.divided(t, a, d, w)?;
                            self.poly(t, a).plus(&q, d.wrapping_neg())
                        }
                        // By zero the quotient is all ones and the remainder `a`, and that times zero is nothing.
                        None => {
                            let q = t.bin(BinOp::UDiv, a, b);
                            let q = self.known(t, q)?;
                            let (a, b, q) = (self.poly(t, a), self.poly(t, b), self.poly(t, q));
                            a.plus(&product(&q, &b, &mut self.work)?, u128::MAX)
                        }
                    },
                    BinOp::LShr => {
                        let k = u8::try_from(t.as_int(b)?).ok().filter(|k| *k < w)?;
                        if let Some(q) = self.quotient(t, x, k, w) {
                            return Some(q);
                        }
                        let a = self.bits(t, a)?;
                        let n = t.int(w, k.into());
                        self.moved(t, &a, w, &|t, a| t.bin(BinOp::LShr, a, n), &|m| m >> k)?
                    }
                    _ => return None,
                }
            }
            Node::Extract(hi, 0, a) => {
                // Cutting off upper bits goes through sums, products and bitwise functions alike.
                let whole = kids[&a];
                let a = self.poly(t, whole);
                if a.terms.keys().any(|m| m.iter().any(|g| g.atoms.contains(&whole))) {
                    // The lower bits of an atom are an atom.
                    return None;
                }
                let mut p = Poly { w, terms: BTreeMap::new() };
                for (m, c) in &a.terms {
                    let mut part = Poly::int(w, *c);
                    for g in m {
                        let mut atoms = vec![];
                        for x in &g.atoms {
                            atoms.push(self.cut(t, *x, hi)?);
                        }
                        let g = self.conjunction(t, atoms, g.mask & mask(w), w)?;
                        part = product(&part, &g, &mut self.work)?;
                    }
                    p = p.plus(&part, 1);
                }
                p
            }
            Node::Extract(hi, lo, a) => {
                if let Some(q) = self.quotient(t, x, lo, w) {
                    return Some(q);
                }
                let whole = kids[&a];
                match self.bits(t, whole) {
                    Some(a) => self.moved(t, &a, w, &|t, a| t.extract(hi, lo, a), &|m| m >> lo & mask(w))?,
                    // Of a sum the bits above the slice do not matter, so they are cut off first.
                    None if hi + 1 < t.width(whole) => {
                        let low = self.cut(t, whole, hi)?;
                        let y = t.extract(hi, lo, low);
                        let y = self.known(t, y)?;
                        self.poly(t, y)
                    }
                    None => return None,
                }
            }
            Node::Zext(_, a) => {
                if let Some(p) = self.remainder(t, kids[&a], w) {
                    return Some(p);
                }
                let a = self.bits(t, kids[&a])?;
                self.moved(t, &a, w, &|t, a| t.zext(w, a), &|m| m)?
            }
            Node::Sext(_, a) => {
                let from = t.width(a);
                let a = self.bits(t, kids[&a])?;
                self.moved(t, &a, w, &|t, a| t.sext(w, a), &|m| eval::signed(from, m) as u128 & mask(w))?
            }
            Node::Concat(a, b) => {
                let low = t.width(b);
                let (a, b) = (t.zext(w, kids[&a]), t.zext(w, kids[&b]));
                let (a, b) = (self.known(t, a)?, self.known(t, b)?);
                self.poly(t, b).plus(&self.poly(t, a), 1 << low)
            }
            _ => return None,
        };
        (p.terms.len() <= MONOMIALS).then(|| self.tidy(t, p))
    }

    /// An equation says that a difference is zero, and that has one form however it is written. Nothing where what is there
    /// is simpler: with a remainder on one side, or with bitwise operations.
    fn equation(&mut self, t: &mut Terms, a: T, b: T) -> Option<T> {
        let w = t.width(a);
        if w < 2 || w == MEM {
            return None;
        }
        let (a, b) = (self.poly(t, a), self.poly(t, b));
        let p = self.tidy(t, a.plus(&b, u128::MAX));
        for p in [&p, &p.scale(u128::MAX)] {
            if let Some(of) = self.divides(t, p) {
                let r = self.left_over(t, of, t.width(of[2]))?;
                let (r, zero) = (self.sum_of(t, r), t.int(t.width(of[2]), 0));
                return Some(t.eq(r, zero));
            }
        }
        let whole = |g: &Gen| matches!(g.atoms[..], [a] if g.mask == possible(t, a) & mask(w));
        if !p.terms.keys().flatten().all(whole) || [&a, &b].into_iter().any(|p| self.divides(t, p).is_some()) {
            return None;
        }
        // The first product has the smaller one of the two factors, and what is subtracted then goes to the other side.
        let small = |c: u128| c <= c.wrapping_neg() & mask(w);
        let first = p.terms.iter().find(|(m, _)| !m.is_empty());
        let p = if first.is_none_or(|(_, c)| small(*c)) { p } else { p.scale(u128::MAX) };
        let (mut left, mut right) = (Poly::int(w, 0), Poly::int(w, 0));
        for (m, c) in p.terms {
            if !m.is_empty() && small(c) {
                left.add(m, c);
            } else {
                right.add(m, c.wrapping_neg() & mask(w));
            }
        }
        let (left, right) = (self.build(t, left), self.build(t, right));
        Some(t.eq(left, right))
    }

    /// The quotient of a term and a constant, in `w` bits.
    fn divided(&mut self, t: &mut Terms, x: T, d: u128, w: Width) -> Option<Poly> {
        if d < 2 || d.is_power_of_two() {
            return None;
        }
        let (mut x, mut d) = (x, d);
        let mut n = bits(possible(t, x));
        // Dividing by 2^k first and by d then is dividing by 2^k * d.
        loop {
            let (y, k, most) = match t.node(x) {
                Node::Zext(_, y) => (y, 0, n),
                Node::Extract(h, k, y) => (y, k, h + 1),
                Node::Bin(BinOp::LShr, y, k) => {
                    let Ok(k) = u8::try_from(t.as_int(k)?) else { break };
                    (y, k, n.saturating_add(k).min(t.width(y)))
                }
                _ => break,
            };
            let more = d << (k & 127);
            if k > 127 || more >> k != d {
                return Some(Poly::int(w, 0));
            }
            (x, d) = (y, more);
            n = most.min(bits(possible(t, y))).min(n.saturating_add(k));
        }
        if n == 0 || d > mask(n) {
            return Some(Poly::int(w, 0));
        }
        let low = t.extract(n - 1, 0, x);
        let low = self.known(t, low)?;
        let by = t.int(n, d);
        let q = t.bin(BinOp::UDiv, low, by);
        self.canon.entry(q).or_insert(q);
        let q = if w >= n { t.zext(w, q) } else { t.extract(w - 1, 0, q) };
        let q = self.known(t, q)?;
        Some(self.poly(t, q))
    }

    /// The extension of `u - d * (u / d)`. It lies between 0 and `u`, also if `d` is zero, so it is the same in more
    /// bits.
    fn remainder(&mut self, t: &mut Terms, a: T, w: Width) -> Option<Poly> {
        let p = self.polys.get(&a)?.clone();
        let of = self.divides(t, &p)?;
        self.left_over(t, of, w)
    }

    /// The dividend, the divisor and the quotient, if a polynomial is a remainder.
    fn divides(&mut self, t: &mut Terms, p: &Poly) -> Option<[T; 3]> {
        if p.terms.len() < 2 {
            // The quotient itself, or something else that is no difference.
            return None;
        }
        let mut tried = 0;
        for g in p.terms.keys().flatten() {
            let [atom] = g.atoms.as_slice() else { continue };
            let q = if let Node::Zext(_, q) = t.node(*atom) { q } else { *atom };
            let Node::Bin(BinOp::UDiv, u, d) = t.node(q) else { continue };
            tried += 1;
            if tried > QUOTIENTS {
                return None;
            }
            if self.left_over(t, [u, d, q], p.w)? == *p {
                return Some([u, d, q]);
            }
        }
        None
    }

    /// `u - q * d` in `w` bits.
    fn left_over(&mut self, t: &mut Terms, of: [T; 3], w: Width) -> Option<Poly> {
        let mut wide = of.map(|x| {
            let x = t.zext(w, x);
            let x = self.known(t, x)?;
            Some(self.poly(t, x))
        });
        let [u, d, q] = &mut wide;
        let r = u.take()?.plus(&product(q.as_ref()?, d.as_ref()?, &mut self.work)?, u128::MAX);
        Some(self.tidy(t, r))
    }

    /// Compilers divide by a constant with a product and a shift. For `x < 2^n` and `0 <= m * d - 2^s <= 2^(s - n)`,
    /// `x * m / 2^s` is `x / d` plus less than `1 / d`, so both have the same whole part.
    ///
    /// `y` is a shift or a slice that starts at bit `k`.
    fn quotient(&mut self, t: &mut Terms, y: T, k: u8, w: Width) -> Option<Poly> {
        let (Node::Bin(BinOp::LShr, a, _) | Node::Extract(_, _, a)) = t.node(y) else { return None };
        let (x, m, s) = match self.scaled(t, a) {
            Some((x, m)) => (x, m, u32::from(k)),
            None => {
                let (x, m, s) = self.averaged(t, a)?;
                (x, m, s + u32::from(k))
            }
        };
        let n = u32::from(bits(possible(t, x)));
        if s < n || s > 126 || m < 2 || m.is_power_of_two() {
            return None;
        }
        let d = (1u128 << s).div_ceil(m);
        let over = m.checked_mul(d)? - (1 << s);
        if over > 1 << (s - n) {
            return None;
        }
        self.divided(t, x, d, w)
    }

    /// `x * m` as the two factors, if the product does not leave the width.
    fn scaled(&mut self, t: &mut Terms, a: T) -> Option<(T, u128)> {
        let a = *self.canon.get(&a)?;
        let p = self.poly(t, a);
        let (one, m) = p.terms.first_key_value()?;
        let ([g], 1) = (one.as_slice(), p.terms.len()) else { return None };
        if g.atoms.len() != 1 || g.mask.checked_mul(*m)? > mask(p.w) {
            return None;
        }
        let x = Poly { w: p.w, terms: BTreeMap::from([(one.clone(), 1)]) };
        let m = *m;
        Some((self.build(t, x), m))
    }

    /// `q + (x - q) / 2` with `q = x * m / 2^j`: the way around a factor that has one bit too many. This is
    /// `x * (2^j + m) / 2^(j + 1)`. Returns `x`, `2^j + m` and `j + 1`.
    fn averaged(&mut self, t: &mut Terms, a: T) -> Option<(T, u128, u32)> {
        let Node::Bin(BinOp::Add, p, q) = t.node(a) else { return None };
        for (q, half) in [(p, q), (q, p)] {
            let inner = |t: &Terms, x: T| match t.node(x) {
                Node::Zext(_, y) => y,
                _ => x,
            };
            let rest = match t.node(inner(t, half)) {
                Node::Bin(BinOp::LShr, r, k) if t.as_int(k) == Some(1) => r,
                Node::Extract(h, 1, r) if h + 1 == t.width(r) => r,
                _ => continue,
            };
            let (product, j, top) = match t.node(inner(t, q)) {
                Node::Bin(BinOp::LShr, r, k) => (r, u8::try_from(t.as_int(k)?).ok()?, t.width(r) - 1),
                Node::Extract(h, j, r) => (r, j, h),
                _ => continue,
            };
            let Some((x, m)) = self.scaled(t, product) else { continue };
            // The quotient is not above x, so it fits if x does.
            let n = bits(possible(t, x));
            if j > 100 || j > top || m > 1 << j || n > t.width(rest) || n > t.width(a) || top - j + 1 < n {
                continue;
            }
            let low =
                |t: &mut Terms, x: T, w: Width| if t.width(x) > w { t.extract(w - 1, 0, x) } else { t.zext(w, x) };
            let w = t.width(rest);
            let (x_low, q_low) = (low(t, x, w), low(t, q, w));
            let expected = t.bin(BinOp::Sub, x_low, q_low);
            if self.depth > 4 {
                return None;
            }
            self.depth += 1;
            let same = self.equal(t, expected, rest);
            self.depth -= 1;
            if same {
                return Some((x, (1 << j) + m, u32::from(j) + 1));
            }
        }
        None
    }

    /// The normal form of a small term that was just made from terms in normal form.
    fn known(&mut self, t: &mut Terms, x: T) -> Option<T> {
        if let Some(c) = self.canon.get(&x) {
            return Some(*c);
        }
        if self.nested >= NESTED {
            return None;
        }
        self.nested += 1;
        let r = self.unfold(t, x);
        self.nested -= 1;
        r
    }

    fn unfold(&mut self, t: &mut Terms, x: T) -> Option<T> {
        let kids = t.children_of(x);
        if kids.iter().any(|k| self.canon.get(k) != Some(k)) {
            return None;
        }
        let same: HashMap<T, T> = kids.iter().map(|k| (*k, *k)).collect();
        // The operator is an extension, a slice or a shift, and below it there is one level less each time.
        let r = match t.node(x) {
            Node::Zext(..) | Node::Sext(..) | Node::Extract(..) => match self.arithmetic(t, x, &same) {
                Some(p) => self.build(t, p),
                None => x,
            },
            _ => x,
        };
        self.canon.insert(x, r);
        self.canon.entry(r).or_insert(r);
        Some(r)
    }

    /// The lower bits of an atom.
    fn cut(&mut self, t: &mut Terms, x: T, hi: u8) -> Option<T> {
        let y = t.extract(hi, 0, x);
        self.known(t, y)
    }

    /// A conjunction of terms in normal form as a polynomial.
    fn conjunction(&mut self, t: &mut Terms, atoms: Vec<T>, m: u128, w: Width) -> Option<Poly> {
        let mut c = Table { atoms: vec![], rows: vec![m] };
        for a in atoms {
            let a = self.table(t, a);
            c = combine([&c, &a], &mut self.work, |x, y| x & y)?;
        }
        Some(self.sum(t, &c, w))
    }

    /// A bitwise function after an operation that moves bits without mixing them.
    fn moved(
        &mut self,
        t: &mut Terms,
        a: &Table,
        w: Width,
        atom: &dyn Fn(&mut Terms, T) -> T,
        row: &dyn Fn(u128) -> u128,
    ) -> Option<Poly> {
        // An operation on an atom alone stays what it is; it would only be named by itself.
        let mut parts = vec![];
        for x in &a.atoms {
            let y = atom(t, *x);
            // Lower bits that are extended again are those of the whole value under a mask.
            if let Node::Zext(_, z) = t.node(y)
                && let Node::Extract(_, 0, whole) = t.node(z)
                && t.width(whole) == w
                && self.canon.get(&whole) == Some(&whole)
                && !self.polys.contains_key(&whole)
            {
                let g = Gen { atoms: vec![whole], mask: possible(t, whole) & mask(t.width(z)) };
                self.polys.entry(y).or_insert(Poly { w, terms: BTreeMap::from([(vec![g], 1)]) });
            }
            parts.push(match self.canon.get(&y) {
                Some(c) => *c,
                None => {
                    self.canon.insert(y, y);
                    y
                }
            });
        }
        // f(a, b) = OR over the choices of (row & a-or-not-a & b-or-not-b).
        let mut out = Table { atoms: vec![], rows: vec![0] };
        for (i, r) in a.rows.iter().enumerate() {
            let mut c = Table { atoms: vec![], rows: vec![row(*r)] };
            for (k, x) in parts.iter().enumerate() {
                let x = self.table(t, *x);
                let on = i >> k & 1 == 1;
                c = combine([&c, &x], &mut self.work, |p, q| p & if on { q } else { !q & mask(w) })?;
            }
            out = combine([&out, &c], &mut self.work, |p, q| p | q)?;
        }
        Some(self.sum(t, &out, w))
    }

    /// A term in normal form as a bitwise function, if it is one of more than itself or a simple one.
    fn bits(&mut self, t: &mut Terms, x: T) -> Option<Table> {
        let p = self.poly(t, x);
        table_of(&p, &mut self.work)
    }

    /// Any term in normal form as a bitwise function, if need be of itself.
    fn table(&mut self, t: &mut Terms, x: T) -> Table {
        let p = self.poly(t, x);
        if let Some(b) = table_of(&p, &mut self.work) {
            return b;
        }
        let w = p.w;
        if let Some(b) = self.shifted(t, &p) {
            return b;
        }
        // Of a sum and its complement only one becomes an atom.
        let not = Poly::int(w, u128::MAX).plus(&p, u128::MAX);
        let sign = |p: &Poly| p.terms.iter().find(|(m, _)| !m.is_empty()).is_some_and(|(_, c)| c >> (w - 1) & 1 == 1);
        if sign(&p) && !sign(&not) {
            let n = self.build(t, not);
            return Table { atoms: vec![n], rows: vec![mask(w), 0] };
        }
        Table { atoms: vec![x], rows: vec![0, mask(w)] }
    }

    /// A bitwise function times a power of two, as a bitwise function of atoms that are shifted to the left.
    fn shifted(&mut self, t: &mut Terms, p: &Poly) -> Option<Table> {
        let k = p.terms.values().map(|c| c.trailing_zeros()).min().filter(|k| *k > 0)?;
        let q = Poly { w: p.w, terms: p.terms.iter().map(|(m, c)| (m.clone(), c >> k)).collect() };
        let mut b = table_of(&q, &mut self.work)?;
        let n = t.int(p.w, k.into());
        for a in &mut b.atoms {
            *a = t.bin(BinOp::Shl, *a, n);
            self.canon.entry(*a).or_insert(*a);
        }
        b.rows.iter_mut().for_each(|r| *r = *r << k & mask(p.w));
        // The order of the atoms gives the rows their meaning, and the numbers of the new ones may be in another.
        let mut out = Table { atoms: vec![], rows: vec![0] };
        for (i, r) in b.rows.iter().enumerate() {
            let mut c = Table { atoms: vec![], rows: vec![*r] };
            for (j, a) in b.atoms.iter().enumerate() {
                let x = Table { atoms: vec![*a], rows: vec![0, mask(p.w)] };
                let on = i >> j & 1 == 1;
                c = combine([&c, &x], &mut self.work, |p, q| p & if on { q } else { !q })?;
            }
            out = combine([&out, &c], &mut self.work, |p, q| p | q)?;
        }
        Some(out)
    }

    /// The polynomial of a bitwise function.
    fn sum(&mut self, t: &mut Terms, f: &Table, w: Width) -> Poly {
        let mut p = Poly::int(w, f.rows[0]);
        self.work += 200 * 3usize.pow(f.atoms.len() as u32);
        for set in 1..f.rows.len() {
            let atoms: Vec<T> = members(set).map(|i| f.atoms[i]).collect();
            let can = atoms.iter().fold(mask(w), |m, a| m & possible(t, *a));
            // Moebius: the coefficient of a conjunction is the alternating sum over its subsets.
            let mut sub = set;
            loop {
                let c = if (set.count_ones() - sub.count_ones()).is_multiple_of(2) { 1 } else { u128::MAX };
                let m = f.rows[sub] & can;
                if m != 0 {
                    p.add(vec![Gen { atoms: atoms.clone(), mask: m }], c);
                }
                if sub == 0 {
                    break;
                }
                sub = (sub - 1) & set;
            }
        }
        // Conjunctions of atoms that are all shifted to the left by the same number are shifted as a whole.
        let mut r = Poly { w, terms: BTreeMap::new() };
        for (m, c) in p.terms {
            match m.as_slice() {
                [g] if let Some((atoms, k)) = unshift(t, &g.atoms) => {
                    r.add(vec![Gen { atoms, mask: g.mask >> k }], c << k);
                }
                _ => r.add(m, c),
            }
        }
        let p = self.tidy(t, r);
        // An atom that is arithmetic and now stands alone is arithmetic again.
        let mut q = Poly { w, terms: BTreeMap::new() };
        for (m, c) in &p.terms {
            let whole = match m.as_slice() {
                [g] if g.atoms.len() == 1 && g.mask == possible(t, g.atoms[0]) => self.polys.get(&g.atoms[0]),
                _ => None,
            };
            match whole {
                Some(r) => q = q.plus(r, *c),
                None => q.add(m.clone(), *c),
            }
        }
        self.tidy(t, q)
    }

    /// Makes the coefficients unique.
    fn tidy(&mut self, t: &Terms, p: Poly) -> Poly {
        let w = p.w;
        let mut out = Poly { w, terms: BTreeMap::new() };
        // The coefficient of each bit position, for each conjunction that stands alone.
        let mut alone: BTreeMap<Vec<T>, Vec<(u128, u128)>> = BTreeMap::new();
        for (m, c) in p.terms {
            match m.as_slice() {
                [g] => alone.entry(g.atoms.clone()).or_default().push((g.mask, c)),
                _ => {
                    // Each factor is a multiple of a power of two, so the upper bits of the coefficient are lost.
                    let low: u32 = m.iter().map(|g| g.mask.trailing_zeros()).sum();
                    let left = u32::from(w).saturating_sub(low);
                    let c = if left == 0 { 0 } else { c & mask(left as u8) };
                    if c != 0 {
                        out.add(m, c);
                    }
                }
            }
        }
        for (atoms, parts) in alone {
            self.work += usize::from(w) * (4 + 2 * parts.len());
            let can = atoms.iter().fold(mask(w), |m, a| m & possible(t, *a));
            let mut groups: Vec<(u128, u128)> = vec![];
            for j in (0..w).filter(|j| can >> j & 1 == 1) {
                let c = parts.iter().filter(|(m, _)| m >> j & 1 == 1).fold(0u128, |s, (_, c)| s.wrapping_add(*c));
                let c = c & mask(w - j);
                if c == 0 {
                    continue;
                }
                match groups.iter_mut().find(|(_, d)| d & mask(w - j) == c) {
                    Some(g) => g.0 |= 1 << j,
                    None => groups.push((1 << j, c)),
                }
            }
            for (m, c) in groups {
                out.add(vec![Gen { atoms: atoms.clone(), mask: m }], c);
            }
        }
        out
    }

    /// The term of a polynomial. The same polynomial always gives the same term. A remainder is computed in as many bits
    /// as the division has.
    fn build(&mut self, t: &mut Terms, p: Poly) -> T {
        if let Some(of) = self.divides(t, &p)
            && t.width(of[2]) < p.w
            && let Some(small) = self.left_over(t, of, t.width(of[2]))
        {
            let r = self.sum_of(t, small);
            let r = t.zext(p.w, r);
            self.polys.entry(r).or_insert(p);
            self.canon.insert(r, r);
            return r;
        }
        self.sum_of(t, p)
    }

    fn sum_of(&mut self, t: &mut Terms, p: Poly) -> T {
        let w = p.w;
        let mut sum: Option<T> = None;
        for (m, c) in &p.terms {
            if m.is_empty() {
                continue;
            }
            let mut product: Option<T> = None;
            for g in m {
                let mut all = g.atoms[0];
                for a in &g.atoms[1..] {
                    all = t.and(all, *a);
                }
                let can = g.atoms.iter().fold(mask(w), |m, a| m & possible(t, *a));
                if g.mask != can {
                    let k = t.int(w, g.mask);
                    all = t.and(all, k);
                }
                product = Some(product.map_or(all, |p| t.bin(BinOp::Mul, p, all)));
            }
            let Some(x) = product else { continue };
            // A coefficient that is small when negated is subtracted.
            let minus = c.wrapping_neg() & mask(w);
            let (c, op) = if minus < *c && sum.is_some() { (minus, BinOp::Sub) } else { (*c, BinOp::Add) };
            let k = t.int(w, c);
            let x = t.bin(BinOp::Mul, x, k);
            sum = Some(match sum {
                None => x,
                Some(s) => t.bin(op, s, x),
            });
        }
        let r = match sum {
            None => t.int(w, p.constant()),
            Some(s) => t.add_int(s, p.constant()),
        };
        if t.as_int(r).is_none() {
            let trivial = p.terms.len() == 1
                && matches!(p.terms.first_key_value(), Some((m, 1)) if matches!(m.as_slice(), [g] if g.atoms == [r]));
            if !trivial {
                self.polys.entry(r).or_insert(p);
            }
        }
        self.canon.insert(r, r);
        r
    }
}

fn members(set: usize) -> impl Iterator<Item = usize> {
    (0..usize::BITS as usize).filter(move |i| set >> i & 1 == 1)
}

/// What is shifted to the left, and by how much, if it is the same for all atoms.
fn unshift(t: &Terms, atoms: &[T]) -> Option<(Vec<T>, u32)> {
    let mut by = None;
    let mut out = vec![];
    for a in atoms {
        let Node::Bin(BinOp::Shl, x, k) = t.node(*a) else { return None };
        let k = t.as_int(k)?;
        if k >= t.width(x).into() || by.is_some_and(|b| b != k) {
            return None;
        }
        by = Some(k);
        out.push(x);
    }
    out.sort_unstable();
    out.dedup();
    Some((out, by? as u32))
}

/// How many bits a number that fits the mask may have.
fn bits(mask: u128) -> Width {
    (128 - mask.leading_zeros()) as Width
}

/// The bits of a term that can be 1.
fn possible(t: &Terms, x: T) -> u128 {
    let w = t.width(x);
    match t.node(x) {
        Node::Zext(_, a) => mask(t.width(a)),
        Node::Bin(BinOp::LShr, _, b) => match t.as_int(b) {
            Some(k) if k < u128::from(w) => mask(w) >> k,
            _ => mask(w),
        },
        Node::Bin(BinOp::Shl, _, b) => match t.as_int(b) {
            Some(k) if k < u128::from(w) => mask(w) << k & mask(w),
            _ => mask(w),
        },
        Node::Bin(BinOp::And, _, b) => t.as_int(b).unwrap_or(mask(w)),
        _ => mask(w),
    }
}

fn product(a: &Poly, b: &Poly, work: &mut usize) -> Option<Poly> {
    let mut p = Poly { w: a.w, terms: BTreeMap::new() };
    for (m, c) in &a.terms {
        *work += 300 * b.terms.len();
        for (n, d) in &b.terms {
            let mut k: Vec<Gen> = m.iter().chain(n).cloned().collect();
            k.sort_unstable();
            if a.w == 1 {
                // One bit times itself is itself, and a product of bits is their conjunction.
                let mut atoms: Vec<T> = k.iter().flat_map(|g| g.atoms.iter().copied()).collect();
                atoms.sort_unstable();
                atoms.dedup();
                k = if atoms.is_empty() { vec![] } else { vec![Gen { atoms, mask: 1 }] };
            }
            if k.len() > DEGREE {
                return None;
            }
            p.add(k, c.wrapping_mul(*d));
        }
        if p.terms.len() > MONOMIALS {
            return None;
        }
    }
    Some(p)
}

/// A function of the atoms of both, from the values of both.
fn combine([a, b]: [&Table; 2], work: &mut usize, f: impl Fn(u128, u128) -> u128) -> Option<Table> {
    let mut atoms: Vec<T> = a.atoms.iter().chain(&b.atoms).copied().collect();
    atoms.sort_unstable();
    atoms.dedup();
    if atoms.len() > ATOMS {
        return None;
    }
    *work += (200 + 20 * atoms.len()) << atoms.len();
    let place =
        |x: &Table| -> Vec<usize> { x.atoms.iter().map(|y| atoms.iter().position(|z| z == y).unwrap_or(0)).collect() };
    let (pa, pb) = (place(a), place(b));
    let index = |p: &[usize], i: usize| p.iter().enumerate().fold(0, |r, (k, at)| r | (i >> at & 1) << k);
    let rows = (0..1usize << atoms.len()).map(|i| f(a.rows[index(&pa, i)], b.rows[index(&pb, i)])).collect();
    let mut t = Table { atoms, rows };
    // Atoms that do not matter are dropped, so that they do not count against the limit.
    let mut k = 0;
    while k < t.atoms.len() {
        if (0..t.rows.len()).all(|i| t.rows[i] == t.rows[i ^ 1 << k]) {
            t.atoms.remove(k);
            let low = (1 << k) - 1;
            t.rows = (0..t.rows.len() / 2).map(|i| t.rows[(i & !low) << 1 | (i & low)]).collect();
        } else {
            k += 1;
        }
    }
    Some(t)
}

/// The polynomial as a bitwise function, if it is one: on each bit position the coefficients have to add up to 0 or 1
/// for every choice of the atoms.
fn table_of(p: &Poly, work: &mut usize) -> Option<Table> {
    let w = p.w;
    let mut atoms: Vec<T> = vec![];
    for m in p.terms.keys() {
        match m.as_slice() {
            [] => {}
            [g] => atoms.extend(&g.atoms),
            _ => return None,
        }
    }
    atoms.sort_unstable();
    atoms.dedup();
    if atoms.len() > ATOMS {
        return None;
    }
    let parts: Vec<(usize, u128, u128)> = p
        .terms
        .iter()
        .filter_map(|(m, c)| {
            let g = m.first()?;
            let set = g.atoms.iter().fold(0, |s, a| s | 1 << atoms.iter().position(|b| a == b).unwrap_or(0));
            Some((set, g.mask, *c))
        })
        .collect();
    let zero = p.constant();
    let mut rows = vec![0u128; 1 << atoms.len()];
    for (i, row) in rows.iter_mut().enumerate() {
        *work += usize::from(w) * (2 + 2 * parts.len());
        for j in 0..w {
            // Position j counts 2^j, so only this many bits of its coefficient matter.
            let m = mask(w - j);
            let mut c = zero >> j & 1;
            for (set, at, d) in &parts {
                if set & i == *set && at >> j & 1 == 1 {
                    c = c.wrapping_add(*d);
                }
            }
            match c & m {
                0 => {}
                1 => *row |= 1 << j,
                _ => return None,
            }
        }
    }
    Some(Table { atoms, rows })
}

/// A guess of how hard a term is for a solver. What `memo` has is not looked at again.
fn price(t: &Terms, x: T, memo: &mut HashMap<T, u64>) -> u64 {
    let mut todo = vec![x];
    while let Some(y) = todo.last().copied() {
        if memo.contains_key(&y) {
            todo.pop();
            continue;
        }
        let kids = t.children_of(y);
        let before = todo.len();
        todo.extend(kids.iter().filter(|k| !memo.contains_key(k)));
        if todo.len() > before {
            continue;
        }
        todo.pop();
        let kids: u64 = kids.iter().map(|k| memo[k]).fold(0, u64::saturating_add);
        let own = match t.node(y) {
            Node::Const(..) => 0,
            Node::Var(..) | Node::Mem(_) => 1,
            Node::Bin(BinOp::Mul, _, b) if t.as_int(b).is_some() => 60,
            Node::Bin(BinOp::Mul, ..) => 400,
            Node::Bin(BinOp::UDiv | BinOp::URem | BinOp::SDiv | BinOp::SRem, ..) => 1000,
            Node::Bin(BinOp::Add | BinOp::Sub, ..) | Node::Un(UnOp::Neg, _) => 8,
            Node::Bin(..) | Node::Cmp(..) => 3,
            _ => 1,
        };
        memo.insert(y, kids.saturating_add(own));
    }
    memo[&x]
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Fixture {
        t: Terms,
        n: Normal,
        v: Vec<T>,
    }

    fn fixture(w: Width) -> Fixture {
        let mut t = Terms::new(false);
        let v = ["x", "y", "z"].map(|n| t.var(w, n, false)).to_vec();
        Fixture { t, n: Normal::new(), v }
    }

    impl Fixture {
        /// Reads an expression in rax, rcx and rdx (or 32-bit t0, t1, t2) as a term.
        fn read(&mut self, s: &str, w: Width) -> T {
            let e = firefly_ir::text::parse_expr(s, w).unwrap();
            self.term(&e)
        }

        fn term(&mut self, e: &firefly_ir::Expr) -> T {
            use firefly_ir::Expr::*;
            use firefly_ir::Loc::{Reg, Tmp};
            match e {
                Const(w, v) => self.t.int(*w, *v),
                Loc(Reg(n)) => self.v[usize::from(*n)],
                Loc(Tmp(n, _)) => self.v[*n as usize],
                Un(o, a) => {
                    let a = self.term(a);
                    self.t.un(*o, a)
                }
                Bin(o, a, b) => {
                    let (a, b) = (self.term(a), self.term(b));
                    self.t.bin(*o, a, b)
                }
                Extract(h, l, a) => {
                    let a = self.term(a);
                    self.t.extract(*h, *l, a)
                }
                Zext(w, a) => {
                    let a = self.term(a);
                    self.t.zext(*w, a)
                }
                Concat(a, b) => {
                    let (a, b) = (self.term(a), self.term(b));
                    self.t.concat(a, b)
                }
                Cmp(o, a, b) => {
                    let (a, b) = (self.term(a), self.term(b));
                    self.t.cmp(*o, a, b)
                }
                e => panic!("{e}"),
            }
        }

        fn same(&mut self, a: &str, b: &str, w: Width) -> bool {
            let (a, b) = (self.read(a, w), self.read(b, w));
            self.n.equal(&mut self.t, a, b)
        }
    }

    #[test]
    fn identities() {
        for (a, b) in [
            ("rax + rcx", "(rax ^ rcx) + 2 * (rax & rcx)"),
            ("rax ^ rcx", "(rax | rcx) - (rax & rcx)"),
            ("rax * rcx", "(rax & rcx) * (rax | rcx) + (rax & ~rcx) * (~rax & rcx)"),
            ("0", "(rax & 0xff) + (rax & ~0xff) - rax"),
            ("rax - rcx", "(rax ^ -rcx) + 2 * (rax & -rcx)"),
            ("((rax + rcx) ^ rdx) * 7", "7 * ((((rax ^ rcx) + 2 * (rax & rcx)) | rdx) - ((rax + rcx) & rdx))"),
            ("(rax + rcx) & ~(rax + rcx)", "0"),
            ("(rax << 8) | (rax >>u 56)", "(rax << 8) + (rax >>u 56)"),
            ("zx64(rax[31:0] + rcx[31:0])", "zx64((rax + rcx)[31:0])"),
            ("zx64((rax * (rax + 1))[0:0])", "0"),
            ("zx64((rax ^ rcx)[31:0])", "(rax & 0xffffffff) ^ zx64(rcx[31:0])"),
            ("cat(rax[63:32], rax[31:0])", "rax"),
            ("zx64((rax + rcx)[15:8])", "zx64((rax[31:0] + rcx[31:0])[15:8])"),
            (
                "zx64((((rax & rcx) + rdx) ^ rcx)[23:16])",
                "zx64((((rax[31:0] & rcx[31:0]) + rdx[31:0]) ^ rcx[31:0])[23:16])",
            ),
        ] {
            assert!(fixture(64).same(a, b, 64), "{a} = {b}");
        }
        for (a, b) in [
            ("rax + rcx", "rax | rcx"),
            ("rax * rcx", "rax * rcx + 1"),
            ("rax", "rax & 0x7fffffffffffffff"),
            ("zx64(rax[31:0] + rcx[31:0])", "rax + rcx"),
            ("rax * 0x8000000000000000", "rax * 0x4000000000000000"),
            ("zx64((rax + rcx)[15:8])", "zx64(rax[15:8] + rcx[15:8])"),
        ] {
            assert!(!fixture(64).same(a, b, 64), "{a} is not {b}");
        }
    }

    #[test]
    fn equations() {
        let mut x = fixture(64);
        for (a, b) in [
            ("rax + 1 == rcx", "rax == rcx - 1"),
            ("rax + 1 == rcx", "rcx - rax == 1"),
            ("rax - rcx == rdx", "rax == rdx + rcx"),
            ("rax * rcx + 3 == rdx * 5", "3 - rdx * 5 == 0 - rcx * rax"),
            ("rax + rcx + rdx == 0", "rax + rcx == 0 - rdx"),
            ("(rax ^ rcx) + 2 * (rax & rcx) == rdx", "rdx - rcx == rax"),
            ("rax + 7 == rax + 5", "0:1"),
        ] {
            assert!(x.same(a, b, 1), "{a} and {b}");
        }
        for (a, b) in [
            ("rax + 1 == rcx", "rax == rcx + 1"),
            ("rax == rcx", "rax == 0 - rcx"),
            ("rax + rcx == 0", "rax == rcx"),
            ("rax * 2 == rcx * 2", "rax == rcx"),
        ] {
            assert!(!x.same(a, b, 1), "{a} and {b}");
        }
    }

    #[test]
    fn divisions_by_constants() {
        // As clang and gcc write x / 3, x / 10, x / 7, x / 14 and x % 10 for 32 bits, and x / 1000 for 16.
        for (a, b) in [
            ("(zx64(rax[31:0]) * 0xaaaaaaab) >>u 33", "zx64(rax[31:0] /u 3)"),
            ("zx64(((zx64(rax[31:0]) * 0xcccccccd) >>u 35)[31:0])", "zx64(rax[31:0]) /u 10"),
            ("zx64(rax[31:0]) - 10 * ((zx64(rax[31:0]) * 0xcccccccd) >>u 35)", "zx64(rax[31:0]) %u 10"),
            ("zx64(rax[31:0] - 10 * ((zx64(rax[31:0]) * 0xcccccccd) >>u 35)[31:0])", "zx64(rax[31:0] %u 10)"),
            (
                "zx64(((zx64(rax[31:0]) * 0x24924925)[63:32] + ((rax[31:0] - (zx64(rax[31:0]) * 0x24924925)[63:32]) >>u 1)) >>u 2)",
                "zx64(rax[31:0] /u 7)",
            ),
            ("(zx64(rax[31:1]) * 0x92492493) >>u 34", "zx64(rax[31:0] /u 14)"),
            ("(zx64(rax[15:0]) * 0x10625) >>u 26", "zx64(rax[15:0] /u 1000)"),
            ("(rax /u 6) /u 5", "(rax /u 6) /u 5"),
        ] {
            assert!(fixture(64).same(a, b, 64), "{a} = {b}");
        }
        for (a, b) in [
            // One too small, one too large, a shift too far, and a product that leaves the width.
            ("(zx64(rax[31:0]) * 0xaaaaaaaa) >>u 33", "zx64(rax[31:0] /u 3)"),
            ("(zx64(rax[31:0]) * 0x24924925) >>u 32", "zx64(rax[31:0] /u 7)"),
            ("(zx64(rax[31:0]) * 0xaaaaaaab) >>u 34", "zx64(rax[31:0] /u 3)"),
            ("(rax * 0xaaaaaaab) >>u 33", "zx64(rax[31:0] /u 3)"),
            (
                "zx64(((zx64(rax[31:0]) * 0x24924925)[63:32] + ((rax[31:0] - (zx64(rax[31:0]) * 0x24924925)[63:32]) >>u 1)) >>u 3)",
                "zx64(rax[31:0] /u 7)",
            ),
        ] {
            assert!(!fixture(64).same(a, b, 64), "{a} is not {b}");
        }
    }

    /// Sums inside of bitwise operations, one in the other. No depth of them may exhaust the stack.
    #[test]
    fn deep_layers() {
        for layers in [10, 100, 3000] {
            let mut f = fixture(64);
            let (y, z) = (f.v[1], f.v[2]);
            let make = |t: &mut Terms, x: T, swap: bool| {
                (0..layers).fold(x, |x, k| {
                    let (a, b) = if swap { (y, x) } else { (x, y) };
                    let sum = t.bin(BinOp::Add, a, b);
                    let k = t.int(64, k * 2 + 1);
                    let both = t.bin(BinOp::And, sum, z);
                    let one = t.bin(BinOp::Or, sum, z);
                    let x = t.bin(BinOp::Add, both, one);
                    t.bin(BinOp::Xor, x, k)
                })
            };
            let x = f.v[0];
            let (a, b) = (make(&mut f.t, x, false), make(&mut f.t, x, true));
            let (a, b) = (f.t.extract(31, 0, a), f.t.extract(31, 0, b));
            let (c, d) = (f.t.extract(15, 8, a), f.t.extract(15, 8, b));
            assert!(f.n.equal(&mut f.t, a, b) && f.n.equal(&mut f.t, c, d));
            let form = f.n.form(&mut f.t, c);
            let got = f.t.eval(&[c, form], &|v| u128::from(v) * 0x1234_5678_9abc_def1, &|_, _| 0);
            assert_eq!(got[0], got[1]);
        }
    }

    /// A remainder is what is left after the quotient, whatever the divisor is, and also in more bits.
    #[test]
    fn remainders_by_something_unknown() {
        let minus = "t1:32 ^ t2:32";
        let other = "(t1:32 | t2:32) - (t1:32 & t2:32)";
        for (a, b, w) in [
            ("t0:32 %u t1:32".to_string(), "t0:32 - (t0:32 /u t1:32) * t1:32".to_string(), 32),
            ("zx64(t0:32 %u t1:32)".into(), "zx64(t0:32) - zx64(t0:32 /u t1:32) * zx64(t1:32)".into(), 64),
            ("zx64(t0:32 %u t1:32)".into(), "zx64(t0:32 - t1:32 * (t0:32 /u t1:32))".into(), 64),
            (format!("5 + t0:32 %u ({minus})"), format!("t0:32 + 5 - (t0:32 /u ({other})) * ({minus})"), 32),
            (
                "t0:32 %u t1:32 == t2:32".into(),
                "zx64(t0:32) - zx64(t0:32 /u t1:32) * zx64(t1:32) == zx64(t2:32)".into(),
                1,
            ),
            ("t0:32 %u 10 <u 3".into(), "zx64(t0:32) - zx64(t0:32 /u 10) * 10 <u 3".into(), 1),
            ("t0:32 %u t1:32 == 0".into(), "zx64(t0:32) == zx64(t1:32) * zx64(t0:32 /u t1:32)".into(), 1),
            ("t0:32 %u 7 == 0".into(), "(t0:32 /u 7) * 7 == t0:32".into(), 1),
        ] {
            assert!(fixture(32).same(&a, &b, w), "{a} is {b}");
        }
        assert!(!fixture(32).same("t0:32 %u t1:32", "t0:32 - t0:32 /u t1:32", 32));
        assert!(!fixture(32).same("t0:32 %u t1:32", "t0:32 - (t0:32 /u t2:32) * t1:32", 32));
    }

    /// Every factor and shift for every number of 6 bits, whether it is a division or not.
    #[test]
    fn every_small_product_and_shift() {
        let mut divisions = 0;
        for m in 0..256u128 {
            for s in 1..16u128 {
                let mut f = fixture(16);
                let x = f.t.extract(5, 0, f.v[0]);
                let x = f.t.zext(16, x);
                let (m1, s1) = (f.t.int(16, m), f.t.int(16, s));
                let product = f.t.bin(BinOp::Mul, x, m1);
                let plain = f.t.bin(BinOp::LShr, product, s1);
                let rest = f.t.bin(BinOp::Sub, x, plain);
                let one = f.t.int(16, 1);
                let half = f.t.bin(BinOp::LShr, rest, one);
                let sum = f.t.bin(BinOp::Add, plain, half);
                let two = f.t.int(16, 2);
                let average = f.t.bin(BinOp::LShr, sum, two);
                let ten = f.t.int(16, 10);
                let rem = f.t.bin(BinOp::URem, plain, ten);
                for e in [plain, average, rem] {
                    let y = f.n.of(&mut f.t, e);
                    let divides = |t: &Terms, x: T| {
                        t.reachable(&[x]).iter().any(|x| matches!(t.node(*x), Node::Bin(BinOp::UDiv, ..)))
                    };
                    divisions += u32::from(e != rem && divides(&f.t, y));
                    for v in 0..64 {
                        let got = f.t.eval(&[e, y], &|_| v, &|_, _| 0);
                        assert_eq!(got[0], got[1], "{v} * {m} >> {s}");
                    }
                }
            }
        }
        assert!(divisions > 300, "{divisions}");
    }

    /// The form of a term, and what `shrink` makes of it, have the values of the term.
    #[test]
    fn the_form_has_the_same_values() {
        use firefly_ir::interp::mix;
        let mut seed = 0u64;
        let mut next = move || {
            seed += 1;
            mix(seed)
        };
        for round in 0..20_000 {
            let w = [1, 2, 8, 32, 64, 128][round % 6];
            let mut f = fixture(w);
            let mut all = f.v.clone();
            let k = f.t.int(w, u128::from(next()));
            let small = f.t.int(w, u128::from(next() % 5));
            all.extend([k, small]);
            for _ in 0..3 + round % 9 {
                let a = all[next() as usize % all.len()];
                let b = all[next() as usize % all.len()];
                let ops = [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Or, BinOp::Xor];
                let x = match next() % 12 {
                    0 => f.t.un(UnOp::Not, a),
                    1 => f.t.un(UnOp::Neg, a),
                    2 => f.t.bin([BinOp::Shl, BinOp::LShr, BinOp::AShr][next() as usize % 3], a, small),
                    3 if w > 1 => {
                        let hi = (next() % u64::from(w)) as u8;
                        let lo = if next() % 2 == 0 { 0 } else { (next() % (u64::from(hi) + 1)) as u8 };
                        let x = f.t.extract(hi, lo, a);
                        if next() % 2 == 0 { f.t.zext(w, x) } else { f.t.sext(w, x) }
                    }
                    4 if w > 1 => {
                        let (x, y) = (f.t.extract(w - 1, w / 2, a), f.t.extract(w / 2 - 1, 0, b));
                        f.t.concat(x, y)
                    }
                    5 => f.t.bin([BinOp::UDiv, BinOp::URem][next() as usize % 2], a, small),
                    6 => f.t.bin([BinOp::UDiv, BinOp::URem][next() as usize % 2], a, b),
                    _ => f.t.bin(ops[next() as usize % 6], a, b),
                };
                all.push(x);
            }
            let x = all[all.len() - 1];
            let y = f.n.of(&mut f.t, x);
            let (s, _) = Normal::new().shrink(&mut f.t, &[x]);
            for _ in 0..6 {
                let vals: HashMap<T, u128> =
                    f.v.iter()
                        .map(|v| {
                            let r = u128::from(next()) << 64 | u128::from(next());
                            (*v, [r, 0, u128::MAX, 1, r % 7][next() as usize % 5])
                        })
                        .collect();
                let got = f.t.eval(&[x, y, s[0]], &|t| vals[&t], &|_, _| 0);
                assert_eq!((got[0], got[0]), (got[1], got[2]), "round {round}, {w} bits");
            }
        }
    }
}
