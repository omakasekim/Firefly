//! Mixed boolean and arithmetic expressions, to a normal form and from there to a short one.
//!
//! Over atoms x, y, ... every bitwise function is a sum of coefficients times conjunctions of atoms, bit by
//! bit: `x | y = x + y - (x & y)`. The coefficient of a conjunction at bit j counts modulo 2^(w-j), and in
//! this form two linear expressions are equal exactly if their coefficients are. Products are kept as
//! polynomials over the conjunctions; there the form is not unique, so some that are equal look different.
//!
//! What comes out is compared with what went in on many values before it is used. That is a net under
//! mistakes in this file, not a proof: the prover judges the whole function in the end.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::OnceLock;

use firefly_ir::interp::mix;
use firefly_ir::{BinOp, CmpOp, UnOp, Width, mask};

use crate::graph::{Graph, Node, V, inverse};

/// More atoms than this are not looked at together. A truth table over them has 64 rows.
const ATOMS: usize = 6;
/// The truth tables of the atoms.
const TABLE: [u64; ATOMS] = [
    0xaaaa_aaaa_aaaa_aaaa,
    0xcccc_cccc_cccc_cccc,
    0xf0f0_f0f0_f0f0_f0f0,
    0xff00_ff00_ff00_ff00,
    0xffff_0000_ffff_0000,
    0xffff_ffff_0000_0000,
];
const VISITS: usize = 600;
const CLASSES: usize = 8;
const PRODUCTS: usize = 64;
const DEGREE: usize = 4;

/// A bitwise function: for each of some disjoint sets of bits, which make up all, a truth table.
type Bits = Vec<(u128, u64)>;

/// A conjunction of atoms (a set of their numbers) under a mask.
type Factor = (u8, u128);

#[derive(Clone, Debug, PartialEq, Eq)]
struct Sum {
    constant: u128,
    /// Conjunction -> its coefficient at each bit.
    linear: BTreeMap<u8, Vec<u128>>,
    products: BTreeMap<Vec<Factor>, u128>,
}

struct Reader<'a> {
    g: &'a Graph,
    w: Width,
    atoms: Vec<V>,
    /// The sums of the atoms that are sums, to recognise the complement of one.
    sums: Vec<(Sum, usize)>,
    memo: HashMap<V, Option<Sum>>,
    visits: usize,
    /// An atom or a constant was met a second time, so there may be something to gather.
    again: bool,
    constants: usize,
    /// Values that are not taken apart.
    whole: HashSet<V>,
}

impl Sum {
    fn zero() -> Sum {
        Sum { constant: 0, linear: BTreeMap::new(), products: BTreeMap::new() }
    }

    fn put(&mut self, set: u8, bits: u128, c: u128, w: Width) {
        if set == 0 {
            self.constant = self.constant.wrapping_add(c.wrapping_mul(bits)) & mask(w);
            return;
        }
        let row = self.linear.entry(set).or_insert_with(|| vec![0; w.into()]);
        for (j, x) in row.iter_mut().enumerate() {
            if bits >> j & 1 == 1 {
                *x = x.wrapping_add(c) & mask(w - j as u8);
            }
        }
        if row.iter().all(|x| *x == 0) {
            self.linear.remove(&set);
        }
    }

    fn put_product(&mut self, key: Vec<Factor>, c: u128, w: Width) {
        let x = self.products.entry(key.clone()).or_insert(0);
        *x = x.wrapping_add(c) & mask(w);
        if *x == 0 {
            self.products.remove(&key);
        }
    }

    /// `self + other * c`
    fn plus(mut self, other: &Sum, c: u128, w: Width) -> Sum {
        self.constant = self.constant.wrapping_add(other.constant.wrapping_mul(c)) & mask(w);
        for (set, row) in &other.linear {
            let mine = self.linear.entry(*set).or_insert_with(|| vec![0; w.into()]);
            for (j, (x, y)) in mine.iter_mut().zip(row).enumerate() {
                *x = x.wrapping_add(y.wrapping_mul(c)) & mask(w - j as u8);
            }
            if mine.iter().all(|x| *x == 0) {
                self.linear.remove(set);
            }
        }
        for (key, d) in &other.products {
            self.put_product(key.clone(), d.wrapping_mul(c), w);
        }
        self
    }

    fn times(&self, other: &Sum, w: Width) -> Option<Sum> {
        let (a, b) = (self.terms(w), other.terms(w));
        if a.len() * b.len() > 4 * PRODUCTS {
            return None;
        }
        let mut out = Sum::zero();
        for (f, c) in &a {
            for (h, d) in &b {
                let c = c.wrapping_mul(*d) & mask(w);
                let mut key = [f.as_slice(), h].concat();
                key.sort_unstable();
                match key.len() {
                    0 => out.put(0, 1, c, w),
                    1 => out.put(key[0].0, key[0].1, c, w),
                    n if n > DEGREE => return None,
                    _ => out.put_product(key, c, w),
                }
            }
        }
        (out.products.len() <= PRODUCTS).then_some(out)
    }

    /// As a list of coefficients and factors.
    fn terms(&self, w: Width) -> Vec<(Vec<Factor>, u128)> {
        let mut out = Vec::new();
        if self.constant != 0 {
            out.push((vec![], self.constant));
        }
        for (set, row) in &self.linear {
            for (bits, c) in alike(row, w) {
                out.push((vec![(*set, bits)], c));
            }
        }
        out.extend(self.products.iter().map(|(k, c)| (k.clone(), *c)));
        out
    }

    /// The sets of bits at which all coefficients agree, each with the sum's value for every row of a truth
    /// table there (without the constant).
    fn classes(&self, w: Width) -> Option<Vec<(u128, [u128; 64])>> {
        let mut out: Vec<(u128, u8, Vec<u128>)> = Vec::new();
        for j in 0..w {
            let here: Vec<u128> = self.linear.values().map(|r| r[usize::from(j)]).collect();
            // A coefficient of a higher bit is known modulo a smaller power.
            let same = |v: &Vec<u128>| v.iter().zip(&here).all(|(a, b)| a & mask(w - j) == *b);
            match out.iter_mut().find(|c| same(&c.2)) {
                Some(c) => c.0 |= 1 << j,
                None => out.push((1 << j, j, here)),
            }
            if out.len() > CLASSES {
                return None;
            }
        }
        let sets: Vec<u8> = self.linear.keys().copied().collect();
        let mut full = Vec::new();
        for (bits, low, coefficients) in out {
            let mut rows = [0u128; 64];
            for (r, x) in rows.iter_mut().enumerate() {
                for (s, c) in sets.iter().zip(&coefficients) {
                    if usize::from(*s) & r == usize::from(*s) {
                        *x = x.wrapping_add(*c);
                    }
                }
                *x &= mask(w - low);
            }
            full.push((bits, rows));
        }
        Some(full)
    }

    /// `self = d * (a bitwise function) + constant`, if it can be written so.
    fn pure(&self, d: u128, w: Width) -> Option<(Bits, u128)> {
        if !self.products.is_empty() {
            return None;
        }
        let mut rest = self.constant;
        let mut free = 0;
        let mut out = Bits::new();
        for (bits, rows) in self.classes(w)? {
            let m = mask(w - bits.trailing_zeros() as u8);
            let (d, minus) = (d & m, d.wrapping_neg() & m);
            let ones =
                |f: &dyn Fn(u128) -> bool| rows.iter().enumerate().fold(0u64, |t, (r, x)| t | u64::from(f(*x)) << r);
            if rows.iter().all(|x| *x == 0) {
                free |= bits;
            } else if rows.iter().all(|x| *x == 0 || *x == d) {
                out.push((bits, ones(&|x| x == d)));
            } else if rows.iter().all(|x| *x == 0 || *x == minus) {
                out.push((bits, ones(&|x| x == 0)));
                rest = rest.wrapping_add(minus.wrapping_mul(bits));
            } else {
                return None;
            }
        }
        rest &= mask(w);
        // Bits that nothing else needs can take in the constant.
        let wanted = if d == 1 { rest } else { rest.wrapping_neg() & mask(w) };
        if (d == 1 || d == mask(w)) && wanted & !free == 0 {
            if wanted != 0 {
                out.push((wanted, u64::MAX));
            }
            free &= !wanted;
            rest = 0;
        }
        if free != 0 {
            out.push((free, 0));
        }
        Some((out, rest))
    }

    fn from_bits(b: &Bits, w: Width) -> Sum {
        let mut out = Sum::zero();
        for (bits, table) in b {
            // Moebius: from values on rows to coefficients of conjunctions.
            let mut c: [u128; 64] = std::array::from_fn(|r| (table >> r & 1).into());
            for i in 0..ATOMS {
                for r in 0..64 {
                    if r >> i & 1 == 1 {
                        c[r] = c[r].wrapping_sub(c[r ^ (1 << i)]);
                    }
                }
            }
            for (set, c) in c.iter().enumerate().filter(|x| *x.1 != 0) {
                out.put(set as u8, *bits, *c, w);
            }
        }
        out
    }
}

/// The bits at which a row of coefficients has the same one.
fn alike(row: &[u128], w: Width) -> Vec<(u128, u128)> {
    let mut out: Vec<(u128, u128)> = Vec::new();
    for (j, c) in row.iter().enumerate() {
        match out.iter_mut().find(|x| x.1 & mask(w - j as u8) == *c) {
            Some(x) => x.0 |= 1 << j,
            None => out.push((1 << j, *c)),
        }
    }
    out.retain(|x| x.1 != 0);
    out
}

fn both(a: &Bits, b: &Bits, f: impl Fn(u64, u64) -> u64) -> Option<Bits> {
    let mut out = Bits::new();
    for (m, x) in a {
        for (n, y) in b {
            if m & n != 0 {
                let t = f(*x, *y);
                match out.iter_mut().find(|o| o.1 == t) {
                    Some(o) => o.0 |= m & n,
                    None => out.push((m & n, t)),
                }
            }
        }
    }
    (out.len() <= CLASSES).then_some(out)
}

impl<'a> Reader<'a> {
    fn new(g: &'a Graph, w: Width) -> Reader<'a> {
        let (atoms, sums, memo) = (Vec::new(), Vec::new(), HashMap::new());
        Reader { g, w, atoms, sums, memo, visits: 0, again: false, constants: 0, whole: HashSet::new() }
    }

    fn constant(&mut self, c: u128) -> Bits {
        self.constants += 1;
        let all = mask(self.w);
        [(c, u64::MAX), (all & !c, 0)].into_iter().filter(|x| x.0 != 0).collect()
    }

    fn atom(&mut self, v: V) -> Option<Bits> {
        let i = match self.atoms.iter().position(|a| *a == v) {
            Some(i) => {
                self.again = true;
                i
            }
            None if self.atoms.len() < ATOMS => {
                self.atoms.push(v);
                self.atoms.len() - 1
            }
            None => return None,
        };
        Some(vec![(mask(self.w), TABLE[i])])
    }

    fn bits(&mut self, v: V) -> Option<Bits> {
        if self.whole.contains(&v) {
            return self.atom(v);
        }
        self.visits += 1;
        if self.visits > VISITS {
            return None;
        }
        match self.g.node(v) {
            Node::Const(c) => Some(self.constant(c)),
            Node::Un(UnOp::Not, a) => {
                let mut b = self.bits(a)?;
                b.iter_mut().for_each(|x| x.1 = !x.1);
                Some(b)
            }
            Node::Bin(op @ (BinOp::And | BinOp::Or | BinOp::Xor), a, b) => {
                let (a, b) = (self.bits(a)?, self.bits(b)?);
                match op {
                    BinOp::And => both(&a, &b, |x, y| x & y),
                    BinOp::Or => both(&a, &b, |x, y| x | y),
                    _ => both(&a, &b, |x, y| x ^ y),
                }
            }
            Node::Zext(x) => match self.low_part(x) {
                Some((y, m)) => {
                    let (y, m) = (self.bits(y)?, self.constant(m));
                    both(&y, &m, |x, y| x & y)
                }
                None => self.atom(v),
            },
            Node::Un(UnOp::Neg, _) | Node::Bin(BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl, ..) => {
                // A sum inside a bitwise operation: bitwise itself, or an atom.
                let s = self.sum(v)?;
                if let Some((b, 0)) = s.pure(1, self.w) {
                    return Some(b);
                }
                // -s - 1 is the complement of s.
                let mut not = Sum::zero().plus(&s, u128::MAX, self.w);
                not.constant = not.constant.wrapping_sub(1) & mask(self.w);
                for (known, i) in &self.sums {
                    if *known == s || *known == not {
                        self.again = true;
                        let t = TABLE[*i];
                        return Some(vec![(mask(self.w), if *known == s { t } else { !t })]);
                    }
                }
                let b = self.atom(v)?;
                let i = TABLE.iter().position(|t| *t == b[0].1)?;
                self.sums.push((s, i));
                Some(b)
            }
            _ => self.atom(v),
        }
    }

    /// `x` is the low part of a value of the full width: that value, and the mask.
    fn low_part(&self, x: V) -> Option<(V, u128)> {
        match self.g.node(x) {
            Node::Extract(hi, 0, y) if self.g.width(y) == self.w => Some((y, mask(hi + 1))),
            _ => None,
        }
    }

    fn sum(&mut self, v: V) -> Option<Sum> {
        if let Some(s) = self.memo.get(&v) {
            self.again = true;
            return s.clone();
        }
        let s = self.new_sum(v);
        self.memo.insert(v, s.clone());
        s
    }

    fn new_sum(&mut self, v: V) -> Option<Sum> {
        if self.whole.contains(&v) {
            return Some(Sum::from_bits(&self.atom(v)?, self.w));
        }
        self.visits += 1;
        if self.visits > VISITS {
            return None;
        }
        let w = self.w;
        match self.g.node(v) {
            Node::Const(c) => {
                self.constants += 1;
                Some(Sum { constant: c, ..Sum::zero() })
            }
            Node::Bin(op @ (BinOp::Add | BinOp::Sub), a, b) => {
                let (a, b) = (self.sum(a)?, self.sum(b)?);
                Some(a.plus(&b, if op == BinOp::Add { 1 } else { u128::MAX }, w))
            }
            Node::Un(op, a) => {
                let mut s = Sum::zero().plus(&self.sum(a)?, u128::MAX, w);
                if op == UnOp::Not {
                    s.constant = s.constant.wrapping_sub(1) & mask(w);
                }
                Some(s)
            }
            Node::Bin(BinOp::Mul, a, b) => {
                let (a, b) = (self.sum(a)?, self.sum(b)?);
                a.times(&b, w)
            }
            Node::Bin(BinOp::Shl, a, b) if self.g.as_const(b).is_some_and(|k| k < w.into()) => {
                let k = self.g.as_const(b)?;
                Some(Sum::zero().plus(&self.sum(a)?, 1 << k, w))
            }
            _ => Some(Sum::from_bits(&self.bits(v)?, w)),
        }
    }
}

// ----- back to an expression -----

/// The shortest way to write each function of three atoms: the operation and the two tables it joins.
#[derive(Clone, Copy)]
enum Way {
    Zero,
    Ones,
    Atom(u8),
    Not(u8),
    Two(BinOp, u8, u8),
}

fn ways() -> &'static [Way; 256] {
    static WAYS: OnceLock<[Way; 256]> = OnceLock::new();
    WAYS.get_or_init(|| {
        let mut way = [Way::Zero; 256];
        let mut cost = [u32::MAX; 256];
        let mut set = |t: usize, w: Way, c: u32, cost: &mut [u32; 256]| {
            let better = c < cost[t];
            if better {
                cost[t] = c;
                way[t] = w;
            }
            better
        };
        set(0, Way::Zero, 1, &mut cost);
        set(0xff, Way::Ones, 1, &mut cost);
        for (i, t) in TABLE[..3].iter().enumerate() {
            set((*t & 0xff) as usize, Way::Atom(i as u8), 1, &mut cost);
        }
        let mut more = true;
        while more {
            more = false;
            for a in 0..256 {
                if cost[a] == u32::MAX {
                    continue;
                }
                more |= set(!a & 0xff, Way::Not(a as u8), cost[a] + 1, &mut cost);
                for b in 0..a {
                    if cost[b] == u32::MAX {
                        continue;
                    }
                    let c = cost[a] + cost[b] + 1;
                    for (op, t) in [(BinOp::And, a & b), (BinOp::Or, a | b), (BinOp::Xor, a ^ b)] {
                        more |= set(t, Way::Two(op, b as u8, a as u8), c, &mut cost);
                    }
                }
            }
        }
        way
    })
}

struct Writer<'a> {
    g: &'a mut Graph,
    w: Width,
    atoms: Vec<V>,
}

impl Writer<'_> {
    fn small(&mut self, t: u8, atoms: &[V]) -> V {
        match ways()[usize::from(t)] {
            Way::Zero => self.g.int(self.w, 0),
            Way::Ones => self.g.int(self.w, u128::MAX),
            Way::Atom(i) => atoms[usize::from(i)],
            Way::Not(a) => {
                let a = self.small(a, atoms);
                self.g.not(a)
            }
            Way::Two(op, a, b) => {
                let (a, b) = (self.small(a, atoms), self.small(b, atoms));
                self.g.bin(op, a, b)
            }
        }
    }

    /// A function of the atoms, given by its truth table.
    fn function(&mut self, t: u64) -> V {
        let halves = |t: u64, i: usize| {
            let (one, zero) = (t & TABLE[i], t & !TABLE[i]);
            // Each spread over both halves again.
            (one | one >> (1 << i), zero | zero << (1 << i))
        };
        let used: Vec<usize> = (0..ATOMS).filter(|i| halves(t, *i).0 != halves(t, *i).1).collect();
        if used.len() <= 3 {
            // The rows in which the atoms that do not matter are 0.
            let mut small = 0u8;
            for r in 0..8usize {
                let row = used.iter().enumerate().fold(0, |x, (k, i)| x | (r >> k & 1) << i);
                small |= ((t >> row & 1) as u8) << r;
            }
            let zero = self.g.int(self.w, 0);
            let atoms: Vec<V> = (0..3).map(|k| used.get(k).map_or(zero, |i| self.atoms[*i])).collect();
            return self.small(small, &atoms);
        }
        // One atom is split off, the one that makes the rest shortest.
        let mut best: Option<V> = None;
        for i in used {
            let (one, zero) = halves(t, i);
            let x = self.atoms[i];
            let v = if one == !zero {
                let f = self.function(zero);
                self.g.bin(BinOp::Xor, x, f)
            } else if zero & !one == 0 {
                let (f, h) = (self.function(zero), self.function(one));
                let h = self.g.bin(BinOp::And, x, h);
                self.g.bin(BinOp::Or, f, h)
            } else if one & !zero == 0 {
                let (f, h) = (self.function(one), self.function(zero));
                let n = self.g.not(x);
                let h = self.g.bin(BinOp::And, n, h);
                self.g.bin(BinOp::Or, f, h)
            } else {
                let (f, h) = (self.function(one), self.function(zero));
                let f = self.g.bin(BinOp::And, x, f);
                let n = self.g.not(x);
                let h = self.g.bin(BinOp::And, n, h);
                self.g.bin(BinOp::Or, f, h)
            };
            best = self.shorter(best, v);
        }
        best.unwrap_or_else(|| self.g.int(self.w, 0))
    }

    fn shorter(&self, a: Option<V>, b: V) -> Option<V> {
        Some(a.filter(|a| self.g.cost(*a) <= self.g.cost(b)).unwrap_or(b))
    }

    fn bitwise(&mut self, b: &Bits) -> V {
        let all = mask(self.w);
        let mut best = None;
        // One function, its complement and constants, each at its bits: (f & a) ^ c.
        if let Some(t) = b.iter().map(|x| x.1).find(|t| *t != 0 && *t != u64::MAX)
            && b.iter().all(|x| x.1 == t || x.1 == !t || x.1 == 0 || x.1 == u64::MAX)
        {
            for t in [t, !t] {
                let of = |f: &dyn Fn(u64) -> bool| b.iter().filter(|x| f(x.1)).fold(0, |m, x| m | x.0);
                let (here, turned, ones) = (of(&|x| x == t), of(&|x| x == !t), of(&|x| x == u64::MAX));
                let f = self.function(t);
                let v = if turned == 0 && here | ones == all {
                    let c = self.g.int(self.w, ones);
                    self.g.bin(BinOp::Or, f, c)
                } else {
                    let a = self.g.int(self.w, here | turned);
                    let c = self.g.int(self.w, turned | ones);
                    let v = self.g.bin(BinOp::And, f, a);
                    self.g.bin(BinOp::Xor, v, c)
                };
                best = self.shorter(best, v);
            }
        }
        let mut v = self.g.int(self.w, 0);
        for (m, t) in b {
            let f = self.function(*t);
            let m = self.g.int(self.w, *m);
            let part = self.g.bin(BinOp::And, f, m);
            v = self.g.bin(BinOp::Or, v, part);
        }
        self.shorter(best, v).unwrap_or(v)
    }

    /// The sum of the terms, those that are added before those that are taken away.
    fn total(&mut self, terms: &[(u128, V)], constant: u128) -> V {
        let all = mask(self.w);
        let negative = |c: u128| c > all >> 1 && self.w > 1;
        // What has the same coefficient is added up first: 3 * (x + y).
        let mut grouped: Vec<(u128, V)> = Vec::new();
        for (c, x) in terms {
            match grouped.iter_mut().find(|g| g.0 == *c && *c != 1 && *c != all) {
                Some(g) => g.1 = self.g.bin(BinOp::Add, g.1, *x),
                None => grouped.push((*c, *x)),
            }
        }
        let terms = &grouped;
        let mut v: Option<V> = None;
        let (plus, minus): (Vec<_>, Vec<_>) = terms.iter().partition(|t| !negative(t.0));
        for (c, x) in plus {
            let c = self.g.int(self.w, c);
            let x = self.g.bin(BinOp::Mul, x, c);
            v = Some(v.map_or(x, |v| self.g.bin(BinOp::Add, v, x)));
        }
        let c = self.g.int(self.w, constant);
        let mut v = match v {
            Some(v) => v,
            None => c,
        };
        let first = v == c && terms.iter().all(|t| negative(t.0));
        for (k, x) in minus {
            let k = self.g.int(self.w, k.wrapping_neg());
            let x = self.g.bin(BinOp::Mul, x, k);
            v = self.g.bin(BinOp::Sub, v, x);
        }
        if first { v } else { self.g.bin(BinOp::Add, v, c) }
    }

    /// Values on the rows of a truth table at some bits, as a sum of functions with coefficients.
    fn split(&mut self, rows: &[u128; 64], m: u128, terms: &mut Vec<(u128, u64)>) -> bool {
        let mut values: Vec<u128> = Vec::new();
        for x in rows.iter().map(|x| x & m).filter(|x| *x != 0) {
            if !values.contains(&x) {
                values.push(x);
            }
        }
        if values.len() > 7 {
            return false;
        }
        let table =
            |f: &dyn Fn(u128) -> bool| rows.iter().enumerate().fold(0u64, |t, (r, x)| t | u64::from(f(x & m)) << r);
        // Where one value is the sum of two others, two functions do for three.
        for (i, p) in values.iter().enumerate() {
            for q in &values[i + 1..] {
                let s = p.wrapping_add(*q) & m;
                if values.len() == 3 && values.contains(&s) && s != *p && s != *q {
                    terms.push((*p, table(&|x| x == *p || x == s)));
                    terms.push((*q, table(&|x| x == *q || x == s)));
                    return true;
                }
            }
        }
        for v in values {
            terms.push((v, table(&|x| x == v)));
        }
        true
    }

    fn linear(&mut self, s: &Sum) -> Option<V> {
        let w = self.w;
        let all = mask(w);
        let mut best = None;
        let mut scales: Vec<u128> = vec![1, all];
        let classes = s.classes(w)?;
        for x in classes.iter().flat_map(|c| c.1) {
            if x != 0 && !scales.contains(&x) && scales.len() < 8 {
                scales.push(x);
            }
        }
        for d in scales {
            if let Some((bits, rest)) = s.pure(d, w) {
                let f = self.bitwise(&bits);
                let v = self.total(&[(d, f)], rest);
                best = self.shorter(best, v);
            }
        }
        // Term by term.
        let mut terms = Vec::new();
        for (set, row) in &s.linear {
            for (bits, c) in alike(row, w) {
                let f = self.factor((*set, bits));
                terms.push((c, f));
            }
        }
        let v = self.total(&terms, s.constant);
        best = self.shorter(best, v);
        // Atoms taken out one by one, and the rest by its values.
        let [(_, rows)] = classes.as_slice() else { return best };
        let singles: Vec<(usize, u128)> =
            (0..self.atoms.len()).map(|i| (i, rows[1 << i])).filter(|x| x.1 != 0).collect();
        for out in 0..1usize << singles.len() {
            let mut left = *rows;
            let mut terms = Vec::new();
            for (k, (i, c)) in singles.iter().enumerate() {
                if out >> k & 1 == 1 {
                    terms.push((*c, self.atoms[*i]));
                    for (r, x) in left.iter_mut().enumerate() {
                        if r >> i & 1 == 1 {
                            *x = x.wrapping_sub(*c) & all;
                        }
                    }
                }
            }
            let mut bases = vec![0];
            for x in &left {
                if !bases.contains(x) && bases.len() < 5 {
                    bases.push(*x);
                }
            }
            for base in bases {
                let shifted = left.map(|x| x.wrapping_sub(base) & all);
                let mut parts = Vec::new();
                if !self.split(&shifted, all, &mut parts) {
                    continue;
                }
                let mut terms = terms.clone();
                for (c, t) in parts {
                    let f = self.function(t);
                    terms.push((c, f));
                }
                // The base is there at every bit, and all ones are -1.
                let v = self.total(&terms, s.constant.wrapping_sub(base));
                best = self.shorter(best, v);
            }
        }
        best
    }

    fn factor(&mut self, f: Factor) -> V {
        let mut v = self.g.int(self.w, f.1);
        for i in (0..self.atoms.len()).filter(|i| f.0 >> i & 1 == 1) {
            v = self.g.bin(BinOp::And, self.atoms[i], v);
        }
        v
    }

    fn write(&mut self, s: &Sum) -> Option<V> {
        if s.products.is_empty() {
            return self.linear(s);
        }
        let rest = Sum { products: BTreeMap::new(), ..s.clone() };
        let mut terms = Vec::new();
        for (key, c) in &s.products {
            let mut v = self.factor(key[0]);
            for f in &key[1..] {
                let f = self.factor(*f);
                v = self.g.bin(BinOp::Mul, v, f);
            }
            terms.push((*c, v));
        }
        let products = self.total(&terms, 0);
        let rest = self.linear(&rest)?;
        let mut best = Some(self.g.bin(BinOp::Add, products, rest));
        for (a, b, rest) in two_factors(s, self.w) {
            let (a, b, rest) = (self.linear(&a)?, self.linear(&b)?, self.linear(&rest)?);
            let v = self.g.bin(BinOp::Mul, a, b);
            let v = self.g.bin(BinOp::Add, v, rest);
            best = self.shorter(best, v);
        }
        best
    }
}

/// Ways to write a sum with products of two as `a * b + rest`, where the rest has no products.
fn two_factors(s: &Sum, w: Width) -> Vec<(Sum, Sum, Sum)> {
    let mut out = Vec::new();
    if s.products.keys().any(|k| k.len() != 2) {
        return out;
    }
    let mut symbols: Vec<Factor> = s.products.keys().flatten().copied().collect();
    symbols.sort_unstable();
    symbols.dedup();
    let get = |p: Factor, q: Factor| s.products.get(&vec![p.min(q), p.max(q)]).copied().unwrap_or(0);
    // A coefficient of a symbol alone, where its mask leaves one to speak of.
    let alone = |f: Factor| s.linear.get(&f.0).map_or(0, |r| r[f.1.trailing_zeros() as usize]);
    for p in &symbols {
        for q in &symbols {
            let c = get(*p, *q);
            // a = p + ..., b = c q + ..., and neither symbol is in both.
            if p == q || c & 1 == 0 || get(*p, *p) != 0 || get(*q, *q) != 0 {
                continue;
            }
            let back = inverse(c);
            for constants in [true, false] {
                let (mut a, mut b) = (Sum::zero(), Sum::zero());
                for r in &symbols {
                    a.put(r.0, r.1, get(*r, *q).wrapping_mul(back), w);
                    b.put(r.0, r.1, get(*p, *r), w);
                }
                if constants {
                    a.constant = alone(*q).wrapping_mul(back) & mask(w);
                    b.constant = alone(*p);
                    if a.constant == 0 && b.constant == 0 {
                        continue;
                    }
                }
                if let Some(ab) = a.times(&b, w) {
                    let rest = s.clone().plus(&ab, u128::MAX, w);
                    if rest.products.is_empty() {
                        out.push((a, b, rest));
                    }
                }
                if out.len() >= 6 {
                    return out;
                }
            }
        }
    }
    out
}

/// A signed comparison made of the sign and the overflow of a difference: `sf != of` is `a < b`.
///
/// With d the sign of `a - b`, x and y the signs of a and b, `a < b` is `d ^ ((x ^ y) & (x ^ d))`. A function of
/// these bits and others can be written with `a < b` in the place of d if it does not depend on d wherever
/// `a < b` does not.
fn compare_signs(g: &mut Graph, v: V) -> V {
    let mut best = v;
    let (f, atoms) = {
        let mut r = Reader::new(g, 1);
        let Some(b) = r.bits(v) else { return v };
        let [(_, f)] = b.as_slice() else { return v };
        (*f, r.atoms)
    };
    for Difference { sign: i, turned, a, b } in differences(g, &atoms) {
        let top = g.width(a) - 1;
        // What `a - 1` can overflow at is known as a value and not by signs.
        let least = (g.as_const(b) == Some(1)).then(|| g.int(top + 1, 1 << top));
        let least = least.map(|k| g.cmp(CmpOp::Eq, a, k)).and_then(|e| atoms.iter().position(|v| *v == e));
        let (x, y) = (g.extract(top, top, a), g.extract(top, top, b));
        // The signs as functions of the atoms there are; new atoms may come behind.
        let mut r = Reader::new(g, 1);
        r.atoms.clone_from(&atoms);
        let (Some(x), Some(y)) = (r.bits(x), r.bits(y)) else { continue };
        let ([(_, x)], [(_, y)]) = (x.as_slice(), y.as_slice()) else { continue };
        let (x, y) = (*x, *y);
        let mut atoms = r.atoms;
        let d = TABLE[i];
        let sign = if turned { !d } else { d };
        let f = least.map_or(f, |e| {
            let (yes, no) = (f & TABLE[e], f & !TABLE[e]);
            let is = x & !sign;
            ((yes | yes >> (1 << e)) & is) | ((no | no << (1 << e)) & !is)
        });
        let less = sign ^ ((x ^ y) & (x ^ sign));
        // Rows in which d is 0 and 1, side by side in the rows where it is 0.
        let step = 1 << i;
        let at = |t: u64| (t & !d, (t & d) >> step);
        let ((f0, f1), (l0, l1)) = (at(f), at(less));
        let free = !(l0 ^ l1) & !d;
        if (f0 ^ f1) & free != 0 {
            continue;
        }
        // For each value of `a < b` that occurs the value of f; the other one can be anything.
        let zero = (f0 & !l0) | (f1 & !l1 & l0);
        let one = (f0 & l0) | (f1 & l1 & !l0);
        let (only0, only1) = (free & !l0, free & l0);
        atoms[i] = g.cmp(CmpOp::Slt, a, b);
        for turn in [0, u64::MAX] {
            let z = zero | (only1 & (one ^ turn));
            let o = one | (only0 & (zero ^ turn));
            let t = (z & !d) | ((o & !d) << step);
            let n = Writer { g, w: 1, atoms: atoms.clone() }.function(t);
            if g.cost(n) < g.cost(best) {
                best = n;
            }
        }
    }
    best
}

/// One of the atoms is the sign of `a - b`, or the opposite of it.
struct Difference {
    sign: usize,
    turned: bool,
    a: V,
    b: V,
}

fn differences(g: &mut Graph, atoms: &[V]) -> Vec<Difference> {
    let mut out = Vec::new();
    let signs: Vec<(usize, V)> = atoms
        .iter()
        .enumerate()
        .filter_map(|(i, s)| match g.node(*s) {
            Node::Extract(hi, lo, v) if hi == lo && hi + 1 == g.width(v) => Some((i, v)),
            _ => None,
        })
        .collect();
    for (sign, v) in &signs {
        let (a, b) = match g.node(*v) {
            Node::Bin(BinOp::Sub, a, b) => (a, b),
            Node::Bin(BinOp::Add, a, c) => match g.as_const(c) {
                Some(c) => (a, g.int(g.width(a), c.wrapping_neg())),
                None => continue,
            },
            Node::Un(UnOp::Neg, b) => (g.int(g.width(b), 0), b),
            _ => continue,
        };
        out.push(Difference { sign: *sign, turned: false, a, b });
    }
    // Where a or b is a sum itself, their difference is written in another way: then two of the signs tell what a and b
    // are, or the sign of the difference and one of the signs.
    for (p, a) in &signs {
        for (q, b) in &signs {
            if q == p || g.width(*b) != g.width(*a) {
                continue;
            }
            let top = g.width(*a) - 1;
            let sub = g.bin(BinOp::Sub, *a, *b);
            let sign = g.extract(top, top, sub);
            // Of the third number the sign is known, so no atom tells of it.
            if g.as_const(sign).is_some() {
                out.push(Difference { sign: *q, turned: false, a: *a, b: sub });
                continue;
            }
            let sum = g.bin(BinOp::Add, *a, *b);
            let above = g.extract(top, top, sum);
            if g.as_const(above).is_some() {
                out.push(Difference { sign: *p, turned: false, a: sum, b: *b });
                continue;
            }
            let not = g.not(sign);
            if let Some(i) = atoms.iter().position(|v| *v == sign || *v == not)
                && ![*p, *q].contains(&i)
            {
                out.push(Difference { sign: i, turned: atoms[i] == not, a: *a, b: *b });
            }
        }
    }
    out
}

/// A shorter form of `v`, or `v`.
pub fn shorten(g: &mut Graph, v: V) -> V {
    let w = g.width(v);
    if g.cost(v) < 4 || w == 0 {
        return v;
    }
    if let Node::Cmp(op @ (CmpOp::Eq | CmpOp::Ne), a, b) = g.node(v) {
        // a == b exactly if a - b == 0, which may have a shorter form.
        let d = g.bin(BinOp::Sub, a, b);
        let e = shorten(g, d);
        let zero = g.int(g.width(a), 0);
        let c = g.cmp(op, e, zero);
        return if g.cost(c) < g.cost(v) { c } else { v };
    }
    let shape = matches!(
        g.node(v),
        Node::Un(..)
            | Node::Zext(_)
            | Node::Bin(BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Shl, ..)
    );
    if !shape {
        return v;
    }
    if w == 1 {
        let c = compare_signs(g, v);
        if c != v {
            return if agree(g, v, c) { c } else { v };
        }
    }
    // Taken apart to the leaves, and with the parts that occur more than once left whole: layers of mixed expressions
    // come off one by one only in the second way, and in the first more may cancel.
    let whole = repeated(g, v);
    let mut best = None;
    for whole in [Some(whole).filter(|x| !x.is_empty()), Some(HashSet::new())].into_iter().flatten() {
        let mut r = Reader::new(g, w);
        r.whole = whole;
        let Some(s) = r.sum(v) else { continue };
        if !r.again && r.constants < 2 {
            continue;
        }
        let atoms = r.atoms;
        let mut out = Writer { g, w, atoms };
        let Some(new) = out.write(&s) else { continue };
        if g.cost(new) >= g.cost(v) || !agree(g, v, new) {
            continue;
        }
        let long = (distinct(g, new), g.cost(new));
        if best.is_none_or(|(_, l)| long < l) {
            best = Some((new, long));
        }
    }
    let Some((new, _)) = best else { return v };
    g.mixed += usize::from(is_mixed(g, v));
    new
}

/// The parts of a sum or a bitwise function that are operations themselves and occur more than once in it.
fn repeated(g: &Graph, v: V) -> HashSet<V> {
    let mut seen = HashSet::new();
    let mut out = HashSet::new();
    let mut work: Vec<V> = g.children(v).collect();
    while let Some(x) = work.pop() {
        if !matches!(g.node(x), Node::Un(..) | Node::Bin(..)) {
            continue;
        }
        if seen.insert(x) {
            work.extend(g.children(x));
        } else {
            out.insert(x);
        }
        if seen.len() > VISITS {
            return HashSet::new();
        }
    }
    out
}

/// How many different nodes a value has, up to a limit.
fn distinct(g: &Graph, v: V) -> usize {
    let mut seen = HashSet::from([v]);
    let mut work = vec![v];
    while let Some(x) = work.pop()
        && seen.len() < 5000
    {
        work.extend(g.children(x).filter(|c| seen.insert(*c)));
    }
    seen.len()
}

/// Whether arithmetic and bitwise operations are nested in each other near the top.
fn is_mixed(g: &Graph, v: V) -> bool {
    let (mut sums, mut bits) = (false, false);
    let mut work = vec![(v, 0)];
    while let Some((v, deep)) = work.pop() {
        match g.node(v) {
            Node::Bin(BinOp::Add | BinOp::Sub | BinOp::Mul, _, b) => sums |= deep == 0 || g.as_const(b).is_none(),
            Node::Bin(BinOp::And | BinOp::Or | BinOp::Xor, ..) => bits = true,
            Node::Un(..) => {}
            _ => continue,
        }
        if deep < 6 {
            work.extend(g.children(v).map(|c| (c, deep + 1)));
        }
    }
    sums && bits
}

/// Whether two values agree, tried on many leaves.
fn agree(g: &Graph, a: V, b: V) -> bool {
    let special = |n: u64| [0, 1, u128::MAX, 1 << 127, u128::MAX >> 1, 2][(n % 6) as usize];
    (0..48u64).all(|n| {
        let leaf = |v: V| {
            let x = mix(u64::from(v.0) << 20 | n);
            if n % 3 == 0 { special(x) } else { u128::from(mix(x)) << 64 | u128::from(x) }
        };

        let (mut one, mut two) = (HashMap::new(), HashMap::new());
        g.eval(a, &leaf, &mut one) == g.eval(b, &leaf, &mut two)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Leaf;
    use firefly_ir::text::parse_expr;

    fn short(text: &str, w: Width) -> String {
        let mut g = Graph::default();
        let e = parse_expr(text, w).unwrap();
        let mem = g.mem_entry();
        let v = g.read(&e, &mut |g, l| g.leaf(Leaf::Entry(l), l.width()), &mut |g, n, a| g.load(n, a, mem));
        let v = crate::shorten_all(&mut g, v, &mut HashMap::new());
        g.write(v, &mut |g, v| match g.node(v) {
            Node::Leaf(Leaf::Entry(l)) => Ok(firefly_ir::Expr::Loc(l)),
            _ => Err(v),
        })
        .unwrap()
        .to_string()
    }

    #[test]
    fn known_patterns() {
        for (long, w, want) in [
            ("(rdi & rsi) + (rdi | rsi)", 64, "rdi + rsi"),
            ("(rdi ^ rsi) + 2 * (rdi & rsi)", 64, "rdi + rsi"),
            ("(rdi | rsi) - (rdi & rsi)", 64, "rdi ^ rsi"),
            ("(rdi & ~rsi) - (~rdi & rsi)", 64, "rdi - rsi"),
            ("rdi + rsi - 2 * (rdi & rsi)", 64, "rdi ^ rsi"),
            ("(rdi | rsi) + (~rdi | rsi) - ~rdi", 64, "rdi + rsi"),
            ("~(~rdi & ~rsi)", 64, "rdi | rsi"),
            (
                "4 * (~rdi & rsi) - (rdi ^ rsi) - (rdi | rsi) + 4 * ~(rdi | rsi) - ~rsi - ~(rdi ^ rsi) + 2 * rdi + 5",
                64,
                "(rdi & rsi) - rdi * 3 + 3",
            ),
            ("(rdi & rsi) * (rdi | rsi) + (rdi & ~rsi) * (~rdi & rsi)", 64, "rdi * rsi"),
            ("(rdi & 0xff) + (rdi | 0xff) - 0xff", 64, "rdi"),
            ("(rdi | 0xf0f0) - (rdi & 0xf0f0)", 64, "rdi ^ 0xf0f0"),
            ("(t0:32 ^ 0x5a) + 2 * (t0:32 & 0x5a)", 32, "t0:32 + 0x5a"),
            ("3 * (rdi ^ rsi) + 6 * (rdi & rsi) + 7", 64, "(rdi + rsi) * 3 + 7"),
            ("((rdi ^ rsi) + 2 * (rdi & rsi)) ^ (rdi + rsi)", 64, "0:64"),
            ("~(rdi + rsi) + (rdi + rsi)", 64, "0xffffffffffffffff:64"),
            ("(rdi & rsi) + (rdi & ~rsi)", 64, "rdi"),
            (
                "(rdi & rsi & rdx) + (rdi | rsi | rdx) - (rdi | rsi) - (rdi & rsi)",
                64,
                "(rdx & ~(rdi ^ rsi)) - (rdi & rsi)",
            ),
            ("(rdi * (rdi + 1)) & 1", 64, "0:64"),
            ("(rdi | rsi) + (rdi & rsi) == rdi + rsi", 1, "1:1"),
            ("((rdi - rsi)[63:63] ^ ((rdi ^ rsi) & (rdi ^ (rdi - rsi)))[63:63])", 1, "rdi <s rsi"),
            ("~((t0:32 - 5)[31:31] ^ ((t0:32 ^ 5) & (t0:32 ^ (t0:32 - 5)))[31:31]) & (t0:32 != 5)", 1, "5 <s t0:32"),
            ("(rdi != 1) & ~((rdi == 0x8000000000000000) ^ (rdi - 1)[63:63])", 1, "1 <s rdi"),
            ("((0 - rdi) ^ (rdi & (0 - rdi)))[63:63]", 1, "0 <s rdi"),
            // One of the numbers is never negative.
            ("(zx64(t0:32) - (5 - rdi))[63:63] & ~(5 - rdi)[63:63]", 1, "zx64(t0:32) <s 5 - rdi"),
            ("(5 - rdi - zx64(t0:32))[63:63] | (5 - rdi)[63:63]", 1, "5 - rdi <s zx64(t0:32)"),
            // The same where one side is a sum, so that the difference is written in another way.
            (
                "((rdi + 1 - rsi) ^ ((rdi + 1 ^ rsi) & (rdi + 1 ^ (rdi + 1 - rsi))))[63:63] | (rsi == rdi + 1)",
                1,
                "rdi + 1 <=s rsi",
            ),
            ("((rdi - 4) ^ ((rdi + 1 ^ 5) & (rdi + 1 ^ (rdi - 4))))[63:63]", 1, "rdi + 1 <s 5"),
            ("zx8(rdi <u 4) | zx8(rsi <u rdx) == 0", 1, "(3 <u rdi) & (rdx <=u rsi)"),
            ("(rdi - 1 <u 3) | (rdi == 4)", 1, "rdi - 1 <u 4"),
            ("(2 <u rdi - 1) & (rdi != 4)", 1, "3 <u rdi - 1"),
            ("cat(0:32, t0:32) /u zx64(t1:32) == zx64((cat(0:32, t0:32) /u zx64(t1:32))[31:0])", 1, "t1:32 != 0"),
            ("(zx64(t0:32) * 0x80078071)[63:47]", 17, "(t0:32 /u 0xfff1)[16:0]"),
            ("t0:32 - zx32((zx64(t0:32) * 0x80078071)[63:47]) * 0xfff1", 32, "t0:32 %u 0xfff1"),
            ("t0:32 - zx32((zx64(t0:32) * 0xcccccccd)[63:35]) * 10", 32, "t0:32 %u 0xa"),
            // By 7 it takes a factor of 33 bits.
            (
                "zx32((zx32((t0:32 - (zx64(t0:32) * 0x24924925)[63:32])[31:1]) + (zx64(t0:32) * 0x24924925)[63:32])[31:2])",
                32,
                "t0:32 /u 7",
            ),
            ("(zx128(rdi) * 0xcccccccccccccccd)[127:67]", 61, "(rdi /u 0xa)[60:0]"),
            // One less in the factor, and it is not a division any more.
            ("(zx64(t0:32) * 0x80078070)[63:47]", 17, "(zx64(t0:32) * 0x80078070)[63:47]"),
            ("(rdi + 3) * (rsi + 5) - 15 - 5 * rdi - 3 * rsi", 64, "rdi * rsi"),
        ] {
            let got = short(long, w);
            assert_eq!(got, want, "{long}");
        }
    }
}
