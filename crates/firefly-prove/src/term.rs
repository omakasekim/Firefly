//! Terms of the prover: a shared graph of bit vectors and memories, simplified while it is built.
//!
//! Children always have smaller numbers than their parents. Every walk goes over the numbers and not over the
//! graph, so the depth of a term cannot exhaust the stack.
//!
//! Each term knows whether it was computed from the stack pointer at the entry ([`Terms::tainted`]). The proof uses
//! this to say which addresses may point into the function's own stack frame.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;

use firefly_ir::{BinOp, CmpOp, UnOp, Width, eval, mask};

pub type T = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Const(Width, u128),
    Var(Width, u32),
    /// A memory: a byte for each 64-bit address.
    Mem(u32),
    Un(UnOp, T),
    Bin(BinOp, T, T),
    Cmp(CmpOp, T, T),
    Ite(T, T, T),
    Zext(Width, T),
    Sext(Width, T),
    Extract(u8, u8, T),
    Concat(T, T),
    /// One byte of a memory.
    Select(T, T),
    /// A memory, an address, a byte.
    Store(T, T, T),
}

/// The width that stands for a memory.
pub const MEM: Width = 0;

#[derive(Clone, Debug)]
pub struct Terms {
    nodes: Vec<Node>,
    widths: Vec<Width>,
    taint: Vec<bool>,
    ids: HashMap<Node, T>,
    names: Vec<(String, bool)>,
    /// The stack pointer at the entry.
    sp: T,
    /// Whether `sp` leaves the remainder 8 when divided by 16, as the calling conventions say.
    aligned: bool,
    /// Whether a simplification used that.
    pub used_alignment: bool,
}

impl Terms {
    pub fn new(aligned: bool) -> Terms {
        let mut t = Terms {
            nodes: vec![],
            widths: vec![],
            taint: vec![],
            ids: HashMap::new(),
            names: vec![],
            sp: 0,
            aligned,
            used_alignment: false,
        };
        t.sp = t.var(64, "sp", true);
        t
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn node(&self, t: T) -> Node {
        self.nodes[t as usize]
    }

    pub fn width(&self, t: T) -> Width {
        self.widths[t as usize]
    }

    /// Whether the value may have been computed from the stack pointer at the entry.
    pub fn tainted(&self, t: T) -> bool {
        self.taint[t as usize]
    }

    pub fn sp(&self) -> T {
        self.sp
    }

    fn push(&mut self, n: Node, w: Width, taint: bool) -> T {
        if let Some(t) = self.ids.get(&n) {
            return *t;
        }
        let id = self.nodes.len() as T;
        self.nodes.push(n);
        self.widths.push(w);
        self.taint.push(taint);
        self.ids.insert(n, id);
        id
    }

    /// A new variable. Two calls give two variables, whatever their names.
    pub fn var(&mut self, w: Width, name: &str, taint: bool) -> T {
        let n = self.names.len() as u32;
        self.names.push((name.into(), taint));
        self.push(if w == MEM { Node::Mem(n) } else { Node::Var(w, n) }, w, taint)
    }

    pub fn mem(&mut self, name: &str) -> T {
        self.var(MEM, name, false)
    }

    /// The name of a variable, unique in this graph.
    pub fn name(&self, t: T) -> Option<String> {
        match self.node(t) {
            Node::Var(_, n) | Node::Mem(n) => Some(format!("{}!{n}", self.names[n as usize].0)),
            _ => None,
        }
    }

    pub fn int(&mut self, w: Width, v: u128) -> T {
        self.push(Node::Const(w, v & mask(w)), w, false)
    }

    pub fn bool(&mut self, v: bool) -> T {
        self.int(1, v.into())
    }

    pub fn as_int(&self, t: T) -> Option<u128> {
        match self.node(t) {
            Node::Const(_, v) => Some(v),
            _ => None,
        }
    }

    pub fn is_true(&self, t: T) -> bool {
        self.node(t) == Node::Const(1, 1)
    }

    pub fn is_false(&self, t: T) -> bool {
        self.node(t) == Node::Const(1, 0)
    }

    /// `t` as a term plus a constant.
    pub fn split(&self, t: T) -> (Option<T>, u128) {
        match self.node(t) {
            Node::Const(_, v) => (None, v),
            Node::Bin(BinOp::Add, a, b) => match self.as_int(b) {
                Some(c) => (Some(a), c),
                None => (Some(t), 0),
            },
            _ => (Some(t), 0),
        }
    }

    /// The constant `c`, if the term is the stack pointer at the entry plus `c`.
    pub fn sp_offset(&self, t: T) -> Option<i64> {
        let (base, c) = self.split(t);
        (base == Some(self.sp)).then_some(c as u64 as i64)
    }

    fn either(&self, ts: &[T]) -> bool {
        ts.iter().any(|t| self.tainted(*t))
    }

    pub fn un(&mut self, op: UnOp, a: T) -> T {
        let w = self.width(a);
        match (op, self.node(a)) {
            (_, Node::Const(_, v)) => return self.int(w, eval::un(op, w, v)),
            (UnOp::Not, Node::Un(UnOp::Not, x)) | (UnOp::Neg, Node::Un(UnOp::Neg, x)) => return x,
            (UnOp::Neg, _) if w == 1 => return a,
            (UnOp::Neg, Node::Bin(BinOp::Sub, x, y)) => return self.bin(BinOp::Sub, y, x),
            _ => {}
        }
        self.push(Node::Un(op, a), w, self.tainted(a))
    }

    pub fn not(&mut self, a: T) -> T {
        self.un(UnOp::Not, a)
    }

    pub fn and(&mut self, a: T, b: T) -> T {
        self.bin(BinOp::And, a, b)
    }

    pub fn or(&mut self, a: T, b: T) -> T {
        self.bin(BinOp::Or, a, b)
    }

    pub fn all(&mut self, ts: &[T]) -> T {
        let mut r = self.bool(true);
        for t in ts {
            r = self.and(r, *t);
        }
        r
    }

    pub fn eq(&mut self, a: T, b: T) -> T {
        self.cmp(CmpOp::Eq, a, b)
    }

    pub fn add_int(&mut self, a: T, c: u128) -> T {
        let c = self.int(self.width(a), c);
        self.bin(BinOp::Add, a, c)
    }

    pub fn bin(&mut self, op: BinOp, a: T, b: T) -> T {
        use BinOp::*;
        let w = self.width(a);
        debug_assert_eq!(w, self.width(b));
        if let (Some(x), Some(y)) = (self.as_int(a), self.as_int(b)) {
            return self.int(w, eval::bin(op, w, x, y));
        }
        let commutes = matches!(op, Add | Mul | And | Or | Xor);
        // A constant goes to the right; the rest is in the order of the numbers.
        let (a, b) = match (commutes, self.as_int(a).is_some(), self.as_int(b).is_some()) {
            (true, true, _) => (b, a),
            (true, false, false) if a > b => (b, a),
            _ => (a, b),
        };
        let ones = mask(w);
        if let Some(c) = self.as_int(b) {
            match op {
                Add | Sub | Or | Xor | Shl | LShr | AShr if c == 0 => return a,
                Mul | And if c == 0 => return b,
                And if c == ones => return a,
                Or if c == ones => return b,
                Xor if c == ones => return self.not(a),
                Mul | UDiv if c == 1 => return a,
                URem if c == 1 => return self.int(w, 0),
                Shl | LShr if c >= u128::from(w) => return self.int(w, 0),
                Sub => return self.add_int(a, c.wrapping_neg()),
                // One shape for what compilers write in two ways.
                Mul | UDiv if c.is_power_of_two() => {
                    let k = self.int(w, c.trailing_zeros().into());
                    return self.bin(if op == Mul { Shl } else { LShr }, a, k);
                }
                URem if c.is_power_of_two() => {
                    let m = self.int(w, c - 1);
                    return self.bin(And, a, m);
                }
                _ => {}
            }
            if let Node::Bin(o, x, y) = self.node(a)
                && let Some(y) = self.as_int(y)
            {
                // The shifts are below the width here: greater ones are gone.
                match (o, op) {
                    (Shl, Shl) | (LShr, LShr) => {
                        let sum = y + c;
                        if sum >= u128::from(w) {
                            return self.int(w, 0);
                        }
                        let k = self.int(w, sum);
                        return self.bin(op, x, k);
                    }
                    (Shl, Mul) | (Mul, Shl) => {
                        let (k, c) = if o == Shl { (y, c) } else { (c, y) };
                        let c = self.int(w, eval::bin(Shl, w, c, k));
                        return self.bin(Mul, x, c);
                    }
                    _ => {}
                }
            }
            let inner = match self.node(a) {
                Node::Bin(o, x, y) if o == op => self.as_int(y).map(|y| (x, y)),
                _ => None,
            };
            if let (Some((x, y)), true) = (inner, matches!(op, Add | Mul | And | Or | Xor)) {
                let c = self.int(w, eval::bin(op, w, y, c));
                return self.bin(op, x, c);
            }
            if op == And
                && let Some(t) = self.align(a, c)
            {
                return t;
            }
        }
        if self.as_int(a) == Some(0) {
            match op {
                Shl | LShr | AShr => return a,
                Sub => return self.un(UnOp::Neg, b),
                _ => {}
            }
        }
        if a == b {
            match op {
                Sub | Xor => return self.int(w, 0),
                And | Or => return a,
                _ => {}
            }
        }
        if matches!(op, UDiv | URem | SDiv | SRem)
            && let Some(t) = self.narrow_division(op, a, b)
        {
            return t;
        }
        match op {
            // The constants of a sum are moved out, so that an address is a base and an offset.
            Add => {
                let ((x, c), (y, d)) = (self.split(a), self.split(b));
                if let (Some(x), Some(y)) = (x, y) {
                    if c != 0 || d != 0 {
                        let s = self.bin(Add, x, y);
                        return self.add_int(s, c.wrapping_add(d));
                    }
                    for (p, q) in [(x, y), (y, x)] {
                        match self.node(p) {
                            Node::Bin(Sub, m, s) if s == q => return m,
                            Node::Un(UnOp::Neg, m) => return self.bin(Sub, q, m),
                            _ => {}
                        }
                    }
                }
            }
            Sub => {
                let ((x, c), (y, d)) = (self.split(a), self.split(b));
                if let Some(y) = y
                    && (d != 0 || (c != 0 && x.is_some()))
                {
                    let x = match x {
                        Some(x) => x,
                        None => self.int(w, 0),
                    };
                    let s = self.bin(Sub, x, y);
                    return self.add_int(s, c.wrapping_sub(d));
                }
                if let Node::Bin(Add, p, q) = self.node(a) {
                    if p == b {
                        return q;
                    }
                    if q == b {
                        return p;
                    }
                }
            }
            And | Or | Xor => {
                let (na, nb) = (self.node(a), self.node(b));
                if na == Node::Un(UnOp::Not, b) || nb == Node::Un(UnOp::Not, a) {
                    return self.int(w, if op == And { 0 } else { ones });
                }
                if op == Xor {
                    for (p, n) in [(a, nb), (b, na)] {
                        if let Node::Bin(Xor, x, y) = n {
                            if x == p {
                                return y;
                            }
                            if y == p {
                                return x;
                            }
                        }
                    }
                } else {
                    // Absorption: p & (p & q), p & (p | q) and their duals.
                    for (p, q, n) in [(a, b, nb), (b, a, na)] {
                        if let Node::Bin(o @ (And | Or), x, y) = n
                            && (x == p || y == p)
                        {
                            return if o == op { q } else { p };
                        }
                    }
                }
            }
            _ => {}
        }
        self.push(Node::Bin(op, a, b), w, self.either(&[a, b]))
    }

    /// A division of extended values as an extended division, with the cases in which that is not the same. A
    /// processor divides twice as many bits as the program asked for, and a solver cannot see through that.
    fn narrow_division(&mut self, op: BinOp, a: T, b: T) -> Option<T> {
        use BinOp::*;
        let w = self.width(a);
        let signed = matches!(op, SDiv | SRem);
        // How many bits an operand really has.
        let from = |t: &Terms, x: T| match t.node(x) {
            Node::Zext(_, y) if !signed => Some(t.width(y)),
            Node::Sext(_, y) if signed => Some(t.width(y)),
            // Not negative, so one more bit makes it a signed number.
            Node::Zext(_, y) if t.width(y) + 1 < w => Some(t.width(y) + 1),
            Node::Const(_, v) if !signed => Some((128 - v.leading_zeros()).max(1) as u8),
            Node::Const(_, v) => {
                let v = eval::signed(w, v);
                let used = 129 - if v < 0 { v.leading_ones() } else { v.leading_zeros() };
                Some(used.min(w.into()) as u8)
            }
            _ => None,
        };
        let n = from(self, a)?.max(from(self, b)?).max(2);
        if n >= w || (self.as_int(a).is_some() && self.as_int(b).is_some()) {
            return None;
        }
        let (x, y) = (self.extract(n - 1, 0, a), self.extract(n - 1, 0, b));
        let r = self.bin(op, x, y);
        let r = if signed { self.sext(w, r) } else { self.zext(w, r) };
        // By zero: all ones, which has more ones in the wider form. The signed division of the smallest number by
        // -1 does not fit into the narrower form. The remainders are the same in every case.
        let (odd, value) = match op {
            UDiv => {
                let zero = self.int(n, 0);
                (self.eq(y, zero), mask(w))
            }
            SDiv => {
                let (min, minus) = (self.int(n, 1 << (n - 1)), self.int(n, mask(n)));
                let (p, q) = (self.eq(x, min), self.eq(y, minus));
                (self.and(p, q), 1 << (n - 1))
            }
            _ => return Some(r),
        };
        let value = self.int(w, value);
        Some(self.ite(odd, value, r))
    }

    /// So many low bits are zero whatever the variables are.
    pub fn low_zeros(&self, x: T) -> u32 {
        let mut least = u32::MAX;
        // Sums and what cannot take a low zero away are looked through, but not without end.
        let mut todo = vec![(x, 0u32)];
        let mut steps = 0;
        while let Some((x, more)) = todo.pop() {
            steps += 1;
            if steps > 64 {
                return 0;
            }
            match self.node(x) {
                Node::Const(_, 0) => {}
                Node::Const(_, v) => least = least.min(v.trailing_zeros() + more),
                Node::Bin(BinOp::Add | BinOp::Sub | BinOp::Or | BinOp::Xor, a, b) | Node::Ite(_, a, b) => {
                    todo.extend([(a, more), (b, more)]);
                }
                Node::Bin(BinOp::Shl, a, k) => match self.as_int(k) {
                    Some(k) => todo.push((a, more.saturating_add(k.min(128) as u32))),
                    None => least = least.min(more),
                },
                Node::Bin(BinOp::Mul, a, k) => match self.as_int(k) {
                    Some(k) if k != 0 => todo.push((a, more.saturating_add(k.trailing_zeros()))),
                    _ => least = least.min(more),
                },
                Node::Zext(_, a) | Node::Sext(_, a) | Node::Extract(_, 0, a) => todo.push((a, more)),
                _ => least = least.min(more),
            }
        }
        least.min(self.width(x).into())
    }

    /// `sp + k` with only its lowest bits, or without them, if the alignment of `sp` tells what they are.
    fn align(&mut self, a: T, c: u128) -> Option<T> {
        let off = self.sp_offset(a)? as u64;
        let c = c as u64;
        if self.aligned && c <= 15 {
            self.used_alignment = true;
            return Some(self.int(64, (off.wrapping_add(8) & c).into()));
        }
        if !self.aligned || c | 15 != u64::MAX || (!c).wrapping_add(1) & !c != 0 {
            return None;
        }
        self.used_alignment = true;
        let low = off.wrapping_add(8) & !c;
        let s = self.sp;
        Some(self.add_int(s, off.wrapping_sub(low).into()))
    }

    pub fn cmp(&mut self, op: CmpOp, a: T, b: T) -> T {
        use CmpOp::*;
        let w = self.width(a);
        debug_assert_eq!(w, self.width(b));
        match op {
            Ne => {
                let e = self.cmp(Eq, a, b);
                return self.not(e);
            }
            Ule | Sle => {
                let l = self.cmp(if op == Ule { Ult } else { Slt }, b, a);
                return self.not(l);
            }
            _ => {}
        }
        if w != MEM {
            if let (Some(x), Some(y)) = (self.as_int(a), self.as_int(b)) {
                return self.bool(eval::cmp(op, w, x, y));
            }
            if op == Ult && (self.as_int(b) == Some(0) || self.as_int(a) == Some(mask(w))) {
                return self.bool(false);
            }
        }
        if a == b {
            return self.bool(op == Eq);
        }
        if op != Eq {
            return self.push(Node::Cmp(op, a, b), 1, self.either(&[a, b]));
        }
        let (a, b) = if self.as_int(a).is_some() || (self.as_int(b).is_none() && a > b) { (b, a) } else { (a, b) };
        if let Some(c) = self.as_int(b) {
            if w == 1 {
                return if c == 1 { a } else { self.not(a) };
            }
            match self.node(a) {
                Node::Bin(o @ (BinOp::Add | BinOp::Xor), x, y) => {
                    if let Some(y) = self.as_int(y) {
                        let v = if o == BinOp::Add { c.wrapping_sub(y) } else { c ^ y };
                        let v = self.int(w, v);
                        return self.eq(x, v);
                    }
                    if o == BinOp::Xor && c == 0 {
                        return self.eq(x, y);
                    }
                }
                Node::Bin(BinOp::Sub, x, y) if c == 0 => return self.eq(x, y),
                Node::Un(op, x) => {
                    let v = self.int(w, eval::un(op, w, c));
                    return self.eq(x, v);
                }
                Node::Ite(p, x, y) if self.as_int(x).is_some() || self.as_int(y).is_some() => {
                    let (x, y) = (self.eq(x, b), self.eq(y, b));
                    return self.ite(p, x, y);
                }
                Node::Zext(_, x) => {
                    let from = self.width(x);
                    if c & !mask(from) != 0 {
                        return self.bool(false);
                    }
                    let v = self.int(from, c);
                    return self.eq(x, v);
                }
                _ => {}
            }
        } else if w != MEM {
            if let (Node::Ite(p, x, y), Node::Ite(q, u, v)) = (self.node(a), self.node(b))
                && p == q
            {
                let (x, y) = (self.eq(x, u), self.eq(y, v));
                return self.ite(p, x, y);
            }
            let ((x, c), (y, d)) = (self.split(a), self.split(b));
            if x == y {
                return self.bool(c == d);
            }
        }
        self.push(Node::Cmp(Eq, a, b), 1, self.either(&[a, b]))
    }

    pub fn ite(&mut self, c: T, a: T, b: T) -> T {
        debug_assert_eq!(self.width(a), self.width(b));
        if a == b || self.is_true(c) {
            return a;
        }
        if self.is_false(c) {
            return b;
        }
        if let Node::Un(UnOp::Not, x) = self.node(c) {
            return self.ite(x, b, a);
        }
        if let Node::Ite(d, x, _) = self.node(a)
            && d == c
        {
            return self.ite(c, x, b);
        }
        if let Node::Ite(d, _, y) = self.node(b)
            && d == c
        {
            return self.ite(c, a, y);
        }
        let w = self.width(a);
        if w == 1 {
            match (self.as_int(a), self.as_int(b)) {
                (Some(1), Some(_)) => return c,
                (Some(0), Some(_)) => return self.not(c),
                (Some(1), None) => return self.or(c, b),
                (None, Some(0)) => return self.and(c, a),
                (Some(0), None) => {
                    let n = self.not(c);
                    return self.and(n, b);
                }
                (None, Some(1)) => {
                    let n = self.not(c);
                    return self.or(n, a);
                }
                _ => {}
            }
        }
        // Which of two clean values is taken may depend on the stack pointer; the result is still not computed
        // from it. A memory carries no taint: what may be stored into it is checked where it is stored.
        let taint = w != MEM && self.either(&[a, b]);
        self.push(Node::Ite(c, a, b), w, taint)
    }

    pub fn zext(&mut self, w: Width, a: T) -> T {
        if w == self.width(a) {
            return a;
        }
        match self.node(a) {
            Node::Const(_, v) => self.int(w, v),
            Node::Zext(_, x) => self.zext(w, x),
            Node::Ite(c, x, y) if self.width(a) > 1 && (self.as_int(x).is_some() || self.as_int(y).is_some()) => {
                let (x, y) = (self.zext(w, x), self.zext(w, y));
                self.ite(c, x, y)
            }
            _ => self.push(Node::Zext(w, a), w, self.tainted(a)),
        }
    }

    pub fn sext(&mut self, w: Width, a: T) -> T {
        let from = self.width(a);
        if w == from {
            return a;
        }
        match self.node(a) {
            Node::Const(_, v) => self.int(w, eval::signed(from, v) as u128),
            Node::Sext(_, x) => self.sext(w, x),
            // The upper bit is 0.
            Node::Zext(_, x) => self.zext(w, x),
            _ => self.push(Node::Sext(w, a), w, self.tainted(a)),
        }
    }

    pub fn extract(&mut self, hi: u8, lo: u8, a: T) -> T {
        let w = self.width(a);
        let to = hi - lo + 1;
        if to == w {
            return a;
        }
        match self.node(a) {
            Node::Const(_, v) => return self.int(to, v >> lo),
            Node::Extract(_, l, x) => return self.extract(hi + l, lo + l, x),
            Node::Concat(x, y) => {
                let n = self.width(y);
                if lo >= n {
                    return self.extract(hi - n, lo - n, x);
                }
                if hi < n {
                    return self.extract(hi, lo, y);
                }
                let (x, y) = (self.extract(hi - n, 0, x), self.extract(n - 1, lo, y));
                return self.concat(x, y);
            }
            Node::Zext(_, x) | Node::Sext(_, x) if hi < self.width(x) => return self.extract(hi, lo, x),
            Node::Zext(_, x) => {
                let n = self.width(x);
                if lo >= n {
                    return self.int(to, 0);
                }
                let x = self.extract(n - 1, lo, x);
                return self.zext(to, x);
            }
            Node::Ite(c, x, y) if self.as_int(x).is_some() || self.as_int(y).is_some() => {
                let (x, y) = (self.extract(hi, lo, x), self.extract(hi, lo, y));
                return self.ite(c, x, y);
            }
            Node::Bin(op @ (BinOp::And | BinOp::Or | BinOp::Xor), x, y) if self.as_int(y).is_some() => {
                let (x, y) = (self.extract(hi, lo, x), self.extract(hi, lo, y));
                return self.bin(op, x, y);
            }
            Node::Un(UnOp::Not, x) => {
                let x = self.extract(hi, lo, x);
                return self.not(x);
            }
            _ => {}
        }
        self.push(Node::Extract(hi, lo, a), to, self.tainted(a))
    }

    pub fn concat(&mut self, a: T, b: T) -> T {
        let (wa, wb) = (self.width(a), self.width(b));
        let w = wa + wb;
        let (na, nb) = (self.node(a), self.node(b));
        match (na, nb) {
            (Node::Const(_, x), Node::Const(_, y)) => return self.int(w, x << wb | y),
            (Node::Const(_, 0), _) => return self.zext(w, b),
            (Node::Extract(h, l, x), Node::Extract(h2, l2, y)) if x == y && l == h2 + 1 => {
                return self.extract(h, l2, x);
            }
            // The low part may be a whole value whose upper bits were cut off before.
            (Node::Extract(h, l, x), Node::Concat(p, q)) => {
                if let Node::Extract(h2, l2, y) = self.node(p)
                    && x == y
                    && l == h2 + 1
                {
                    let p = self.extract(h, l2, x);
                    return self.concat(p, q);
                }
            }
            _ => {}
        }
        // Upper bits that repeat the sign: what a processor makes before a signed division.
        if let Node::Extract(h, l, x) = na
            && l == wb
            && self.extract(l - 1, 0, x) == b
        {
            return self.extract(h, 0, x);
        }
        if let Node::Bin(BinOp::AShr, x, k) = na
            && x == b
            && self.as_int(k).is_some_and(|k| k + 1 >= wb.into())
        {
            return self.sext(w, b);
        }
        // Concatenations hang to the right, so that bytes that belong together meet.
        if let Node::Concat(p, q) = na {
            let low = self.concat(q, b);
            return self.concat(p, low);
        }
        self.push(Node::Concat(a, b), w, self.either(&[a, b]))
    }

    /// Whether two addresses are certainly the same (`Some(true)`) or certainly not.
    fn same_address(&self, a: T, b: T) -> Option<bool> {
        let ((x, c), (y, d)) = (self.split(a), self.split(b));
        if x == y { Some(c == d) } else { None }
    }

    /// The byte at an address. `taint` says whether a byte that was not stored visibly may be computed from the
    /// stack pointer.
    pub fn select(&mut self, m: T, a: T, taint: bool) -> T {
        let mut m = m;
        // Stores that may or may not be meant, but whose distance does not involve the stack pointer any more: an
        // index into an array of the frame. Choosing between them here is much easier than for the solver.
        let mut maybe: Vec<(T, T)> = vec![];
        while let Node::Store(under, at, v) = self.node(m) {
            match self.same_address(at, a) {
                Some(true) => return self.choose(maybe, v),
                Some(false) => {}
                None => {
                    if !(self.tainted(a) && self.tainted(at)) || maybe.len() >= 256 {
                        break;
                    }
                    let d = self.bin(BinOp::Sub, a, at);
                    if self.tainted(d) {
                        break;
                    }
                    let zero = self.int(64, 0);
                    let is = self.eq(d, zero);
                    maybe.push((is, v));
                }
            }
            m = under;
        }
        let t = self.push(Node::Select(m, a), 8, taint);
        // The same byte may be asked for with both answers.
        self.taint[t as usize] |= taint;
        self.choose(maybe, t)
    }

    /// The first value whose condition holds, or `last`.
    fn choose(&mut self, maybe: Vec<(T, T)>, last: T) -> T {
        maybe.into_iter().rev().fold(last, |r, (is, v)| self.ite(is, v, r))
    }

    pub fn store(&mut self, m: T, a: T, v: T) -> T {
        if let Node::Store(under, at, _) = self.node(m)
            && at == a
        {
            return self.store(under, a, v);
        }
        if self.node(v) == Node::Select(m, a) {
            return m;
        }
        self.push(Node::Store(m, a, v), MEM, false)
    }

    pub fn load(&mut self, m: T, a: T, bytes: u8, taint: bool) -> T {
        let mut r = self.select(m, a, taint);
        for i in 1..bytes {
            let at = self.add_int(a, i.into());
            let b = self.select(m, at, taint);
            r = self.concat(b, r);
        }
        r
    }

    pub fn store_all(&mut self, m: T, a: T, bytes: u8, v: T) -> T {
        let mut m = m;
        for i in 0..bytes {
            let at = self.add_int(a, i.into());
            let b = self.extract(8 * i + 7, 8 * i, v);
            m = self.store(m, at, b);
        }
        m
    }

    fn children(&self, t: T) -> ([T; 3], usize) {
        match self.node(t) {
            Node::Const(..) | Node::Var(..) | Node::Mem(_) => ([0; 3], 0),
            Node::Un(_, a) | Node::Zext(_, a) | Node::Sext(_, a) | Node::Extract(_, _, a) => ([a, 0, 0], 1),
            Node::Bin(_, a, b) | Node::Cmp(_, a, b) | Node::Concat(a, b) | Node::Select(a, b) => ([a, b, 0], 2),
            Node::Ite(a, b, c) | Node::Store(a, b, c) => ([a, b, c], 3),
        }
    }

    /// All terms in these, children first.
    pub fn reachable(&self, roots: &[T]) -> Vec<T> {
        let Some(top) = roots.iter().max() else { return vec![] };
        let mut seen = vec![false; *top as usize + 1];
        for r in roots {
            seen[*r as usize] = true;
        }
        for t in (0..=*top).rev() {
            if seen[t as usize] {
                let (c, n) = self.children(t);
                for x in &c[..n] {
                    seen[*x as usize] = true;
                }
            }
        }
        (0..=*top).filter(|t| seen[*t as usize]).collect()
    }

    /// The variables in these terms.
    pub fn vars(&self, roots: &[T]) -> BTreeSet<T> {
        let is = |t: &T| matches!(self.node(*t), Node::Var(..) | Node::Mem(_));
        self.reachable(roots).into_iter().filter(is).collect()
    }

    pub fn children_of(&self, t: T) -> Vec<T> {
        let (c, n) = self.children(t);
        c[..n].to_vec()
    }

    /// The same operator on other operands.
    pub fn replace_children(&mut self, t: T, with: &HashMap<T, T>) -> T {
        let (c, n) = self.children(t);
        let k = c.map(|x| with.get(&x).copied().unwrap_or(x));
        if c[..n] == k[..n] {
            return t;
        }
        match self.node(t) {
            Node::Const(..) | Node::Var(..) | Node::Mem(_) => t,
            Node::Un(o, _) => self.un(o, k[0]),
            Node::Bin(o, ..) => self.bin(o, k[0], k[1]),
            Node::Cmp(o, ..) => self.cmp(o, k[0], k[1]),
            Node::Ite(..) => self.ite(k[0], k[1], k[2]),
            Node::Zext(w, _) => self.zext(w, k[0]),
            Node::Sext(w, _) => self.sext(w, k[0]),
            Node::Extract(h, l, _) => self.extract(h, l, k[0]),
            Node::Concat(..) => self.concat(k[0], k[1]),
            Node::Select(..) => {
                let taint = self.tainted(t);
                self.select(k[0], k[1], taint)
            }
            Node::Store(..) => self.store(k[0], k[1], k[2]),
        }
    }

    fn sort(&self, t: T) -> String {
        match self.width(t) {
            MEM => "(Array (_ BitVec 64) (_ BitVec 8))".into(),
            w => format!("(_ BitVec {w})"),
        }
    }

    fn smt_name(&self, t: T) -> String {
        match self.node(t) {
            Node::Const(w, v) if w % 4 == 0 => format!("#x{v:0n$x}", n = usize::from(w / 4)),
            Node::Const(w, v) => format!("#b{v:0n$b}", n = usize::from(w)),
            Node::Var(..) | Node::Mem(_) => format!("|{}|", self.name(t).unwrap_or_default()),
            _ => format!("n{t}"),
        }
    }

    /// Declares the variables of the terms and defines each term, in SMT-LIB. Afterwards `n5` is term 5.
    pub fn smt(&self, roots: &[T], out: &mut String) {
        for t in self.reachable(roots) {
            let n = |t: T| self.smt_name(t);
            let body = match self.node(t) {
                Node::Const(..) => continue,
                Node::Var(..) | Node::Mem(_) => {
                    let _ = writeln!(out, "(declare-fun {} () {})", n(t), self.sort(t));
                    continue;
                }
                Node::Un(o, a) => format!("({} {})", if o == UnOp::Not { "bvnot" } else { "bvneg" }, n(a)),
                Node::Bin(o, a, b) => {
                    let o = match o {
                        BinOp::Add => "bvadd",
                        BinOp::Sub => "bvsub",
                        BinOp::Mul => "bvmul",
                        BinOp::UDiv => "bvudiv",
                        BinOp::URem => "bvurem",
                        BinOp::SDiv => "bvsdiv",
                        BinOp::SRem => "bvsrem",
                        BinOp::And => "bvand",
                        BinOp::Or => "bvor",
                        BinOp::Xor => "bvxor",
                        BinOp::Shl => "bvshl",
                        BinOp::LShr => "bvlshr",
                        BinOp::AShr => "bvashr",
                    };
                    format!("({o} {} {})", n(a), n(b))
                }
                Node::Cmp(o, a, b) => {
                    let (o, not) = match o {
                        CmpOp::Eq => ("=", false),
                        CmpOp::Ne => ("=", true),
                        CmpOp::Ult => ("bvult", false),
                        CmpOp::Ule => ("bvule", false),
                        CmpOp::Slt => ("bvslt", false),
                        CmpOp::Sle => ("bvsle", false),
                    };
                    let (yes, no) = if not { ("#b0", "#b1") } else { ("#b1", "#b0") };
                    format!("(ite ({o} {} {}) {yes} {no})", n(a), n(b))
                }
                Node::Ite(c, a, b) => format!("(ite (= {} #b1) {} {})", n(c), n(a), n(b)),
                Node::Zext(w, a) => format!("((_ zero_extend {}) {})", w - self.width(a), n(a)),
                Node::Sext(w, a) => format!("((_ sign_extend {}) {})", w - self.width(a), n(a)),
                Node::Extract(h, l, a) => format!("((_ extract {h} {l}) {})", n(a)),
                Node::Concat(a, b) => format!("(concat {} {})", n(a), n(b)),
                Node::Select(m, a) => format!("(select {} {})", n(m), n(a)),
                Node::Store(m, a, v) => format!("(store {} {} {})", n(m), n(a), n(v)),
            };
            let _ = writeln!(out, "(define-fun n{t} () {} {body})", self.sort(t));
        }
    }

    /// The name of a term in the text that [`Terms::smt`] wrote.
    pub fn smt_ref(&self, t: T) -> String {
        self.smt_name(t)
    }

    /// The values of terms, when each variable has the value that `var` gives, and each memory the bytes that `mem`
    /// gives. This is the meaning of a term, and it is tested against the interpreter.
    pub fn eval(&self, roots: &[T], var: &dyn Fn(T) -> u128, mem: &dyn Fn(T, u64) -> u8) -> Vec<u128> {
        let mut vals: HashMap<T, u128> = HashMap::new();
        let mut mems: HashMap<T, (T, BTreeMap<u64, u8>)> = HashMap::new();
        for t in self.reachable(roots) {
            let w = self.width(t);
            let v = |t: T| vals[&t];
            let r = match self.node(t) {
                Node::Const(_, v) => v,
                Node::Var(..) => var(t) & mask(w),
                Node::Mem(_) => {
                    mems.insert(t, (t, BTreeMap::new()));
                    continue;
                }
                Node::Store(m, a, b) => {
                    let mut c = mems[&m].clone();
                    c.1.insert(v(a) as u64, v(b) as u8);
                    mems.insert(t, c);
                    continue;
                }
                Node::Ite(c, a, b) if w == MEM => {
                    let m = mems[if v(c) == 1 { &a } else { &b }].clone();
                    mems.insert(t, m);
                    continue;
                }
                Node::Select(m, a) => {
                    let ((base, over), a) = (&mems[&m], v(a) as u64);
                    over.get(&a).copied().unwrap_or_else(|| mem(*base, a)).into()
                }
                Node::Un(o, a) => eval::un(o, w, v(a)),
                Node::Bin(o, a, b) => eval::bin(o, w, v(a), v(b)),
                Node::Cmp(o, a, b) => eval::cmp(o, self.width(a), v(a), v(b)).into(),
                Node::Ite(c, a, b) => v(if v(c) == 1 { a } else { b }),
                Node::Zext(_, a) => v(a),
                Node::Sext(_, a) => eval::signed(self.width(a), v(a)) as u128 & mask(w),
                Node::Extract(_, l, a) => v(a) >> l & mask(w),
                Node::Concat(a, b) => v(a) << self.width(b) | v(b),
            };
            vals.insert(t, r);
        }
        roots.iter().map(|r| vals.get(r).copied().unwrap_or(0)).collect()
    }
}
