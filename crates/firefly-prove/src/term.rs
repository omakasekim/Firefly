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

use crate::range::Set;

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

fn joined(op: BinOp, a: &Set, b: &Set) -> Set {
    match op {
        BinOp::And => a.and(b),
        BinOp::Or => a.or(b),
        _ => a.xor(b),
    }
}

/// So many variables are replaced in one question.
const SOLVED: usize = 64;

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

/// So many terms are few.
const FEW: usize = 500;
/// A goal is split into no more cases than this, and after so many conditions.
const CASES: usize = 32;
const DEEP: usize = 12;

/// What is known of some terms: a number, or a set of numbers.
#[derive(Clone, Default)]
struct Known {
    values: HashMap<T, T>,
    sets: HashMap<T, Set>,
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

    /// `a < b`, of terms that are not both numbers. A number stands on the right, and what only depends on fewer bits
    /// is a comparison of those.
    fn less(&mut self, op: CmpOp, a: T, b: T) -> T {
        let w = self.width(a);
        let most = if op == CmpOp::Slt { mask(w) >> 1 } else { mask(w) };
        if let Some(c) = self.as_int(a) {
            // c < b is not b < c + 1.
            if c == most {
                return self.bool(false);
            }
            let next = self.int(w, c.wrapping_add(1));
            let l = self.less(op, b, next);
            return self.not(l);
        }
        if let Some(c) = self.as_int(b)
            && let Some((x, s)) = self.compared(op, a, c)
            && let Some(t) = self.within(x, &s)
        {
            return t;
        }
        match (self.node(a), self.node(b)) {
            (Node::Zext(_, x), Node::Zext(_, y)) if self.width(x) == self.width(y) && self.width(x) < w => {
                return self.cmp(CmpOp::Ult, x, y);
            }
            (Node::Sext(_, x), Node::Sext(_, y)) if self.width(x) == self.width(y) => return self.cmp(op, x, y),
            _ => {}
        }
        self.push(Node::Cmp(op, a, b), 1, self.either(&[a, b]))
    }

    /// The values of a term for which the comparison `a op c` holds. The term is `a` without what is added to it and
    /// without the zeros in front of it.
    fn compared(&self, op: CmpOp, a: T, c: u128) -> Option<(T, Set)> {
        let w = self.width(a);
        let least = if op == CmpOp::Slt { 1 << (w - 1) } else { 0 };
        let set = match op {
            CmpOp::Eq => Set::between(w, c, c),
            CmpOp::Ult | CmpOp::Slt if c == least => Set::none(w),
            CmpOp::Ult | CmpOp::Slt => Set::between(w, least, c.wrapping_sub(1)),
            _ => return None,
        };
        let (mut x, mut set) = (a, set);
        loop {
            let (y, added) = self.split(x);
            (x, set) = (y?, set.minus(added));
            match self.node(x) {
                Node::Zext(_, y) => (x, set) = (y, set.narrow(self.width(y))),
                _ => return Some((x, set)),
            }
        }
    }

    /// The same for a condition that is made of comparisons of one term with numbers.
    fn range(&self, t: T, deep: u8) -> Option<(T, Set)> {
        match self.node(t) {
            Node::Un(UnOp::Not, p) => self.range(p, deep).map(|(x, s)| (x, s.not())),
            Node::Cmp(op, a, b) if self.width(a) != MEM => self.compared(op, a, self.as_int(b)?),
            Node::Extract(h, l, a) if h == l && h + 1 == self.width(a) => self.compared(CmpOp::Slt, a, 0),
            Node::Bin(op @ (BinOp::And | BinOp::Or | BinOp::Xor), p, q) if deep > 0 && self.width(t) == 1 => {
                let ((x, p), (y, q)) = (self.range(p, deep - 1)?, self.range(q, deep - 1)?);
                (x == y).then(|| (x, joined(op, &p, &q)))
            }
            _ => None,
        }
    }

    /// Whether the value of a term is in a set, if that is one range on the circle of all numbers. The same set gives
    /// the same term: of all ways to write it, the one that adds least to `x`.
    fn within(&mut self, x: T, set: &Set) -> Option<T> {
        if set.is_empty() || set.is_all() {
            return Some(self.bool(set.is_all()));
        }
        let w = self.width(x);
        let (m, half) = (mask(w), 1u128 << (w - 1));
        let (lo, hi) = set.arc()?;
        let (after, before) = (hi.wrapping_add(1) & m, lo.wrapping_sub(1) & m);
        if lo == hi || after == before {
            let k = self.int(w, if lo == hi { lo } else { after });
            let e = self.eq(x, k);
            return Some(if lo == hi { e } else { self.not(e) });
        }
        if lo == half && after == 0 || lo == 0 && after == half {
            let sign = self.extract(w - 1, w - 1, x);
            return Some(if lo == half { sign } else { self.not(sign) });
        }
        let shapes = [(false, 0, lo, after), (true, 0, after, lo), (false, half, lo, after), (true, half, after, lo)];
        // Between two that are equally far the number decides, so that a set and its complement agree.
        let far = |s: &(bool, u128, u128, u128)| {
            let o = s.2.wrapping_sub(s.1) & m;
            (o.min(o.wrapping_neg() & m), o, s.1)
        };
        let (no, least, first, end) = shapes.into_iter().min_by_key(far)?;
        let moved = first.wrapping_sub(least);
        let y = self.add_int(x, moved.wrapping_neg());
        let end = end.wrapping_sub(moved) & m;
        // Half of all numbers are told apart by one bit.
        let (no, node) = match least {
            0 if end == half => (!no, Node::Extract(w - 1, w - 1, y)),
            0 => (no, Node::Cmp(CmpOp::Ult, y, self.int(w, end))),
            _ if end == 0 => (no, Node::Extract(w - 1, w - 1, y)),
            _ => (no, Node::Cmp(CmpOp::Slt, y, self.int(w, end))),
        };
        let t = self.push(node, 1, self.tainted(y));
        Some(if no { self.not(t) } else { t })
    }

    /// Whether two bits are the overflow and the sign of one subtraction `a - b`. They differ exactly if `a < b`, and
    /// this is what is returned.
    fn signs(&mut self, p: T, q: T) -> Option<T> {
        for (o, s) in [(p, q), (q, p)] {
            let (Node::Extract(h, l, both), Node::Extract(i, k, d)) = (self.node(o), self.node(s)) else { return None };
            let w = self.width(d);
            if (h, l, i, k) != (w - 1, w - 1, w - 1, w - 1) || self.width(both) != w {
                continue;
            }
            // The operands have different signs, and the sign of the first is not that of the result.
            let Node::Bin(BinOp::And, x, y) = self.node(both) else { continue };
            for (x, y) in [(x, y), (y, x)] {
                let (Node::Bin(BinOp::Xor, a, b), Node::Bin(BinOp::Xor, e, f)) = (self.node(x), self.node(y)) else {
                    continue;
                };
                for (a, b) in [(a, b), (b, a)] {
                    if ((e, f) == (a, d) || (e, f) == (d, a)) && self.bin(BinOp::Sub, a, b) == d {
                        return Some(self.cmp(CmpOp::Slt, a, b));
                    }
                }
            }
        }
        None
    }

    /// Two conditions on the same terms as one comparison.
    fn condition(&mut self, op: BinOp, p: T, q: T) -> Option<T> {
        if let (Some((x, a)), Some((y, b))) = (self.range(p, 3), self.range(q, 3))
            && x == y
            && let Some(t) = self.within(x, &joined(op, &a, &b))
        {
            return Some(t);
        }
        if op == BinOp::Xor { self.signs(p, q) } else { self.joined(op, p, q) }
    }

    /// Joins an equation and an order of the same two terms: `a == b | a < b` is `a <= b`, and `a != b & a <= b` is
    /// `a < b`.
    fn joined(&mut self, op: BinOp, p: T, q: T) -> Option<T> {
        for (e, o) in [(p, q), (q, p)] {
            let e = match (op, self.node(e)) {
                (BinOp::Or, _) => e,
                (BinOp::And, Node::Un(UnOp::Not, e)) => e,
                _ => continue,
            };
            let Node::Cmp(CmpOp::Eq, x, y) = self.node(e) else { continue };
            for (a, b) in [(x, y), (y, x)] {
                for less in [CmpOp::Slt, CmpOp::Ult] {
                    let below = self.cmp(less, a, b);
                    let above = self.cmp(less, b, a);
                    let not_above = self.not(above);
                    if op == BinOp::Or && o == below {
                        return Some(not_above);
                    }
                    if op == BinOp::And && o == not_above {
                        return Some(below);
                    }
                }
            }
        }
        None
    }

    /// An equation with a concatenation or an extension, without the pieces that both sides have in common.
    fn pieces(&mut self, a: T, b: T) -> Option<T> {
        let (mut left, other) = match (self.node(a), self.node(b)) {
            (Node::Concat(..) | Node::Zext(..), _) => (Some(a), b),
            (_, Node::Concat(..) | Node::Zext(..)) => (Some(b), a),
            _ => return None,
        };
        // The slices that are not decided, from the top.
        let mut open: Vec<(u8, u8)> = vec![];
        let mut hi = self.width(a);
        let mut common = false;
        while let Some(x) = left {
            let p;
            (p, left) = match self.node(x) {
                Node::Concat(p, q) => (p, Some(q)),
                Node::Zext(w, q) => (self.int(w - self.width(q), 0), Some(q)),
                _ => (x, None),
            };
            let lo = hi - self.width(p);
            let q = self.extract(hi - 1, lo, other);
            if p == q {
                common = true;
            } else if self.as_int(p).is_some() && self.as_int(q).is_some() {
                return Some(self.bool(false));
            } else {
                match open.last_mut() {
                    Some(o) if o.1 == hi => o.1 = lo,
                    _ => open.push((hi - 1, lo)),
                }
            }
            hi = lo;
        }
        if !common {
            return None;
        }
        let mut all = self.bool(true);
        for (hi, lo) in open {
            let (p, q) = (self.extract(hi, lo, a), self.extract(hi, lo, b));
            let same = self.eq(p, q);
            all = self.and(all, same);
        }
        Some(all)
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
                if w == 1
                    && let Some(t) = self.condition(op, a, b)
                {
                    return t;
                }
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

    /// From here on nothing is concluded from the alignment of `sp`.
    pub fn forget_alignment(&mut self) {
        self.aligned = false;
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
            return self.less(op, a, b);
        }
        if w == 1
            && let Some(t) = self.condition(BinOp::Xor, a, b)
        {
            return self.not(t);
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
            if let Some(t) = self.pieces(a, b) {
                return t;
            }
            if let (Node::Ite(p, x, y), Node::Ite(q, u, v)) = (self.node(a), self.node(b))
                && p == q
            {
                let (x, y) = (self.eq(x, u), self.eq(y, v));
                return self.ite(p, x, y);
            }
            match (self.node(a), self.node(b)) {
                (Node::Zext(_, x), Node::Zext(_, y)) | (Node::Sext(_, x), Node::Sext(_, y))
                    if self.width(x) == self.width(y) =>
                {
                    return self.eq(x, y);
                }
                _ => {}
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
        debug_assert!(w >= self.width(a), "{w} bits are fewer than {}", self.width(a));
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
        debug_assert!(w >= from, "{w} bits are fewer than {from}");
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
            // The sign of a sum with a number says in which range the other part is.
            Node::Bin(BinOp::Add, _, y) if lo == w - 1 && self.as_int(y).is_some() => {
                if let Some((x, s)) = self.compared(CmpOp::Slt, a, 0)
                    && let Some(t) = self.within(x, &s)
                {
                    return t;
                }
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
        // Often this is a small part of very many terms.
        self.reachable_few(roots).unwrap_or_else(|| self.reachable_many(roots))
    }

    fn reachable_few(&self, roots: &[T]) -> Option<Vec<T>> {
        let mut todo: BTreeSet<T> = roots.iter().copied().collect();
        let mut out = vec![];
        // A child has a smaller number than its parent, so nothing comes twice.
        while let Some(t) = todo.pop_last() {
            if out.len() == FEW {
                return None;
            }
            out.push(t);
            let (c, n) = self.children(t);
            todo.extend(&c[..n]);
        }
        out.reverse();
        Some(out)
    }

    fn reachable_many(&self, roots: &[T]) -> Vec<T> {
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

    /// Uses up the conditions that give an unknown its value: where one of `given` says `x = t` and `x` is not a part of
    /// `t`, then `t` takes the place of `x` in all conditions and in `rest`. The same for some of the bits of `x`; the
    /// others become new unknowns. Values for which all conditions hold are not lost, and none are added: from those
    /// afterwards come those before if `x` gets the value of what took its place. Returns whether there was one.
    pub fn solve(&mut self, given: &mut Vec<T>, rest: &mut [T]) -> bool {
        let mut by: HashMap<T, T> = HashMap::new();
        // What is put into a condition may make it one that can be used up.
        for _ in 0..3 {
            let before = by.len();
            let mut memo = HashMap::new();
            let mut left = vec![];
            let mut todo: Vec<T> = given.iter().rev().copied().collect();
            while let Some(g) = todo.pop() {
                let g = self.put(g, &by, &mut memo);
                if let (Node::Bin(BinOp::And, a, b), 1) = (self.node(g), self.width(g)) {
                    todo.extend([b, a]);
                } else if !self.is_true(g) {
                    match self.gives(g).filter(|_| by.len() < SOLVED) {
                        Some((x, t)) => {
                            by.insert(x, t);
                            memo.clear();
                        }
                        None => left.push(g),
                    }
                }
            }
            *given = left;
            let news = self.use_known(given, &mut []);
            if by.len() == before && !news {
                break;
            }
        }
        let mut memo = HashMap::new();
        for g in given.iter_mut().chain(rest.iter_mut()) {
            *g = self.put(*g, &by, &mut memo);
        }
        self.use_known(given, rest);
        !by.is_empty()
    }

    /// Uses what the conditions say of a term in those that come after it and in `rest`: that it is true or false, or
    /// that it is one of some numbers. Conditions on smaller terms come first. Each is replaced by one that says the
    /// same where those before it hold, so all of them together say what they said, and where they hold, nothing in
    /// `rest` has another value than before. Returns whether a condition has changed.
    pub fn use_known(&mut self, given: &mut Vec<T>, rest: &mut [T]) -> bool {
        given.sort_by_key(|g| self.told(*g).0);
        given.dedup();
        let mut known = Known::default();
        let mut news = false;
        for g in given.iter_mut() {
            let old = std::mem::replace(g, self.learn(*g, &mut known));
            news |= old != *g;
        }
        given.retain(|g| !self.is_true(*g));
        let mut memo = HashMap::new();
        for r in rest {
            *r = self.put_known(*r, &known, &mut memo);
        }
        news
    }

    /// What a condition says is true or false.
    fn told(&self, g: T) -> (T, bool) {
        if let Node::Un(UnOp::Not, c) = self.node(g) { (c, false) } else { (g, true) }
    }

    /// Adds a condition to what is known. Returns one that says the same where all is so that was known before.
    fn learn(&mut self, g: T, known: &mut Known) -> T {
        let g = self.put_known(g, known, &mut HashMap::new());
        let (c, yes) = self.told(g);
        if self.as_int(c).is_some() {
            return g;
        }
        let yes = self.bool(yes);
        known.values.insert(c, yes);
        if let Some((x, set)) = self.range(g, 3) {
            let set = known.sets.get(&x).map_or(set.clone(), |s| s.and(&set));
            if let Some((v, _)) = set.arc().filter(|(lo, hi)| lo == hi) {
                let v = self.int(self.width(x), v);
                known.values.insert(x, v);
            }
            known.sets.insert(x, set);
        }
        g
    }

    /// A goal as several smaller ones. Where ways have joined, a value is a choice between those that it had on each way,
    /// and both sides may tell their ways by different conditions. Here each way gets a goal of its own: if the conditions
    /// are so, what is left of the goal holds. Each comes with what says that they are not so. Where `given` holds, the
    /// goal holds exactly if for each of these pairs one of the two does.
    pub fn cases(&mut self, given: &[T], goal: T) -> Vec<(T, T)> {
        let mut known = Known::default();
        for g in given {
            self.learn(*g, &mut known);
        }
        let mut out = vec![];
        let goal = self.put_known(goal, &known, &mut HashMap::new());
        let mut todo = vec![(known, self.bool(false), goal, 0)];
        while let Some((known, other, goal, deep)) = todo.pop() {
            let few = deep < DEEP && todo.len() + out.len() < CASES;
            let Some(c) = self.decides(goal).filter(|_| few) else {
                if !self.is_true(goal) {
                    out.push((other, goal));
                }
                continue;
            };
            for way in [self.not(c), c] {
                let mut known = known.clone();
                let way = self.learn(way, &mut known);
                if self.as_int(way) == Some(0) {
                    // Nobody goes this way.
                    continue;
                }
                let not = self.not(way);
                let other = self.or(other, not);
                let left = self.put_known(goal, &known, &mut HashMap::new());
                todo.push((known, other, left, deep + 1));
            }
        }
        out
    }

    /// The condition of the outermost choice in a term.
    fn decides(&self, t: T) -> Option<T> {
        let choice = |t: T| if let Node::Ite(c, ..) = self.node(t) { Some(c) } else { None };
        self.reachable(&[t]).into_iter().rev().find_map(choice)
    }

    fn put_known(&mut self, t: T, known: &Known, memo: &mut HashMap<T, T>) -> T {
        for x in self.reachable(&[t]) {
            if memo.contains_key(&x) {
                continue;
            }
            let y = self.replace_children(x, memo);
            let mut r = known.values.get(&x).or_else(|| known.values.get(&y)).copied();
            if r.is_none()
                && self.width(y) == 1
                && let Some((x, holds)) = self.range(y, 3)
                && let Some(all) = known.sets.get(&x)
            {
                let both = all.and(&holds);
                if both.is_empty() || both == *all {
                    r = Some(self.bool(!both.is_empty()));
                }
            }
            memo.insert(x, r.unwrap_or(y));
        }
        memo[&t]
    }

    /// A term with others in the place of unknowns. What an unknown stands for has none that was replaced before it, so
    /// this ends.
    fn put(&mut self, t: T, by: &HashMap<T, T>, memo: &mut HashMap<T, T>) -> T {
        if !memo.contains_key(&t) {
            for x in self.reachable(&[t]) {
                if !memo.contains_key(&x) {
                    let r = match by.get(&x) {
                        Some(u) => self.put(*u, by, memo),
                        None => self.replace_children(x, memo),
                    };
                    memo.insert(x, r);
                }
            }
        }
        memo[&t]
    }

    /// The unknown that a condition gives a value, and the value.
    fn gives(&mut self, g: T) -> Option<(T, T)> {
        let ways = match self.node(g) {
            Node::Var(..) => [(g, self.bool(true)); 2],
            Node::Un(UnOp::Not, a) => [(a, self.bool(false)); 2],
            Node::Bin(BinOp::Xor, a, b) => [(a, self.not(b)), (b, self.not(a))],
            Node::Cmp(CmpOp::Eq, a, b) => [(a, b), (b, a)],
            _ => return None,
        };
        for (x, t) in ways {
            let (x, hi, lo) = match self.node(x) {
                Node::Extract(h, l, x) => (x, h, l),
                _ => (x, self.width(x).saturating_sub(1), 0),
            };
            let Node::Var(w, name) = self.node(x) else { continue };
            // The stack pointer stays, because much is known of terms that have it.
            if x == self.sp || self.reachable(&[t]).contains(&x) {
                continue;
            }
            let (name, taint) = self.names[name as usize].clone();
            let mut all = t;
            if lo > 0 {
                let low = self.var(lo, &format!("{name}[{}:0]", lo - 1), taint);
                all = self.concat(all, low);
            }
            if hi + 1 < w {
                let top = self.var(w - hi - 1, &format!("{name}[{}:{}]", w - 1, hi + 1), taint);
                all = self.concat(top, all);
            }
            return Some((x, all));
        }
        None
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
        self.write(roots, out, false);
    }

    /// The same with functions of which nothing is known in the place of products and quotients, see
    /// [`crate::proof::How`]. Returns whether there are any.
    pub fn smt_apart(&self, roots: &[T], out: &mut String) -> bool {
        self.write(roots, out, true)
    }

    fn write(&self, roots: &[T], out: &mut String, apart: bool) -> bool {
        let mut unknown: BTreeSet<String> = BTreeSet::new();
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
                    if apart && self.is_hard(t) {
                        let (f, sort) = (format!("|any {o} {}|", self.width(t)), self.sort(t));
                        if !unknown.contains(&f) {
                            let _ = writeln!(out, "(declare-fun {f} ({sort} {sort}) {sort})");
                        }
                        let body = format!("({f} {} {})", n(a), n(b));
                        unknown.insert(f);
                        body
                    } else {
                        format!("({o} {} {})", n(a), n(b))
                    }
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
        !unknown.is_empty()
    }

    /// A product, a quotient or a remainder that is more than a shift or a mask.
    fn is_hard(&self, t: T) -> bool {
        let shift = |t: T| self.as_int(t).is_some_and(u128::is_power_of_two);
        match self.node(t) {
            Node::Bin(BinOp::Mul, a, b) => !shift(a) && !shift(b),
            Node::Bin(BinOp::UDiv | BinOp::URem | BinOp::SDiv | BinOp::SRem, _, b) => !shift(b),
            _ => false,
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

#[cfg(test)]
mod tests {
    use firefly_ir::interp::mix;

    use super::*;

    #[test]
    fn a_few_terms_of_many() {
        let mut t = Terms::new(false);
        let mut all = vec![t.var(8, "a", false), t.var(8, "b", false)];
        let ops = [BinOp::Add, BinOp::Xor, BinOp::Mul, BinOp::And];
        for k in 0..3000u64 {
            // Mostly from the last ones, so that some have very many terms in them.
            let pick =
                |r: u64| all[all.len() - 1 - (r as usize % all.len().min(if r.is_multiple_of(5) { 3000 } else { 9 }))];
            let (x, y) = (pick(mix(k)), pick(mix(k ^ 1 << 40)));
            all.push(t.bin(ops[k as usize % 4], x, y));
        }
        let (mut few, mut many) = (0, 0);
        for k in 0..400usize {
            let roots = [all[mix(k as u64) as usize % all.len()], all[k % 40]];
            let expected = t.reachable_many(&roots);
            assert_eq!(t.reachable(&roots), expected);
            assert_eq!(t.reachable_few(&roots).is_some(), expected.len() <= FEW);
            *if expected.len() <= FEW { &mut few } else { &mut many } += 1;
        }
        assert!(few > 20 && many > 20, "{few} {many}");
        assert!(t.reachable(&[]).is_empty());
    }
}
