//! Expressions as C. An expression has a width and no sign; C knows signs, computes with `int` at least, and gives an
//! operation the wider type of its two operands. So every piece of text goes with its type in C and with what is known
//! of its value there, and a cast is written where the meaning would change without it, and only there.

use std::cmp::Ordering;

use firefly_ir::{BinOp, CmpOp, Expr, Loc, UnOp, Width, eval, mask};
use firefly_simplify::class;

use crate::shape::table;
use crate::text::comment;

/// Binding strength of the operators of C, the strongest highest.
mod prec {
    pub const TERNARY: u8 = 1;
    pub const LOR: u8 = 2;
    pub const LAND: u8 = 3;
    pub const OR: u8 = 4;
    pub const XOR: u8 = 5;
    pub const AND: u8 = 6;
    pub const EQUAL: u8 = 7;
    pub const LESS: u8 = 8;
    pub const SHIFT: u8 = 9;
    pub const ADD: u8 = 10;
    pub const MUL: u8 = 11;
    pub const UNARY: u8 = 12;
    pub const ATOM: u8 = 13;
}
use prec::*;

/// How the function around an expression names its places.
pub trait Places {
    fn loc(&self, l: Loc) -> String;
    /// Whether a place is a pointer in the text and not a number.
    fn points(&self, l: Loc) -> bool;
    /// Whether a place holds what the function was given.
    fn given(&self, l: Loc) -> bool;
    /// The pointer and the number of the element that so many bytes at an address are, if they are one.
    fn item(&self, bytes: u8, addr: &Expr) -> Option<(String, Expr)>;
    /// What is known of a number: the text at that address, or what it stands for.
    fn note(&self, c: u128) -> Option<&str>;
}

/// A piece of C.
///
/// Its lowest bits, as many as the expression has, are always right. If its type has fewer bits than that, `max` is
/// known.
#[derive(Clone)]
struct Text {
    s: String,
    p: u8,
    /// The bits of its type: 32, 64 or 128.
    bits: Width,
    signed: bool,
    /// Known if the value is exactly that of the expression, as a number without a sign: the largest it can be.
    max: Option<u128>,
    /// The same without a cast that only makes it wider, and whether a sum reads well with it.
    bare: Option<(Box<Text>, bool)>,
}

/// The name of the type for a number of so many bits.
pub fn unsigned(w: Width) -> String {
    if w == 1 { "bool".into() } else { format!("u{}", class(w)) }
}

/// Whether C has a type of just this width.
fn whole(w: Width) -> bool {
    matches!(w, 8 | 16 | 32 | 64 | 128)
}

/// The bits of the type in which C computes with numbers of this width.
fn room(w: Width) -> Width {
    class(w).max(32)
}

pub fn number(c: u128) -> String {
    match c {
        0..10 => c.to_string(),
        c if c > u64::MAX.into() => format!("(u128){:#x} << 64 | {:#x}", c >> 64, c as u64),
        c => format!("{c:#x}"),
    }
}

/// A number with a sign: in tens if it is small, as people write limits.
fn decimal(w: Width, c: u128) -> String {
    let v = eval::signed(w, c);
    match v.unsigned_abs() {
        // In the last case the hexadecimal one would have a type without a sign.
        0..=9999 | 0x8000_0000..=0xffff_ffff => v.to_string(),
        n if v < 0 => format!("-{n:#x}"),
        n => format!("{n:#x}"),
    }
}

/// An operand of an operator that binds as strongly as `p`. Few people know how bit operations and comparisons bind, so
/// they get parentheses inside of anything else, and so does arithmetic inside of them.
fn at(t: &Text, p: u8) -> String {
    let bits = matches!(t.p, LAND..=AND) && p >= LOR && t.p != p;
    let test = matches!(t.p, EQUAL | LESS) && matches!(p, OR..=SHIFT);
    let shift = t.p == SHIFT && p >= LOR;
    let sum = matches!(t.p, ADD | MUL) && matches!(p, OR..=AND | SHIFT);
    if t.p < p || bits || test || shift || sum { format!("({})", t.s) } else { t.s.clone() }
}

/// An operator between two operands.
fn pair(x: &Text, op: &str, y: &Text, p: u8) -> String {
    // For these the order does not matter.
    let right = if matches!(p, LOR..=AND) { p } else { p + 1 };
    format!("{} {op} {}", at(x, p), at(y, right))
}

/// 0 or 1.
fn test(s: String, p: u8) -> Text {
    Text { s, p, bits: 32, signed: true, max: Some(1), bare: None }
}

impl Text {
    fn atom(s: String, w: Width) -> Text {
        Text { s, p: ATOM, bits: room(w), signed: class(w) < 32, max: Some(mask(w)), bare: None }
    }

    fn constant(c: u128) -> Text {
        let small = |bits: u32| c < 1 << (bits - 1);
        let (bits, signed) = match c {
            _ if c <= u32::MAX.into() => (32, small(32)),
            _ if c <= u64::MAX.into() => (64, small(64)),
            _ => (128, false),
        };
        Text { s: number(c), p: if bits == 128 { OR } else { ATOM }, bits, signed, max: Some(c), bare: None }
    }

    /// Brought to the type of `w` bits without a sign.
    fn cast(&self, w: Width) -> Text {
        // C makes the inner one wider in the same way.
        let from = self.bare.as_ref().map_or(self, |b| &b.0);
        Text {
            s: format!("({}){}", unsigned(w), at(from, UNARY)),
            p: UNARY,
            bits: room(w),
            signed: w < 32,
            max: Some(self.max.unwrap_or(u128::MAX).min(mask(w))),
            bare: None,
        }
    }

    /// With exactly the value of an expression of `w` bits.
    fn exact(self, w: Width) -> Text {
        match self.max {
            Some(_) => self,
            None if whole(w) => self.cast(w),
            None => self.cut(w),
        }
    }

    /// The lowest `w` bits.
    fn cut(self, w: Width) -> Text {
        let max = self.max.unwrap_or(u128::MAX).min(mask(w));
        Text { s: pair(&self, "&", &Text::constant(mask(w)), AND), p: AND, max: Some(max), bare: None, ..self }
    }

    /// In a type with at least as many bits as the expression, so that a sum overflows where it should.
    fn roomy(self, w: Width) -> Text {
        if self.bits < room(w) { self.cast(room(w)) } else { self }
    }

    fn stripped(self) -> Text {
        match self.bare {
            Some((b, _)) => *b,
            None => self,
        }
    }

    /// A number with a sign, made wider if its type is narrower than the expression.
    fn grown(self, w: Width) -> Text {
        if self.bits >= room(w) {
            return self;
        }
        let s = format!("(i{}){}", room(w), at(&self, UNARY));
        Text { s, p: UNARY, bits: room(w), signed: true, max: self.max, bare: Some((Box::new(self), true)) }
    }
}

/// The type of an operation: its bits, and whether it has a sign.
fn common(x: &Text, y: &Text) -> (Width, bool) {
    match x.bits.cmp(&y.bits) {
        Ordering::Less => (y.bits, y.signed),
        Ordering::Equal => (x.bits, x.signed && y.signed),
        Ordering::Greater => (x.bits, x.signed),
    }
}

/// The largest value of a result of which the lowest `w` bits are right: `known`, if that does not overflow, or what the
/// type allows if it is just as wide.
fn largest(w: Width, (bits, signed): (Width, bool), known: Option<u128>) -> Option<u128> {
    let top = mask(if signed { bits - 1 } else { bits }).min(mask(w));
    known.filter(|m| *m <= top).or_else(|| (!signed && bits == w).then(|| mask(w)))
}

/// Leaves out a cast that makes an operand wider, if the other one gives the operation its type.
fn lean(x: Text, y: Text, w: Width) -> (Text, Text) {
    let plain = |t: &Text| t.bare.as_ref().is_some_and(|b| b.1);
    if plain(&x) && y.bits >= room(w) {
        (x.stripped(), y)
    } else if plain(&y) && x.bits >= room(w) {
        (x, y.stripped())
    } else {
        (x, y)
    }
}

/// The same where the values count and not the type.
fn leanest(x: Text, y: Text, w: Width) -> (Text, Text) {
    if x.max.is_some() && y.max.is_some() {
        return (x.stripped(), y.stripped());
    }
    if x.bare.is_some() && y.bits >= room(w) {
        (x.stripped(), y)
    } else if y.bare.is_some() && x.bits >= room(w) {
        (x, y.stripped())
    } else {
        (x, y)
    }
}

/// All bits up to the highest one that can be set.
fn ones(m: u128) -> u128 {
    if m == 0 { 0 } else { u128::MAX >> m.leading_zeros() }
}

/// Writes expressions of one function.
pub struct Printer<'a> {
    pub places: &'a dyn Places,
    /// Whether it is for a comment: no other one can begin there.
    pub comment: bool,
}

impl Printer<'_> {
    /// The value for a place with `w` bits, for a parameter or a result.
    pub fn fit(&self, e: &Expr, w: Width) -> String {
        let from = e.width().unwrap_or(64);
        if w == 1 && from == 1 {
            return self.truth(e, false).s;
        }
        if let (Expr::Zext(_, a), true) = (e, w > 1)
            && let Expr::Const(_, c) = **a
        {
            return self.constant(c).s;
        }
        let mut t = self.text(e);
        if from < w || !whole(from) {
            t = t.exact(from);
        }
        if from > w && t.max.is_none_or(|m| m > mask(w)) {
            t = t.cast(w);
        }
        if t.max.is_some() { t.stripped().s } else { t.s }
    }

    /// What stands behind a place whose old value is one side of an operation: `+= 4`.
    pub fn change(&self, op: BinOp, by: &Expr) -> Option<String> {
        let w = by.width().unwrap_or(64);
        let sign = match (op, by) {
            (BinOp::Add, Expr::Const(_, 1)) => return Some("++".into()),
            (BinOp::Sub, Expr::Const(_, 1)) => return Some("--".into()),
            (BinOp::Shl | BinOp::LShr, Expr::Const(_, c)) if *c >= w.into() => return None,
            (BinOp::Shl, Expr::Const(_, c)) => return Some(format!(" <<= {c}")),
            (BinOp::LShr, Expr::Const(_, c)) => return Some(format!(" >>= {c}")),
            (BinOp::Add, _) => "+",
            (BinOp::Sub, _) => "-",
            (BinOp::Mul, _) => "*",
            (BinOp::UDiv, _) => "/",
            (BinOp::URem, _) => "%",
            (BinOp::And, _) => "&",
            (BinOp::Or, _) => "|",
            (BinOp::Xor, _) => "^",
            (BinOp::Shl, _) => "<<",
            (BinOp::LShr, _) => ">>",
            (BinOp::SDiv | BinOp::SRem | BinOp::AShr, _) => return None,
        };
        let t = self.text(by);
        let all = matches!(op, BinOp::UDiv | BinOp::URem | BinOp::Shl | BinOp::LShr);
        Some(format!(" {sign}= {}", if all { t.exact(w) } else { t }.stripped().s))
    }

    /// A condition, or its opposite.
    pub fn condition(&self, c: &Expr, not: bool) -> String {
        self.truth(c, not).s
    }

    /// The value where no type is given: behind `switch`, or in a remark.
    pub fn value(&self, e: &Expr) -> String {
        self.text(e).exact(e.width().unwrap_or(64)).stripped().s
    }

    /// The same as the operand of a cast.
    pub fn operand(&self, e: &Expr) -> String {
        at(&self.text(e), UNARY)
    }

    /// What is in memory at an address.
    pub fn memory(&self, bytes: u8, addr: &Expr) -> String {
        match self.places.item(bytes, addr) {
            Some((name, Expr::Const(_, 0))) => format!("*{name}"),
            Some((name, Expr::Const(w, c))) => format!("{name}[{}]", decimal(w, c)),
            Some((name, i)) => format!("{name}[{}]", self.text(&i).stripped().s),
            None => self.memory_as(&unsigned(bytes * 8), bytes, addr),
        }
    }

    /// The same as a value of some type, if no pointer leads there.
    fn memory_as(&self, to: &str, bytes: u8, addr: &Expr) -> String {
        match table(addr, bytes) {
            Some((at, i)) => format!("(({to} *){})[{}]", self.constant(at.into()).s, self.text(&i).stripped().s),
            None => format!("*{}", self.cast(addr, to)),
        }
    }

    fn constant(&self, c: u128) -> Text {
        let t = Text::constant(c);
        match self.places.note(c).map(comment) {
            Some(note) if self.comment => Text { s: format!("{} ({note})", t.s), ..t },
            Some(note) => Text { s: format!("{} /* {note} */", t.s), ..t },
            None => t,
        }
    }

    /// An address as a pointer to something else than it is one to.
    fn cast(&self, addr: &Expr, to: &str) -> String {
        // One of bytes goes on by bytes, as a number does.
        let from = self.pointer(addr, 1).unwrap_or_else(|| self.text(addr));
        format!("({to} *){}", at(&from, UNARY))
    }

    /// The address of values with so many bytes.
    pub fn address(&self, e: &Expr, bytes: u8) -> String {
        match self.pointer(e, bytes) {
            Some(t) => t.s,
            None => self.cast(e, &unsigned(bytes * 8)),
        }
    }

    /// The value for a parameter of which nothing is known.
    pub fn anything(&self, e: &Expr) -> String {
        let pointer = [1, 2, 4, 8, 16].into_iter().find_map(|n| self.pointer(e, n));
        pointer.map_or_else(|| self.fit(e, 64), |t| t.s)
    }

    /// The address of an element, told from a pointer: `p + 1`.
    fn pointer(&self, e: &Expr, bytes: u8) -> Option<Text> {
        let (name, index) = self.places.item(bytes, e)?;
        let (s, p) = match index {
            Expr::Const(_, 0) => (name, ATOM),
            Expr::Const(w, c) if eval::signed(w, c) < 0 => {
                (format!("{name} - {}", decimal(w, c.wrapping_neg() & mask(w))), ADD)
            }
            Expr::Const(w, c) => (format!("{name} + {}", decimal(w, c)), ADD),
            i => (format!("{name} + {}", at(&self.text(&i).stripped(), MUL)), ADD),
        };
        Some(Text { s, p, bits: 64, signed: false, max: None, bare: None })
    }

    /// What stands behind a pointer that goes on by some elements: `++`.
    pub fn step(&self, by: &Expr) -> String {
        match by {
            Expr::Const(_, 1) => "++".into(),
            Expr::Const(w, c) if *c == mask(*w) => "--".into(),
            Expr::Const(w, c) if eval::signed(*w, *c) < 0 => {
                format!(" -= {}", decimal(*w, c.wrapping_neg() & mask(*w)))
            }
            Expr::Const(w, c) => format!(" += {}", decimal(*w, *c)),
            i => format!(" += {}", self.text(i).stripped().s),
        }
    }

    /// Two addresses that are compared as such: elements of the same size, or one and 0.
    fn pointers(&self, op: CmpOp, a: &Expr, b: &Expr) -> Option<(Text, Text)> {
        let fixed = |e: &Expr, n: u8| {
            let zero = matches!((op, e), (CmpOp::Eq | CmpOp::Ne, Expr::Const(_, 0)));
            let known = zero || matches!(self.places.item(n, e), Some((_, Expr::Const(..))));
            known.then(|| self.pointer(e, n).unwrap_or_else(|| Text::constant(0)))
        };
        if matches!(op, CmpOp::Slt | CmpOp::Sle) || matches!((a, b), (Expr::Const(..), Expr::Const(..))) {
            return None;
        }
        [1, 2, 4, 8, 16].into_iter().find_map(|n| fixed(a, n).zip(fixed(b, n)))
    }

    /// Something of one bit of which only counts whether it is 0, or its opposite.
    fn truth(&self, e: &Expr, not: bool) -> Text {
        let t = match e {
            Expr::Const(_, c) => return test(((*c == 1) != not).to_string(), ATOM),
            Expr::Un(UnOp::Not, a) => return self.truth(a, !not),
            Expr::Cmp(op, a, b) if not => {
                return match op {
                    CmpOp::Eq => self.compare(CmpOp::Ne, a, b),
                    CmpOp::Ne => self.compare(CmpOp::Eq, a, b),
                    CmpOp::Ult => self.compare(CmpOp::Ule, b, a),
                    CmpOp::Ule => self.compare(CmpOp::Ult, b, a),
                    CmpOp::Slt => self.compare(CmpOp::Sle, b, a),
                    CmpOp::Sle => self.compare(CmpOp::Slt, b, a),
                };
            }
            Expr::Cmp(op, a, b) => return self.compare(*op, a, b),
            Expr::Extract(k, l, a) if k == l && whole(k + 1) => {
                let sign = if not { ">=" } else { "<" };
                return test(format!("(i{}){} {sign} 0", k + 1, self.operand(a)), LESS);
            }
            Expr::Extract(k, l, a) if k == l => {
                let (x, y) = leanest(self.text(a), Text::constant(1 << k), a.width().unwrap_or(64));
                Text { s: pair(&x, "&", &y, AND), p: AND, max: None, ..x }
            }
            e => self.text(e),
        };
        if not { test(format!("!{}", at(&t, UNARY)), UNARY) } else { t }
    }

    fn compare(&self, op: CmpOp, a: &Expr, b: &Expr) -> Text {
        let w = a.width().unwrap_or(64);
        // As people write it: first what the function computes, then what it was given, a number last.
        let still = |e: &Expr| {
            let mut computed = false;
            e.visit(&mut |e| {
                computed |= matches!(e, Expr::Load(..)) || matches!(e, Expr::Loc(l) if !self.places.given(*l))
            });
            if matches!(e, Expr::Const(..)) { 2 } else { u8::from(!computed) }
        };
        let turned = still(a) > still(b);
        let (sign, p) = match op {
            CmpOp::Eq => ("==", EQUAL),
            CmpOp::Ne => ("!=", EQUAL),
            CmpOp::Ult | CmpOp::Slt => (if turned { ">" } else { "<" }, LESS),
            CmpOp::Ule | CmpOp::Sle => (if turned { ">=" } else { "<=" }, LESS),
        };
        let (a, b) = if turned { (b, a) } else { (a, b) };
        if let Some((x, y)) = self.pointers(op, a, b) {
            return test(pair(&x, sign, &y, p), p);
        }
        let (x, y) = match op {
            // The only negative number of one bit is 1.
            CmpOp::Slt | CmpOp::Sle if w == 1 => (self.text(b), self.text(a)),
            CmpOp::Slt | CmpOp::Sle => (self.with_sign(a), self.with_sign(b)),
            _ => {
                let (x, y) = (self.text(a), self.text(b));
                let exact = x.max.is_some() && y.max.is_some();
                // In types of just this width equal bits are equal numbers.
                let same = !exact && p == EQUAL && x.bits == w && y.bits == w;
                if same { (x, y) } else { leanest(x.exact(w), y.exact(w), w) }
            }
        };
        test(pair(&x, sign, &y, p), p)
    }

    /// The value as a number with a sign, in a type with one. The type may be narrower than the expression.
    fn with_sign(&self, e: &Expr) -> Text {
        let w = e.width().unwrap_or(64);
        let done = |s: String, p: u8| Text { s, p, bits: room(w), signed: true, max: None, bare: None };
        match e {
            Expr::Const(_, c) => {
                let v = eval::signed(w, *c);
                // The smallest number has no name of its own.
                if i64::try_from(v).is_ok_and(|v| v != i64::MIN) {
                    let bits = if i32::try_from(v).is_ok() { 32 } else { 64 };
                    return Text { bits, ..done(decimal(w, *c), if v < 0 { UNARY } else { ATOM }) };
                }
                return done(format!("(i{}){}", class(w), at(&Text::constant(*c), UNARY)), UNARY);
            }
            Expr::Sext(_, a) => return self.with_sign(a),
            Expr::Load(n, a) if self.places.item(*n, a).is_none() => {
                return done(self.memory_as(&format!("i{w}"), *n, a), UNARY);
            }
            _ if w == 1 => {
                // The bit can come from a type without a sign.
                let t = self.text(e).exact(1);
                let t = if t.signed { t } else { done(format!("(i32){}", at(&t, UNARY)), UNARY) };
                return Text { bits: t.bits, ..done(format!("-{}", at(&t, UNARY)), UNARY) };
            }
            _ => {}
        }
        let t = self.text(e);
        let fits = match t.max {
            Some(m) => m <= mask(w - 1),
            None => t.bits == w,
        };
        if t.signed && fits {
            return t;
        }
        if !whole(w) {
            let (all, up) = (class(w), class(w) - w);
            return done(format!("(i{all})({} << {up}) >> {up}", at(&t.roomy(w), SHIFT)), SHIFT);
        }
        let from = match e {
            // One cast does for two.
            Expr::Extract(_, 0, a) => self.text(a),
            _ if t.max.is_some() => t.stripped(),
            _ => t,
        };
        done(format!("(i{w}){}", at(&from, UNARY)), UNARY)
    }

    /// Factors and divisors are numbers in tens for most people.
    fn factor(&self, e: &Expr) -> Text {
        let t = self.text(e);
        if let Expr::Const(_, c @ 0..100_000) = e { Text { s: c.to_string(), ..t } } else { t }
    }

    /// A sum, a difference or a product.
    fn sum(&self, op: BinOp, x: Text, y: Text, w: Width) -> Text {
        let known = x.max.zip(y.max).and_then(|(a, b)| match op {
            BinOp::Add => a.checked_add(b),
            BinOp::Mul => a.checked_mul(b),
            _ => None,
        });
        let (x, y) = lean(x, y, w);
        let kind = common(&x, &y);
        let (x, y) = match kind.0 < room(w) && largest(w, kind, known).is_none() {
            true if x.p == ATOM && y.p != ATOM => (x, y.roomy(w)),
            true => (x.roomy(w), y),
            false => (x, y),
        };
        let kind = common(&x, &y);
        let (sign, p) = match op {
            BinOp::Add => ("+", ADD),
            BinOp::Sub => ("-", ADD),
            _ => ("*", MUL),
        };
        let max = largest(w, kind, known);
        Text { s: pair(&x, sign, &y, p), p, bits: kind.0, signed: kind.1, max, bare: None }
    }

    fn bitwise(&self, op: BinOp, a: &Expr, b: &Expr, w: Width) -> Text {
        let (x, y) = leanest(self.text(a), self.text(b), w);
        let kind = common(&x, &y);
        let either = x.max.zip(y.max).map(|m| ones(m.0 | m.1).min(mask(w)));
        let (sign, p, max) = match op {
            BinOp::And => ("&", AND, [x.max, y.max].into_iter().flatten().min()),
            BinOp::Or => ("|", OR, either),
            _ => ("^", XOR, either),
        };
        let max = max.or_else(|| largest(w, kind, None));
        Text { s: pair(&x, sign, &y, p), p, bits: kind.0, signed: kind.1, max, bare: None }
    }

    fn shift(&self, op: BinOp, a: &Expr, b: &Expr, w: Width) -> Text {
        let by = match b {
            Expr::Const(_, c) if *c < w.into() => Some(*c as u32),
            Expr::Const(..) if op == BinOp::AShr => Some(u32::from(w) - 1),
            // C leaves open what this gives.
            Expr::Const(..) => return Text::constant(0),
            _ => None,
        };
        let n = match by {
            Some(c) => Text::atom(c.to_string(), 8),
            None => self.text(b).exact(w).stripped(),
        };
        let enough = |t: &Text| by.is_some_and(|c| c < t.bits.into());
        let (x, sign) = match op {
            BinOp::Shl => (self.text(a).roomy(w), "<<"),
            BinOp::LShr => {
                let x = self.text(a).exact(w);
                let bare = x.bare.as_ref().filter(|b| b.1 && enough(&b.0)).map(|b| (*b.0).clone());
                (bare.unwrap_or_else(|| if enough(&x) { x } else { x.roomy(w) }), ">>")
            }
            _ => (self.with_sign(a).grown(w), ">>"),
        };
        let max = match op {
            BinOp::Shl => {
                let known = x.max.zip(by).and_then(|(m, c)| m.checked_mul(1 << c));
                largest(w, (x.bits, x.signed), known)
            }
            BinOp::LShr => x.max.map(|m| m >> by.unwrap_or(0)),
            _ => None,
        };
        Text { s: pair(&x, sign, &n, SHIFT), p: SHIFT, max, bare: None, ..x }
    }

    fn divide(&self, op: BinOp, a: &Expr, b: &Expr, w: Width) -> Text {
        let sign = if matches!(op, BinOp::UDiv | BinOp::SDiv) { "/" } else { "%" };
        if matches!(op, BinOp::SDiv | BinOp::SRem) {
            let (x, y) = (self.with_sign(a).grown(w), self.with_sign(b));
            return Text { s: pair(&x, sign, &y, MUL), p: MUL, max: None, bare: None, ..x };
        }
        let (x, y) = leanest(self.text(a).exact(w), self.factor(b).exact(w), w);
        let (bits, signed) = common(&x, &y);
        let max = match op {
            BinOp::UDiv => x.max,
            _ => x.max.zip(y.max).map(|m| m.0.min(m.1.saturating_sub(1))),
        };
        Text { s: pair(&x, sign, &y, MUL), p: MUL, bits, signed, max, bare: None }
    }

    /// Operations on single bits, for which C has other operators.
    fn one_bit(&self, op: BinOp, a: &Expr, b: &Expr) -> Text {
        use BinOp::*;
        let two = |op: &str, p: u8, not: bool| test(pair(&self.truth(a, false), op, &self.truth(b, not), p), p);
        match op {
            And | Mul => two("&&", LAND, false),
            Or => two("||", LOR, false),
            Xor | Add | Sub => test(pair(&self.text(a), "!=", &self.text(b), EQUAL), EQUAL),
            Shl | LShr | URem | SRem => two("&&", LAND, true),
            UDiv | SDiv => two("||", LOR, true),
            AShr => self.text(a),
        }
    }

    /// Bits `hi` to `lo`.
    fn bits(&self, hi: u8, lo: u8, a: &Expr) -> Text {
        let (w, from) = (hi - lo + 1, a.width().unwrap_or(64));
        let t = self.text(a);
        if lo == 0 {
            return match t.max {
                Some(m) if m <= mask(w) => t.stripped(),
                _ if whole(w) => t.cast(w),
                _ => t.cut(w),
            };
        }
        let down = |t: Text| {
            let t = if lo < t.bits { t } else { t.roomy(from) };
            let s = pair(&t, ">>", &Text::atom(lo.to_string(), 8), SHIFT);
            Text { s, p: SHIFT, max: t.max.map(|m| m >> lo), bare: None, ..t }
        };
        if hi + 1 == from {
            return down(t.exact(from));
        }
        if whole(hi + 1) && !whole(w) {
            return down(t.cast(hi + 1));
        }
        let t = down(t);
        match t.max {
            Some(m) if m <= mask(w) => t,
            _ if whole(w) => t.cast(w),
            _ => t.cut(w),
        }
    }

    /// Two parts of a value. They may be those of another one in another order, or the same one several times.
    fn joined(&self, a: &Expr, b: &Expr, w: Width) -> Text {
        let low = b.width().unwrap_or(1);
        if let (Expr::Extract(h, 0, x), Expr::Extract(top, l, y)) = (a, b)
            && x == y
            && *l == h + 1
            && top + 1 == w
            && matches!(w, 8 | 16 | 32 | 64)
        {
            let x = self.fit(x, w);
            let s = if low <= w / 2 { format!("rotl{w}({x}, {low})") } else { format!("rotr{w}({x}, {l})") };
            return Text::atom(s, w);
        }
        let (mut parts, mut rest) = (vec![a], b);
        while let Expr::Concat(p, q) = rest {
            parts.push(p);
            rest = q;
        }
        parts.push(rest);
        if parts.len() > 2 && parts.iter().all(|p| *p == rest) {
            let each = rest.width().unwrap_or(1);
            let times = (0..parts.len()).fold(0u128, |n, k| n | 1 << (k * usize::from(each)));
            return self.sum(BinOp::Mul, self.text(rest).exact(each), Text::constant(times), w);
        }
        let x = self.text(a).exact(w - low);
        let x = if w >= 32 && (x.signed || x.bits < room(w)) { x.cast(room(w)) } else { x };
        let y = self.text(b).exact(low).stripped();
        let max = x.max.and_then(|m| m.checked_mul(1 << low)).unwrap_or(u128::MAX);
        let s = pair(&x, "<<", &Text::atom(low.to_string(), 8), SHIFT);
        let x = Text { s, p: SHIFT, bare: None, ..x };
        let (bits, signed) = common(&x, &y);
        Text { s: pair(&x, "|", &y, OR), p: OR, bits, signed, max: Some((max | mask(low)).min(mask(w))), bare: None }
    }

    fn text(&self, e: &Expr) -> Text {
        let w = e.width().unwrap_or(64);
        match e {
            Expr::Const(1, _) | Expr::Cmp(..) => self.truth(e, false),
            Expr::Un(UnOp::Not, _) if w == 1 => {
                let t = self.truth(e, false);
                // Not 0, but which number is not said.
                if t.max.is_none() { test(pair(&t, "!=", &Text::constant(0), EQUAL), EQUAL) } else { t }
            }
            Expr::Un(UnOp::Neg, a) if w == 1 => self.text(a),
            Expr::Bin(op, a, b) if w == 1 => self.one_bit(*op, a, b),
            Expr::Const(_, c) => self.constant(*c),
            Expr::Loc(l) if self.places.points(*l) => {
                Text { p: UNARY, ..Text::atom(format!("(u64){}", self.places.loc(*l)), w) }
            }
            Expr::Loc(l) => Text::atom(self.places.loc(*l), w),
            // Bytes count as numbers do.
            Expr::Bin(BinOp::Add | BinOp::Sub, ..) if let Some(p) = self.pointer(e, 1) => {
                Text { p: UNARY, ..Text::atom(format!("(u64){}", at(&p, UNARY)), w) }
            }
            Expr::Load(n, a) => Text { p: UNARY, ..Text::atom(self.memory(*n, a), w) },
            Expr::Un(op, a) => {
                let t = self.text(a).roomy(w);
                let operand = at(&t, UNARY);
                let s = match op {
                    UnOp::Not => format!("~{operand}"),
                    // Two of them in a row are another operator.
                    UnOp::Neg if operand.starts_with('-') => format!("-({operand})"),
                    UnOp::Neg => format!("-{operand}"),
                };
                Text { s, p: UNARY, max: largest(w, (t.bits, t.signed), None), bare: None, ..t }
            }
            Expr::Bin(op, a, b) => match op {
                BinOp::Add | BinOp::Sub => self.sum(*op, self.text(a), self.text(b), w),
                BinOp::Mul => self.sum(*op, self.factor(a), self.factor(b), w),
                BinOp::And | BinOp::Or | BinOp::Xor => self.bitwise(*op, a, b, w),
                BinOp::Shl | BinOp::LShr | BinOp::AShr => self.shift(*op, a, b, w),
                BinOp::UDiv | BinOp::URem | BinOp::SDiv | BinOp::SRem => self.divide(*op, a, b, w),
            },
            Expr::Ite(c, a, b) => {
                let c = self.truth(c, false);
                let (x, y) = leanest(self.text(a), self.text(b), w);
                let kind = common(&x, &y);
                let max = x.max.zip(y.max).map(|m| m.0.max(m.1)).or_else(|| largest(w, kind, None));
                let first = if x.p == TERNARY { format!("({})", x.s) } else { x.s };
                let s = format!("{} ? {first} : {}", at(&c, LOR), y.s);
                Text { s, p: TERNARY, bits: kind.0, signed: kind.1, max, bare: None }
            }
            Expr::Zext(_, a) => {
                let from = a.width().unwrap_or(64);
                let t = self.text(a).exact(from);
                if t.bits >= room(w) {
                    return t;
                }
                // What can overflow does so in its own type: there the cast says it.
                let whole_sum = t.max == Some(mask(from))
                    && matches!(**a, Expr::Un(..) | Expr::Bin(BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl, ..));
                Text { bare: Some((Box::new(t.clone()), !whole_sum)), ..t.cast(room(w)) }
            }
            Expr::Sext(_, a) => self.with_sign(a).grown(w),
            Expr::Extract(k, l, _) if k == l && whole(k + 1) => self.truth(e, false),
            Expr::Extract(hi, lo, a) => self.bits(*hi, *lo, a),
            Expr::Concat(a, b) => self.joined(a, b, w),
        }
    }
}
