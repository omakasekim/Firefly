//! Values as a graph in which equal ones are the same node. The constructors simplify as they build, so what
//! they return is never more complicated than what was asked for.
//!
//! Memory is a value too: a chain of stores on what was there at the entry, after a call or at a join. A load
//! looks through the stores that cannot concern it.

use std::collections::HashMap;

use firefly_ir::{BinOp, CmpOp, Expr, Loc, UnOp, Width, eval, mask};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct V(pub u32);

/// A value the graph does not look into.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Leaf {
    /// What the location holds at the entry of the function.
    Entry(Loc),
    /// What the statement (block, index) makes up.
    Havoc(u32, u32),
    /// What the call at the end of the block leaves in the location.
    After(u32, Loc),
    /// The join of a variable (a number the user of the graph gives) at a block.
    Phi(u32, u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Const(u128),
    Leaf(Leaf),
    /// Bytes, address, memory.
    Load(u8, V, V),
    Un(UnOp, V),
    Bin(BinOp, V, V),
    Cmp(CmpOp, V, V),
    Ite(V, V, V),
    Zext(V),
    Sext(V),
    Extract(u8, u8, V),
    Concat(V, V),
    MemEntry,
    MemPhi(u32),
    /// Memory after the call at the end of a block: the memory before it, and rsp at the call.
    MemCall(u32, V, V),
    /// Bytes, memory before, address, value.
    Store(u8, V, V, V),
}

#[derive(Default)]
pub struct Graph {
    nodes: Vec<Node>,
    width: Vec<Width>,
    /// Bits that are known to be 0, and known to be 1.
    known: Vec<(u128, u128)>,
    cost: Vec<u32>,
    deep: Vec<u32>,
    ids: HashMap<(Node, Width), V>,
    /// What was asked for, and what came of it. Without it a value that is used twice at every level would be
    /// worked through 2^n times.
    done: HashMap<(Node, Width), V>,
    /// The frame of the function is reached only through constant offsets from the `rsp` of the entry, so no
    /// other address points into it.
    pub private_frame: bool,
    /// How many bytes from `rsp` up belong to a callee.
    pub home: i64,
    /// Expressions for which a shorter form was found, and which of them are to get it. None: all.
    pub met: usize,
    pub some: Option<crate::Portion>,
    /// How many mixed boolean and arithmetic expressions were made shorter.
    pub mixed: usize,
}

/// More values than this are not worked with: they would need more than half a gigabyte.
const NODES: usize = 2_000_000;
/// How far a load looks back through stores.
const LOOK_BACK: usize = 2000;

/// How two accesses lie to each other.
enum Lie {
    Apart,
    /// The first is inside the second, so many bytes from its start.
    Inside(u8),
    Unknown,
}

impl Graph {
    pub fn node(&self, v: V) -> Node {
        self.nodes[v.0 as usize]
    }

    pub fn width(&self, v: V) -> Width {
        self.width[v.0 as usize]
    }

    /// The number of nodes of the value written out as a tree.
    pub fn cost(&self, v: V) -> u32 {
        self.cost[v.0 as usize]
    }

    /// The length of the longest way from the value written out as a tree down to a leaf.
    pub fn deep(&self, v: V) -> u32 {
        self.deep[v.0 as usize]
    }

    pub fn as_const(&self, v: V) -> Option<u128> {
        if let Node::Const(c) = self.node(v) { Some(c) } else { None }
    }

    pub fn zeros(&self, v: V) -> u128 {
        self.known[v.0 as usize].0
    }

    /// The bits that are not known to be 0.
    pub fn can_be(&self, v: V) -> u128 {
        mask(self.width(v)) & !self.zeros(v)
    }

    pub fn children(&self, v: V) -> impl Iterator<Item = V> + use<> {
        let c = match self.node(v) {
            Node::Const(_) | Node::Leaf(_) | Node::MemEntry | Node::MemPhi(_) => [None; 3],
            Node::Un(_, a) | Node::Zext(a) | Node::Sext(a) | Node::Extract(_, _, a) => [Some(a), None, None],
            Node::Load(_, a, b)
            | Node::Bin(_, a, b)
            | Node::Cmp(_, a, b)
            | Node::Concat(a, b)
            | Node::MemCall(_, a, b) => [Some(a), Some(b), None],
            Node::Ite(a, b, c) | Node::Store(_, a, b, c) => [Some(a), Some(b), Some(c)],
        };
        c.into_iter().flatten()
    }

    fn intern(&mut self, n: Node, w: Width) -> V {
        if let Some(v) = self.ids.get(&(n, w)) {
            return *v;
        }
        // Nothing is printed: whoever started the work gets no result, as for a function that is too large.
        if self.nodes.len() >= NODES {
            std::panic::resume_unwind(Box::new("too many values"));
        }
        let v = V(self.nodes.len() as u32);
        let known = self.find_known(n, w);
        // Memory costs nothing: it is not written out.
        let cost = match n {
            Node::Load(_, a, _) => self.cost(a).saturating_add(1),
            Node::MemEntry | Node::MemPhi(_) | Node::MemCall(..) | Node::Store(..) => 0,
            Node::Const(_) | Node::Leaf(_) => 1,
            Node::Un(_, a) | Node::Zext(a) | Node::Sext(a) | Node::Extract(_, _, a) => self.cost(a).saturating_add(1),
            Node::Bin(_, a, b) | Node::Cmp(_, a, b) | Node::Concat(a, b) => {
                self.cost(a).saturating_add(self.cost(b)).saturating_add(1)
            }
            Node::Ite(a, b, c) => {
                self.cost(a).saturating_add(self.cost(b)).saturating_add(self.cost(c)).saturating_add(1)
            }
        };
        let deep = match n {
            Node::Load(_, a, _) => self.deep(a) + 1,
            Node::Const(_) | Node::Leaf(_) => 0,
            Node::MemEntry | Node::MemPhi(_) | Node::MemCall(..) | Node::Store(..) => 0,
            Node::Un(_, a) | Node::Zext(a) | Node::Sext(a) | Node::Extract(_, _, a) => self.deep(a) + 1,
            Node::Bin(_, a, b) | Node::Cmp(_, a, b) | Node::Concat(a, b) => self.deep(a).max(self.deep(b)) + 1,
            Node::Ite(a, b, c) => self.deep(a).max(self.deep(b)).max(self.deep(c)) + 1,
        };
        self.nodes.push(n);
        self.width.push(w);
        self.known.push(known);
        self.cost.push(cost);
        self.deep.push(deep);
        self.ids.insert((n, w), v);
        v
    }

    fn find_known(&self, n: Node, w: Width) -> (u128, u128) {
        let all = mask(w);
        let of = |v: V| self.known[v.0 as usize];
        let low = |n: u32| if n == 0 { 0 } else { mask(n.min(w.into()) as u8) };
        match n {
            Node::Const(c) => (!c & all, c),
            Node::Un(UnOp::Not, a) => (of(a).1, of(a).0),
            Node::Un(UnOp::Neg, a) => (low(of(a).0.trailing_ones()), 0),
            Node::Bin(op, a, b) => {
                let ((za, oa), (zb, ob)) = (of(a), of(b));
                match op {
                    BinOp::And => (za | zb, oa & ob),
                    BinOp::Or => (za & zb, oa | ob),
                    BinOp::Xor => ((za & zb) | (oa & ob), (za & ob) | (oa & zb)),
                    BinOp::Add | BinOp::Sub => {
                        let mut z = low(za.trailing_ones().min(zb.trailing_ones()));
                        // Two numbers of n bits have a sum of n + 1.
                        if op == BinOp::Add {
                            let top = |z: u128| 128 - (!z & all).leading_zeros();
                            z |= all & !low(top(za).max(top(zb)) + 1);
                        }
                        (z, 0)
                    }
                    BinOp::Mul => (low(za.trailing_ones() + zb.trailing_ones()), 0),
                    BinOp::Shl => match self.as_const(b) {
                        Some(k) if k < w.into() => (((za << k) | low(k as u32)) & all, (oa << k) & all),
                        _ => (0, 0),
                    },
                    BinOp::UDiv => match self.as_const(b) {
                        Some(k) if k != 0 => (all & !low(128 - ((!za & all) / k).leading_zeros()), 0),
                        _ => (0, 0),
                    },
                    // That a remainder is small is left to the reader: the prover does not know it, and a solver does not
                    // find it out in time where it stands inside of something else.
                    _ => (0, 0),
                }
            }
            Node::Ite(_, a, b) => (of(a).0 & of(b).0, of(a).1 & of(b).1),
            Node::Zext(a) => (of(a).0 | (all & !mask(self.width(a))), of(a).1),
            Node::Sext(a) => {
                let (z, o) = of(a);
                let from = self.width(a);
                let up = all & !mask(from);
                let top = 1u128 << (from - 1);
                (if z & top != 0 { z | up } else { z }, if o & top != 0 { o | up } else { o })
            }
            Node::Extract(_, lo, a) => ((of(a).0 >> lo) & all, (of(a).1 >> lo) & all),
            Node::Concat(a, b) => {
                let low = self.width(b);
                ((of(a).0 << low) | of(b).0, (of(a).1 << low) | of(b).1)
            }
            _ => (0, 0),
        }
    }

    fn once(&mut self, ask: Node, w: Width, make: impl FnOnce(&mut Graph) -> V) -> V {
        if let Some(v) = self.done.get(&(ask, w)) {
            return *v;
        }
        let v = make(self);
        self.done.insert((ask, w), v);
        v
    }

    // ----- constructors -----

    pub fn int(&mut self, w: Width, c: u128) -> V {
        self.intern(Node::Const(c & mask(w)), w)
    }

    pub fn leaf(&mut self, l: Leaf, w: Width) -> V {
        self.intern(Node::Leaf(l), w)
    }

    pub fn mem_entry(&mut self) -> V {
        self.intern(Node::MemEntry, 0)
    }

    pub fn mem_phi(&mut self, block: u32) -> V {
        self.intern(Node::MemPhi(block), 0)
    }

    pub fn mem_call(&mut self, block: u32, before: V, rsp: V) -> V {
        self.intern(Node::MemCall(block, before, rsp), 0)
    }

    pub fn un(&mut self, op: UnOp, a: V) -> V {
        let w = self.width(a);
        self.once(Node::Un(op, a), w, |g| g.make_un(op, a, w))
    }

    fn make_un(&mut self, op: UnOp, a: V, w: Width) -> V {
        if let Some(c) = self.as_const(a) {
            return self.int(w, eval::un(op, w, c));
        }
        match (op, self.node(a)) {
            (UnOp::Neg, _) if w == 1 => a,
            (_, Node::Un(o, b)) if o == op => b,
            (UnOp::Neg, Node::Un(UnOp::Not, b)) => {
                let one = self.int(w, 1);
                self.bin(BinOp::Add, b, one)
            }
            (UnOp::Not, Node::Un(UnOp::Neg, b)) => {
                let m = self.int(w, mask(w));
                self.bin(BinOp::Add, b, m)
            }
            (UnOp::Neg, Node::Bin(BinOp::Sub, x, y)) => self.bin(BinOp::Sub, y, x),
            (UnOp::Neg, Node::Bin(BinOp::Add, x, y)) if self.as_const(y).is_some() => {
                let m = self.un(UnOp::Neg, y);
                self.bin(BinOp::Sub, m, x)
            }
            (UnOp::Neg, Node::Bin(BinOp::Mul, x, y)) if self.as_const(y).is_some() => {
                let m = self.un(UnOp::Neg, y);
                self.bin(BinOp::Mul, x, m)
            }
            (UnOp::Neg, Node::Zext(x)) if self.width(x) == 1 => self.sext(w, x),
            (UnOp::Neg, Node::Sext(x)) if self.width(x) == 1 => self.zext(w, x),
            (UnOp::Not, Node::Sext(x)) if self.width(x) == 1 => {
                let n = self.not(x);
                self.sext(w, n)
            }
            (UnOp::Not, Node::Bin(BinOp::Xor, x, y)) if self.as_const(y).is_some() => {
                let m = self.not(y);
                self.bin(BinOp::Xor, x, m)
            }
            (UnOp::Not, Node::Bin(o @ (BinOp::And | BinOp::Or), x, y)) if self.easy_not(x) && self.easy_not(y) => {
                let (x, y) = (self.not(x), self.not(y));
                self.bin(if o == BinOp::And { BinOp::Or } else { BinOp::And }, x, y)
            }
            (UnOp::Not, Node::Cmp(o, x, y)) => match o {
                CmpOp::Eq => self.cmp(CmpOp::Ne, x, y),
                CmpOp::Ne => self.cmp(CmpOp::Eq, x, y),
                CmpOp::Ult => self.cmp(CmpOp::Ule, y, x),
                CmpOp::Ule => self.cmp(CmpOp::Ult, y, x),
                CmpOp::Slt => self.cmp(CmpOp::Sle, y, x),
                CmpOp::Sle => self.cmp(CmpOp::Slt, y, x),
            },
            (_, Node::Ite(c, x, y)) if self.as_const(x).is_some() && self.as_const(y).is_some() => {
                let (x, y) = (self.un(op, x), self.un(op, y));
                self.ite(c, x, y)
            }
            _ => self.intern(Node::Un(op, a), w),
        }
    }

    pub fn not(&mut self, a: V) -> V {
        self.un(UnOp::Not, a)
    }

    /// Something whose complement costs nothing.
    fn easy_not(&self, a: V) -> bool {
        matches!(self.node(a), Node::Un(UnOp::Not, _) | Node::Const(_) | Node::Cmp(..))
    }

    /// `v` as a value and a constant that is added to it.
    pub fn offset(&self, v: V) -> (Option<V>, u128) {
        match self.node(v) {
            Node::Const(c) => (None, c),
            Node::Bin(BinOp::Add, a, b) => match self.as_const(b) {
                Some(c) => (Some(a), c),
                None => (Some(v), 0),
            },
            _ => (Some(v), 0),
        }
    }

    pub fn add_const(&mut self, base: V, c: u128) -> V {
        let c = self.int(self.width(base), c);
        self.bin(BinOp::Add, base, c)
    }

    /// The two values of a choice that costs no more than a constant each: `ite(c, 3, 4)`, or a condition made
    /// wider.
    fn choice(&mut self, v: V) -> Option<(V, V, V)> {
        let w = self.width(v);
        match self.node(v) {
            Node::Ite(c, x, y) if self.as_const(x).is_some() && self.as_const(y).is_some() => Some((c, x, y)),
            Node::Zext(c) if self.width(c) == 1 => Some((c, self.int(w, 1), self.int(w, 0))),
            Node::Sext(c) if self.width(c) == 1 => Some((c, self.int(w, mask(w)), self.int(w, 0))),
            _ => None,
        }
    }

    pub fn bin(&mut self, op: BinOp, a: V, b: V) -> V {
        let w = self.width(a);
        self.once(Node::Bin(op, a, b), w, |g| g.make_bin(op, a, b, w))
    }

    fn make_bin(&mut self, op: BinOp, mut a: V, mut b: V, w: Width) -> V {
        use BinOp::*;
        let all = mask(w);
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.int(w, eval::bin(op, w, x, y));
        }
        // Constants to the right, else the older value first.
        if matches!(op, Add | Mul | And | Or | Xor)
            && (self.as_const(a).is_some() || (self.as_const(b).is_none() && b < a))
        {
            (a, b) = (b, a);
        }
        let cb = self.as_const(b);
        if w == 1 {
            // Numbers of one bit.
            match op {
                Add | Sub => return self.bin(Xor, a, b),
                Mul => return self.bin(And, a, b),
                Shl | LShr | URem => {
                    let nb = self.not(b);
                    return self.bin(And, a, nb);
                }
                AShr => return a,
                UDiv => {
                    let nb = self.not(b);
                    return self.bin(Or, a, nb);
                }
                _ => {}
            }
        } else {
            // An operation goes into a choice between constants, and into two choices by the same condition.
            let (x, y) = (self.choice(a), self.choice(b));
            match (x, y) {
                (Some((c, x, y)), None) if cb.is_some() => {
                    let (x, y) = (self.bin(op, x, b), self.bin(op, y, b));
                    return self.ite(c, x, y);
                }
                (None, Some((c, x, y))) if self.as_const(a).is_some() => {
                    let (x, y) = (self.bin(op, a, x), self.bin(op, a, y));
                    return self.ite(c, x, y);
                }
                (Some((c, x, y)), Some((d, p, q))) if c == d || self.not(c) == d => {
                    let (p, q) = if c == d { (p, q) } else { (q, p) };
                    let (x, y) = (self.bin(op, x, p), self.bin(op, y, q));
                    return self.ite(c, x, y);
                }
                _ => {}
            }
            // A mask made of a condition.
            for (m, x) in [(a, b), (b, a)] {
                if let Node::Sext(c) = self.node(m)
                    && op == And
                    && self.width(c) == 1
                {
                    let zero = self.int(w, 0);
                    return self.ite(c, x, zero);
                }
            }
            if let (Node::Ite(c, x, y), Node::Ite(d, p, q)) = (self.node(a), self.node(b))
                && c == d
            {
                let (x, y) = (self.bin(op, x, p), self.bin(op, y, q));
                return self.ite(c, x, y);
            }
        }
        if let Some(v) = self.narrow_division(op, a, cb, w) {
            return v;
        }
        let new = match op {
            Add => self.add(a, b, cb, w),
            Sub => self.sub(a, b, cb, w),
            Mul => match cb {
                Some(0) => Some(b),
                Some(1) => Some(a),
                Some(c) if c == all => Some(self.un(UnOp::Neg, a)),
                Some(c) if c.is_power_of_two() => {
                    let k = self.int(w, c.trailing_zeros().into());
                    Some(self.bin(Shl, a, k))
                }
                Some(c) => match self.node(a) {
                    Node::Bin(Mul, x, y) => self.as_const(y).map(|d| {
                        let k = self.int(w, c.wrapping_mul(d));
                        self.bin(Mul, x, k)
                    }),
                    Node::Bin(Shl, x, y) => self.as_const(y).map(|d| {
                        let k = self.int(w, eval::bin(Shl, w, c, d));
                        self.bin(Mul, x, k)
                    }),
                    Node::Un(UnOp::Neg, x) => {
                        let k = self.int(w, c.wrapping_neg());
                        Some(self.bin(Mul, x, k))
                    }
                    _ => None,
                },
                None => None,
            },
            UDiv => match cb {
                Some(1) => Some(a),
                Some(c) if c.is_power_of_two() => {
                    let k = self.int(w, c.trailing_zeros().into());
                    Some(self.bin(LShr, a, k))
                }
                _ => None,
            },
            URem => match cb {
                Some(0) => Some(a),
                Some(c) if c.is_power_of_two() => {
                    let k = self.int(w, c - 1);
                    Some(self.bin(And, a, k))
                }
                _ => None,
            },
            SDiv => (cb == Some(1)).then_some(a),
            SRem => match cb {
                Some(0) => Some(a),
                Some(1) => Some(self.int(w, 0)),
                _ => None,
            },
            And => self.and(a, b, cb, w),
            Or => self.or(a, b, cb, w),
            Xor => self.xor(a, b, cb, w),
            Shl | LShr | AShr => self.shift(op, a, cb, w),
        };
        if let Some(v) = new {
            return v;
        }
        if let (And | Or | Xor, Node::Extract(h, l, x), Node::Extract(i, m, y)) = (op, self.node(a), self.node(b))
            && l > 0
            && w > 1
            && (h, l) == (i, m)
        {
            let (x, y) = (self.extract(h, 0, x), self.extract(h, 0, y));
            let whole = self.bin(op, x, y);
            return self.extract(h, l, whole);
        }
        self.intern(Node::Bin(op, a, b), w)
    }

    fn add(&mut self, a: V, b: V, cb: Option<u128>, w: Width) -> Option<V> {
        use BinOp::*;
        if let Some(c) = cb {
            if c == 0 {
                return Some(a);
            }
            return match self.node(a) {
                Node::Bin(Add, x, y) => self.as_const(y).map(|d| self.add_const(x, c.wrapping_add(d))),
                Node::Bin(Sub, x, y) => self.as_const(x).map(|d| {
                    let k = self.int(w, c.wrapping_add(d));
                    self.bin(Sub, k, y)
                }),
                // ~x + c = c - 1 - x
                Node::Un(UnOp::Not, x) => {
                    let k = self.int(w, c.wrapping_sub(1));
                    Some(self.bin(Sub, k, x))
                }
                Node::Un(UnOp::Neg, x) => Some(self.bin(Sub, b, x)),
                _ => None,
            };
        }
        if a == b {
            let one = self.int(w, 1);
            return Some(self.bin(Shl, a, one));
        }
        for (x, y) in [(a, b), (b, a)] {
            if let Node::Bin(Mul, q, c) = self.node(y)
                && let Some(c) = self.as_const(c)
                && let Some(r) = self.remainder(x, q, c.wrapping_neg() & mask(w), w)
            {
                return Some(r);
            }
            match self.node(x) {
                Node::Un(UnOp::Neg, n) => return Some(self.bin(Sub, y, n)),
                Node::Un(UnOp::Not, n) if n == y => return Some(self.int(w, mask(w))),
                Node::Bin(Sub, p, q) if q == y => return Some(p),
                Node::Bin(Add, p, q) if self.as_const(q).is_some() => {
                    let s = self.bin(Add, p, y);
                    return Some(self.bin(Add, s, q));
                }
                Node::Bin(Sub, p, q) if self.as_const(p).is_some() => {
                    let s = self.bin(Sub, y, q);
                    return Some(self.bin(Add, s, p));
                }
                _ => {}
            }
        }
        None
    }

    /// A number that was made wider, divided by a constant that fits into it before, is divided first and made wider then.
    fn narrow_division(&mut self, op: BinOp, a: V, cb: Option<u128>, w: Width) -> Option<V> {
        use BinOp::*;
        let c = cb.filter(|c| *c != 0)?;
        let (x, signed) = match (op, self.node(a)) {
            (UDiv | URem, Node::Zext(x)) => (x, false),
            // By -1 the least number has a quotient that does not fit.
            (SDiv | SRem, Node::Sext(x)) if c != mask(w) => (x, true),
            // A signed division of what was made wider with zeros is an unsigned one, but a solver does not see that in time.
            _ => return None,
        };
        let n = self.width(x);
        if n == 1 || !(if signed { fits(c, w, n) } else { c <= mask(n) }) {
            return None;
        }
        let d = self.int(n, c);
        let v = self.bin(op, x, d);
        Some(if signed { self.sext(w, v) } else { self.zext(w, v) })
    }

    /// `a - q * d`, if q is `a / d`.
    fn remainder(&mut self, a: V, q: V, d: u128, w: Width) -> Option<V> {
        if d == 0 {
            return None;
        }
        let d = self.int(w, d);
        (self.bin(BinOp::UDiv, a, d) == q).then(|| self.bin(BinOp::URem, a, d))
    }

    fn sub(&mut self, a: V, b: V, cb: Option<u128>, w: Width) -> Option<V> {
        use BinOp::*;
        if let Some(c) = cb {
            return Some(self.add_const(a, c.wrapping_neg()));
        }
        if a == b {
            return Some(self.int(w, 0));
        }
        if self.as_const(a) == Some(0) {
            return Some(self.un(UnOp::Neg, b));
        }
        if let Node::Bin(o @ (Mul | Shl), q, c) = self.node(b)
            && let Some(c) = self.as_const(c)
        {
            let c = if o == Mul { c } else { eval::bin(Shl, w, 1, c) };
            if let Some(r) = self.remainder(a, q, c, w) {
                return Some(r);
            }
        }
        match self.node(b) {
            Node::Un(UnOp::Neg, n) => return Some(self.bin(Add, a, n)),
            Node::Un(UnOp::Not, n) => {
                let s = self.bin(Add, a, n);
                return Some(self.add_const(s, 1));
            }
            Node::Bin(Add, p, q) if self.as_const(q).is_some() => {
                let s = self.bin(Sub, a, p);
                return Some(self.bin(Sub, s, q));
            }
            Node::Bin(Add, p, q) if p == a || q == a => {
                return Some(self.un(UnOp::Neg, if p == a { q } else { p }));
            }
            Node::Bin(Sub, p, q) if p == a => return Some(q),
            Node::Bin(Sub, p, q) if self.as_const(p).is_some() => {
                let s = self.bin(Add, a, q);
                return Some(self.bin(Sub, s, p));
            }
            _ => {}
        }
        match self.node(a) {
            Node::Bin(Add, p, q) if self.as_const(q).is_some() => {
                let s = self.bin(Sub, p, b);
                Some(self.bin(Add, s, q))
            }
            Node::Bin(Add, p, q) if p == b || q == b => Some(if p == b { q } else { p }),
            Node::Bin(Sub, p, q) if p == b => Some(self.un(UnOp::Neg, q)),
            _ => None,
        }
    }

    fn and(&mut self, a: V, b: V, cb: Option<u128>, w: Width) -> Option<V> {
        use BinOp::*;
        let all = mask(w);
        if a == b {
            return Some(a);
        }
        if let Some(c) = cb {
            // What can be 1 at all.
            let live = !self.zeros(a) & all;
            if c & live == 0 {
                return Some(self.int(w, 0));
            }
            if live & !c == 0 {
                return Some(a);
            }
            // The low bits are cut out.
            if c & (c + 1) == 0 {
                let low = self.extract(c.trailing_ones() as u8 - 1, 0, a);
                return Some(self.zext(w, low));
            }
            return match self.node(a) {
                Node::Bin(And, x, y) => self.as_const(y).map(|d| {
                    let k = self.int(w, c & d);
                    self.bin(And, x, k)
                }),
                Node::Bin(o @ (Or | Xor), x, y) if self.as_const(y).is_some() => {
                    let (x, y) = (self.bin(And, x, b), self.bin(And, y, b));
                    Some(self.bin(o, x, y))
                }
                Node::Zext(x) => {
                    let k = self.int(self.width(x), c);
                    let y = self.bin(And, x, k);
                    Some(self.zext(w, y))
                }
                _ => None,
            };
        }
        self.lattice(And, a, b, w)
    }

    fn or(&mut self, a: V, b: V, cb: Option<u128>, w: Width) -> Option<V> {
        use BinOp::*;
        let all = mask(w);
        if a == b {
            return Some(a);
        }
        if let Some(c) = cb {
            if c & !self.known[a.0 as usize].1 == 0 {
                return Some(a);
            }
            // Every bit that c leaves open is 0.
            if !self.zeros(a) & all & !c == 0 {
                return Some(b);
            }
            if let Node::Bin(Or, x, y) = self.node(a)
                && let Some(d) = self.as_const(y)
            {
                let k = self.int(w, c | d);
                return Some(self.bin(Or, x, k));
            }
            return None;
        }
        // `zext(low) | high << width of low` is a concatenation.
        for (x, y) in [(a, b), (b, a)] {
            if let (Node::Zext(lo), Node::Bin(Shl, h, k)) = (self.node(x), self.node(y))
                && self.as_const(k) == Some(self.width(lo).into())
            {
                let hi = self.extract(w - 1 - self.width(lo), 0, h);
                return Some(self.concat(hi, lo));
            }
        }
        self.lattice(Or, a, b, w)
    }

    /// Absorption and complements, which `&` and `|` have in common.
    fn lattice(&mut self, op: BinOp, a: V, b: V, w: Width) -> Option<V> {
        let other = if op == BinOp::And { BinOp::Or } else { BinOp::And };
        let bottom = if op == BinOp::And { 0 } else { mask(w) };
        for (x, y) in [(a, b), (b, a)] {
            match self.node(x) {
                Node::Un(UnOp::Not, n) if n == y => return Some(self.int(w, bottom)),
                Node::Bin(o, p, q) if o == op && (p == y || q == y) => return Some(x),
                Node::Bin(o, p, q) if o == other && (p == y || q == y) => return Some(y),
                Node::Cmp(..) if self.not(x) == y => return Some(self.int(w, bottom)),
                _ => {}
            }
        }
        if let (Node::Cmp(o1, p1, q1), Node::Cmp(o2, p2, q2)) = (self.node(a), self.node(b)) {
            return self.two_tests(op, (o1, p1, q1), (o2, p2, q2));
        }
        None
    }

    /// `a < b | a == b` is `a <= b`, and what goes with it.
    fn two_tests(&mut self, op: BinOp, x: (CmpOp, V, V), y: (CmpOp, V, V)) -> Option<V> {
        // p < c | p == c is p < c + 1, and c < p & p != c + 1 is c + 1 < p. The equation may be on p without what
        // is added to it.
        for (x, y) in [(x, y), (y, x)] {
            let (p, c) = match (op, x.0, y.0) {
                (BinOp::Or, CmpOp::Ult | CmpOp::Slt, CmpOp::Eq) => (x.1, x.2),
                (BinOp::And, CmpOp::Ult | CmpOp::Slt, CmpOp::Ne) => (x.2, x.1),
                _ => continue,
            };
            let (Some(c), Some(k)) = (self.as_const(c), self.as_const(y.2)) else { continue };
            let w = self.width(p);
            let next = c.wrapping_add(1) & mask(w);
            let least = if x.0 == CmpOp::Ult { 0 } else { 1 << (w - 1) };
            let at = if op == BinOp::Or { c } else { next };
            let (base, d) = self.offset(p);
            if next == least || !((p == y.1 && k == at) || (base == Some(y.1) && k.wrapping_add(d) & mask(w) == at)) {
                continue;
            }
            let n = self.int(w, next);
            return Some(if op == BinOp::Or { self.cmp(x.0, p, n) } else { self.cmp(x.0, n, p) });
        }
        for (x, y) in [(x, y), (y, x)] {
            let whole = match (op, x.0, y.0) {
                (BinOp::Or, CmpOp::Ult, CmpOp::Eq) => CmpOp::Ule,
                (BinOp::Or, CmpOp::Slt, CmpOp::Eq) => CmpOp::Sle,
                (BinOp::And, CmpOp::Ule, CmpOp::Ne) => CmpOp::Ult,
                (BinOp::And, CmpOp::Sle, CmpOp::Ne) => CmpOp::Slt,
                _ => continue,
            };
            // Whether two sums are equal can be written without either of them.
            let same = self.cmp(y.0, x.1, x.2);
            if (x.1, x.2) == (y.1, y.2) || self.node(same) == Node::Cmp(y.0, y.1, y.2) {
                return Some(self.cmp(whole, x.1, x.2));
            }
        }
        None
    }

    fn xor(&mut self, a: V, b: V, cb: Option<u128>, w: Width) -> Option<V> {
        use BinOp::*;
        if a == b {
            return Some(self.int(w, 0));
        }
        if let Some(c) = cb {
            if c == 0 {
                return Some(a);
            }
            if c == mask(w) {
                return Some(self.not(a));
            }
            return match self.node(a) {
                Node::Bin(Xor, x, y) => self.as_const(y).map(|d| {
                    let k = self.int(w, c ^ d);
                    self.bin(Xor, x, k)
                }),
                Node::Un(UnOp::Not, x) => {
                    let k = self.int(w, !c);
                    Some(self.bin(Xor, x, k))
                }
                _ => None,
            };
        }
        for (x, y) in [(a, b), (b, a)] {
            match self.node(x) {
                Node::Un(UnOp::Not, n) => {
                    let v = self.bin(Xor, n, y);
                    return Some(self.not(v));
                }
                Node::Bin(Xor, p, q) if p == y => return Some(q),
                Node::Bin(Xor, p, q) if q == y => return Some(p),
                Node::Bin(Xor, p, q) if self.as_const(q).is_some() => {
                    let v = self.bin(Xor, p, y);
                    return Some(self.bin(Xor, v, q));
                }
                _ => {}
            }
        }
        // A test and its opposite differ always.
        if w == 1 && matches!(self.node(a), Node::Cmp(..)) && self.not(a) == b {
            return Some(self.int(1, 1));
        }
        None
    }

    fn shift(&mut self, op: BinOp, a: V, cb: Option<u128>, w: Width) -> Option<V> {
        use BinOp::*;
        let Some(k) = cb else {
            return (self.as_const(a) == Some(0)).then_some(a);
        };
        if k == 0 {
            return Some(a);
        }
        if op == AShr {
            let k = k.min(u128::from(w) - 1) as u8;
            let up = self.extract(w - 1, k, a);
            return Some(self.sext(w, up));
        }
        if k >= w.into() {
            return Some(self.int(w, 0));
        }
        let k = k as u8;
        if op == LShr {
            let up = self.extract(w - 1, k, a);
            return Some(self.zext(w, up));
        }
        match self.node(a) {
            Node::Bin(Shl, x, y) => self.as_const(y).map(|d| {
                let sum = d + u128::from(k);
                if sum >= w.into() {
                    return self.int(w, 0);
                }
                let k = self.int(w, sum);
                self.bin(Shl, x, k)
            }),
            Node::Bin(Mul, x, y) => self.as_const(y).map(|d| {
                let m = self.int(w, d << k);
                self.bin(Mul, x, m)
            }),
            // (x >> k) << k
            Node::Zext(x) => match self.node(x) {
                Node::Extract(hi, lo, y) if lo == k && hi == w - 1 && self.width(y) == w => {
                    let m = self.int(w, mask(w) & !mask(k));
                    Some(self.bin(And, y, m))
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub fn cmp(&mut self, op: CmpOp, a: V, b: V) -> V {
        self.once(Node::Cmp(op, a, b), 1, |g| g.make_cmp(op, a, b))
    }

    fn make_cmp(&mut self, op: CmpOp, a: V, b: V) -> V {
        use CmpOp::*;
        let w = self.width(a);
        let (ca, cb) = (self.as_const(a), self.as_const(b));
        if let (Some(x), Some(y)) = (ca, cb) {
            return self.int(1, eval::cmp(op, w, x, y).into());
        }
        if a == b {
            return self.int(1, matches!(op, Eq | Ule | Sle).into());
        }
        if matches!(op, Eq | Ne) {
            if ca.is_some() || (cb.is_none() && b < a) {
                return self.equal(op, b, a, w);
            }
            return self.equal(op, a, b, w);
        }
        // Between constants the condition is the answer.
        for (v, other, left) in [(a, b, true), (b, a, false)] {
            if self.as_const(other).is_some()
                && let Some((c, x, y)) = self.choice(v)
            {
                let (x, y) = if left {
                    (self.cmp(op, x, other), self.cmp(op, y, other))
                } else {
                    (self.cmp(op, other, x), self.cmp(op, other, y))
                };
                return self.ite(c, x, y);
            }
        }
        let all = mask(w);
        let sign = 1u128 << (w - 1);
        // The least and the greatest number of the order.
        let (least, most) = if matches!(op, Ult | Ule) { (0, all) } else { (sign, sign - 1) };
        // To `<`, where there is a constant.
        if let Some(c) = cb {
            match op {
                Ult | Slt if c == least => return self.int(1, 0),
                Ult | Slt if c == least.wrapping_add(1) & all => {
                    let k = self.int(w, least);
                    return self.cmp(Eq, a, k);
                }
                Ult | Slt if c == most => return self.cmp(Ne, a, b),
                Ule | Sle if c == most => return self.int(1, 1),
                Ule | Sle => {
                    let k = self.int(w, c.wrapping_add(1));
                    return self.cmp(if op == Ule { Ult } else { Slt }, a, k);
                }
                _ => {}
            }
        }
        if let Some(c) = ca {
            match op {
                Ult | Slt if c == most => return self.int(1, 0),
                Ult | Slt if c == most.wrapping_sub(1) & all => {
                    let k = self.int(w, most);
                    return self.cmp(Eq, b, k);
                }
                Ult | Slt if c == least => return self.cmp(Ne, b, a),
                Ule | Sle if c == least => return self.int(1, 1),
                Ule | Sle => {
                    let k = self.int(w, c.wrapping_sub(1));
                    return self.cmp(if op == Ule { Ult } else { Slt }, k, b);
                }
                _ => {}
            }
        }
        // What is known of the bits may decide it: the ranges do not meet.
        let range = |v: V| {
            let (z, o) = self.known[v.0 as usize];
            (o, !z & all)
        };
        let signed = matches!(op, Slt | Sle);
        let ((la, ha), (lb, hb)) = (range(a), range(b));
        if !signed || (ha | hb) & sign == 0 {
            let strict = matches!(op, Ult | Slt);
            if ha < lb || (!strict && ha <= lb) {
                return self.int(1, 1);
            }
            if la > hb || (strict && la >= hb) {
                return self.int(1, 0);
            }
        }
        // Both sides were made wider in the same way.
        let inner = |g: &Graph, v: V| match g.node(v) {
            Node::Zext(x) => Some((x, false)),
            Node::Sext(x) => Some((x, true)),
            _ => None,
        };
        let plain = if matches!(op, Ult | Slt) { Ult } else { Ule };
        match (inner(self, a), inner(self, b)) {
            (Some((x, s)), Some((y, t))) if s == t && self.width(x) == self.width(y) => {
                return self.cmp(if s { op } else { plain }, x, y);
            }
            (Some((x, false)), None) if cb.is_some_and(|c| c <= mask(self.width(x))) => {
                let k = self.int(self.width(x), cb.unwrap_or(0));
                return self.cmp(plain, x, k);
            }
            (None, Some((y, false))) if ca.is_some_and(|c| c <= mask(self.width(y))) => {
                let k = self.int(self.width(y), ca.unwrap_or(0));
                return self.cmp(plain, k, y);
            }
            (Some((x, true)), None) if signed && cb.is_some_and(|c| fits(c, w, self.width(x))) => {
                let k = self.int(self.width(x), cb.unwrap_or(0));
                return self.cmp(op, x, k);
            }
            (None, Some((y, true))) if signed && ca.is_some_and(|c| fits(c, w, self.width(y))) => {
                let k = self.int(self.width(y), ca.unwrap_or(0));
                return self.cmp(op, k, y);
            }
            _ => {}
        }
        self.intern(Node::Cmp(op, a, b), 1)
    }

    fn equal(&mut self, op: CmpOp, a: V, b: V, w: Width) -> V {
        let ne = op == CmpOp::Ne;
        let all = mask(w);
        let ((za, oa), (zb, ob)) = (self.known[a.0 as usize], self.known[b.0 as usize]);
        if (za & ob) | (oa & zb) != 0 {
            return self.int(1, ne.into());
        }
        if w == 1 {
            let v = self.bin(BinOp::Xor, a, b);
            return if ne { v } else { self.not(v) };
        }
        if let Some(c) = self.as_const(b) {
            // Only the lowest bit can be set.
            if za | 1 == all && c <= 1 {
                let v = self.extract(0, 0, a);
                return if ne == (c == 0) { v } else { self.not(v) };
            }
            let to = |g: &mut Graph, x: V, c: u128| {
                let k = g.int(g.width(x), c);
                g.cmp(op, x, k)
            };
            match self.node(a) {
                Node::Bin(BinOp::Add, x, y) => {
                    if let Some(d) = self.as_const(y) {
                        return to(self, x, c.wrapping_sub(d));
                    }
                }
                Node::Bin(BinOp::Sub, x, y) => {
                    if let Some(d) = self.as_const(x) {
                        return to(self, y, d.wrapping_sub(c));
                    }
                    // `x - y == -1` is `x + 1 == y`: often the number of the next round is there already.
                    let (x, k, y) = if c >> (w - 1) == 1 { (x, c.wrapping_neg() & all, y) } else { (y, c, x) };
                    let k = self.int(w, k);
                    let x = self.bin(BinOp::Add, x, k);
                    return self.cmp(op, x, y);
                }
                Node::Bin(BinOp::Xor, x, y) => {
                    if let Some(d) = self.as_const(y) {
                        return to(self, x, c ^ d);
                    }
                    if c == 0 {
                        return self.cmp(op, x, y);
                    }
                }
                Node::Bin(BinOp::Mul, x, y) => {
                    // Multiplying by an odd number can be undone.
                    if let Some(d) = self.as_const(y).filter(|d| d & 1 == 1) {
                        return to(self, x, c.wrapping_mul(inverse(d)) & all);
                    }
                }
                Node::Un(o, x) => return to(self, x, eval::un(o, w, c)),
                Node::Zext(x) => return to(self, x, c),
                Node::Sext(x) => {
                    return if fits(c, w, self.width(x)) { to(self, x, c) } else { self.int(1, ne.into()) };
                }
                Node::Concat(x, y) => {
                    let (p, q) = (to(self, x, c >> self.width(y)), to(self, y, c));
                    return self.bin(if ne { BinOp::Or } else { BinOp::And }, p, q);
                }
                Node::Ite(d, x, y) if self.as_const(x).is_some() || self.as_const(y).is_some() => {
                    let (x, y) = (self.cmp(op, x, b), self.cmp(op, y, b));
                    return self.ite(d, x, y);
                }
                _ => {}
            }
            return self.intern(Node::Cmp(op, a, b), 1);
        }
        if let Some(v) = self.quotient_fits(a, b).or_else(|| self.quotient_fits(b, a)) {
            return if ne { self.not(v) } else { v };
        }
        match (self.node(a), self.node(b)) {
            (Node::Zext(x), Node::Zext(y)) | (Node::Sext(x), Node::Sext(y)) if self.width(x) == self.width(y) => {
                return self.cmp(op, x, y);
            }
            (Node::Un(o, x), Node::Un(p, y)) if o == p => return self.cmp(op, x, y),
            _ => {}
        }
        // The same is added on both sides.
        if let ((Some(x), ca), (Some(y), cb)) = (self.offset(a), self.offset(b)) {
            if x == y {
                return self.int(1, ne.into());
            }
            if ca == cb && ca != 0 {
                return self.cmp(op, x, y);
            }
        }
        for (x, y) in [(a, b), (b, a)] {
            if let Node::Bin(o @ (BinOp::Add | BinOp::Xor | BinOp::Sub), p, q) = self.node(x)
                && (p == y || (q == y && o != BinOp::Sub))
            {
                let zero = self.int(w, 0);
                return self.cmp(op, if p == y { q } else { p }, zero);
            }
        }
        self.intern(Node::Cmp(op, a, b), 1)
    }

    /// A division instruction faults if the quotient of the wide numbers is not that of the narrow ones made
    /// wider. When `a` is the one and `b` the other: the condition under which they are equal.
    fn quotient_fits(&mut self, a: V, b: V) -> Option<V> {
        let Node::Bin(op, x, y) = self.node(a) else { return None };
        let (inner, signed) = match (op, self.node(b)) {
            (BinOp::UDiv, Node::Zext(i)) => (i, false),
            (BinOp::SDiv, Node::Sext(i)) => (i, true),
            _ => return None,
        };
        let w = self.width(inner);
        let (p, q) = (self.narrow(x, w, signed)?, self.narrow(y, w, signed)?);
        if self.bin(op, p, q) != inner {
            return None;
        }
        if !signed {
            // By 0 the quotient is all ones, in both widths.
            let zero = self.int(w, 0);
            return Some(self.cmp(CmpOp::Ne, q, zero));
        }
        // Only the least number by -1 leaves the range.
        let (least, minus) = (self.int(w, 1 << (w - 1)), self.int(w, mask(w)));
        let (l, m) = (self.cmp(CmpOp::Eq, p, least), self.cmp(CmpOp::Eq, q, minus));
        let both = self.bin(BinOp::And, l, m);
        Some(self.not(both))
    }

    pub fn ite(&mut self, c: V, a: V, b: V) -> V {
        self.once(Node::Ite(c, a, b), self.width(a), |g| g.make_ite(c, a, b))
    }

    fn make_ite(&mut self, c: V, a: V, b: V) -> V {
        let w = self.width(a);
        if let Some(k) = self.as_const(c) {
            return if k == 1 { a } else { b };
        }
        if a == b {
            return a;
        }
        // One form for a condition and its opposite, so that choices by the same condition are seen as such.
        if let Node::Un(UnOp::Not, _) | Node::Cmp(CmpOp::Ne | CmpOp::Ule | CmpOp::Sle, ..) = self.node(c) {
            let d = self.not(c);
            if !matches!(self.node(d), Node::Un(UnOp::Not, _) | Node::Cmp(CmpOp::Ne | CmpOp::Ule | CmpOp::Sle, ..)) {
                return self.ite(d, b, a);
            }
        }
        // What the arms say about the same condition is known here.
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
        if w == 1 {
            match (self.as_const(a), self.as_const(b)) {
                (Some(1), _) => return self.bin(BinOp::Or, c, b),
                (Some(_), _) => {
                    let n = self.not(c);
                    return self.bin(BinOp::And, n, b);
                }
                (_, Some(0)) => return self.bin(BinOp::And, c, a),
                (_, Some(_)) => {
                    let n = self.not(c);
                    return self.bin(BinOp::Or, n, a);
                }
                _ => {}
            }
            if self.not(a) == b {
                let v = self.bin(BinOp::Xor, c, a);
                return self.not(v);
            }
        }
        // x == k ? k : x
        if let Node::Cmp(CmpOp::Eq, x, y) = self.node(c)
            && ((a, b) == (x, y) || (a, b) == (y, x))
        {
            return b;
        }
        let all = mask(w);
        match (self.node(a), self.node(b)) {
            (Node::Zext(x), Node::Zext(y)) if self.width(x) == self.width(y) => {
                let v = self.ite(c, x, y);
                return self.zext(w, v);
            }
            (Node::Zext(x), Node::Const(k)) if k <= mask(self.width(x)) => {
                let y = self.int(self.width(x), k);
                let v = self.ite(c, x, y);
                return self.zext(w, v);
            }
            (Node::Const(k), Node::Zext(y)) if k <= mask(self.width(y)) => {
                let x = self.int(self.width(y), k);
                let v = self.ite(c, x, y);
                return self.zext(w, v);
            }
            (Node::Const(1), Node::Const(0)) => return self.zext(w, c),
            (Node::Const(0), Node::Const(1)) => {
                let n = self.not(c);
                return self.zext(w, n);
            }
            (Node::Const(x), Node::Const(0)) if x == all => return self.sext(w, c),
            (Node::Const(0), Node::Const(y)) if y == all => {
                let n = self.not(c);
                return self.sext(w, n);
            }
            _ => {}
        }
        self.intern(Node::Ite(c, a, b), w)
    }

    pub fn zext(&mut self, w: Width, a: V) -> V {
        if self.width(a) == w {
            return a;
        }
        match self.node(a) {
            Node::Const(c) => self.int(w, c),
            Node::Zext(x) => self.zext(w, x),
            // The part that was cut off is zero.
            Node::Extract(hi, 0, x) if !self.zeros(x) & mask(self.width(x)) & !mask(hi + 1) == 0 => self.fit(x, w),
            Node::Ite(c, x, y) if self.as_const(x).is_some() && self.as_const(y).is_some() => {
                let (x, y) = (self.zext(w, x), self.zext(w, y));
                self.ite(c, x, y)
            }
            _ => self.intern(Node::Zext(a), w),
        }
    }

    pub fn sext(&mut self, w: Width, a: V) -> V {
        let from = self.width(a);
        if from == w {
            return a;
        }
        if self.zeros(a) >> (from - 1) & 1 == 1 {
            return self.zext(w, a);
        }
        match self.node(a) {
            Node::Const(c) => self.int(w, eval::signed(from, c) as u128),
            Node::Sext(x) => self.sext(w, x),
            Node::Ite(c, x, y) if self.as_const(x).is_some() && self.as_const(y).is_some() => {
                let (x, y) = (self.sext(w, x), self.sext(w, y));
                self.ite(c, x, y)
            }
            _ => self.intern(Node::Sext(a), w),
        }
    }

    /// Bits `hi` down to `lo`.
    pub fn extract(&mut self, hi: u8, lo: u8, a: V) -> V {
        let w = hi - lo + 1;
        if w == self.width(a) {
            return a;
        }
        self.once(Node::Extract(hi, lo, a), w, |g| g.make_extract(hi, lo, a, w))
    }

    fn make_extract(&mut self, hi: u8, lo: u8, a: V, w: Width) -> V {
        let (z, o) = self.known[a.0 as usize];
        if ((z | o) >> lo) & mask(w) == mask(w) {
            return self.int(w, o >> lo);
        }
        use BinOp::*;
        match self.node(a) {
            Node::Extract(_, l, x) => return self.extract(hi + l, lo + l, x),
            Node::Concat(x, y) => {
                let low = self.width(y);
                if lo >= low {
                    return self.extract(hi - low, lo - low, x);
                }
                if hi < low {
                    return self.extract(hi, lo, y);
                }
                let (x, y) = (self.extract(hi - low, 0, x), self.extract(low - 1, lo, y));
                return self.concat(x, y);
            }
            Node::Zext(x) => {
                let low = self.width(x);
                if hi < low {
                    return self.extract(hi, lo, x);
                }
                if lo < low {
                    let y = self.extract(low - 1, lo, x);
                    return self.zext(w, y);
                }
            }
            Node::Sext(x) => {
                let low = self.width(x);
                if hi < low {
                    return self.extract(hi, lo, x);
                }
                let y = self.extract(low - 1, lo.min(low - 1), x);
                return self.sext(w, y);
            }
            Node::Un(UnOp::Not, x) => {
                let y = self.extract(hi, lo, x);
                return self.not(y);
            }
            Node::Un(UnOp::Neg, x) if lo == 0 => {
                let y = self.extract(hi, lo, x);
                return self.un(UnOp::Neg, y);
            }
            Node::Bin(op @ (And | Or | Xor), x, y) => {
                let (p, q) = (self.extract(hi, lo, x), self.extract(hi, lo, y));
                // One shift is shorter than two, and the unshifted value is often there already.
                let plain = |p: V, x: V| match (self.node(p), self.node(x)) {
                    (Node::Extract(_, _, from), Node::Extract(_, _, x)) => from == x,
                    (Node::Extract(_, _, from), _) => from == x,
                    _ => false,
                };
                if lo == 0 || w == 1 || !plain(p, x) || !plain(q, y) {
                    return self.bin(op, p, q);
                }
                if hi + 1 < self.width(a) {
                    let a = self.extract(hi, 0, a);
                    return self.extract(hi, lo, a);
                }
            }
            Node::Bin(op @ (Add | Sub | Mul), x, y) if lo == 0 => {
                let (x, y) = (self.extract(hi, lo, x), self.extract(hi, lo, y));
                return self.bin(op, x, y);
            }
            // Of a part of a quotient a solver does not see it in time.
            Node::Bin(Mul, x, m) if hi + 1 == self.width(a) => {
                if let Some(m) = self.as_const(m)
                    && let Some(q) = self.quotient(x, m, lo, self.width(a))
                {
                    return self.fit(q, w);
                }
            }
            Node::Bin(Add, x, y) if hi + 1 == self.width(a) => {
                for (x, y) in [(x, y), (y, x)] {
                    if let Some(q) = self.long_quotient(x, y, lo) {
                        return self.fit(q, w);
                    }
                }
            }
            Node::Bin(Shl, x, y) => {
                if let Some(k) = self.as_const(y) {
                    let k = k as u8;
                    if lo >= k {
                        return self.extract(hi - k, lo - k, x);
                    }
                    if lo == 0 {
                        // hi >= k, or all the bits would be known.
                        let x = self.extract(hi, 0, x);
                        let k = self.int(w, k.into());
                        return self.bin(Shl, x, k);
                    }
                }
            }
            // The quotient and the remainder of numbers that were made wider fit into the narrow width.
            Node::Bin(op @ (UDiv | URem | SDiv | SRem), x, y) if lo == 0 => {
                let signed = matches!(op, SDiv | SRem);
                if let (Some(p), Some(q)) = (self.narrow(x, w, signed), self.narrow(y, w, signed)) {
                    return self.bin(op, p, q);
                }
            }
            Node::Ite(c, x, y) => {
                let (x, y) = (self.extract(hi, lo, x), self.extract(hi, lo, y));
                return self.ite(c, x, y);
            }
            Node::Load(_, addr, m) if lo.is_multiple_of(8) && matches!(w, 8 | 16 | 32 | 64) => {
                let at = self.add_const(addr, (lo / 8).into());
                return self.load(w / 8, at, m);
            }
            _ => {}
        }
        self.intern(Node::Extract(hi, lo, a), w)
    }

    /// `v` in `w` bits. It has to be small enough.
    fn fit(&mut self, v: V, w: Width) -> V {
        if self.width(v) > w { self.extract(w - 1, 0, v) } else { self.zext(w, v) }
    }

    /// `x * m >> s`, all in `w` bits, is how compilers divide by a constant. Below 2^n that is `x / d` if
    /// `0 <= m * d - 2^s <= 2^(s - n)`. The quotient has the width of `x` without the zeros that were put above it.
    fn quotient(&mut self, x: V, m: u128, s: u8, w: Width) -> Option<V> {
        let most = !self.zeros(x) & mask(self.width(x));
        if most.checked_mul(m)? > mask(w) {
            return None;
        }
        let d = divisor(m, s, 128 - most.leading_zeros())?;
        let mut x = x;
        if let Node::Zext(y) = self.node(x) {
            x = y;
        }
        // An even divisor may have been taken out before.
        if let Node::Zext(y) = self.node(x)
            && let Node::Extract(hi, k, z) = self.node(y)
            && hi + 1 == self.width(z)
            && let Some(d) = d.checked_mul(1 << k).filter(|d| *d <= mask(self.width(z)))
        {
            let d = self.int(self.width(z), d);
            return Some(self.bin(BinOp::UDiv, z, d));
        }
        let n = self.width(x);
        (d <= mask(n)).then(|| {
            let d = self.int(n, d);
            self.bin(BinOp::UDiv, x, d)
        })
    }

    /// `((x - q) / 2 + q) >> s` with `q = x * m >> n` is the same with a factor of n + 1 bits, `2^n + m`, and a shift
    /// by `n + 1 + s`. `half` is `(x - q) / 2`.
    fn long_quotient(&mut self, half: V, q: V, s: u8) -> Option<V> {
        let Node::Zext(up) = self.node(half) else { return None };
        let Node::Extract(hi, 1, sub) = self.node(up) else { return None };
        let n = self.width(q);
        let Node::Bin(BinOp::Sub, x, y) = self.node(sub) else { return None };
        if y != q || n > 64 || self.width(x) != n || hi + 1 != n {
            return None;
        }
        let Node::Extract(top, low, p) = self.node(q) else { return None };
        let Node::Bin(BinOp::Mul, wide, m) = self.node(p) else { return None };
        let m = self.as_const(m)?;
        if low != n || top + 1 != 2 * n || self.width(p) != 2 * n || m > mask(n) || self.node(wide) != Node::Zext(x) {
            return None;
        }
        let d = divisor((1 << n) + m, n + 1 + s, n.into())?;
        let d = self.int(n, d);
        Some(self.bin(BinOp::UDiv, x, d))
    }

    /// `v` in `w` bits, if it is nothing but that made wider.
    fn narrow(&mut self, v: V, w: Width, signed: bool) -> Option<V> {
        match self.node(v) {
            Node::Zext(x) if self.width(x) < w || (!signed && self.width(x) == w) => Some(self.zext(w, x)),
            Node::Sext(x) if signed && self.width(x) <= w => Some(self.sext(w, x)),
            Node::Const(c) if !signed && c <= mask(w) => Some(self.int(w, c)),
            Node::Const(c) if signed && fits(c, self.width(v), w) => Some(self.int(w, c)),
            _ => None,
        }
    }

    /// `a` above `b`.
    pub fn concat(&mut self, a: V, b: V) -> V {
        let (wa, wb) = (self.width(a), self.width(b));
        self.once(Node::Concat(a, b), wa + wb, |g| g.make_concat(a, b, wa + wb, wb))
    }

    fn make_concat(&mut self, a: V, b: V, w: Width, wb: Width) -> V {
        if self.as_const(a) == Some(0) {
            return self.zext(w, b);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.int(w, x << wb | y);
        }
        // The copies of the sign on top of the number.
        let sign = self.extract(wb - 1, wb - 1, b);
        if self.sext(w - wb, sign) == a {
            return self.sext(w, b);
        }
        // Parts of the same value, one below the other; what was joined to the lower one stays below.
        let (next, rest) = match self.node(b) {
            Node::Concat(p, q) => (p, Some(q)),
            _ => (b, None),
        };
        let joined = match (self.node(a), self.node(next)) {
            (Node::Extract(h, m, x), Node::Extract(n, l, y)) if x == y && m == n + 1 => Some(self.extract(h, l, x)),
            // The low part of a value is cut out in a simpler form than an extract: ask for it.
            (Node::Extract(h, m, x), _) if m == self.width(next) && self.extract(m - 1, 0, x) == next => {
                Some(self.extract(h, 0, x))
            }
            (Node::Load(n, p, m), Node::Load(k, q, o)) if m == o && matches!(n + k, 2 | 4 | 8 | 16) => {
                (self.add_const(q, k.into()) == p).then(|| self.load(n + k, q, m))
            }
            _ => None,
        };
        if let Some(v) = joined {
            return match rest {
                Some(r) => self.concat(v, r),
                None => v,
            };
        }
        match self.node(a) {
            Node::Zext(x) => {
                let v = self.concat(x, b);
                self.zext(w, v)
            }
            Node::Concat(x, y) => {
                let low = self.concat(y, b);
                if self.node(low) == Node::Concat(y, b) {
                    return self.intern(Node::Concat(x, low), w);
                }
                self.concat(x, low)
            }
            _ => self.intern(Node::Concat(a, b), w),
        }
    }

    // ----- memory -----

    fn lie(&self, a: V, n: u8, b: V, k: u8) -> Lie {
        let ((pa, ca), (pb, cb)) = (self.offset(a), self.offset(b));
        if pa == pb {
            let d = (ca as u64).wrapping_sub(cb as u64);
            if d <= 16 && d + u64::from(n) <= u64::from(k) {
                return Lie::Inside(d as u8);
            }
            if d >= u64::from(k) && d.wrapping_neg() >= u64::from(n) {
                return Lie::Apart;
            }
            return Lie::Unknown;
        }
        if self.private_frame && self.is_frame(pa) != self.is_frame(pb) {
            return Lie::Apart;
        }
        Lie::Unknown
    }

    /// Whether this is the `rsp` of the entry.
    pub fn is_frame(&self, base: Option<V>) -> bool {
        base.is_some_and(|b| self.node(b) == Node::Leaf(Leaf::Entry(Loc::Reg(firefly_ir::RSP))))
    }

    /// The memory a load really depends on, or the value that a store left there: its low bit and it.
    fn look(&self, bytes: u8, addr: V, mem: V) -> Result<V, (u8, V)> {
        let mut m = mem;
        for _ in 0..LOOK_BACK {
            match self.node(m) {
                Node::Store(k, before, at, value) => match self.lie(addr, bytes, at, k) {
                    Lie::Apart => m = before,
                    Lie::Inside(d) => return Err((d * 8, value)),
                    Lie::Unknown => break,
                },
                // A callee leaves the frame alone, but what lies below its arguments is its own.
                Node::MemCall(_, before, rsp) if self.private_frame => {
                    let ((base, at), (floor, low)) = (self.offset(addr), self.offset(rsp));
                    if !(self.is_frame(base)
                        && self.is_frame(floor)
                        && at as i64 >= (low as i64).saturating_add(self.home))
                    {
                        break;
                    }
                    m = before;
                }
                _ => break,
            }
        }
        Ok(m)
    }

    pub fn load(&mut self, bytes: u8, addr: V, mem: V) -> V {
        match self.look(bytes, addr, mem) {
            Ok(m) => self.intern(Node::Load(bytes, addr, m), bytes * 8),
            Err((lo, value)) => self.extract(lo + bytes * 8 - 1, lo, value),
        }
    }

    /// Whether the load `v`, done with this memory, gives the same.
    pub fn loads_same(&self, v: V, mem: V) -> bool {
        matches!(self.node(v), Node::Load(n, a, m) if self.look(n, a, mem) == Ok(m))
    }

    pub fn store(&mut self, bytes: u8, mem: V, addr: V, value: V) -> V {
        // What is there already changes nothing.
        if self.load(bytes, addr, mem) == value {
            return mem;
        }
        self.intern(Node::Store(bytes, mem, addr, value), 0)
    }

    // ----- to and from expressions -----

    pub fn read(
        &mut self,
        e: &Expr,
        loc: &mut impl FnMut(&mut Graph, Loc) -> V,
        load: &mut impl FnMut(&mut Graph, u8, V) -> V,
    ) -> V {
        match e {
            Expr::Const(w, c) => self.int(*w, *c),
            Expr::Loc(l) => loc(self, *l),
            Expr::Load(n, a) => {
                let a = self.read(a, loc, load);
                load(self, *n, a)
            }
            Expr::Un(op, a) => {
                let a = self.read(a, loc, load);
                self.un(*op, a)
            }
            Expr::Bin(op, a, b) => {
                let (a, b) = (self.read(a, loc, load), self.read(b, loc, load));
                self.bin(*op, a, b)
            }
            Expr::Cmp(op, a, b) => {
                let (a, b) = (self.read(a, loc, load), self.read(b, loc, load));
                self.cmp(*op, a, b)
            }
            Expr::Ite(c, a, b) => {
                let c = self.read(c, loc, load);
                let (a, b) = (self.read(a, loc, load), self.read(b, loc, load));
                self.ite(c, a, b)
            }
            Expr::Zext(w, a) => {
                let a = self.read(a, loc, load);
                self.zext(*w, a)
            }
            Expr::Sext(w, a) => {
                let a = self.read(a, loc, load);
                self.sext(*w, a)
            }
            Expr::Extract(hi, lo, a) => {
                let a = self.read(a, loc, load);
                self.extract(*hi, *lo, a)
            }
            Expr::Concat(a, b) => {
                let (a, b) = (self.read(a, loc, load), self.read(b, loc, load));
                self.concat(a, b)
            }
        }
    }

    /// The value written out. `leaf` is asked first what stands for a value (`Err` where it has no answer); it
    /// has to know leaves and loads, or the one it does not know is the error.
    pub fn write(&self, v: V, leaf: &mut impl FnMut(&Graph, V) -> Result<Expr, V>) -> Result<Expr, V> {
        let mut missing = v;
        if self.as_const(v).is_none() {
            match leaf(self, v) {
                Ok(e) => return Ok(e),
                Err(x) => missing = x,
            }
        }
        let w = self.width(v);
        let num = |c: u128| Expr::int(w, c);
        Ok(match self.node(v) {
            Node::Const(c) => num(c),
            Node::Un(op, a) => Expr::un(op, self.write(a, leaf)?),
            Node::Bin(op, a, b) => {
                let x = self.write(a, leaf)?;
                match self.as_const(b) {
                    // x + 0xfff...f8 reads better as x - 8.
                    Some(c) if op == BinOp::Add && c > mask(w) >> 1 && w > 1 => {
                        Expr::bin(BinOp::Sub, x, num(c.wrapping_neg()))
                    }
                    _ => Expr::bin(op, x, self.write(b, leaf)?),
                }
            }
            Node::Cmp(op, a, b) => Expr::cmp(op, self.write(a, leaf)?, self.write(b, leaf)?),
            Node::Ite(c, a, b) => Expr::ite(self.write(c, leaf)?, self.write(a, leaf)?, self.write(b, leaf)?),
            // Shifts and masks are kept as parts of values; here they get their usual form again.
            Node::Zext(a) => match self.node(a) {
                Node::Extract(hi, lo, x) if hi == w - 1 && self.width(x) == w => {
                    Expr::bin(BinOp::LShr, self.write(x, leaf)?, num(lo.into()))
                }
                Node::Extract(hi, 0, x) if self.width(x) == w && !matches!(hi, 7 | 15 | 31 | 63) => {
                    Expr::bin(BinOp::And, self.write(x, leaf)?, num(mask(hi + 1)))
                }
                _ => Expr::zext(w, self.write(a, leaf)?),
            },
            Node::Sext(a) => match self.node(a) {
                Node::Extract(hi, lo, x) if hi == w - 1 && self.width(x) == w => {
                    Expr::bin(BinOp::AShr, self.write(x, leaf)?, num(lo.into()))
                }
                _ => Expr::sext(w, self.write(a, leaf)?),
            },
            Node::Extract(hi, lo, a) => Expr::extract(hi, lo, self.write(a, leaf)?),
            Node::Concat(a, b) => Expr::concat(self.write(a, leaf)?, self.write(b, leaf)?),
            Node::Load(..) | Node::Leaf(_) | Node::MemEntry | Node::MemPhi(_) | Node::MemCall(..) | Node::Store(..) => {
                return Err(missing);
            }
        })
    }

    /// Builds the node anew over other children, which simplifies it again. Not for memory.
    pub fn rebuild(&mut self, v: V, c: &[V]) -> V {
        let w = self.width(v);
        match self.node(v) {
            Node::Load(n, ..) => self.load(n, c[0], c[1]),
            Node::Un(op, _) => self.un(op, c[0]),
            Node::Bin(op, ..) => self.bin(op, c[0], c[1]),
            Node::Cmp(op, ..) => self.cmp(op, c[0], c[1]),
            Node::Ite(..) => self.ite(c[0], c[1], c[2]),
            Node::Zext(_) => self.zext(w, c[0]),
            Node::Sext(_) => self.sext(w, c[0]),
            Node::Extract(hi, lo, _) => self.extract(hi, lo, c[0]),
            Node::Concat(..) => self.concat(c[0], c[1]),
            Node::Store(n, ..) => self.store(n, c[0], c[1], c[2]),
            Node::MemCall(b, ..) => self.mem_call(b, c[0], c[1]),
            Node::Const(_) | Node::Leaf(_) | Node::MemEntry | Node::MemPhi(_) => v,
        }
    }

    /// The value where `leaf` gives what leaves and loads are.
    pub fn eval(&self, v: V, leaf: &impl Fn(V) -> u128, memo: &mut HashMap<V, u128>) -> u128 {
        if let Some(x) = memo.get(&v) {
            return *x;
        }
        let w = self.width(v);
        let mut of = |v: V| self.eval(v, leaf, memo);
        let r = match self.node(v) {
            Node::Const(c) => c,
            Node::Un(op, a) => eval::un(op, w, of(a)),
            Node::Bin(op, a, b) => eval::bin(op, w, of(a), of(b)),
            Node::Cmp(op, a, b) => eval::cmp(op, self.width(a), of(a), of(b)).into(),
            Node::Ite(c, a, b) => {
                if of(c) == 1 {
                    of(a)
                } else {
                    of(b)
                }
            }
            Node::Zext(a) => of(a),
            Node::Sext(a) => eval::signed(self.width(a), of(a)) as u128 & mask(w),
            Node::Extract(_, lo, a) => (of(a) >> lo) & mask(w),
            Node::Concat(a, b) => of(a) << self.width(b) | of(b),
            _ => leaf(v) & mask(w),
        };
        memo.insert(v, r);
        r
    }
}

/// The number that `x * m >> s` divides by, for all x of `n` bits.
fn divisor(m: u128, s: u8, n: u32) -> Option<u128> {
    if m == 0 || s >= 127 || u32::from(s) < n {
        return None;
    }
    let one = 1u128 << s;
    let d = one.div_ceil(m);
    let over = m.checked_mul(d)? - one;
    (d >= 2 && over <= 1 << (u32::from(s) - n)).then_some(d)
}

/// The number that undoes a multiplication by an odd one (Newton's method, 128 bits).
pub fn inverse(d: u128) -> u128 {
    let mut x = d;
    for _ in 0..7 {
        x = x.wrapping_mul(2u128.wrapping_sub(d.wrapping_mul(x)));
    }
    x
}

/// Whether a constant of `w` bits is a signed number of `to` bits.
fn fits(c: u128, w: Width, to: Width) -> bool {
    eval::signed(to, c & mask(to)) == eval::signed(w, c)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::Rng;
    use firefly_ir::interp::State;

    /// Reading an expression, shortening it and writing it out again changes no value.
    #[test]
    fn nothing_changes_a_value() {
        let mut r = Rng(11);
        for n in 0..30_000u32 {
            let w = [1, 8, 32, 64, 16, 128][n as usize % 6];
            let e = r.expr(w, 1 + (n % 5) as u8);
            let mut g = Graph::default();
            let mem = g.mem_entry();
            let v = g.read(&e, &mut |g, l| g.leaf(Leaf::Entry(l), l.width()), &mut |g, n, a| g.load(n, a, mem));
            let short = crate::shorten_all(&mut g, v, &mut HashMap::new());
            for v in [v, short] {
                assert_eq!(g.width(v), w);
                let back = write_all(&g, v);
                assert_eq!(back.width(), Ok(w), "{e}");
                for _ in 0..12 {
                    let s = r.state();
                    assert_eq!(s.eval(&e), s.eval(&back), "\n{e}\n{back}");
                }
            }
        }
    }

    fn write_all(g: &Graph, v: V) -> Expr {
        g.write(v, &mut |g, v| match g.node(v) {
            Node::Leaf(Leaf::Entry(l)) => Ok(Expr::Loc(l)),
            Node::Load(n, a, _) => Ok(Expr::load(n, write_all(g, a))),
            _ => Err(v),
        })
        .unwrap()
    }

    /// All numbers of 8 bits made wider and divided by small constants of either sign.
    #[test]
    fn divisions_of_small_numbers() {
        let mut g = Graph::default();
        let x = g.leaf(Leaf::Entry(Loc::Tmp(0, 8)), 8);
        let mut narrow = 0;
        for op in [BinOp::UDiv, BinOp::URem, BinOp::SDiv, BinOp::SRem] {
            for wide in [g.zext(16, x), g.sext(16, x)] {
                for c in (0..300).chain(0xfee0..=0xffff) {
                    let d = g.int(16, c);
                    let v = g.bin(op, wide, d);
                    narrow += usize::from(matches!(g.node(v), Node::Zext(_) | Node::Sext(_)));
                    for n in 0..256u128 {
                        let long = if g.node(wide) == Node::Sext(x) { eval::signed(8, n) as u128 & 0xffff } else { n };
                        let new = g.eval(v, &|_| n, &mut HashMap::new());
                        assert_eq!(new, eval::bin(op, 16, long, c), "{n} {op:?} {c:#x}");
                    }
                }
            }
        }
        assert!(narrow > 900, "{narrow}");
    }

    /// All factors and shifts for numbers of 6 bits, tried on all of them.
    #[test]
    fn divisions_by_multiplication() {
        let mut found = 0;
        for m in 1..512u128 {
            for s in 0..16u8 {
                if let Some(d) = divisor(m, s, 6) {
                    assert!((0..64).all(|x| (x * m) >> s == x / d), "{m} {s} {d}");
                    found += 1;
                }
            }
        }
        assert!(found > 200, "{found}");
        assert_eq!(divisor(u128::MAX, 126, 64), None);
    }

    #[test]
    fn a_value_used_twice_at_every_level() {
        crate::on_deep_stack(used_twice).unwrap();
    }

    fn used_twice() {
        let mut g = Graph::default();
        let mut v = g.leaf(Leaf::Entry(Loc::Reg(0)), 64);
        let y = g.leaf(Leaf::Entry(Loc::Reg(1)), 64);
        for _ in 0..400 {
            let a = g.bin(BinOp::Mul, v, y);
            let b = g.bin(BinOp::UDiv, v, y);
            v = g.bin(BinOp::Xor, a, b);
        }
        assert!(g.cost(v) == u32::MAX);
        let low = g.extract(31, 0, v);
        let not = g.not(low);
        let _ = crate::shorten_all(&mut g, not, &mut HashMap::new());
        assert!(g.nodes.len() < 100_000);
    }

    /// The number of the next round is compared itself, whichever way the test was written.
    #[test]
    fn a_counter_after_its_step() {
        let mut g = Graph::default();
        let i = g.leaf(Leaf::Entry(Loc::Tmp(0, 64)), 64);
        let n = g.leaf(Leaf::Entry(Loc::Reg(6)), 64);
        let next = g.add_const(i, 1);
        let want = g.cmp(CmpOp::Eq, next, n);
        let (d, e) = (g.bin(BinOp::Sub, i, n), g.bin(BinOp::Sub, n, i));
        let (one, minus) = (g.int(64, 1), g.int(64, u64::MAX.into()));
        assert_eq!(g.cmp(CmpOp::Eq, d, minus), want);
        assert_eq!(g.cmp(CmpOp::Eq, e, one), want);
    }

    #[test]
    fn memory() {
        let mut g = Graph::default();
        let m = g.mem_entry();
        let sp = g.leaf(Leaf::Entry(Loc::Reg(4)), 64);
        let p = g.leaf(Leaf::Entry(Loc::Reg(7)), 64);
        let x = g.leaf(Leaf::Entry(Loc::Reg(0)), 64);
        let below = g.add_const(sp, 8u128.wrapping_neg());
        let m1 = g.store(8, m, below, x);
        let one = g.int(32, 1);
        let m2 = g.store(4, m1, p, one);
        // The pointer may point into the frame, unless the frame is private.
        let l = g.load(8, below, m2);
        assert!(matches!(g.node(l), Node::Load(..)));
        g.private_frame = true;
        assert_eq!(g.load(8, below, m2), x);
        let high = g.add_const(below, 4);
        let part = g.extract(63, 32, x);
        assert_eq!(g.load(4, high, m2), part);
        // Half inside, half outside.
        let l = g.load(8, high, m2);
        assert!(matches!(g.node(l), Node::Load(..)));
        assert_eq!(g.store(8, m2, below, x), m2);
    }

    #[test]
    fn inverses() {
        for d in [1u128, 3, 0xdead_beef, u128::MAX, 0x1234_5678_9abc_def1] {
            assert_eq!(d.wrapping_mul(inverse(d)), 1);
        }
        assert_eq!(State::default().get(Loc::Reg(0)), 0);
    }
}
