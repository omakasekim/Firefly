//! How many bits of a value matter. A compiler keeps a number of 32 bits in a register of 64, and the upper half is 0
//! or nobody looks at it. Where such values join, they join in a temporary of their own width.

use std::collections::HashMap;

use firefly_ir::{Abi, BinOp, UnOp, Width};

use crate::Options;
use crate::emit::{call_reads, return_reads};
use crate::graph::{Graph, Leaf, Node, V};
use crate::ssa::{Effect, End, Ssa, Var};

/// Joins (the block, and the variable whose values meet there) that get along with fewer bits than the variable has.
pub type Widths = HashMap<(usize, usize), Width>;

/// The narrowest type of C that has so many bits.
pub fn class(bits: Width) -> Width {
    [1, 8, 16, 32, 64].into_iter().find(|c| bits <= *c).unwrap_or(128)
}

/// How many of its lowest bits each value is asked for, if so many of the roots are looked at: `(value, bits)`. `args`
/// gives the values that meet in a join. What is not in the result plays no part.
pub fn demand(g: &Graph, mut roots: Vec<(V, Width)>, args: &dyn Fn(V) -> Vec<V>) -> HashMap<V, Width> {
    let mut of: HashMap<V, Width> = HashMap::new();
    while let Some((v, n)) = roots.pop() {
        let w = g.width(v);
        let n = n.min(w);
        let old = of.entry(v).or_insert(0);
        if n <= *old {
            continue;
        }
        *old = n;
        let mut need = |v: V, n: Width| roots.push((v, n));
        match g.node(v) {
            Node::Leaf(Leaf::Phi(..)) => args(v).into_iter().for_each(|a| need(a, n)),
            Node::Un(UnOp::Not | UnOp::Neg, a) | Node::Zext(a) | Node::Sext(a) => need(a, n),
            Node::Bin(op, a, b) => {
                let by = |x: V| g.as_const(x).map(|k| k.min(w.into()) as Width);
                let masked = |x: V| g.as_const(x).map_or(n, |c| n.min(length(c)));
                let (p, q) = match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Or | BinOp::Xor => (n, n),
                    BinOp::And => (masked(b), masked(a)),
                    BinOp::Shl => (n - by(b).unwrap_or(0).min(n), w),
                    BinOp::LShr | BinOp::AShr => (by(b).map_or(w, |k| n.saturating_add(k)), w),
                    BinOp::UDiv | BinOp::URem | BinOp::SDiv | BinOp::SRem => (w, w),
                };
                need(a, p);
                need(b, q);
            }
            Node::Ite(c, a, b) => {
                need(c, 1);
                need(a, n);
                need(b, n);
            }
            Node::Extract(_, lo, a) => need(a, lo + n),
            Node::Concat(a, b) => {
                need(b, n);
                need(a, n - n.min(g.width(b)));
            }
            _ => g.children(v).for_each(|c| need(c, g.width(c))),
        }
    }
    of
}

/// The number of bits up to the highest one that is set.
fn length(c: u128) -> Width {
    (128 - c.leading_zeros()) as Width
}

/// For the joins and what they are made of: how many bits a value can have, and whether anything but numbers that
/// stand in the code comes to it. Both begin with the least and only grow.
fn known(g: &Graph, joins: &[V], args: &dyn Fn(V) -> Vec<V>) -> HashMap<V, (Width, bool)> {
    let inputs = |v: V| match g.node(v) {
        Node::Leaf(Leaf::Phi(..)) => args(v),
        Node::Ite(_, a, b) | Node::Bin(BinOp::And | BinOp::Or | BinOp::Xor, a, b) => vec![a, b],
        Node::Zext(a) | Node::Bin(BinOp::LShr, a, _) => vec![a],
        _ => vec![],
    };
    let mut known: HashMap<V, (Width, bool)> = HashMap::new();
    let mut users: HashMap<V, Vec<V>> = HashMap::new();
    let mut work = joins.to_vec();
    while let Some(v) = work.pop() {
        if known.insert(v, (0, false)).is_none() {
            for i in inputs(v) {
                users.entry(i).or_default().push(v);
                work.push(i);
            }
        }
    }
    let mut work: Vec<V> = known.keys().copied().collect();
    while let Some(v) = work.pop() {
        let most = |all: Vec<V>| all.iter().map(|i| known[i].0).max().unwrap_or(0);
        let any = |all: Vec<V>| all.iter().any(|i| known[i].1);
        let (bits, computed) = match g.node(v) {
            Node::Leaf(Leaf::Phi(..)) | Node::Ite(..) => (most(inputs(v)), any(inputs(v))),
            Node::Bin(BinOp::And, a, b) => (known[&a].0.min(known[&b].0), true),
            Node::Bin(BinOp::Or | BinOp::Xor | BinOp::LShr, ..) | Node::Zext(_) => (most(inputs(v)), true),
            Node::Const(_) => (128, false),
            _ => (128, true),
        };
        let new = (bits.min(length(g.can_be(v))), computed);
        if new != known[&v] {
            known.insert(v, new);
            work.extend(users.get(&v).into_iter().flatten());
        }
    }
    known
}

/// The joins that can do with fewer bits.
pub fn widths(g: &Graph, ssa: &Ssa, abi: Abi, options: &Options) -> Widths {
    let preds = ssa.preds();
    let args = |v: V| -> Vec<V> {
        let Node::Leaf(Leaf::Phi(b, var)) = g.node(v) else { return vec![] };
        let from = preds[b as usize].iter().filter_map(|p| ssa.blocks[*p].as_ref());
        from.map(|p| p.after[var as usize]).collect()
    };
    let mut roots = Vec::new();
    for b in ssa.blocks.iter().flatten() {
        for e in &b.effects {
            if let Effect::Store { addr, value, .. } = e {
                roots.extend([*addr, *value]);
            }
        }
        let mut reads = |l: Vec<firefly_ir::Loc>| roots.extend(l.iter().map(|l| b.out[ssa.index[&Var::Loc(*l)]]));
        match &b.end {
            End::Call(..) => reads(call_reads(abi)),
            End::Ret(_) => reads(return_reads(abi, options)),
            _ => {}
        }
        if let End::If(v, ..) | End::Switch(v, ..) | End::Call(v, _) | End::Ret(v) = b.end {
            roots.push(v);
        }
    }
    let asked = demand(g, roots.into_iter().map(|v| (v, g.width(v))).collect(), &args);
    let joins: Vec<V> = asked.keys().copied().filter(|v| matches!(g.node(*v), Node::Leaf(Leaf::Phi(..)))).collect();

    let known = known(g, &joins, &args);
    let mut out = Widths::new();
    for v in joins {
        let Node::Leaf(Leaf::Phi(b, var)) = g.node(v) else { continue };
        // A few small numbers do not make a small type: `int` it was, most likely.
        let (bits, computed) = known[&v];
        let kept = class(if computed { bits } else { bits.max(32) });
        let n = kept.min(class(asked[&v].max(8)));
        if n < g.width(v) {
            out.insert((b as usize, var as usize), n);
        }
    }
    out
}
