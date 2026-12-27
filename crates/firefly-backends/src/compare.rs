//! Where two graphs of one function differ.
//!
//! They are compared by instruction, not by block: where a block ends is a matter of taste (some tools end one at
//! every call), which instructions there are and what follows each is not.

use std::collections::{BTreeMap, BTreeSet};

use firefly_lift::{Cfg, CfgBlock, Edge, Found, Image};
use serde::{Deserialize, Serialize};

use crate::{Function, Graph};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    /// Only Firefly has the instruction.
    OnlyOurs,
    /// Only the tool has it.
    OnlyTheirs,
    /// Both have it, with other bytes.
    Bytes,
    /// It goes on elsewhere.
    Next,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Difference {
    pub kind: Kind,
    pub addr: u64,
    pub ours: String,
    pub theirs: String,
}

struct Insn<'a> {
    bytes: &'a str,
    text: &'a str,
    next: BTreeSet<Edge>,
}

fn flat(blocks: &[CfgBlock]) -> BTreeMap<u64, Insn<'_>> {
    let mut out = BTreeMap::new();
    for b in blocks {
        for (n, l) in b.lines.iter().enumerate() {
            let next = match b.lines.get(n + 1) {
                Some(l) => BTreeSet::from([Edge::Block(l.addr)]),
                None => b.next.iter().copied().collect(),
            };
            out.entry(l.addr).or_insert(Insn { bytes: &l.bytes, text: &l.text, next });
        }
    }
    out
}

/// Jumps out of the function are tail calls, blocks are in order, and an empty block is none.
pub(crate) fn normalise(blocks: &mut Vec<CfgBlock>, img: &Image) {
    blocks.retain(|b| !b.lines.is_empty());
    blocks.sort_by_key(|b| b.addr);
    blocks.dedup_by_key(|b| b.addr);
    let there: BTreeSet<u64> = blocks.iter().flat_map(|b| b.lines.iter().map(|l| l.addr)).collect();
    for b in blocks {
        for e in &mut b.next {
            if let Edge::Block(a) = *e
                && !there.contains(&a)
            {
                // Some tools name the place that a jump reads its target from, or a number of theirs for an import.
                let code = img.segments.iter().any(|s| s.exec && s.contains(a));
                *e = if code { Edge::Tail(a) } else { Edge::Computed };
            }
        }
        b.next.sort_unstable();
        b.next.dedup();
    }
}

fn names(next: &BTreeSet<Edge>) -> String {
    if next.is_empty() {
        return "nothing".into();
    }
    next.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ")
}

/// What another tool sees differently, by address. Empty means that both have the same instructions in the same order
/// on every path. If ours has holes ([`Cfg::holes`]), it is a part of the graph, and what is only theirs may be right.
pub fn differences(ours: &Cfg, theirs: &Graph) -> Vec<Difference> {
    let (a, b) = (flat(&ours.blocks), flat(&theirs.blocks));
    let mut out = Vec::new();
    for (addr, x) in &a {
        let mut push = |kind, ours, theirs| out.push(Difference { kind, addr: *addr, ours, theirs });
        let Some(y) = b.get(addr) else {
            push(Kind::OnlyOurs, x.text.to_string(), String::new());
            continue;
        };
        if x.bytes != y.bytes {
            push(Kind::Bytes, format!("{} ({})", x.text, x.bytes), format!("{} ({})", y.text, y.bytes));
        } else if x.next != y.next {
            // A tool that says nothing about a computed jump does not contradict.
            let open = |e: &Edge| matches!(e, Edge::Computed | Edge::Unknown);
            if y.next.is_empty() && x.next.iter().all(open) {
                continue;
            }
            push(Kind::Next, names(&x.next), names(&y.next));
        }
    }
    for (addr, y) in b.iter().filter(|(addr, _)| !a.contains_key(addr)) {
        let theirs = y.text.to_string();
        out.push(Difference { kind: Kind::OnlyTheirs, addr: *addr, ours: String::new(), theirs });
    }
    out.sort_by_key(|d| (d.addr, d.kind));
    out
}

/// Functions that only one side has: ours, then theirs.
pub fn missing(ours: &[Found], theirs: &[Function]) -> (Vec<u64>, Vec<u64>) {
    let a: BTreeSet<u64> = ours.iter().map(|f| f.addr).collect();
    let b: BTreeSet<u64> = theirs.iter().map(|f| f.addr).collect();
    (a.difference(&b).copied().collect(), b.difference(&a).copied().collect())
}
