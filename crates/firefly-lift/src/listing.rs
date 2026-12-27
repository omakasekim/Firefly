//! The control flow graph of a function with its instructions, for reading. It is there also where the function
//! cannot be lifted.

use std::collections::{BTreeMap, BTreeSet};

use iced_x86::Instruction;
use serde::Serialize;

use crate::explore::{Explorer, Key, Mode, Node, Out};
use crate::{CallSite, Hole, Image, Limits, Refusal, Table, name_of, nodes, print};

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Line {
    pub addr: u64,
    /// In hexadecimal.
    pub bytes: String,
    pub text: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Edge {
    /// To another block.
    Block(u64),
    /// To another function.
    Tail(u64),
    /// Out of the function, to an address that is computed.
    Computed,
    /// To a place that is not modelled.
    Unknown,
}

impl std::fmt::Display for Edge {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Edge::Block(a) => write!(f, "{a:#x}"),
            Edge::Tail(a) => write!(f, "tail call {a:#x}"),
            Edge::Computed => f.write_str("computed"),
            Edge::Unknown => f.write_str("unknown"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CfgBlock {
    pub addr: u64,
    pub lines: Vec<Line>,
    pub next: Vec<Edge>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Cfg {
    pub addr: u64,
    pub name: String,
    pub blocks: Vec<CfgBlock>,
    pub calls: Vec<CallSite>,
    pub tables: Vec<Table>,
    /// What stands in the way of lifting it. If there is anything, the graph is a part of the real one: what is only
    /// reached through a hole is missing, and also ways elsewhere that are open only after it, such as those of the
    /// second round of a loop.
    pub holes: Vec<Hole>,
}

/// The successors of the last instruction of a node. Parts of one instruction are looked through.
fn ends(nodes: &BTreeMap<Key, Node>, from: Key, seen: &mut BTreeSet<Key>, out: &mut BTreeSet<Edge>) {
    if !seen.insert(from) {
        return;
    }
    let Some(n) = nodes.get(&from) else { return };
    let mut to = |k: &Key| match k {
        Key::At(a, 0) => {
            out.insert(Edge::Block(*a));
        }
        Key::At(_, _) => match nodes.get(k).and_then(|n| n.insns.first()) {
            Some(i) => {
                out.insert(Edge::Block(i.ip()));
            }
            None => ends(nodes, *k, seen, out),
        },
        Key::Tail(a) => {
            out.insert(Edge::Tail(*a));
        }
        Key::Hole(_) => {
            out.insert(Edge::Unknown);
        }
        Key::Gone => {}
    };
    match &n.out {
        Out::Goto(a) | Out::Call(_, a) => to(a),
        Out::If(_, a, b) => {
            to(a);
            to(b);
        }
        Out::Switch(_, cases) => cases.iter().for_each(|c| to(&c.1)),
        Out::Tail(_) => {
            out.insert(Edge::Computed);
        }
        Out::Hole => {
            out.insert(Edge::Unknown);
        }
        Out::Ret(_) | Out::Trap(_) => {}
    }
}

fn line(img: &Image, i: &Instruction) -> Line {
    let mut b = vec![0; i.len()];
    let bytes = match img.read(i.ip(), &mut b) {
        Some(()) => b.iter().map(|b| format!("{b:02x}")).collect(),
        None => String::new(),
    };
    Line { addr: i.ip(), bytes, text: print(i) }
}

/// The control flow graph of the function at an address.
pub fn cfg(img: &Image, addr: u64, limits: &Limits) -> Result<Cfg, Refusal> {
    let mut x = Explorer::new(img, addr, limits, Mode::View, false);
    x.run()?;
    if x.needs_af {
        x = Explorer::new(img, addr, limits, Mode::View, true);
        x.run()?;
    }
    let nodes = nodes(&mut x, addr)?;
    let mut insns: BTreeMap<u64, Instruction> = BTreeMap::new();
    let mut next: BTreeMap<u64, BTreeSet<Edge>> = BTreeMap::new();
    for (k, n) in &nodes {
        for w in n.insns.windows(2) {
            next.entry(w[0].ip()).or_default().insert(Edge::Block(w[1].ip()));
        }
        insns.extend(n.insns.iter().map(|i| (i.ip(), *i)));
        let last = match (n.insns.last(), k) {
            (Some(i), _) => i.ip(),
            // Only parts of an instruction that another node has begun.
            (None, Key::At(a, _)) => *a,
            _ => continue,
        };
        ends(&nodes, *k, &mut BTreeSet::new(), next.entry(last).or_default());
        if let (Key::At(a, 1..), Some(i)) = (k, n.insns.first()) {
            next.entry(*a).or_default().insert(Edge::Block(i.ip()));
        }
    }
    let mut before: BTreeMap<u64, usize> = BTreeMap::new();
    for e in next.values().flatten() {
        if let Edge::Block(a) = e {
            *before.entry(*a).or_default() += 1;
        }
    }
    // A block begins at the entry, where several paths meet, and behind a fork.
    let mut heads = BTreeSet::from([addr]);
    for (a, to) in &next {
        for e in to {
            if let Edge::Block(b) = e {
                let through = insns.get(a).is_some_and(|i| i.next_ip() == *b);
                if to.len() > 1 || before.get(b) != Some(&1) || !through {
                    heads.insert(*b);
                }
            }
        }
    }
    let mut blocks = Vec::new();
    for h in &heads {
        let mut b = CfgBlock { addr: *h, lines: vec![], next: vec![] };
        let mut at = *h;
        while let Some(i) = insns.get(&at) {
            b.lines.push(line(img, i));
            let to = next.get(&at);
            match to.map(|t| t.iter().collect::<Vec<_>>()).as_deref() {
                Some([Edge::Block(a)]) if !heads.contains(a) => at = *a,
                Some(t) => {
                    b.next = t.iter().map(|e| **e).collect();
                    break;
                }
                None => break,
            }
        }
        blocks.push(b);
    }
    let tables = x.used.tables.iter().map(|(a, t)| Table { addr: *a, targets: t.clone() }).collect();
    let calls = crate::calls(img, &x);
    Ok(Cfg {
        addr,
        name: name_of(img, addr),
        blocks,
        calls,
        tables,
        holes: std::mem::take(&mut x.holes).into_values().collect(),
    })
}
