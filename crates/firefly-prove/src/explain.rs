//! A proof in words, for whoever wants to know why the two functions do the same. Nothing rests on this text.

use std::collections::BTreeSet;
use std::fmt;

use crate::proof::{Cover, Item, Memory, Proof, Relation, Side, Value};

/// A copy of a block. A certificate may come from anywhere, so the number may be wrong.
fn node(c: &Cover, n: usize) -> String {
    let Some(x) = c.nodes.get(n) else { return format!("node {n} (there is none)") };
    let same = |m: &usize| c.nodes[*m].block == x.block;
    let all = (0..c.nodes.len()).filter(same).count();
    match all {
        1 => format!("bb{}", x.block),
        _ => format!("bb{} (copy {} of {all})", x.block, (0..=n).filter(same).count()),
    }
}

fn list<X: fmt::Display>(xs: &[X]) -> String {
    xs.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ")
}

fn relation(f: &mut fmt::Formatter, r: &Relation) -> fmt::Result {
    let (mut same, mut any, mut defined): (Vec<Item>, Vec<Value>, Vec<String>) = Default::default();
    for d in &r.defs {
        match &d.is {
            Some(Value::Item(Side::Original, i)) if d.side == Side::Candidate && *i == d.item => same.push(d.item),
            Some(v) => defined.push(format!("{} = {v}", Value::Item(d.side, d.item))),
            None => any.push(Value::Item(d.side, d.item)),
        }
    }
    if !same.is_empty() {
        writeln!(f, "  the same on both sides: {}", list(&same))?;
    }
    for d in defined {
        writeln!(f, "  {d}")?;
    }
    for x in &r.facts {
        writeln!(f, "  {x}")?;
    }
    // That the original's own values may be anything goes without saying.
    any.retain(|v| matches!(v, Value::Item(Side::Candidate, _)));
    if !any.is_empty() {
        writeln!(f, "  of these nothing is known: {}", list(&any))?;
    }
    if !r.far.is_empty() {
        writeln!(f, "  addresses outside of the frame: {}", list(&r.far))?;
    }
    Ok(())
}

/// How the two functions go together: where they meet, and what holds there each time. What belongs to the candidate has
/// a prime, and `sp` is the stack pointer at the entry.
impl fmt::Display for Proof {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let both = |at: [usize; 2]| {
            format!(
                "{} of the original and {} of the candidate",
                node(&self.covers[0], at[0]),
                node(&self.covers[1], at[1])
            )
        };
        writeln!(
            f,
            "{}",
            match self.memory {
                Memory::Split => "Each byte of the frame is a variable of its own, and all other memory is one.",
                Memory::Private => "The frame is a part of memory that no address from elsewhere leads to.",
                Memory::Flat => "Nothing is taken for granted about the frame: any address may lead there.",
            }
        )?;
        if self.cuts.len() < 2 && self.calls.is_empty() {
            writeln!(f, "Both run from the entry to the end without a loop or a call, so one comparison is enough.")?;
        }
        for c in self.cuts.iter().skip(1) {
            writeln!(f, "Both are at the same time at {}. Then:", both(c.at))?;
            relation(f, &c.relation)?;
            if let Some(on) = c.on {
                writeln!(f, "  from here on they are counted as {}", both(on))?;
            }
        }
        for c in &self.calls {
            write!(f, "One call is made by {}", both(c.at))?;
            match c.args {
                Some(0) => write!(f, "; it takes nothing from the stack")?,
                Some(n) => write!(f, "; it takes at most {n} bytes from the stack")?,
                None => {}
            }
            writeln!(f, "{}.", if c.kept { "; it leaves its arguments on the stack as they were" } else { "" })?;
        }
        for (a, b) in &self.havoc {
            let of = |s: usize, x: (usize, usize)| format!("statement {} of {}", x.1, node(&self.covers[s], x.0));
            writeln!(f, "One undefined value: {} and {}.", of(0, *a), of(1, *b))?;
        }
        let tables: BTreeSet<String> =
            self.constants.iter().map(|c| format!("{:#x} ({} bytes)", c.addr, c.bytes.len())).collect();
        if !tables.is_empty() {
            writeln!(f, "Constant memory: {}.", list(&tables.into_iter().collect::<Vec<_>>()))?;
        }
        Ok(())
    }
}
