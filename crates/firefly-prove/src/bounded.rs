//! The check of a part of the inputs, for what no proof is found of. Its result is [`crate::Verdict::Bounded`], and
//! never a certificate.
//!
//! Loops are unrolled: the unrolled function is the function as long as it goes back at most so many times, and
//! stops with a trap of its own afterwards. A pair of runs of which one comes to that trap is left out.

use std::collections::{HashMap, VecDeque};

use firefly_ir::{Block, Function, Term};

/// What is left out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    /// The trap at which an unrolled function has gone back too often. The functions themselves do not have it.
    pub trap: Option<u8>,
    /// Only registers at the entry with at most so many bits are looked at.
    pub bits: Option<u8>,
}

/// A trap that neither function has, and not the one that marks a hole.
pub fn unused_trap(f: [&Function; 2]) -> Option<u8> {
    (0..crate::HOLE).rev().find(|n| f.iter().all(|f| f.blocks.iter().all(|b| b.term != Some(Term::Trap(*n)))))
}

/// The edges that go back: every cycle has at least one of them.
fn back(f: &Function) -> Vec<Vec<bool>> {
    let next: Vec<Vec<usize>> = f.blocks.iter().map(|b| b.term.as_ref().map_or(vec![], Term::targets)).collect();
    let mut out: Vec<Vec<bool>> = next.iter().map(|n| vec![false; n.len()]).collect();
    // 0: not seen, 1: on the way, 2: done.
    let mut state = vec![0u8; next.len()];
    let mut work = vec![(0usize, 0usize)];
    state[0] = 1;
    while let Some((b, k)) = work.pop() {
        let Some(t) = next[b].get(k).copied() else {
            state[b] = 2;
            continue;
        };
        work.push((b, k + 1));
        match state[t] {
            0 => {
                state[t] = 1;
                work.push((t, 0));
            }
            1 => out[b][k] = true,
            _ => {}
        }
    }
    out
}

pub fn has_loop(f: &Function) -> bool {
    back(f).iter().flatten().any(|b| *b)
}

/// The function with every way that goes back at most `times` times, and the block that each new one is a copy of.
/// `None` if there would be more than `limit` blocks.
pub fn unroll(f: &Function, times: u32, trap: u8, limit: usize) -> Option<(Function, Vec<usize>)> {
    let back = back(f);
    let mut ids: HashMap<(usize, u32), usize> = HashMap::from([((0, 0), 0)]);
    let mut origin = vec![0];
    let mut todo = VecDeque::from([(0usize, 0u32)]);
    let mut out = Function { blocks: vec![], ..f.clone() };
    // The end of all ways that are too long gets its number when all others have theirs.
    let end = usize::MAX;
    while let Some((b, depth)) = todo.pop_front() {
        let block = &f.blocks[b];
        let mut to = vec![];
        for (k, t) in block.term.as_ref()?.targets().into_iter().enumerate() {
            let depth = depth + u32::from(back[b][k]);
            if depth > times {
                to.push(end);
                continue;
            }
            let new = origin.len();
            let id = *ids.entry((t, depth)).or_insert(new);
            if id == new {
                origin.push(t);
                todo.push_back((t, depth));
            }
            to.push(id);
        }
        if origin.len() > limit {
            return None;
        }
        out.blocks.push(Block { term: Some(retarget(block.term.as_ref()?, &to)), ..block.clone() });
    }
    let last = out.blocks.len();
    let mut cut = false;
    for b in &mut out.blocks {
        let term = b.term.as_ref()?;
        let to: Vec<usize> = term.targets().into_iter().map(|t| if t == end { last } else { t }).collect();
        cut |= to.contains(&last);
        b.term = Some(retarget(term, &to));
    }
    if cut {
        out.blocks.push(Block { addr: None, stmts: vec![], term: Some(Term::Trap(trap)) });
        origin.push(0);
    }
    Some((out, origin))
}

/// The same end of a block with other targets, in the order of [`Term::targets`].
fn retarget(t: &Term, to: &[usize]) -> Term {
    match t {
        Term::Goto(_) => Term::Goto(to[0]),
        Term::Call(e, _) => Term::Call(e.clone(), to[0]),
        Term::If(c, ..) => Term::If(c.clone(), to[0], to[1]),
        Term::Switch(e, cases, _) => {
            let cases = cases.iter().zip(to).map(|(c, t)| (c.0, *t)).collect();
            Term::Switch(e.clone(), cases, to[to.len() - 1])
        }
        Term::Ret(_) | Term::Trap(_) => t.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use firefly_ir::text::parse;

    const LOOP: &str = "fn f @ 0x0 sysv {\nbb0:\n  rax = 0\n  goto bb1\nbb1:\n  if rax <u rdi goto bb2 else bb3\n\
        bb2:\n  rax = rax + 1\n  goto bb1\nbb3:\n  t0:64 = mem64[rsp]\n  rsp = rsp + 8\n  ret t0:64\n}\n";

    #[test]
    fn unrolled_functions_have_no_loop() {
        let f = parse(LOOP).unwrap();
        assert!(has_loop(&f));
        for n in 0..6 {
            let (g, origin) = unroll(&f, n, 254, 100).unwrap();
            g.check().unwrap();
            assert!(!has_loop(&g));
            assert_eq!(g.blocks.len(), origin.len());
            // bb0, then bb1, bb2 and bb3 each time, and the end.
            assert_eq!(g.blocks.len(), 2 + 3 * (n as usize + 1));
        }
        assert!(unroll(&f, 1000, 254, 100).is_none());
        assert_eq!(unused_trap([&f, &f]), Some(254));
    }
}
