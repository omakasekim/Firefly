//! Runs two functions with nothing but the interpreter and says whether somebody outside can tell them apart. It
//! shares no code with the gate.

use std::collections::BTreeMap;

use firefly_ir::interp::{End, State, World, mix, run};
use firefly_ir::{Function, Loc};

use super::random::Rng;

const SP: u64 = 0x7fff_0000_1000;
/// Where pointers point to: far from the stack.
const DATA: u64 = 0x5000_0000;

#[derive(Default)]
struct Outside {
    /// What each callee was given.
    calls: Vec<Vec<u128>>,
}

fn outer(s: &State) -> BTreeMap<u64, u8> {
    // Only what differs from the memory at the entry counts.
    let plain = State { fill: s.fill, ..State::default() };
    let stack = SP - (1 << 20)..SP + 8;
    s.mem.iter().map(|(a, b)| (*a, *b)).filter(|(a, b)| !stack.contains(a) && plain.byte(*a) != *b).collect()
}

fn digest(v: &[u128], m: &BTreeMap<u64, u8>) -> u64 {
    let h = v.iter().fold(1, |h, x| mix(h ^ mix(*x as u64) ^ (*x >> 64) as u64));
    m.iter().fold(h, |h, (a, b)| mix(h ^ mix(*a) ^ u64::from(*b)))
}

impl World for Outside {
    fn havoc(&mut self, _: Loc) -> u128 {
        0
    }

    fn call(&mut self, target: u64, s: &mut State) -> bool {
        let mut given = vec![u128::from(target)];
        given.extend([7, 6, 2, 1, 8, 9, 0, 10].map(|r| s.get(Loc::Reg(r))));
        given.extend((0..8).map(|r| s.get(Loc::Xmm(r))));
        let rsp = s.get(Loc::Reg(4)) as u64;
        given.push(s.load(rsp, 8));
        let h = digest(&given, &outer(s));
        given.push(h.into());
        self.calls.push(given);
        // The callee changes everything that it may.
        let n = self.calls.len() as u64;
        for r in [0, 1, 2, 6, 7, 8, 9, 10, 11] {
            let l = Loc::Reg(r);
            let old = s.get(l) as u64;
            s.set(l, if matches!(r, 0 | 2) { mix(h ^ u64::from(r)) & 0xff } else { mix(old ^ n) }.into());
        }
        for r in 0..16 {
            let l = Loc::Xmm(r);
            let old = s.get(l) as u64;
            s.set(l, if r < 2 { mix(h ^ 77) } else { mix(old ^ n) }.into());
        }
        for f in firefly_ir::Flag::ALL {
            let old = s.get(Loc::Flag(f)) as u64;
            s.set(Loc::Flag(f), (mix(old ^ n) & 1).into());
        }
        s.store(DATA + (h & 0x1f8), 8, mix(h).into());
        for k in 1..=64 {
            let a = rsp - 8 * k;
            s.store(a, 8, mix(a ^ n).into());
        }
        self.calls.len() < 60
    }
}

type Seen = (End, Vec<Vec<u128>>, Vec<u128>, BTreeMap<u64, u8>);

fn see(f: &Function, start: &State, results: &[Loc]) -> Option<Seen> {
    let mut s = start.clone();
    let mut w = Outside::default();
    let end = run(f, &mut s, &mut w, 3000);
    let regs: Vec<u128> = match end {
        // rax, rsp, what a callee preserves, and the results.
        End::Ret(_) => [0, 4, 3, 5, 12, 13, 14, 15].map(Loc::Reg).iter().chain(results).map(|l| s.get(*l)).collect(),
        End::Trap(_) => vec![],
        _ => return None,
    };
    let mem = outer(&s);
    Some((end, w.calls, regs, mem))
}

/// A difference that one of `n` inputs shows. `fixed` registers always have the given values.
pub fn difference(
    a: &Function,
    b: &Function,
    fixed: &[(Loc, u128)],
    results: &[Loc],
    r: &mut Rng,
    n: usize,
) -> Option<String> {
    for _ in 0..n {
        let mut s = State { fill: r.next(), ..State::default() };
        for l in (0..16).map(Loc::Reg).chain((0..16).map(Loc::Xmm)) {
            let v = match r.below(8) {
                0 | 1 => r.below(6) as u128,
                2 => r.number(l.width()),
                3 => u128::from(r.next()),
                4 => r.below(300) as u128,
                _ => u128::from(DATA + 8 * r.below(40) as u64),
            };
            s.set(l, v);
        }
        s.set(Loc::Reg(4), SP.into());
        for f in firefly_ir::Flag::ALL {
            s.set(Loc::Flag(f), r.below(2) as u128);
        }
        // Small numbers in memory, so that loops over it end.
        for k in 0..64 {
            let v = if r.below(3) == 0 { 0 } else { r.next() };
            s.store(DATA + 8 * k, 8, v.into());
        }
        fixed.iter().for_each(|(l, v)| s.set(*l, *v));
        // A side that does not end in time is no witness.
        if let (Some(x), Some(y)) = (see(a, &s, results), see(b, &s, results))
            && x != y
        {
            return Some(format!("{:x?}\n{:x?}\n{:x?}", s.locs, (&x.0, &x.1, &x.2), (&y.0, &y.1, &y.2)));
        }
    }
    None
}
