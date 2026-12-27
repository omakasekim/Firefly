//! Runs a lifted function in the interpreter, for one input. The processor never sees a byte of the sample.

use std::collections::BTreeMap;
use std::time::{Duration, Instant};

use firefly_ir::interp::{End, State, World, run};
use firefly_ir::{Function, Loc, REGS, RSP};
use firefly_lift::Image;
use serde::Serialize;

const TIME: Duration = Duration::from_secs(10);
/// Entries of each list in the result.
const SHOWN: usize = 256;
/// Bytes of the image that are put into memory.
const LOADED: u64 = 1 << 20;
const STACK: u64 = 0x7fff_ffff_0008;
/// The return address that a function finds on its stack.
const BACK: u64 = 0xffff_ffff_ffff_0000;

#[derive(Clone, Debug, Default)]
pub struct Input {
    pub registers: BTreeMap<String, u128>,
    pub memory: Vec<(u64, Vec<u8>)>,
    /// What the calls return, in order. Later ones return 0.
    pub returns: Vec<u64>,
    /// Blocks.
    pub steps: usize,
}

#[derive(Debug, Serialize)]
pub struct Outcome {
    pub ended: String,
    pub blocks_run: usize,
    /// Registers that are not as they were at the beginning.
    pub registers: BTreeMap<String, String>,
    /// Bytes that were changed, in runs: address -> hexadecimal digits.
    pub memory: BTreeMap<String, String>,
    pub calls: Vec<Call>,
    /// The first blocks, by address.
    pub path: Vec<String>,
    pub notes: Vec<String>,
}

#[derive(Debug, Serialize)]
pub struct Call {
    pub target: String,
    pub arguments: Vec<String>,
    pub returned: String,
}

struct Watch<'a> {
    f: &'a Function,
    start: Instant,
    late: bool,
    count: usize,
    path: Vec<String>,
    calls: Vec<Call>,
    more_calls: usize,
    returns: std::slice::Iter<'a, u64>,
    unknown: usize,
}

impl World for Watch<'_> {
    fn block(&mut self, block: usize, _: &State) -> bool {
        self.count += 1;
        if self.path.len() < SHOWN {
            self.path.push(match self.f.blocks[block].addr {
                None => format!("bb{block}"),
                Some(a) => format!("bb{block} ({a:#x})"),
            });
        }
        self.late = self.start.elapsed() > TIME;
        !self.late
    }

    fn havoc(&mut self, _: Loc) -> u128 {
        self.unknown += 1;
        0
    }

    fn call(&mut self, target: u64, s: &mut State) -> bool {
        let value = self.returns.next().copied().unwrap_or(0);
        if self.calls.len() < SHOWN {
            let args = self.f.abi.args().iter().map(|r| format!("{:#x}", s.get(Loc::Reg(*r)))).collect();
            self.calls.push(Call { target: format!("{target:#x}"), arguments: args, returned: format!("{value:#x}") });
        } else {
            self.more_calls += 1;
        }
        s.set(Loc::Reg(0), value.into());
        true
    }
}

fn location(name: &str) -> Option<Loc> {
    if let Some(r) = REGS.iter().position(|r| *r == name) {
        return Some(Loc::Reg(r as u8));
    }
    let n: u8 = name.strip_prefix("xmm")?.parse().ok()?;
    (n < 16).then_some(Loc::Xmm(n))
}

pub fn emulate(f: &Function, image: Option<&Image>, input: &Input) -> Result<Outcome, String> {
    f.check().map_err(|e| format!("not a well-formed function: {e}"))?;
    let mut s = State::default();
    let mut notes = vec!["memory that nobody set holds arbitrary bytes, the same in every run".to_string()];
    if let Some(image) = image {
        let mut left = LOADED;
        for x in image.segments.iter().filter(|x| x.read && !x.exec) {
            let mut n = x.size.min(left);
            // Piece by piece: a byte that is not in the file must not take the others along.
            let mut at = x.addr;
            while n > 0 {
                let mut buf = [0u8; 256];
                let k = n.min(256);
                if image.read(at, &mut buf[..k as usize]).is_some() {
                    (at..).zip(&buf[..k as usize]).for_each(|(a, b)| s.store(a, 1, (*b).into()));
                }
                at = at.wrapping_add(k);
                n -= k;
                left -= k;
            }
            if left == 0 {
                notes.push(format!("only the first {} KiB of the data of the file are in memory", LOADED >> 10));
                break;
            }
        }
    }
    s.set(Loc::Reg(RSP), STACK.into());
    for (name, v) in &input.registers {
        let l = location(name).ok_or_else(|| format!("no register `{}`", crate::text::short(name, 40)))?;
        if l != Loc::Reg(RSP) && l.width() < 128 && *v > u64::MAX.into() {
            return Err(format!("the value of {name} has more than 64 bits"));
        }
        s.set(l, *v & firefly_ir::mask(l.width()));
    }
    let sp = s.get(Loc::Reg(RSP)) as u64;
    s.store(sp, 8, BACK.into());
    for (a, bytes) in &input.memory {
        for (k, b) in bytes.iter().enumerate() {
            s.store(a.wrapping_add(k as u64), 1, (*b).into());
        }
    }
    let first = s.clone();
    let mut w = Watch {
        f,
        start: Instant::now(),
        late: false,
        count: 0,
        path: vec![],
        calls: vec![],
        more_calls: 0,
        returns: input.returns.iter(),
        unknown: 0,
    };
    let end = run(f, &mut s, &mut w, input.steps);
    let ended = match end {
        End::Ret(BACK) => "returned".into(),
        End::Ret(a) => format!("returned to {a:#x}, which is not where it was called from"),
        End::Trap(n) => format!("trap {n}"),
        End::Stopped => format!("stopped after {} s", TIME.as_secs()),
        End::Steps => format!("stopped after {} blocks", input.steps),
    };
    let registers = (0..16u8)
        .map(Loc::Reg)
        .chain((0..16).map(Loc::Xmm))
        .filter(|l| s.get(*l) != first.get(*l))
        .map(|l| (l.to_string(), format!("{:#x}", s.get(l))))
        .collect();
    let mut changed: Vec<u64> = s.mem.keys().copied().filter(|a| s.byte(*a) != first.byte(*a)).collect();
    changed.sort_unstable();
    let mut memory: Vec<(u64, String, u64)> = Vec::new();
    for a in changed {
        let digits = format!("{:02x}", s.byte(a));
        let full = memory.len() == SHOWN;
        match memory.last_mut() {
            Some((_, text, end)) if *end == a && text.len() < 512 => {
                text.push_str(&digits);
                *end = a.wrapping_add(1);
            }
            _ if full => {
                notes.push("more memory was changed than is shown".into());
                break;
            }
            _ => memory.push((a, digits, a.wrapping_add(1))),
        }
    }
    if !w.calls.is_empty() {
        notes.push("callees were not run: each returned the given value and changed nothing else".into());
    }
    if w.more_calls > 0 {
        notes.push(format!("{} more calls are not shown", w.more_calls));
    }
    if w.unknown > 0 {
        notes.push(format!("{} values that the processor leaves undefined were taken as 0", w.unknown));
    }
    Ok(Outcome {
        ended,
        blocks_run: w.count,
        registers,
        memory: memory.into_iter().map(|(a, t, _)| (format!("{a:#x}"), t)).collect(),
        calls: w.calls,
        path: w.path,
        notes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use firefly_ir::text::parse;

    #[test]
    fn a_run() {
        let f = parse(
            "fn f @ 0x10 sysv {
             bb0: mem16[rdi] = 0xbbaa rdi = 7 call 0x2000 then bb1
             bb1: rax = rax + rsi rsp = rsp + 8 ret mem64[rsp - 8] }",
        )
        .unwrap();
        let mut i = Input { steps: 10, returns: vec![5], ..Input::default() };
        i.registers = [("rdi".to_string(), 0x100), ("rsi".to_string(), 3)].into();
        let o = emulate(&f, None, &i).unwrap();
        assert_eq!((o.ended.as_str(), o.registers["rax"].as_str()), ("returned", "0x8"));
        assert_eq!((o.memory["0x100"].as_str(), o.calls[0].arguments[0].as_str()), ("aabb", "0x7"));
        i.registers = [("bogus".to_string(), 1)].into();
        assert!(emulate(&f, None, &i).is_err());
    }

    #[test]
    fn no_end() {
        let f = parse("fn f @ 0x10 sysv { bb0: rax = rax + 1 goto bb0 }").unwrap();
        let o = emulate(&f, None, &Input { steps: 100, ..Input::default() }).unwrap();
        assert_eq!((o.ended.as_str(), o.blocks_run), ("stopped after 100 blocks", 100));
    }
}
