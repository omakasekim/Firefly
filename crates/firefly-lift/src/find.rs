//! Finds the functions of a program.

use std::collections::BTreeMap;

use iced_x86::{FlowControl, OpKind};
use serde::Serialize;

use crate::explore::decode;
use crate::image::{Arch, How, Image, Kind};
use crate::name_of;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Found {
    pub addr: u64,
    pub name: String,
    /// As a table of the file tells it.
    pub size: Option<u64>,
    pub how: How,
    /// Only a jump to an import.
    pub stub: bool,
}

/// Which bytes of the code have been looked at as the start of an instruction.
struct Seen(Vec<(u64, Vec<u64>)>);

impl Seen {
    fn new(img: &Image) -> Seen {
        let code = img.segments.iter().filter(|s| s.exec);
        // No more than the file has, whatever its header says.
        Seen(code.map(|s| (s.addr, vec![0; (s.file_size.min(img.data.len() as u64) / 64 + 1) as usize])).collect())
    }

    /// Whether this is the first time.
    fn first(&mut self, a: u64) -> bool {
        for (base, bits) in &mut self.0 {
            if let Some(d) = a.checked_sub(*base)
                && let Some(word) = usize::try_from(d / 64).ok().and_then(|i| bits.get_mut(i))
            {
                let bit = 1 << (d % 64);
                let new = *word & bit == 0;
                *word |= bit;
                return new;
            }
        }
        false
    }
}

/// All functions, by address: those that tables of the file name, and those that code calls which was found.
pub fn functions(img: &Image) -> Vec<Found> {
    if img.kind == Kind::Object {
        return vec![];
    }
    let mut all: BTreeMap<u64, (How, u64)> = BTreeMap::new();
    let entry = img.entry.map(|e| (e, 0, How::Entry));
    let stubs = img.stubs.keys().map(|a| (*a, 0, How::Symbol));
    for (a, size, how) in img.starts.iter().copied().chain(entry).chain(stubs) {
        if img.is_code(a) {
            let f = all.entry(a).or_insert((how, size));
            *f = (f.0.min(how), f.1.max(size));
        }
    }
    if img.arch == Arch::X86_64 {
        let mut seen = Seen::new(img);
        let mut starts: Vec<u64> = all.keys().copied().collect();
        while let Some(f) = starts.pop() {
            let mut paths = vec![f];
            while let Some(mut at) = paths.pop() {
                while seen.first(at) {
                    let Ok(i) = decode(img, at) else { break };
                    let near = i.op_count() > 0 && i.op0_kind() == OpKind::NearBranch64;
                    let to = if near { i.near_branch_target() } else { 0 };
                    match i.flow_control() {
                        FlowControl::Call if near && to != i.next_ip() && img.is_code(to) => {
                            if let std::collections::btree_map::Entry::Vacant(e) = all.entry(to) {
                                e.insert((How::Call, 0));
                                starts.push(to);
                            }
                        }
                        FlowControl::ConditionalBranch => paths.push(to),
                        FlowControl::UnconditionalBranch => {
                            at = to;
                            continue;
                        }
                        FlowControl::Return | FlowControl::IndirectBranch | FlowControl::Exception => break,
                        _ => {}
                    }
                    at = i.next_ip();
                }
            }
        }
    }
    all.into_iter()
        .map(|(addr, (how, size))| Found {
            addr,
            name: name_of(img, addr),
            size: (size > 0).then_some(size),
            how,
            stub: img.stubs.contains_key(&addr),
        })
        .collect()
}
