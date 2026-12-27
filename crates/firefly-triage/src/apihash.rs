//! Numbers that are hashes of the names of Windows functions, which code looks up without naming them.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::code::Code;
use crate::{ApiHash, Place, Triage};

const NAMES: &str = include_str!("api.txt");

fn ror(k: u32, end: bool) -> impl Fn(&[u8]) -> u32 {
    move |n| {
        let h = n.iter().fold(0u32, |h, c| h.rotate_right(k).wrapping_add((*c).into()));
        if end { h.rotate_right(k) } else { h }
    }
}

fn fold(start: u32, f: impl Fn(u32, u32) -> u32) -> impl Fn(&[u8]) -> u32 {
    move |n| n.iter().fold(start, |h, c| f(h, (*c).into()))
}

fn murmur3(n: &[u8]) -> u32 {
    let mix = |k: u32| k.wrapping_mul(0xcc9e_2d51).rotate_left(15).wrapping_mul(0x1b87_3593);
    let (words, rest) = n.as_chunks::<4>();
    let mut h = 0u32;
    for w in words {
        h = (h ^ mix(u32::from_le_bytes(*w))).rotate_left(13).wrapping_mul(5).wrapping_add(0xe654_6b64);
    }
    if !rest.is_empty() {
        h ^= mix(rest.iter().rev().fold(0, |v, b| v << 8 | u32::from(*b)));
    }
    h ^= n.len() as u32;
    h = (h ^ h >> 16).wrapping_mul(0x85eb_ca6b);
    h = (h ^ h >> 13).wrapping_mul(0xc2b2_ae35);
    h ^ h >> 16
}

fn one_at_a_time(n: &[u8]) -> u32 {
    let h = n.iter().fold(0u32, |h, c| {
        let h = h.wrapping_add((*c).into());
        let h = h.wrapping_add(h << 10);
        h ^ h >> 6
    });
    let h = h.wrapping_add(h << 3);
    let h = h ^ h >> 11;
    h.wrapping_add(h << 15)
}

type Hash = Box<dyn Fn(&[u8]) -> u32>;

fn algorithms() -> Vec<(&'static str, Hash)> {
    vec![
        ("ror13", Box::new(ror(13, false))),
        ("ror13 with the final zero", Box::new(ror(13, true))),
        ("ror7", Box::new(ror(7, false))),
        ("ror11", Box::new(ror(11, false))),
        ("rol7 xor", Box::new(fold(0, |h, c| h.rotate_left(7) ^ c))),
        ("rol5 add", Box::new(fold(0, |h, c| h.rotate_left(5).wrapping_add(c)))),
        ("djb2", Box::new(fold(5381, |h, c| h.wrapping_mul(33).wrapping_add(c)))),
        ("djb2 xor", Box::new(fold(5381, |h, c| h.wrapping_mul(33) ^ c))),
        ("sdbm", Box::new(fold(0, |h, c| h.wrapping_mul(65599).wrapping_add(c)))),
        ("times 31", Box::new(fold(0, |h, c| h.wrapping_mul(31).wrapping_add(c)))),
        ("FNV-1", Box::new(fold(0x811c_9dc5, |h, c| h.wrapping_mul(0x0100_0193) ^ c))),
        ("FNV-1a", Box::new(fold(0x811c_9dc5, |h, c| (h ^ c).wrapping_mul(0x0100_0193)))),
        ("CRC-32", Box::new(crc32fast::hash)),
        ("one-at-a-time", Box::new(one_at_a_time)),
        ("MurmurHash3", Box::new(murmur3)),
    ]
}

/// The library and the names of its functions, from lines such as `kernel32.dll: A B C`.
fn names() -> impl Iterator<Item = (&'static str, &'static str)> {
    NAMES
        .lines()
        .filter_map(|l| l.split_once(": "))
        .flat_map(|(lib, names)| names.split_ascii_whitespace().map(move |n| (lib, n)))
}

fn known() -> HashMap<u32, (&'static str, String)> {
    let mut out: HashMap<u32, (&'static str, String)> = HashMap::new();
    let all = algorithms();
    for (lib, name) in names() {
        // The number that Metasploit's block_api takes: library in capitals and UTF-16, then the name, each with zero.
        let wide: Vec<u8> = lib.bytes().chain([0]).flat_map(|c| [c.to_ascii_uppercase(), 0]).collect();
        let end = [name.as_bytes(), &[0]].concat();
        let sum = ror(13, false)(&wide).wrapping_add(ror(13, false)(&end));
        out.entry(sum).or_insert(("ror13 of library and name", format!("{lib}!{name}")));
        for (algorithm, f) in &all {
            out.entry(f(name.as_bytes())).or_insert((algorithm, name.into()));
        }
    }
    // Names in one case come second: where both give the same number, the usual way is the likelier.
    for (_, name) in names() {
        for (case, n) in [("lower", name.to_ascii_lowercase()), ("upper", name.to_ascii_uppercase())] {
            for (algorithm, f) in &all {
                let label: &'static str = match (case, *algorithm) {
                    ("lower", "ror13") => "ror13 of small letters",
                    ("upper", "ror13") => "ror13 of capitals",
                    ("lower", "djb2") => "djb2 of small letters",
                    ("upper", "djb2") => "djb2 of capitals",
                    ("lower", "FNV-1a") => "FNV-1a of small letters",
                    ("upper", "FNV-1a") => "FNV-1a of capitals",
                    ("lower", "CRC-32") => "CRC-32 of small letters",
                    ("upper", "CRC-32") => "CRC-32 of capitals",
                    _ => continue,
                };
                out.entry(f(n.as_bytes())).or_insert((label, name.into()));
            }
        }
    }
    out.retain(|h, _| *h > 0xffff && *h != u32::MAX);
    out
}

const MOST: usize = 5000;

pub(crate) fn collect(place: &Place, code: &Code, t: &mut Triage) {
    t.api_hashes = find(place, code);
    if t.api_hashes.len() >= MOST {
        t.notes.push(format!("more than {MOST} numbers that may be hashes of names; the rest is not listed"));
    }
}

fn find(place: &Place, code: &Code) -> Vec<ApiHash> {
    let known = known();
    let mut out: Vec<ApiHash> = Vec::new();
    let mut seen = BTreeSet::new();
    let mut add = |hash: u32, addr: Option<u64>, offset: u64| {
        if let Some((algorithm, name)) = known.get(&hash)
            && seen.insert((hash, offset))
            && out.len() < MOST
        {
            let algorithm = algorithm.to_string();
            out.push(ApiHash { hash, name: name.clone(), algorithm, addr, offset, sure: false });
        }
    };
    for (v, at, _) in &code.numbers {
        let high = v >> 32;
        if high == 0 || (high == 0xffff_ffff && v >> 31 & 1 == 1) {
            add(*v as u32, Some(*at), place.offset(*at).unwrap_or(0));
        }
    }
    // In tables: only places of 4 bytes, and only beside another one of the same algorithm.
    let mut last: BTreeMap<&str, (usize, u32)> = BTreeMap::new();
    for (i, w) in place.data.as_chunks::<4>().0.iter().enumerate() {
        let h = u32::from_le_bytes(*w);
        if let Some((algorithm, _)) = known.get(&h)
            && let Some((j, before)) = last.insert(algorithm, (i, h))
            && i - j <= 8
            && before != h
        {
            for (k, h) in [(j, before), (i, h)] {
                let (offset, addr) = place.of(4 * k);
                add(h, addr, offset);
            }
        }
    }
    let mut count: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
    out.iter().for_each(|h| {
        count.entry(h.algorithm.clone()).or_default().insert(h.hash);
    });
    out.iter_mut().for_each(|h| h.sure = count[&h.algorithm].len() >= 2);
    out.sort_by_key(|h| (!h.sure, h.offset));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Numbers that others published.
    #[test]
    fn published_numbers() {
        let k = known();
        for (hash, name, algorithm) in [
            (0xec0e_4e8e, "LoadLibraryA", "ror13"),
            (0x7c0d_fcaa, "GetProcAddress", "ror13"),
            (0x91af_ca54, "VirtualAlloc", "ror13"),
            (0x0726_774c, "kernel32.dll!LoadLibraryA", "ror13 of library and name"),
            (0xe553_a458, "kernel32.dll!VirtualAlloc", "ror13 of library and name"),
            (0x56a2_b5f0, "kernel32.dll!ExitProcess", "ror13 of library and name"),
            (0x006b_8029, "ws2_32.dll!WSAStartup", "ror13 of library and name"),
        ] {
            assert_eq!(k.get(&hash), Some(&(algorithm, name.to_string())), "{hash:#x}");
        }
        // Check values of the algorithms themselves.
        assert_eq!(murmur3(b"test"), 0xba6b_d213);
        assert_eq!(one_at_a_time(b"a"), 0xca2e_9442);
        assert_eq!(fold(0x811c_9dc5, |h, c| (h ^ c).wrapping_mul(0x0100_0193))(b"foobar"), 0xbf9c_f968);
    }

    #[test]
    fn names_are_names() {
        let all: Vec<_> = names().collect();
        assert!(all.len() > 300);
        assert_eq!(all.iter().collect::<BTreeSet<_>>().len(), all.len());
        assert!(all.iter().all(|n| n.1.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')));
    }
}
