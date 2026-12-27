//! The code signature: what in it is expected, and what does not belong there.
//!
//! Hardly anybody looks at the bytes in and behind a signature, and some of them can be changed without breaking it, so
//! it is a known place to hide things. It is searched like every other place, and a finding there says so. Only the
//! identifiers of algorithms are left out, and only where a certificate or a signer has to name one. Whether a signature
//! is genuine is not checked.

use std::collections::BTreeSet;
use std::ops::Range;

use firefly_lift::read::Reader;

use crate::strings::printable;
use crate::{Finding, Triage, entropy, part};

/// Elements in all certificates of a file together. Signatures of programs have some hundreds.
const ELEMENTS: usize = 1 << 17;
/// Elements inside of each other.
const DEPTH: usize = 64;
/// Signatures in a file, and parts of one. What is behind the last of them counts as unused.
pub(crate) const PARTS: usize = 64;

const INTEGER: u8 = 2;
const BIT_STRING: u8 = 3;
const IDENTIFIER: u8 = 6;
const SEQUENCE: u8 = 0x30;
const SET: u8 = 0x31;
/// `[0]` and `[1]`, which mean something else in every structure.
const FIRST: u8 = 0xa0;
const SECOND: u8 = 0xa1;

/// 1.2.840.113549.1.7.2
const SIGNED_DATA: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x07, 0x02];
/// 1.2.840.113549.1.9.6: another signer confirms the signature, in old ones with the time.
const COUNTERSIGNATURE: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x06];
/// Attributes with a signature of its own: 1.2.840.113549.1.9.16.2.14 and 1.3.6.1.4.1.311.3.3.1 with the time,
/// 1.3.6.1.4.1.311.2.4.1 for programs that are signed twice.
const WITH_SIGNATURE: [&[u8]; 3] = [
    &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x10, 0x02, 0x0e],
    &[0x2b, 0x06, 0x01, 0x04, 0x01, 0x82, 0x37, 0x03, 0x03, 0x01],
    &[0x2b, 0x06, 0x01, 0x04, 0x01, 0x82, 0x37, 0x02, 0x04, 0x01],
];

/// All offsets are those of the whole file.
#[derive(Default)]
pub(crate) struct Signature {
    /// Where the header says that signatures are, as far as the program goes.
    pub places: Vec<Range<u64>>,
    /// How many there are.
    count: usize,
    /// Where one of them names an algorithm, and how long the identifier is.
    names: BTreeSet<(u64, usize)>,
    /// What is in these places and belongs to no signature. Zeros around it do not count: room is left for a signature
    /// before its length is known.
    unused: Vec<Range<u64>>,
    /// Whether all of that is behind the end of a list of blobs. Apple's tool leaves there what was there before.
    old: bool,
    /// So few of such bytes that they only fill up the signature of a Mach-O file.
    padding: u64,
    /// Offset and size where the header names more than there is.
    outside: Vec<(u64, u64)>,
    /// Elements that may still be read.
    left: usize,
}

impl Signature {
    /// The certificate table of a PE file: entries with a length and a kind, each at a multiple of 8.
    pub fn pe(data: &[u8], at: u64, size: u64) -> Signature {
        let mut s = Signature { left: ELEMENTS, ..Signature::default() };
        let table = s.place(data, 0, at, size);
        let r = Reader::new(table);
        let mut used = Vec::new();
        let mut next = 0;
        for _ in 0..PARTS {
            let (Some(len), Some(kind)) = (r.u32(next).map(u64::from), r.u16(next + 6)) else { break };
            let Some(entry) = len.checked_sub(8).and_then(|n| r.slice(next + 8, n)) else { break };
            // PKCS #7. Windows takes no other kind.
            if kind == 2
                && let Some(n) = s.cms(entry, at + next + 8)
            {
                used.push(next..next + 8 + n);
                s.count += 1;
            }
            next = (next + len).next_multiple_of(8);
        }
        s.rest(table, at, used);
        s
    }

    /// What the load commands of a Mach-O file name: a list of blobs, each with a kind and a length. The program begins
    /// at `start` in the file.
    pub fn macho(data: &[u8], start: u64, commands: &[(u64, u64)]) -> Signature {
        let mut s = Signature { left: ELEMENTS, old: true, ..Signature::default() };
        for (at, size) in commands.iter().copied() {
            let b = s.place(data, start, at, size);
            let signature = s.blobs(b, start + at);
            s.count += usize::from(signature.is_some());
            let (used, end) = signature.unwrap_or((vec![], u64::MAX));
            let before = s.unused.len();
            s.rest(b, start + at, used);
            s.old &= s.unused[before..].iter().all(|r| r.start >= end);
        }
        // Signatures are filled up to a multiple of 16.
        let all: u64 = s.unused.iter().map(length).sum();
        if s.old && all < 16 {
            s.padding = all;
            s.unused.clear();
        }
        s
    }

    /// What of the list of blobs at `offset` belongs to a signature, and where in the file the list ends. None if it is
    /// no signature.
    fn blobs(&mut self, b: &[u8], offset: u64) -> Option<(Vec<Range<u64>>, u64)> {
        const HASHES: u32 = 0xfade_0c02;
        let r = Reader::new(b);
        let (0xfade_0cc0, len, n) = (r.u32_be(0)?, u64::from(r.u32_be(4)?), u64::from(r.u32_be(8)?)) else {
            return None;
        };
        let (all, n) = (r.part(0, len), n.min(PARTS as u64));
        let blob = |at: u64| {
            let (kind, len) = (all.u32_be(at)?, u64::from(all.u32_be(at + 4)?));
            Some((kind, at, len, all.slice(at + 8, len.checked_sub(8)?)?))
        };
        let blobs: Vec<_> = (0..n).filter_map(|i| blob(all.u32_be(16 + 8 * i)?.into())).collect();
        // Without hashes of the code nothing is signed.
        if !blobs.iter().any(|b| b.0 == HASHES) {
            return None;
        }
        let mut used = vec![Range { start: 0, end: 12 + 8 * n }];
        for (kind, at, len, inside) in blobs {
            match kind {
                // Requirements, hashes, libraries, entitlements in two forms, conditions for the start.
                0xfade_0c00 | 0xfade_0c01 | HASHES | 0xfade_0c05 | 0xfade_7171 | 0xfade_7172 | 0xfade_8181 => {
                    used.push(at..at + len);
                }
                // The certificates. Without any the program was signed by nobody in particular.
                0xfade_0b01 if inside.is_empty() => used.push(at..at + len),
                0xfade_0b01 => used.extend(self.cms(inside, offset + at + 8).map(|n| at..at + 8 + n)),
                _ => {}
            }
        }
        Some((used, offset + len))
    }

    /// The bytes that the header names, as far as there are any.
    fn place<'a>(&mut self, data: &'a [u8], start: u64, at: u64, size: u64) -> &'a [u8] {
        let b = part(data, at, size);
        let (from, len) = (start.saturating_add(at), b.len() as u64);
        if len < size {
            self.outside.push((from, size));
        }
        if len > 0 {
            self.places.push(from..from + len);
        }
        b
    }

    /// Notes what of the bytes at `offset` is not `used`.
    fn rest(&mut self, b: &[u8], offset: u64, used: Vec<Range<u64>>) {
        let all = holes(b.len() as u64, used).into_iter().filter_map(|h| filled(b, h));
        self.unused.extend(all.map(|r| offset + r.start..offset + r.end));
    }

    /// The length of a signature in the form of CMS (PKCS #7) at the beginning of `b`. It notes where that names
    /// algorithms.
    fn cms(&mut self, b: &[u8], offset: u64) -> Option<u64> {
        let (tree, end) = Tree::read(b, &mut self.left)?;
        let mut names = Vec::new();
        if !tree.content(0, &mut names) {
            return None;
        }
        self.names.extend(names.iter().map(|n| (offset + n.start as u64, n.len())));
        Some(end as u64)
    }

    pub fn has(&self, offset: u64) -> bool {
        self.places.iter().any(|p| p.contains(&offset))
    }

    /// Whether a signature ends in front of this place.
    pub fn is_before(&self, offset: u64) -> bool {
        self.count > 0 && self.places.iter().any(|p| p.end <= offset)
    }

    /// Whether the identifier of an algorithm is expected there.
    pub fn names(&self, offset: u64, len: usize) -> bool {
        self.names.contains(&(offset, len))
    }

    pub fn fact(&self) -> String {
        let mut fact = match self.count {
            0 if self.places.is_empty() && self.outside.is_empty() => "none".into(),
            0 => "the header names one, but there is none".into(),
            1 => "there is one; it was not checked".into(),
            n => format!("there are {n}; they were not checked"),
        };
        if self.padding > 0 {
            fact += &format!("; {} bytes of padding are not zero", self.padding);
        }
        fact
    }

    /// Lets every finding in a signature say so, and adds what there is to say about the signatures.
    pub fn report(&self, bytes: &[u8], t: &mut Triage) {
        for f in t.findings.iter_mut().filter(|f| f.offset.is_some_and(|o| self.has(o))) {
            // In front, because the end of a long text is often not shown.
            f.detail.insert_str(0, "in the code signature: ");
        }
        let mut find = |title: &str, detail, offset, weight| {
            let (title, technique) = (title.into(), None);
            t.findings.push(Finding { title, detail, addr: None, offset, weight, sure: true, technique });
        };
        if let Some((at, mut detail, known)) = describe(bytes, &self.unused) {
            let title = if self.count == 0 {
                "No signature where the header names one"
            } else {
                "Data in the signature that it does not use"
            };
            let old = self.old && !known;
            if old {
                detail += "; signing again can leave the end of a longer signature there";
            }
            let weight = if known {
                60
            } else if old {
                25
            } else {
                50
            };
            find(title, detail, Some(at), weight);
        }
        if let Some((at, size)) = self.outside.first() {
            let detail = format!("the header names {size} bytes at {at:#x}, more than there are");
            find("The signature goes past the end of the program", detail, None, 25);
        }
    }
}

fn length(r: &Range<u64>) -> u64 {
    r.end - r.start
}

/// What there is in some places together: which of them to look at first, how many bytes and what they begin like there,
/// and whether that can be run or unpacked. None if there is no place.
pub(crate) fn describe(bytes: &[u8], places: &[Range<u64>]) -> Option<(u64, String, bool)> {
    let inside = |r: &Range<u64>| part(bytes, r.start, length(r));
    // The largest, but noise must not hide a small program.
    let first = places.iter().max_by_key(|r| (beginning(inside(r)).1, length(r)))?;
    let data = inside(first);
    let all: u64 = places.iter().map(length).sum();
    let more =
        if places.len() < 2 { String::new() } else { format!(" in {} places, {} here", places.len(), data.len()) };
    let (what, known) = beginning(data);
    Some((first.start, format!("{all} bytes{more}{what}, entropy {:.2}", entropy(data)), known))
}

/// What data begins like, as the end of a sentence, and whether that is something that can be run or unpacked.
pub(crate) fn beginning(data: &[u8]) -> (String, bool) {
    const SCRIPTS: [&[u8]; 6] = [b"#!", b"<script", b"<html", b"<hta:", b"<job", b"<?php"];
    let script = |s: &&[u8]| data.get(..s.len()).is_some_and(|d| d.eq_ignore_ascii_case(s));
    let known = match data {
        [b'M', b'Z', ..] | [0x7f, b'E', b'L', b'F', ..] | [0xce | 0xcf, 0xfa, 0xed, 0xfe, ..] => "a program",
        [b'P', b'K', 3, 4, ..] => "a ZIP archive",
        [b'R', b'a', b'r', b'!', ..] => "a RAR archive",
        [b'7', b'z', 0xbc, 0xaf, ..] => "a 7z archive",
        _ if SCRIPTS.iter().any(script) => "a script",
        _ => {
            let text: String = data.iter().take(40).take_while(|b| printable(**b)).map(|b| char::from(*b)).collect();
            return (if text.len() < 8 { String::new() } else { format!(", which begins with {text:?}") }, false);
        }
    };
    (format!(", which begins like {known}"), true)
}

/// What of `0..len` is in none of the ranges.
pub(crate) fn holes(len: u64, mut used: Vec<Range<u64>>) -> Vec<Range<u64>> {
    used.push(len..len);
    used.sort_by_key(|r| r.start);
    let mut out = Vec::new();
    let mut at = 0;
    for r in used {
        if r.start.min(len) > at {
            out.push(at..r.start.min(len));
        }
        at = at.max(r.end);
    }
    out
}

/// The range without the zeros at its ends. None if there is nothing else in it.
pub(crate) fn filled(bytes: &[u8], r: Range<u64>) -> Option<Range<u64>> {
    let b = part(bytes, r.start, length(&r));
    let (first, last) = (b.iter().position(|b| *b != 0)?, b.iter().rposition(|b| *b != 0)?);
    Some(r.start + first as u64..r.start + last as u64 + 1)
}

/// An element of BER, of which DER is a stricter form: a tag, and other elements or a value.
struct Element {
    tag: u8,
    body: Range<usize>,
    /// Numbers of the elements inside.
    inside: Vec<usize>,
}

/// An element and all others inside of it.
struct Tree<'a> {
    bytes: &'a [u8],
    all: Vec<Element>,
}

impl<'a> Tree<'a> {
    /// The element at the beginning of `bytes`, and where it ends. None if it is damaged, or if there is something in
    /// it that certificates do not have.
    fn read(bytes: &'a [u8], left: &mut usize) -> Option<(Tree<'a>, usize)> {
        let mut all: Vec<Element> = Vec::new();
        // Those that go on: the number, the end if it was given, and how far it can go at most.
        let mut open: Vec<(usize, Option<usize>, usize)> = Vec::new();
        let mut at = 0;
        loop {
            while let Some(&(n, end, limit)) = open.last() {
                let ended = match end {
                    Some(end) => at == end,
                    // Two zeros end an element without a length.
                    None => bytes.get(at..limit)?.starts_with(&[0, 0]),
                };
                if !ended {
                    break;
                }
                all[n].body.end = at;
                at += if end.is_none() { 2 } else { 0 };
                open.pop();
            }
            if open.is_empty() && !all.is_empty() {
                return Some((Tree { bytes, all }, at));
            }
            let limit = open.last().map_or(bytes.len(), |o| o.2);
            let [tag, first, more @ ..] = bytes.get(at..limit)? else { return None };
            // Tags of more than one byte are for numbers above 30.
            if tag & 0x1f == 0x1f {
                return None;
            }
            let (len, bytes_of_len) = match first {
                0..=0x7f => (Some(usize::from(*first)), 0),
                0x80 if tag & 0x20 != 0 => (None, 0),
                0x81..=0x84 => {
                    let k = usize::from(first & 0x7f);
                    (Some(more.get(..k)?.iter().fold(0, |n, b| n << 8 | usize::from(*b))), k)
                }
                _ => return None,
            };
            let body = at + 2 + bytes_of_len;
            let end = match len {
                Some(n) => Some(body.checked_add(n).filter(|e| *e <= limit)?),
                None => None,
            };
            *left = left.checked_sub(1)?;
            let n = all.len();
            if let Some(&(up, ..)) = open.last() {
                all[up].inside.push(n);
            }
            all.push(Element { tag: *tag, body: body..end.unwrap_or(limit), inside: vec![] });
            if tag & 0x20 != 0 {
                if open.len() == DEPTH {
                    return None;
                }
                open.push((n, end, end.unwrap_or(limit)));
                at = body;
            } else {
                at = end?;
            }
        }
    }

    fn tag(&self, n: usize) -> u8 {
        self.all[n].tag
    }

    /// The elements inside, if it is one with this tag.
    fn inside(&self, n: usize, tag: u8) -> &[usize] {
        if self.tag(n) == tag { &self.all[n].inside } else { &[] }
    }

    fn identifier(&self, n: usize) -> Option<&[u8]> {
        if self.tag(n) == IDENTIFIER { self.bytes.get(self.all[n].body.clone()) } else { None }
    }

    /// `ContentInfo` of RFC 5652. Whether it is a signature; `names` gets the places of identifiers of algorithms.
    fn content(&self, n: usize, names: &mut Vec<Range<usize>>) -> bool {
        let [kind, content] = *self.inside(n, SEQUENCE) else { return false };
        let [data] = *self.inside(content, FIRST) else { return false };
        // Version, algorithms of digests, what is signed, certificates and revocations if there are any, signers.
        let [version, digests, what, more @ .., signers] = self.inside(data, SEQUENCE) else { return false };
        let signers = self.inside(*signers, SET);
        let kinds = [*version, *digests, *what].map(|n| self.tag(n));
        if self.identifier(kind) != Some(SIGNED_DATA)
            || kinds != [INTEGER, SET, SEQUENCE]
            || !matches!(
                more.iter().map(|n| self.tag(*n)).collect::<Vec<_>>()[..],
                [] | [FIRST | SECOND] | [FIRST, SECOND]
            )
            || signers.is_empty()
        {
            return false;
        }
        self.inside(*digests, SET).iter().for_each(|d| self.algorithm(*d, names));
        let certificates = more.iter().flat_map(|m| self.inside(*m, FIRST));
        certificates.for_each(|c| self.certificate(*c, names));
        signers.iter().for_each(|s| self.signer(*s, names));
        true
    }

    /// `Certificate` of RFC 5280: what it is signed with, which it names twice, and what its key is for.
    fn certificate(&self, n: usize, names: &mut Vec<Range<usize>>) {
        let [body, signed_with, _] = *self.inside(n, SEQUENCE) else { return };
        self.algorithm(signed_with, names);
        // The version can be missing. Then: number, algorithm, issuer, validity, subject, key.
        let body = match self.inside(body, SEQUENCE) {
            [version, rest @ ..] if self.tag(*version) == FIRST => rest,
            all => all,
        };
        let [_, signed_with, _, _, _, key, ..] = *body else { return };
        self.algorithm(signed_with, names);
        if let [kind, bits] = *self.inside(key, SEQUENCE)
            && self.tag(bits) == BIT_STRING
        {
            self.algorithm(kind, names);
        }
    }

    /// `SignerInfo` of RFC 5652: version, whose key, digest, signed attributes, algorithm, signature, more attributes.
    fn signer(&self, n: usize, names: &mut Vec<Range<usize>>) {
        let [_, _, digest, rest @ ..] = self.inside(n, SEQUENCE) else { return };
        self.algorithm(*digest, names);
        let rest = match rest {
            [signed, rest @ ..] if self.tag(*signed) == FIRST => rest,
            all => all,
        };
        let [signed_with, _, more @ ..] = rest else { return };
        self.algorithm(*signed_with, names);
        for a in more.iter().flat_map(|m| self.inside(*m, SECOND)) {
            let [kind, values] = *self.inside(*a, SEQUENCE) else { continue };
            for v in self.inside(values, SET) {
                match self.identifier(kind) {
                    Some(COUNTERSIGNATURE) => self.signer(*v, names),
                    Some(k) if WITH_SIGNATURE.contains(&k) => {
                        self.content(*v, names);
                    }
                    _ => {}
                }
            }
        }
    }

    /// `AlgorithmIdentifier`: the identifier, and what else the algorithm needs.
    fn algorithm(&self, n: usize, names: &mut Vec<Range<usize>>) {
        if let [id] | [id, _] = *self.inside(n, SEQUENCE)
            && self.tag(id) == IDENTIFIER
        {
            names.push(self.all[id].body.clone());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// How many elements there are, and where the first one ends.
    fn read(b: &[u8]) -> Option<(usize, usize)> {
        Tree::read(b, &mut 1000).map(|(t, end)| (t.all.len(), end))
    }

    #[test]
    fn elements() {
        for (b, want) in [
            (&[2, 1, 5][..], (1, 3)),
            // Two numbers in a list, and bytes behind it.
            (&[0x30, 6, 2, 1, 5, 2, 1, 6, 9, 9], (3, 8)),
            // The same without a length, and lists without anything.
            (&[0x30, 0x80, 2, 1, 5, 2, 1, 6, 0, 0, 9], (3, 10)),
            (&[0x30, 0x80, 0x30, 0x80, 0, 0, 0x30, 0, 0, 0], (3, 10)),
            // A length of four bytes.
            (&[0x30, 0x84, 0, 0, 0, 3, 2, 1, 5], (2, 9)),
        ] {
            assert_eq!(read(b), Some(want), "{b:x?}");
        }
        for damaged in [
            &[][..],
            &[0x30],
            // Longer than the bytes, longer than the list around it, a list that ends too early or never.
            &[2, 2, 5],
            &[0x30, 3, 2, 2, 5, 6],
            &[0x30, 4, 2, 1, 5],
            &[0x30, 0x80, 2, 1, 5],
            &[0x30, 0x80, 2, 1, 5, 0],
            // Its end is behind that of the list around it.
            &[0x30, 5, 0x30, 0x80, 2, 1, 5, 0, 0],
            // A value without a length, a tag of two bytes, a length of five, one that is cut off.
            &[2, 0x80, 1, 0, 0],
            &[0x1f, 0x81, 1, 0],
            &[2, 0x85, 0, 0, 0, 0, 1, 5],
            &[2, 0x82, 1],
        ] {
            assert_eq!(read(damaged), None, "{damaged:x?}");
        }
        let nested = |n: usize| [[0x30, 0x80].repeat(n), vec![0; 2 * n]].concat();
        assert_eq!(read(&nested(DEPTH)), Some((DEPTH, 4 * DEPTH)));
        assert_eq!(read(&nested(DEPTH + 1)), None);
        // Fewer elements may be read than there are.
        assert!(Tree::read(&[0x30, 6, 2, 1, 5, 2, 1, 6], &mut 2).is_none());
    }

    #[test]
    fn what_is_left() {
        let left = |size, used: &[(u64, u64)]| -> Vec<(u64, u64)> {
            holes(size, used.iter().map(|(a, b)| *a..*b).collect()).iter().map(|r| (r.start, r.end)).collect()
        };
        assert_eq!(left(10, &[]), [(0, 10)]);
        assert_eq!(left(10, &[(6, 8), (0, 2), (1, 4)]), [(4, 6), (8, 10)]);
        assert_eq!(left(10, &[(2, 3), (30, 40)]), [(0, 2), (3, 10)]);
        assert!(left(10, &[(0, 20)]).is_empty() && left(0, &[]).is_empty());
        assert_eq!(filled(&[0, 0, 5, 0, 7, 0], 1..6), Some(2..5));
        assert_eq!(filled(&[0, 0, 5, 0, 7, 0], 3..4), None);
    }

    #[test]
    fn beginnings() {
        for (data, what) in [
            (&b"MZ\x90"[..], "a program"),
            (b"\x7fELF\x02", "a program"),
            (b"\xcf\xfa\xed\xfe\x07", "a program"),
            (b"PK\x03\x04", "a ZIP archive"),
            (b"Rar!\x1a", "a RAR archive"),
            (b"7z\xbc\xaf", "a 7z archive"),
            (b"#! /bin/sh", "a script"),
            (b"<SCRIPT>", "a script"),
        ] {
            assert_eq!(beginning(data), (format!(", which begins like {what}"), true));
        }
        assert_eq!(beginning(b"\"plain\" text\0"), (", which begins with \"\\\"plain\\\" text\"".into(), false));
        for data in [&b"short\0"[..], b"\x01\x02", b""] {
            assert_eq!(beginning(data), (String::new(), false));
        }
    }
}
