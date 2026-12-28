//! Code signatures: what belongs there is no finding, and everything else there is found, with its place.
//!
//! The programs are our own samples. They get a signature here that has the right form and is worth nothing: the triage
//! does not check it.

use std::path::PathBuf;

use firefly_lift::Image;
use firefly_triage::{Finding, IocKind, Options, Triage, analyse};

/// CMS with a certificate for RSA and one for elliptic curves, made with OpenSSL by signature/make.sh.
const DER: &[u8] = include_bytes!("signature/signature.der");
/// The same with lengths that are only known at the end.
const BER: &[u8] = include_bytes!("signature/signature.ber");

const RSA: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 1, 1];
const CURVES: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 2, 1];
const SIGNED_DATA: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 7, 2];

const CONSTANTS: &str = "Constants of ciphers and checks";
const PROGRAM: &str = "A program inside the file";
const UNUSED: &str = "Data in the signature that it does not use";
const NONE: &str = "No signature where the header names one";
const BEHIND: &str = "Data behind the signature";
const HERE: &str = "in the code signature: ";

fn read(name: &str) -> Vec<u8> {
    std::fs::read(PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../../corpus/bin")).join(name)).unwrap()
}

fn triage(bytes: &[u8]) -> Triage {
    analyse(bytes, Some(&Image::parse(bytes).unwrap()), &Options::default())
}

fn fact<'a>(t: &'a Triage, name: &str) -> &'a str {
    &t.facts.iter().find(|f| f.name == name).unwrap().value
}

/// The findings with this title: offset, weight, detail.
fn all<'a>(t: &'a Triage, title: &str) -> Vec<&'a Finding> {
    t.findings.iter().filter(|f| f.title == title).collect()
}

fn one<'a>(t: &'a Triage, title: &str, about: &str) -> &'a Finding {
    let all = all(t, title);
    assert_eq!(all.len(), 1, "{about}: {title}: {:?}", t.findings);
    all[0]
}

/// The one that is about the signature. There may be another one about the program.
fn inside<'a>(t: &'a Triage, title: &str, about: &str) -> &'a Finding {
    let all: Vec<_> = all(t, title).into_iter().filter(|f| f.detail.starts_with(HERE)).collect();
    assert_eq!(all.len(), 1, "{about}: {title}: {:?}", t.findings);
    all[0]
}

/// Whether an algorithm is named that only the certificates have. The program itself has a few others.
fn names_a_key(t: &Triage) -> bool {
    t.crypto.iter().any(|c| c.algorithm == "RSA" || c.algorithm == "Elliptic curves")
}

fn find(bytes: &[u8], what: &[u8]) -> u64 {
    bytes.windows(what.len()).position(|w| w == what).unwrap() as u64
}

/// Behind the headers a place that nobody uses.
fn room(b: &[u8]) -> usize {
    0x408 + find(&b[0x400..], &[0; 32]) as usize
}

fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().unwrap())
}

fn put(b: &mut [u8], at: usize, v: &[u8]) {
    b[at..at + v.len()].copy_from_slice(v);
}

/// Where the header of a PE file has the place of the certificate table.
fn directory(b: &[u8]) -> usize {
    u32_at(b, 0x3c) as usize + 24 + 112 + 8 * 4
}

/// A PE file with this certificate table at its end.
fn windows_from(name: &str, table: &[u8]) -> Vec<u8> {
    let mut b = read(name);
    b.resize(b.len().next_multiple_of(8), 0);
    let (dir, at) = (directory(&b), b.len() as u32);
    put(&mut b, dir, &at.to_le_bytes());
    put(&mut b, dir + 4, &(table.len() as u32).to_le_bytes());
    b.extend(table);
    b
}

fn windows(table: &[u8]) -> Vec<u8> {
    windows_from("plain-O2.exe", table)
}

/// An entry of the table. 2 is the kind of signatures.
fn entry(kind: u16, inside: &[&[u8]]) -> Vec<u8> {
    let mut e = vec![0; 8];
    inside.iter().for_each(|b| e.extend(*b));
    e.resize(e.len().next_multiple_of(8), 0);
    let len = e.len() as u32;
    put(&mut e, 0, &len.to_le_bytes());
    put(&mut e, 4, &[0, 2]);
    put(&mut e, 6, &kind.to_le_bytes());
    e
}

/// The load commands of a Mach-O file: kind and place.
fn commands(b: &[u8]) -> Vec<(u32, usize)> {
    let mut at = 32;
    let next = |_| {
        let c = (u32_at(b, at), at);
        at += u32_at(b, at + 4) as usize;
        c
    };
    (0..u32_at(b, 16)).map(next).collect()
}

/// A Mach-O file with this at its end, where `LC_CODE_SIGNATURE` names it.
fn mac_from(name: &str, signature: &[u8]) -> Vec<u8> {
    let mut b = read(name);
    b.resize(b.len().next_multiple_of(16), 0);
    let at = b.len() as u32;
    b.extend(signature);
    let (count, size) = (u32_at(&b, 16), u32_at(&b, 20));
    // There is room for one more command in front of the first section.
    let new = 32 + size as usize;
    assert!(b[new..new + 16].iter().all(|b| *b == 0));
    for (k, v) in [0x1d, 16, at, signature.len() as u32].into_iter().enumerate() {
        put(&mut b, new + 4 * k, &v.to_le_bytes());
    }
    put(&mut b, 16, &(count + 1).to_le_bytes());
    put(&mut b, 20, &(size + 16).to_le_bytes());
    // The last segment holds it: size in memory, then offset and size in the file.
    let last =
        commands(&b).into_iter().filter(|c| c.0 == 0x19).map(|c| c.1).find(|c| b[c + 8..].starts_with(b"__LINKEDIT"));
    let last = last.unwrap();
    let size = b.len() as u64 - u64::from(u32_at(&b, last + 40));
    put(&mut b, last + 32, &size.next_multiple_of(0x1000).to_le_bytes());
    put(&mut b, last + 48, &size.to_le_bytes());
    b
}

fn mac(signature: &[u8]) -> Vec<u8> {
    mac_from("plain-O2.macho", signature)
}

fn blob(kind: u32, inside: &[&[u8]]) -> Vec<u8> {
    let len = 8 + inside.iter().map(|b| b.len()).sum::<usize>() as u32;
    [&kind.to_be_bytes()[..], &len.to_be_bytes(), &inside.concat()].concat()
}

/// A list of blobs with their numbers.
fn blobs(all: &[(u32, Vec<u8>)]) -> Vec<u8> {
    let mut at = 12 + 8 * all.len() as u32;
    let mut index = (all.len() as u32).to_be_bytes().to_vec();
    for (kind, b) in all {
        index.extend(kind.to_be_bytes());
        index.extend(at.to_be_bytes());
        at += b.len() as u32;
    }
    let all: Vec<u8> = all.iter().flat_map(|b| b.1.clone()).collect();
    [&0xfade_0cc0u32.to_be_bytes()[..], &at.to_be_bytes(), &index, &all].concat()
}

fn hashes() -> (u32, Vec<u8>) {
    (0, blob(0xfade_0c02, &[&[0x5a; 80]]))
}

/// What is in a signed Mac program: hashes of the code, requirements, entitlements, certificates.
fn apple(cms: &[u8]) -> Vec<u8> {
    let plist = b"<plist version=\"1.0\"><dict/></plist>";
    let (needs, rights) = (blob(0xfade_0c01, &[&[0; 4]]), blob(0xfade_7171, &[plist]));
    blobs(&[hashes(), (2, needs), (5, rights), (0x10000, blob(0xfade_0b01, &[cms]))])
}

fn der(tag: u8, inside: &[&[u8]]) -> Vec<u8> {
    let body = inside.concat();
    [&[tag, 0x84], &(body.len() as u32).to_be_bytes()[..], &body].concat()
}

/// What is said to be signed: something of Windows.
fn content() -> Vec<u8> {
    der(0x30, &[&der(6, &[&[0x2b, 6, 1, 4, 1, 0x82, 0x37, 2, 1, 4]])])
}

/// A message by hand, with these elements behind its version.
fn message(inside: &[&[u8]]) -> Vec<u8> {
    let data = der(0x30, &[&[2, 1, 1], &inside.concat()]);
    der(0x30, &[&der(6, &[SIGNED_DATA]), &der(0xa0, &[&data])])
}

/// A signature by hand, without certificates: the signer is said to use RSA, and has these attributes that nobody signed.
fn signed_with(attributes: &[(&[u8], &[u8])]) -> Vec<u8> {
    let algorithm = |id: &[u8]| der(0x30, &[&der(6, &[id]), &[5, 0]]);
    let sha256 = algorithm(&[0x60, 0x86, 0x48, 1, 0x65, 3, 4, 2, 1]);
    let attributes: Vec<u8> =
        attributes.iter().flat_map(|(id, value)| der(0x30, &[&der(6, &[id]), &der(0x31, &[value])])).collect();
    let who = der(0x30, &[&der(0x30, &[]), &[2, 1, 7]]);
    let signer =
        der(0x30, &[&[2, 1, 1], &who, &sha256, &algorithm(RSA), &der(4, &[&[0x77; 256]]), &der(0xa1, &[&attributes])]);
    message(&[&der(0x31, &[&sha256]), &content(), &der(0x31, &[&signer])])
}

/// Kinds of attributes that have a signature inside: the time twice, and a second signature.
const TIME: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 9, 0x10, 2, 0x0e];
const TIME_OF_WINDOWS: &[u8] = &[0x2b, 6, 1, 4, 1, 0x82, 0x37, 3, 3, 1];
const SECOND: &[u8] = &[0x2b, 6, 1, 4, 1, 0x82, 0x37, 2, 4, 1];
const COUNTERSIGNATURE: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 9, 6];
/// One that nobody knows.
const OTHER: &[u8] = &[0x2a, 3, 4, 5];

/// The signer of a signature by hand, which is what a countersignature is.
fn signer() -> Vec<u8> {
    let s = signed_with(&[]);
    // Behind its version, 2 1 1, the second one.
    let at = s.windows(3).enumerate().filter(|(_, w)| *w == [2, 1, 1]).nth(1).unwrap().0 - 6;
    s[at..].to_vec()
}

/// Files with signatures of every kind, without anything else in them.
fn clean() -> Vec<(&'static str, Vec<u8>, &'static str)> {
    let many = signed_with(&[
        (TIME, DER),
        (TIME_OF_WINDOWS, BER),
        (SECOND, &signed_with(&[(TIME, DER), (COUNTERSIGNATURE, &signer())])),
        (COUNTERSIGNATURE, &signer()),
    ]);
    let one = "there is one; it was not checked";
    let mut unpadded = entry(2, &[DER]);
    let len = 8 + DER.len() as u32;
    put(&mut unpadded, 0, &len.to_le_bytes());
    let alternate = blobs(&[hashes(), (0x1000, hashes().1), (0x10000, blob(0xfade_0b01, &[BER]))]);
    vec![
        ("PE", windows(&entry(2, &[DER])), one),
        ("PE, the length without the padding", windows(&unpadded), one),
        ("PE, BER", windows(&entry(2, &[BER])), one),
        (
            "PE, two signatures",
            windows(&[entry(2, &[DER]), entry(2, &[BER])].concat()),
            "there are 2; they were not checked",
        ),
        ("PE, signatures inside of one", windows(&entry(2, &[&many])), one),
        ("PE, room behind it", windows(&[entry(2, &[DER]), vec![0; 5000]].concat()), one),
        ("Mach-O", mac(&apple(DER)), one),
        ("Mach-O, BER", mac(&apple(BER)), one),
        ("Mach-O, signatures inside of one", mac(&apple(&many)), one),
        ("Mach-O, room behind it", mac(&[apple(BER), vec![0; 9000]].concat()), one),
        ("Mach-O, signed by nobody", mac(&apple(&[])), one),
        ("Mach-O, hashes of two kinds", mac(&alternate), one),
    ]
}

/// The program in these files.
fn plain(name: &str) -> &'static str {
    if name.contains("PE") { "plain-O2.exe" } else { "plain-O2.macho" }
}

fn titles(t: &Triage) -> Vec<(&str, u8)> {
    t.findings.iter().map(|f| (f.title.as_str(), f.weight)).collect()
}

#[test]
fn what_belongs_there_is_no_finding() {
    // It is in there, and more than once: otherwise this test says nothing.
    for s in [DER, BER] {
        assert!(s.windows(RSA.len()).filter(|w| *w == RSA).count() >= 2);
        assert!(s.windows(CURVES.len()).any(|w| w == CURVES));
    }
    for (name, b, signature) in clean() {
        let (t, without) = (triage(&b), triage(&read(plain(name))));
        assert_eq!(titles(&t), titles(&without), "{name}: {:?}", t.findings);
        assert!(!names_a_key(&without));
        assert_eq!(t.crypto.len(), without.crypto.len(), "{name}: {:?}", t.crypto);
        assert_eq!(fact(&t, "signature"), signature, "{name}");
        assert_eq!(fact(&without, "signature"), "none");
    }
}

/// Programs that somebody put into a signed file: where, and what is said about the place beside the program itself.
fn stuffed(p: &[u8]) -> Vec<(&'static str, Vec<u8>, bool, &'static str)> {
    let whole = |mut b: Vec<u8>, more: &[u8]| {
        b.extend(more);
        b
    };
    let with = |kind| blobs(&[hashes(), (0x10000, blob(0xfade_0b01, &[DER])), (5, blob(kind, &[p]))]);
    let other = whole(with(0x1234_5678), &[0; 40]);
    // The list ends before the last blob, though it names it and the kind is a known one.
    let mut short = with(0xfade_7171);
    let end = short.len() as u32 - p.len() as u32 - 8;
    put(&mut short, 4, &end.to_be_bytes());
    let no_hashes = blobs(&[(5, blob(0xfade_7171, &[p]))]);
    let in_front = {
        let mut b = read("plain-O2.exe");
        b.extend(p);
        b.resize(b.len().next_multiple_of(8), 0);
        let (dir, at, table) = (directory(&b), b.len() as u32, entry(2, &[DER]));
        put(&mut b, dir, &at.to_le_bytes());
        put(&mut b, dir + 4, &(table.len() as u32).to_le_bytes());
        whole(b, &table)
    };
    vec![
        ("PE, in the entry", windows(&entry(2, &[DER, p])), true, UNUSED),
        ("PE, in the entry, behind zeros", windows(&entry(2, &[DER, &[0; 300], p])), true, UNUSED),
        ("PE, an entry of its own", windows(&[entry(2, &[DER]), entry(2, &[p])].concat()), true, UNUSED),
        ("PE, an entry of another kind", windows(&[entry(1, &[p]), entry(2, &[DER])].concat()), true, UNUSED),
        ("PE, no entry", windows(&[entry(2, &[DER]), p.to_vec()].concat()), true, UNUSED),
        ("PE, no signature", windows(&entry(2, &[p])), true, NONE),
        ("PE, no signature and no entry", windows(p), true, NONE),
        ("PE, an element that is no signature", windows(&entry(2, &[&der(4, &[p])])), true, NONE),
        ("PE, behind the table", whole(windows(&entry(2, &[DER])), p), false, BEHIND),
        ("PE, in front of the table", in_front, false, "Data behind the program"),
        ("Mach-O, behind the list", mac(&[&apple(DER), p].concat()), true, UNUSED),
        ("Mach-O, behind the certificates", mac(&apple(&[DER, p].concat())), true, UNUSED),
        ("Mach-O, in place of the certificates", mac(&apple(p)), true, UNUSED),
        ("Mach-O, a blob nobody knows", mac(&other), true, UNUSED),
        ("Mach-O, a blob behind the end of the list", mac(&short), true, UNUSED),
        ("Mach-O, no hashes", mac(&no_hashes), true, NONE),
        ("Mach-O, no list", mac(p), true, NONE),
        ("Mach-O, behind the signature", whole(mac(&apple(DER)), p), false, BEHIND),
    ]
}

#[test]
fn a_program_in_the_signature_is_found() {
    for payload in ["plain-O1.exe", "plain-O1.elf", "plain-O1.macho"] {
        let p = read(payload);
        for (name, b, inside, own) in stuffed(&p) {
            let (t, name) = (triage(&b), format!("{payload} in {name}"));
            let at = b.windows(p.len()).rposition(|w| w == p).unwrap() as u64;
            let f = one(&t, PROGRAM, &name);
            assert_eq!(
                (f.offset, f.sure, f.detail.starts_with(HERE)),
                (Some(at), true, inside),
                "{name}: {}",
                f.detail
            );
            assert_eq!(f.weight, if inside { 75 } else { 55 }, "{name}");
            // The place is one of its own, and whoever looks there first finds the beginning of the program.
            let f = one(&t, own, &name);
            // Behind the list the end of an older signature would look the same: it begins with a blob, too.
            let least = if name.ends_with("a blob behind the end of the list") { 25 } else { 50 };
            assert!(f.sure && f.weight >= least, "{name}: {f:?}");
            assert!(f.offset.is_some_and(|o| o <= at && at - o < 32), "{name}: {f:?} {at:#x}");
            // What belongs to the signature is still no finding.
            let program = read(plain(&name)).len() as u64;
            let (payload, own) = (at..at + p.len() as u64, 0..program);
            assert!(
                t.crypto.iter().all(|c| payload.contains(&c.offset) || own.contains(&c.offset)),
                "{name}: {:?}",
                t.crypto
            );
        }
    }
}

/// A signature says how long it is, so what is behind that is told, whatever it is.
#[test]
fn data_that_belongs_to_no_signature() {
    let noise: Vec<u8> = (1..=700u32).map(|n| (n.wrapping_mul(2_654_435_761) >> 24) as u8 | 1).collect();
    for (what, more, weight) in [
        (&noise[..], "", 50),
        (&[7; 16], "", 50),
        (b"<script language=\"VBScript\">", ", which begins like a script", 60),
        (b"PK\x03\x04 and more of an archive", ", which begins like a ZIP archive", 60),
        (b"MZ and more of a program", ", which begins like a program", 60),
        (b"tag=123456789012", ", which begins with \"tag=123456789012\"", 50),
    ] {
        let t = triage(&windows(&entry(2, &[DER, what])));
        let f = one(&t, UNUSED, "PE");
        let detail = format!("{} bytes{more}, entropy ", what.len());
        assert!(f.detail.starts_with(&detail) && f.weight == weight, "{f:?}");
        // Apple's tool leaves the end of an older signature, so there it is less of a surprise.
        let t = triage(&mac(&[&apple(DER), what].concat()));
        let f = one(&t, UNUSED, "Mach-O");
        assert!(f.detail.starts_with(&detail) && f.weight == if weight == 50 { 25 } else { 60 }, "{f:?}");
        assert_eq!(f.detail.contains("longer signature"), weight == 50, "{f:?}");
    }
    // Fewer bytes are the padding of a Mach-O file, which is not cleared. In a PE file it is.
    let t = triage(&mac(&[&apple(DER), &[7; 15][..]].concat()));
    assert!(all(&t, UNUSED).is_empty());
    assert_eq!(fact(&t, "signature"), "there is one; it was not checked; 15 bytes of padding are not zero");
    let t = triage(&windows(&entry(2, &[DER, &[7]])));
    assert!(one(&t, UNUSED, "one byte").detail.starts_with("1 bytes, "));
    // Inside of the list there is no padding.
    let t = triage(&mac(&blobs(&[hashes(), (0x77, blob(0x1234_5678, &[&[7; 4]])), (2, blob(0xfade_0c01, &[]))])));
    let f = one(&t, UNUSED, "a small blob");
    assert!(f.detail.starts_with("12 bytes, ") && !f.detail.contains("longer") && f.weight == 50, "{f:?}");
    // In several places the largest is the one to look at, if the other cannot be run or unpacked.
    let zip = &b"PK\x03\x04 is an archive"[..];
    for (other, at, detail, weight) in [
        (&[1; 40][..], &noise[..], "740 bytes in 2 places, 700 here, entropy ", 50),
        (zip, zip, "718 bytes in 2 places, 18 here, which begins like a ZIP archive, ", 60),
    ] {
        let b = windows(&[entry(2, &[DER, other]), entry(2, &[DER, &noise])].concat());
        let t = triage(&b);
        let f = one(&t, UNUSED, "two places");
        assert_eq!((f.offset, f.weight), (Some(find(&b, at)), weight), "{f:?}");
        assert!(f.detail.starts_with(detail), "{f:?}");
    }
    // A few bytes behind the signature. In front of it they are the rounding of a section.
    let mut b = windows(&entry(2, &[DER]));
    let end = b.len() as u64;
    b.extend([1, 2, 3]);
    let t = triage(&b);
    let f = one(&t, BEHIND, "three bytes");
    assert_eq!((f.offset, f.weight), (Some(end), 50), "{f:?}");
    // The right signature in an entry of a kind that Windows does not take.
    let t = triage(&windows(&entry(1, &[DER])));
    assert_eq!(inside(&t, CONSTANTS, "kind 1").detail, format!("{HERE}Elliptic curves, RSA"));
    one(&t, NONE, "kind 1");
    // More signatures than anybody has: what is behind them is not passed over.
    let mut table: Vec<u8> = (0..70).flat_map(|_| entry(2, &[&signed_with(&[])])).collect();
    table.extend(&noise);
    one(&triage(&windows(&table)), UNUSED, "70 signatures");
}

/// The identifier that is expected in a certificate stays a finding everywhere else.
#[test]
fn the_same_identifier_elsewhere() {
    let key = der(0x30, &[&der(0x30, &[&der(6, &[RSA]), &[5, 0]]), &der(3, &[&[0; 65]])]);
    // In the data of the program, signed or not.
    let mut b = mac_from("suspect.macho", &apple(DER));
    let image = Image::parse(&b).unwrap();
    let data = image.sections.iter().find(|s| s.name == "__data").unwrap();
    put(&mut b, data.offset as usize, RSA);
    let t = triage(&b);
    let c: Vec<_> = t.crypto.iter().filter(|c| c.algorithm == "RSA").collect();
    assert_eq!((c.len(), c[0].addr), (1, Some(data.addr)), "{c:?}");
    let f = one(&t, CONSTANTS, "__data");
    assert!(f.detail.contains("RSA") && !f.detail.contains("signature"), "{f:?}");

    let mut b = windows(&entry(2, &[DER]));
    let image = Image::parse(&b).unwrap();
    let data = image.sections.iter().find(|s| s.name == ".rdata").unwrap();
    let there = &b[data.offset as usize..][..data.file_size as usize];
    let at = data.offset + find(there, &[0; 16]) + 4;
    assert!(!names_a_key(&triage(&b)));
    put(&mut b, at as usize, CURVES);
    let t = triage(&b);
    let c: Vec<_> = t.crypto.iter().filter(|c| c.algorithm == "Elliptic curves").collect();
    assert_eq!((c.len(), c[0].offset), (1, at), "{c:?}");
    let f = one(&t, CONSTANTS, ".rdata");
    assert!(f.detail.contains("Elliptic curves") && !f.detail.contains("signature"), "{f:?}");

    // In the signature, but not where a certificate or a signer names an algorithm.
    let strange = der(0x30, &[&der(6, &[RSA]), &der(0x31, &[&[5, 0]])]);
    let longer = der(0x30, &[&der(6, &[RSA, &[9]]), &[5, 0]]);
    let mut version = signed_with(&[]);
    let at = version.windows(3).position(|w| w == [2, 1, 1]).unwrap();
    // Something else than a number in the place of the version: this is no signature.
    version[at] = 4;
    let mut encrypted = signed_with(&[]);
    let at = find(&encrypted, SIGNED_DATA) as usize + SIGNED_DATA.len() - 1;
    // 1.2.840.113549.1.7.3: another kind of message, which only looks the same here.
    encrypted[at] = 3;
    for (name, cms, what) in [
        ("a key in an attribute", signed_with(&[(OTHER, &key)]), "RSA"),
        ("in a value", signed_with(&[(OTHER, &der(4, &[CURVES]))]), "Elliptic curves"),
        ("as the kind of an attribute", signed_with(&[(RSA, &[5, 0])]), "RSA"),
        ("in an attribute with another signature", signed_with(&[(TIME, &strange)]), "RSA"),
        ("a whole signature in an attribute nobody knows", signed_with(&[(OTHER, &signed_with(&[]))]), "RSA"),
        (
            "a longer identifier",
            signed_with(&[(COUNTERSIGNATURE, &replace(&signer(), &key_of_signer(), &longer))]),
            "RSA",
        ),
        ("behind the signature", [DER, &key].concat(), "RSA"),
        ("no signature", version, "RSA"),
        ("another kind of message", encrypted, "RSA"),
        (
            "an element too many",
            message(&[&der(0x31, &[]), &content(), &der(4, &[&[7; 8]]), &der(0x31, &[&signer()])]),
            "RSA",
        ),
        ("nobody signed", message(&[&der(0x31, &[&key_of_signer()]), &content(), &der(0x31, &[])]), "RSA"),
        ("the certificates alone", key.clone(), "RSA"),
    ] {
        for (kind, b) in [("PE", windows(&entry(2, &[&cms]))), ("Mach-O", mac(&apple(&cms)))] {
            let t = triage(&b);
            let f = inside(&t, CONSTANTS, &format!("{kind}: {name}"));
            assert_eq!(f.detail, format!("{HERE}{what}"), "{kind}: {name}");
        }
    }
    // Among the hashes of the code.
    let odd = blobs(&[(0, blob(0xfade_0c02, &[RSA])), (0x10000, blob(0xfade_0b01, &[DER]))]);
    assert_eq!(inside(&triage(&mac(&odd)), CONSTANTS, "hashes").detail, format!("{HERE}RSA"));
}

/// What a signer by hand says about its key.
fn key_of_signer() -> Vec<u8> {
    der(0x30, &[&der(6, &[RSA]), &[5, 0]])
}

/// Puts one more byte into an element and into everything around it.
fn replace(b: &[u8], old: &[u8], new: &[u8]) -> Vec<u8> {
    let at = find(b, old) as usize;
    let grown = [&b[..at], new, &b[at + old.len()..]].concat();
    // Only the signer itself is around it.
    der(b[0], &[&grown[6..]])
}

/// Everything else is searched there as anywhere.
#[test]
fn marks_scripts_and_keys_in_the_signature() {
    let xored: Vec<u8> = b"\0see http://203.0.113.9/x\0".iter().map(|b| b ^ 0x5a).collect();
    let sbox = {
        let t = triage(&read("suspect.exe"));
        let at = t.crypto.iter().find(|c| c.what == "S-box").unwrap().offset as usize;
        read("suspect.exe")[at..at + 256].to_vec()
    };
    for (title, what, detail) in [
        ("Made with UPX", &b"..UPX!.."[..], "the mark UPX! is in the file"),
        ("Command lines", b"\0powershell -enc dwBoAG8AYQBtAGkA\0", "powershell -enc dwBoAG8AYQBtAGkA"),
        ("Command lines", b"\0cmd.exe /c whoami\0", "cmd.exe /c whoami"),
        ("Encoded strings", b"\0aHR0cDovLzIwMy4wLjExMy43L2Jpbg==\0", "\"http://203.0.113.7/bin\""),
        ("Encoded strings", &xored, "\"see http://203.0.113.9/x\""),
        ("Addresses in the net", b"\0http://203.0.113.7/gate\0", "hxxp://203[.]0[.]113[.]7/gate"),
        (CONSTANTS, b"-----BEGIN RSA PRIVATE KEY-----", "RSA"),
        (CONSTANTS, &sbox, "AES"),
    ] {
        // Where the signature has a use for the bytes, so that only the search can find them.
        let cms = signed_with(&[(OTHER, &der(4, &[what]))]);
        for (kind, b) in [("PE", windows(&entry(2, &[&cms]))), ("Mach-O", mac(&apple(&cms)))] {
            let t = triage(&b);
            assert!(all(&t, UNUSED).is_empty(), "{kind}: {title}");
            let f = if title == CONSTANTS { inside(&t, title, kind) } else { one(&t, title, kind) };
            assert_eq!(f.detail, format!("{HERE}{detail}"), "{kind}: {title}");
            let at = find(&b, what);
            assert!(f.offset.is_some_and(|o| (at..at + what.len() as u64).contains(&o)), "{kind}: {title}: {f:?}");
        }
    }
    // Names of functions, of which three are a sign, say where they are, too.
    let names = b"\0OpenProcess\0WriteProcessMemory\0CreateRemoteThread\0";
    let t = triage(&windows(&entry(2, &[&signed_with(&[(OTHER, &der(4, &[names]))])])));
    let f = one(&t, "Can write into other programs", "names");
    assert_eq!(f.detail.matches("(by name in the code signature)").count(), 3, "{f:?}");
}

/// What is in the program and in its signature is told twice: a list of both would hide the second place.
#[test]
fn both_places_are_told() {
    let cms = signed_with(&[(OTHER, &der(4, &[b"\0cmd.exe /c calc\0UPX!\0-----BEGIN RSA PRIVATE KEY-----"]))]);
    let t = triage(&windows_from("suspect.exe", &entry(2, &[&cms])));
    for (title, inside) in [("Command lines", "cmd.exe /c calc"), (CONSTANTS, "RSA")] {
        let f = all(&t, title);
        assert_eq!(f.len(), 2, "{title}: {f:?}");
        let there: Vec<_> = f.iter().filter(|f| f.detail.starts_with(HERE)).collect();
        assert_eq!((there.len(), there[0].detail.as_str()), (1, format!("{HERE}{inside}").as_str()), "{title}");
    }
    // A mark, once in the program and once in the signature.
    let mut b = windows(&entry(2, &[&cms]));
    let at = room(&b);
    put(&mut b, at, b"UPX!");
    let t = triage(&b);
    let f: Vec<_> = all(&t, "Made with UPX").iter().map(|f| f.detail.starts_with(HERE)).collect();
    assert_eq!(f.len(), 2);
    assert!(f.contains(&true) && f.contains(&false));
    assert!(t.iocs.iter().any(|i| i.kind == IocKind::Command));
}

/// The header can name any place as that of the signature, and nothing disappears by that.
#[test]
fn a_signature_that_is_put_over_the_program() {
    let whole = read("suspect.exe");
    let before = triage(&whole);
    let command = find(&whole, b"cmd.exe /c whoami");
    let len = whole.len() as u64;
    // In the middle of a command, all of the program, the same behind its headers, and one byte.
    for (at, size) in [(command + 5, 60), (0, len), (0x400, len - 0x400), (command, 1)] {
        let mut b = whole.clone();
        let dir = directory(&b);
        put(&mut b, dir, &(at.max(1) as u32).to_le_bytes());
        put(&mut b, dir + 4, &((size - u64::from(at == 0)) as u32).to_le_bytes());
        let t = triage(&b);
        let about = format!("{size:#x} bytes at {at:#x}");
        // Another image gives other strings only where the header is.
        assert_eq!(
            (t.iocs.len(), t.crypto.len(), t.api_hashes.len()),
            (before.iocs.len(), before.crypto.len(), before.api_hashes.len()),
            "{about}"
        );
        let names = |t: &Triage| t.findings.iter().map(|f| f.title.clone()).collect::<std::collections::BTreeSet<_>>();
        let (mut old, new) = (names(&before), names(&t));
        old.insert(NONE.into());
        assert_eq!(new, old, "{about}");
        assert_eq!(fact(&t, "signature"), "the header names one, but there is none", "{about}");
        // Whatever begins in that place says so.
        let there = |f: &&Finding| f.title != NONE && f.offset.is_some_and(|o| o >= at.max(1) && o - at < size);
        assert!(t.findings.iter().filter(there).all(|f| f.detail.starts_with(HERE)), "{about}: {:?}", t.findings);
    }
}

/// A rule can match in the program and in its signature.
#[test]
#[cfg(feature = "yara")]
fn rules_say_how_many_places_are_in_the_signature() {
    let cms = signed_with(&[(OTHER, &der(4, &[b"..a mark.."]))]);
    let mut b = windows(&entry(2, &[&cms]));
    let rules = vec![("test.yar".into(), "rule a { strings: $m = \"a mark\" condition: any of them }".into())];
    let options = Options { rules, ..Options::default() };
    let detail = |b: &[u8]| {
        let t = analyse(b, Some(&Image::parse(b).unwrap()), &options);
        one(&t, "YARA rule a", "rules").detail.clone()
    };
    assert_eq!(detail(&b), "1 places, 1 of them in the code signature");
    let at = room(&b);
    put(&mut b, at, b"a mark");
    assert_eq!(detail(&b), "2 places, 1 of them in the code signature");
}

#[test]
fn signatures_outside_of_the_file() {
    const PAST: &str = "The signature goes past the end of the program";
    let signed = [("PE", windows(&entry(2, &[DER]))), ("Mach-O", mac(&apple(DER)))];
    for (kind, b) in &signed {
        // Where the header has offset and size.
        let place =
            if *kind == "PE" { directory(b) } else { commands(b).into_iter().find(|c| c.0 == 0x1d).unwrap().1 + 8 };
        let (at, size, len) = (u32_at(b, place), u32_at(b, place + 4), b.len() as u32);
        for (offset, n) in [
            // Nothing of it is there.
            (len, size),
            (len + 1, 8),
            (u32::MAX, u32::MAX),
            (u32::MAX - 7, 0x100),
            // It begins in the file.
            (at, size + 1),
            (at, u32::MAX),
            (len - 1, 2),
        ] {
            let mut b = b.clone();
            put(&mut b, place, &offset.to_le_bytes());
            put(&mut b, place + 4, &n.to_le_bytes());
            let t = triage(&b);
            let about = format!("{kind}: {n:#x} at {offset:#x}");
            let f = one(&t, PAST, &about);
            assert!(
                f.sure && f.detail == format!("the header names {n} bytes at {offset:#x}, more than there are"),
                "{f:?}"
            );
            // The old one is there all the same, and now belongs to nothing, or it is still read.
            let whole = offset == at;
            assert_eq!(fact(&t, "signature").starts_with("there is one"), whole, "{about}");
            assert_eq!(names_a_key(&t), !whole, "{about}: {:?}", t.findings);
            // In a Mach-O file it is in the last segment.
            assert_eq!(all(&t, "Data behind the program").is_empty(), whole || *kind == "Mach-O", "{about}");
        }
    }
    // The file ends in the middle of the signature.
    for (kind, mut b) in signed {
        b.truncate(b.len() - 900);
        let t = triage(&b);
        one(&t, PAST, kind);
        assert_eq!(
            fact(&t, "signature"),
            if kind == "PE" { "the header names one, but there is none" } else { "there is one; it was not checked" }
        );
    }
}

/// More than one `LC_CODE_SIGNATURE`, which no tool writes: each place is a signature, or not.
#[test]
fn several_places_in_a_mach_o_file() {
    let p = read("plain-O1.elf");
    let mut b = mac(&[apple(DER), p.clone()].concat());
    let first = commands(&b).into_iter().find(|c| c.0 == 0x1d).unwrap().1;
    let at = find(&b, &p) as u32;
    // The command that says which sources the program was made from has the right length for a second one.
    let second = commands(&b).into_iter().find(|c| c.0 == 0x29).unwrap().1;
    put(&mut b, second, &0x1du32.to_le_bytes());
    put(&mut b, second + 8, &at.to_le_bytes());
    put(&mut b, second + 12, &(p.len() as u32).to_le_bytes());
    let size = at - u32_at(&b, first + 8);
    put(&mut b, first + 12, &size.to_le_bytes());
    let t = triage(&b);
    assert_eq!(fact(&t, "signature"), "there is one; it was not checked");
    assert_eq!(one(&t, UNUSED, "the second").offset, Some(at.into()));
    assert!(one(&t, PROGRAM, "the second").detail.starts_with(HERE));
    assert!(!names_a_key(&t), "{:?}", t.crypto);
}

/// A universal file with these parts for these processors.
fn universal(parts: &[(u32, &[u8])]) -> Vec<u8> {
    let mut b = [0xcafe_babeu32.to_be_bytes(), (parts.len() as u32).to_be_bytes()].concat();
    let mut at = 0x4000u32;
    for (cpu, p) in parts {
        [*cpu, 0, at, p.len() as u32, 14].iter().for_each(|v| b.extend(v.to_be_bytes()));
        at = (at + p.len() as u32).next_multiple_of(0x4000);
    }
    let mut at = 0x4000;
    for (_, p) in parts {
        b.resize(at, 0);
        b.extend(*p);
        at = b.len().next_multiple_of(0x4000);
    }
    b
}

const X86_64: u32 = 0x0100_0007;
const ARM64: u32 = 0x0100_000c;

/// Only the part that was read is searched, and the result says so.
#[test]
fn parts_of_a_universal_file() {
    let (quiet, loud, elf) = (mac(&apple(BER)), mac_from("suspect.macho", &apple(DER)), read("plain-O1.elf"));
    let b = universal(&[(ARM64, &loud), (X86_64, &quiet), (7, &loud)]);
    let start = 0x4000 + loud.len().next_multiple_of(0x4000) as u64;
    let t = triage(&b);
    // As the part alone, with the offsets of the whole file.
    let alone = triage(&quiet);
    assert_eq!(titles(&t), titles(&alone), "{:?}", t.findings);
    assert!(!names_a_key(&t), "{:?}", t.crypto);
    assert_eq!(
        (t.crypto.len(), t.iocs.len(), t.strings.len()),
        (alone.crypto.len(), alone.iocs.len(), alone.strings.len())
    );
    for (s, a) in t.strings.iter().zip(&alone.strings) {
        assert_eq!((&s.text, s.offset, s.addr), (&a.text, a.offset + start, a.addr));
    }
    let last = start + quiet.len().next_multiple_of(0x4000) as u64;
    let n = loud.len();
    let want = format!(
        "part 2 of 3 of a universal file, at offset {start:#x}; not looked at: part 1 (arm64) at 0x4000 with {n} bytes, part 3 (x86) at {last:#x} with {n} bytes"
    );
    assert_eq!(t.notes.first(), Some(&want));
    assert_eq!((t.file.size, t.hashes.sha256 == alone.hashes.sha256), (b.len() as u64, false));

    // What is loud when it is the part that was read. The first of all if there is none for x86-64.
    let t = triage(&universal(&[(ARM64, &loud), (7, &quiet)]));
    let alone = triage(&loud);
    assert_eq!(titles(&t), titles(&alone));
    for (f, a) in t.findings.iter().zip(&alone.findings) {
        assert_eq!((&f.detail, f.addr, f.offset), (&a.detail, a.addr, a.offset.map(|o| o + 0x4000)));
    }

    // A program in the part that was read, once in its signature and once behind it.
    let stuffed = mac(&[&apple(DER), &elf[..]].concat());
    let b = universal(&[(ARM64, &loud), (X86_64, &stuffed)]);
    let t = triage(&b);
    let at = find(&b, &elf);
    assert_eq!((one(&t, PROGRAM, "part").offset, one(&t, UNUSED, "part").offset), (Some(at), Some(at)));
    let behind = [&quiet[..], &elf].concat();
    let t = triage(&universal(&[(ARM64, &loud), (X86_64, &behind)]));
    assert_eq!(one(&t, BEHIND, "part").offset, one(&t, PROGRAM, "part").offset);
}

/// What is in none of the parts would be seen by nobody.
#[test]
fn data_between_the_parts() {
    const OUTSIDE: &str = "Data in no part of the universal file";
    let (quiet, elf) = (mac(&apple(BER)), read("plain-O1.elf"));
    // Zeros at the end do not count.
    let long = elf.iter().rposition(|b| *b != 0).unwrap() + 1;
    let whole = universal(&[(X86_64, &quiet), (ARM64, &quiet)]);
    assert!(all(&triage(&whole), OUTSIDE).is_empty());
    let mut behind = whole.clone();
    behind.extend(&elf);
    let mut between = whole.clone();
    let gap = 0x4000 + quiet.len() + 64;
    put(&mut between, gap, &[0x7a; 100]);
    let mut front = whole.clone();
    put(&mut front, 0x100, b"#!/bin/sh\necho hidden\n");
    for (b, at, n, what, weight) in [
        (behind, whole.len(), long, ", which begins like a program", 60),
        (between, gap, 100, ", which begins with \"zzzz", 50),
        (front, 0x100, 22, ", which begins like a script", 60),
    ] {
        let t = triage(&b);
        let f = one(&t, OUTSIDE, what);
        assert_eq!((f.offset, f.weight, f.sure), (Some(at as u64), weight, true), "{f:?}");
        assert!(f.detail.starts_with(&format!("{n} bytes{what}")), "{f:?}");
    }
}

/// A program of the system: signed by Apple, universal, and the first one that people try.
#[test]
fn a_program_of_the_system() {
    let mut seen = 0;
    for path in ["/bin/ls", "/bin/cat", "/usr/bin/true"] {
        let Ok(b) = std::fs::read(path) else { continue };
        if !b.starts_with(&[0xca, 0xfe, 0xba]) && !b.starts_with(&[0xcf, 0xfa, 0xed, 0xfe]) {
            continue;
        }
        seen += 1;
        let t = triage(&b);
        assert!(b.windows(RSA.len()).any(|w| w == RSA), "{path}");
        assert!(fact(&t, "signature").starts_with("there is one; it was not checked"), "{path}");
        // Of an older signature there may be certificates left, which are none of this one.
        if all(&t, UNUSED).is_empty() {
            assert!(!t.crypto.iter().any(|c| c.algorithm == "RSA"), "{path}: {:?}", t.crypto);
            assert!(!t.findings.iter().any(|f| f.detail.starts_with(HERE)), "{path}: {:?}", t.findings);
        }
        assert_eq!(b[0] == 0xca, t.notes.iter().any(|n| n.contains("not looked at: part ")), "{path}: {:?}", t.notes);
    }
    if seen == 0 {
        println!("not checked: the programs of a Mac are not here");
    }
}

/// However the signature is damaged, it does not hide the program behind it.
#[test]
fn damaged_signatures() {
    let rounds: u64 = std::env::var("FIREFLY_FUZZ").ok().and_then(|n| n.parse().ok()).unwrap_or(150);
    let p = read("plain-O1.elf");
    let p = &p[..600];
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move |below: usize| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        (x % below.max(1) as u64) as usize
    };
    let cms = signed_with(&[(TIME, DER), (SECOND, BER), (COUNTERSIGNATURE, &signer())]);
    for (kind, whole) in [
        ("PE", windows(&[entry(2, &[&cms]), entry(2, &[BER, p])].concat())),
        ("Mach-O", mac(&[&apple(&cms), p].concat())),
    ] {
        let (from, at) = (find(&whole, if kind == "PE" { &cms } else { &[0xfa, 0xde, 0x0c, 0xc0] }), find(&whole, p));
        let from = if kind == "PE" { from - 8 } else { from } as usize;
        for round in 0..rounds {
            let mut b = whole.clone();
            for _ in 0..=next(4) {
                // Half of the time where the lengths of the table or the list are.
                let span = if next(2) == 0 { 64 } else { at as usize - from };
                let place = from + next(span);
                b[place] = [0, 0xff, 0x80, 0x84, 0x30, next(256) as u8][next(6)];
            }
            let start = std::time::Instant::now();
            let t = triage(&b);
            assert!(start.elapsed().as_secs() < 20, "{kind} {round}");
            let f = one(&t, PROGRAM, &format!("{kind} {round}"));
            assert_eq!((f.offset, f.detail.starts_with(HERE)), (Some(at), true), "{kind} {round}");
            // Unless the list of blobs says that it is longer than it is.
            if kind == "PE" || b[from + 4..from + 8] == whole[from + 4..from + 8] {
                let own = t.findings.iter().any(|f| f.sure && (f.title == UNUSED || f.title == NONE));
                assert!(own, "{kind} {round}: {:?}", t.findings);
            }
        }
    }
}
