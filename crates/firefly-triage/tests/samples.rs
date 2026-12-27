//! The triage of our own samples: `corpus/src/suspect.c` says what is in them.

use std::path::PathBuf;

use firefly_lift::Image;
use firefly_triage::{Encoding, IocKind, Options, Triage, analyse};

fn corpus() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../../corpus/bin"))
}

fn read(name: &str) -> Vec<u8> {
    std::fs::read(corpus().join(name)).unwrap()
}

fn triage(bytes: &[u8]) -> Triage {
    analyse(bytes, Image::parse(bytes).ok().as_ref(), &Options::default())
}

/// The samples made from `suspect.c`.
fn suspects() -> Vec<String> {
    let text = std::fs::read_to_string(corpus().join("../manifest.json")).unwrap();
    let m: serde_json::Value = serde_json::from_str(&text).unwrap();
    let of = |s: &&serde_json::Value| s["source"] == "src/suspect.c";
    m["samples"].as_array().unwrap().iter().filter(of).map(|s| s["file"].as_str().unwrap().to_string()).collect()
}

#[test]
fn everything_hidden_is_found() {
    let mut seen = 0;
    for name in suspects() {
        seen += 1;
        let t = triage(&read(&name));
        let has = |kind, raw: &str| {
            t.iocs.iter().find(|i| i.kind == kind && i.raw == raw).unwrap_or_else(|| panic!("{name}: {raw}"))
        };
        for (kind, raw) in [
            (IocKind::Url, "http://update.example.com/gate.php?id=%s"),
            (IocKind::Url, "https://cdn.example.net/a/b.bin"),
            (IocKind::Ipv4, "192.0.2.44:8443"),
            (IocKind::Ipv6, "2001:db8::17"),
            (IocKind::Email, "ops@example.org"),
            (IocKind::Path, "C:\\Users\\Public\\svchost32.exe"),
            (IocKind::Path, "/tmp/.hidden/agent"),
            (IocKind::Registry, "HKEY_CURRENT_USER\\Software\\Microsoft\\Windows\\CurrentVersion\\Run"),
            (IocKind::Mutex, "Global\\FireflySampleMutex"),
            (IocKind::UserAgent, "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"),
            (IocKind::Command, "cmd.exe /c whoami"),
            (IocKind::Wallet, "bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4"),
        ] {
            assert!(has(kind, raw).addr.is_some(), "{name}: {raw}");
        }
        assert_eq!(has(IocKind::Url, "http://203.0.113.7/bin").encoding, Encoding::Base64);
        assert_eq!(has(IocKind::Url, "http://198.51.100.23/key").encoding, Encoding::Xor(0x5a));
        assert_eq!(has(IocKind::Url, "http://203.0.113.7/bin").defanged, "hxxp://203[.]0[.]113[.]7/bin");
        // No two of the kinds that are easily guessed wrong.
        let count = |k| t.iocs.iter().filter(|i| i.kind == k).count();
        assert_eq!((count(IocKind::Ipv6), count(IocKind::Wallet), count(IocKind::Email)), (1, 1, 1), "{name}");

        let sbox = t.crypto.iter().find(|c| c.what == "S-box").unwrap_or_else(|| panic!("{name}: no S-box"));
        assert_eq!(sbox.algorithm, "AES");
        for (algorithm, what) in [
            ("MD5 or SHA-1", "initial state"),
            ("SHA-256", "initial state"),
            ("ChaCha20 or Salsa20", "constant for 256-bit keys"),
        ] {
            let there = |c: &firefly_triage::Constant| c.algorithm == algorithm && c.what == what;
            assert!(t.crypto.iter().any(there), "{name}: {algorithm}: {:?}", t.crypto);
        }
        let mut names: Vec<_> = t.api_hashes.iter().filter(|h| h.sure).map(|h| h.name.as_str()).collect();
        names.sort_unstable();
        names.dedup();
        if name == "suspect-all.exe" {
            // Its constants are obfuscated, too; one of the numbers is computed there.
            assert_eq!(names, ["GetProcAddress", "LoadLibraryA"]);
        } else {
            assert_eq!(names, ["GetProcAddress", "LoadLibraryA", "VirtualAlloc"], "{name}");
        }
        let f =
            t.findings.iter().find(|f| f.title == "Functions looked up by hash").unwrap_or_else(|| panic!("{name}"));
        assert!(f.addr.is_some() && f.detail.contains("GetProcAddress"), "{name}: {}", f.detail);
        // Also where a hash is in the file twice.
        for h in t.api_hashes.iter().filter(|h| h.sure) {
            let text = format!("{} ({}, {:#010x})", h.name, h.algorithm, h.hash);
            assert!(f.detail.matches(&text).count() < 2, "{name}: {}", f.detail);
        }
    }
    assert_eq!(seen, 9);
}

#[test]
fn strings_on_the_stack() {
    for name in ["suspect.elf", "suspect.exe", "suspect.macho"] {
        let t = triage(&read(name));
        let stack: Vec<_> =
            t.strings.iter().filter(|s| s.encoding == Encoding::Stack).map(|s| s.text.as_str()).collect();
        assert!(stack.contains(&"kernel32.dll"), "{name}: {stack:?}");
        // Eight letters at once.
        assert!(stack.iter().any(|s| s.starts_with("://local")), "{name}: {stack:?}");
    }
    let t = triage(&read("suspect.exe"));
    assert!(t.strings.iter().any(|s| s.encoding == Encoding::Utf16 && s.text == "\\\\.\\pipe\\firefly-sample"));
    assert!(t.iocs.iter().any(|i| i.kind == IocKind::Pipe));
}

/// The hashes as pefile 2024.8.26 and the tools of the system give them.
#[test]
fn hashes() {
    for (name, want) in [
        ("plain-O2.exe", Some("f9ade0aa18f660a34a4fa23392e21838")),
        ("suspect.exe", Some("e52ae4ccbcbf4800100ea521ac186baa")),
        ("delay.exe", None),
        ("suspect.elf", None),
    ] {
        assert_eq!(triage(&read(name)).hashes.imphash.as_deref(), want, "{name}");
    }
    let t = triage(b"abc");
    assert_eq!(t.hashes.md5, "900150983cd24fb0d6963f7d28e17f72");
    assert_eq!(t.hashes.sha1, "a9993e364706816aba3e25717850c26c9cd0d89d");
    assert_eq!(t.hashes.sha256, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    assert_eq!(t.hashes.crc32, "352441c2");
    assert_eq!(t.file.format, "unknown");
}

/// Harmless programs without anything hidden have nothing weighty.
#[test]
fn plain_samples_are_quiet() {
    let suspects = suspects();
    for e in std::fs::read_dir(corpus()).unwrap() {
        let name = e.unwrap().file_name().into_string().unwrap();
        if suspects.contains(&name) {
            continue;
        }
        let t = triage(&read(&name));
        let loud: Vec<_> = t.findings.iter().filter(|f| f.weight > 30).map(|f| (&f.title, &f.detail)).collect();
        assert!(loud.is_empty(), "{name}: {loud:?}");
        assert!(t.iocs.iter().all(|i| i.common), "{name}: {:?}", t.iocs);
    }
}

#[test]
fn headers() {
    let t = triage(&read("suspect.exe"));
    let fact = |t: &Triage, n: &str| t.facts.iter().find(|f| f.name == n).map(|f| f.value.clone());
    assert_eq!(fact(&t, "signature").as_deref(), Some("none"));
    assert!(t.sections.iter().any(|s| s.name == ".text" && s.rights == "r-x" && s.entropy > 3.0));
    let t = triage(&read("suspect.elf"));
    assert_eq!(fact(&t, "no execution of data (NX)").as_deref(), Some("yes"));
    // The file goes on behind its end.
    for name in ["suspect.exe", "suspect.elf"] {
        let mut b = read(name);
        let end = b.len() as u64;
        b.extend(b"PK\x03\x04and more of an archive");
        let t = triage(&b);
        let f = t.findings.iter().find(|f| f.title == "Data behind the program").unwrap_or_else(|| panic!("{name}"));
        assert_eq!((f.offset, f.weight), (Some(end), 50), "{name}");
    }
}

#[test]
fn a_program_inside_a_program() {
    let mut b = read("suspect.exe");
    let end = b.len() as u64;
    b.extend(read("plain-O1.elf"));
    b.extend(read("plain-O1.exe"));
    let t = triage(&b);
    let all: Vec<_> = t.findings.iter().filter(|f| f.title == "A program inside the file").map(|f| f.offset).collect();
    assert_eq!(all.len(), 2);
    assert!(all.contains(&Some(end)));
}

/// Our own file, dressed up as one from a packer: names of sections, and code that looks random.
#[test]
fn signs_of_packers() {
    let mut b = read("plain-O2.exe");
    let title = |b: &[u8], t: &str| triage(b).findings.iter().any(|f| f.title == t);
    assert!(!title(&b, "Packed with UPX"));
    let at = b.windows(6).position(|w| w == b".text\0").unwrap();
    b[at..at + 5].copy_from_slice(b"UPX0\0");
    assert!(title(&b, "Packed with UPX"));
    let text = Image::parse(&b).unwrap().sections.iter().find(|s| s.exec).unwrap().clone();
    assert!(!title(&b, "Compressed or encrypted code"));
    let mut x = 1u32;
    for c in &mut b[text.offset as usize..][..text.file_size as usize] {
        x = x.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        *c = (x >> 24) as u8;
    }
    assert_eq!(title(&b, "Compressed or encrypted code"), text.file_size >= 4096);
    // The flag "writable" of the section.
    b[at + 39] |= 0x80;
    assert!(title(&b, "Writable code") && title(&b, "Entry point in a writable section"));
}

#[test]
fn json_and_back() {
    let t = triage(&read("suspect-all.exe"));
    let text = serde_json::to_string(&t).unwrap();
    assert_eq!(serde_json::from_str::<Triage>(&text).unwrap(), t);
}

/// Damaged files and noise: no panic, and not much longer than a whole one.
#[test]
fn damaged_files() {
    let rounds: u64 = std::env::var("FIREFLY_FUZZ").ok().and_then(|n| n.parse().ok()).unwrap_or(12);
    let mut x = 0x2545_f491_4f6c_dd1du64;
    let mut next = move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    let mut slowest = std::time::Duration::ZERO;
    for name in ["suspect.exe", "suspect-all.exe", "suspect.macho", "fat.macho", "sectionless.elf", "delay.exe"] {
        let whole = read(name);
        for round in 0..rounds {
            let mut b = whole.clone();
            if round % 4 == 3 {
                b.truncate(next() as usize % b.len());
            }
            for _ in 0..1 + next() % 8 {
                if b.is_empty() {
                    break;
                }
                // Mostly in the headers.
                let span = if next() % 4 == 0 { b.len() } else { b.len().min(1024) };
                let at = next() as usize % span;
                let v = [0, 0xff, 0x7f, 0x80, next() as u8][next() as usize % 5];
                let n = 1 << (next() % 4);
                b.iter_mut().skip(at).take(n).for_each(|c| *c = v);
            }
            let start = std::time::Instant::now();
            triage(&b);
            slowest = slowest.max(start.elapsed());
        }
    }
    let noise: Vec<u8> = (0..1 << 20).map(|_| next() as u8).collect();
    triage(&noise);
    let t = analyse(&noise, Image::raw(&noise, 0x1000, firefly_ir::Abi::SysV).ok().as_ref(), &Options::default());
    // Chance gives a few constants of 32 bits, but nothing that is called sure.
    assert!(t.api_hashes.iter().all(|h| !h.sure), "{:?}", t.api_hashes);
    assert!(slowest.as_secs() < 20, "{slowest:?}");
}
