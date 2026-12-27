//! The loaders: the same as the `object` crate says, and nothing worse than an error for damaged files.

use std::collections::BTreeSet;
use std::path::Path;
use std::time::{Duration, Instant};

use firefly_ir::interp::mix;
use firefly_lift::{Format, Image, Limits, SymbolKind, cfg, functions, lift};
use object::{Object, ObjectSection, ObjectSegment, ObjectSymbol};

fn samples() -> Vec<(String, Vec<u8>)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus/bin");
    let mut out: Vec<(String, Vec<u8>)> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .map(|p| (p.file_name().unwrap().to_string_lossy().into(), std::fs::read(&p).unwrap()))
        .collect();
    out.sort();
    out
}

/// The part of a fat file that is taken.
fn slice<'a>(image: &Image, data: &'a [u8]) -> &'a [u8] {
    &data[image.offset as usize..]
}

/// Files that `FIREFLY_FILES` names, separated by colons, are compared as well.
fn name_of(n: object::NameOrOrdinal<&[u8]>) -> Option<String> {
    n.name().map(|n| String::from_utf8_lossy(n).into())
}

#[test]
fn same_as_object() {
    let mut files = samples();
    if let Some(more) = std::env::var_os("FIREFLY_FILES") {
        files.extend(std::env::split_paths(&more).map(|p| (p.display().to_string(), std::fs::read(&p).unwrap())));
    }
    for (name, data) in files {
        let ours = Image::parse(&data).unwrap_or_else(|e| panic!("{name}: {e}"));
        let theirs = object::File::parse(slice(&ours, &data)).unwrap();
        let macho = ours.format == Format::MachO;
        let plain = |n: &str| if macho { n.strip_prefix('_').unwrap_or(n).to_string() } else { n.to_string() };

        // For Mach-O object has the offset that is in the file.
        let start = theirs.entry() + if macho { ours.base } else { 0 };
        assert_eq!(ours.entry.unwrap_or(0), start, "{name}: entry");
        let base = if ours.format == Format::Pe { theirs.relative_address_base() } else { ours.base };
        assert_eq!(ours.base, base, "{name}: base");

        let a: Vec<_> = ours.sections.iter().map(|s| (s.name.clone(), s.addr, s.size)).collect();
        for s in theirs.sections() {
            let want = (s.name().unwrap().to_string(), s.address(), s.size());
            // Sections that are not in memory have no place here.
            if s.kind() == object::SectionKind::Metadata || want.1 == 0 {
                continue;
            }
            // A PE section is as long in memory as its header says; object gives the smaller of the two sizes.
            let found =
                a.iter().any(|o| o.0 == want.0 && o.1 == want.1 && (o.2 == want.2 || ours.format == Format::Pe));
            assert!(found, "{name}: section {want:x?} is missing in {a:x?}");
        }
        for s in theirs.segments() {
            if s.size() > 0 && s.name() != Ok(Some("__PAGEZERO")) {
                let ok = ours.segments.iter().any(|o| o.addr == s.address() && o.size >= s.size());
                assert!(ok, "{name}: segment {:#x} is missing", s.address());
            }
        }

        let text = |s: &object::Symbol| s.kind() == object::SymbolKind::Text && s.is_definition();
        let want: BTreeSet<(String, u64)> = theirs
            .symbols()
            .chain(theirs.dynamic_symbols())
            .filter(|s| text(s) && ours.is_code(s.address()) && s.name() != Ok("__mh_execute_header"))
            .map(|s| (plain(s.name().unwrap()), s.address()))
            .collect();
        let got: BTreeSet<(String, u64)> =
            ours.symbols.iter().filter(|s| s.kind == SymbolKind::Function).map(|s| (s.name.clone(), s.addr)).collect();
        let missing: Vec<_> = want.difference(&got).collect();
        assert!(missing.is_empty(), "{name}: function symbols {missing:x?}");

        let want: BTreeSet<String> =
            theirs.imports().unwrap().filter_map(|i| Some(plain(&name_of(i.unwrap().name())?))).collect();
        let got: BTreeSet<String> = ours.imports.iter().map(|i| i.name.clone()).collect();
        // object does not read the table of delayed imports.
        let missing: Vec<_> = want.difference(&got).collect();
        assert!(missing.is_empty(), "{name}: imports {missing:?}, have {got:?}");
        let more: Vec<_> = got.difference(&want).collect();
        assert!(more.is_empty() || !name.starts_with("suspect."), "{name}: more imports: {more:?}");

        let want: BTreeSet<(String, u64)> = theirs
            .exports()
            .unwrap()
            .map(|e| e.unwrap())
            .filter_map(|e| match e.target() {
                object::ExportTarget::Address { address: a } => Some((plain(&name_of(e.name())?), a)),
                _ => None,
            })
            .collect();
        let got: BTreeSet<(String, u64)> = ours.exports.iter().map(|e| (e.name.clone(), e.addr)).collect();
        let missing: Vec<_> = want.difference(&got).collect();
        assert!(missing.is_empty(), "{name}: exports {missing:x?}");
    }
}

fn text_at(image: &Image, at: u64) -> String {
    let mut out = String::new();
    let mut b = [0];
    for a in at..at.saturating_add(80) {
        if image.read(a, &mut b).is_none() || b[0] == 0 {
            break;
        }
        out.push(b[0].into());
    }
    out
}

/// A table of pointers to strings, which every format fills in its own way when the program is loaded.
#[test]
fn pointers_are_filled_in() {
    let first = b"http://update.example.com/gate.php";
    let mut count = 0;
    for (name, data) in samples() {
        let image = Image::parse(&data).unwrap();
        let part = slice(&image, &data);
        let Some(at) = part.windows(first.len()).position(|w| w == first) else { continue };
        let at = image.addr_of(at as u64).unwrap_or_else(|| panic!("{name}: the string is nowhere"));
        let table = image.segments.iter().find_map(|s| {
            (s.addr..s.addr + s.size).step_by(8).find(|a| {
                // The address is in the header of a section, too, but there the next one is not.
                let mut b = [0; 16];
                image.read(*a, &mut b).is_some()
                    && u64::from_le_bytes(b[..8].try_into().unwrap()) == at
                    && text_at(&image, u64::from_le_bytes(b[8..].try_into().unwrap()))
                        == "https://cdn.example.net/a/b.bin"
            })
        });
        let table = table.unwrap_or_else(|| panic!("{name}: no pointer to {at:#x}"));
        let get = |n: u64| {
            let mut b = [0; 8];
            image.read(table + n * 8, &mut b).unwrap();
            text_at(&image, u64::from_le_bytes(b))
        };
        assert_eq!(get(2), "192.0.2.44:8443", "{name}");
        assert_eq!(get(8), "Global\\FireflySampleMutex", "{name}");
        assert_eq!(get(11), "bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4", "{name}");
        count += 1;
    }
    assert_eq!(count, 9, "samples with the table");
}

#[test]
fn imports_have_their_slots() {
    for (name, want) in [
        ("suspect.elf", "mprotect"),
        ("sectionless.elf", "mprotect"),
        ("relr.elf", "mprotect"),
        ("suspect.macho", "mprotect"),
        ("chained.macho", "mprotect"),
        ("fat.macho", "mprotect"),
        ("suspect.exe", "VirtualProtect"),
        ("delay.exe", "VirtualProtect"),
    ] {
        let data = samples().into_iter().find(|s| s.0 == name).unwrap().1;
        let image = Image::parse(&data).unwrap();
        let i = image.imports.iter().find(|i| i.name == want).unwrap_or_else(|| panic!("{name}: no {want}"));
        assert_eq!(image.import_at_slot(i.slot.unwrap()), Some(want), "{name}");
        assert!(i.library.is_some() || name.ends_with("elf"), "{name}");
        // The call in the code goes to it by name.
        let calls: BTreeSet<String> = functions(&image)
            .iter()
            .filter(|f| !f.stub)
            .filter_map(|f| cfg(&image, f.addr, &Limits::default()).ok())
            .flat_map(|c| c.calls)
            .filter_map(|c| c.name)
            .collect();
        assert!(calls.contains(want), "{name}: {calls:?}");
    }
}

/// Damaged files. `FIREFLY_FUZZ` is how many of each sample, in place of 60.
#[test]
fn damaged_files() {
    let rounds: u64 = std::env::var("FIREFLY_FUZZ").ok().and_then(|n| n.parse().ok()).unwrap_or(60);
    let limits = Limits { blocks: 200, insns: 2000, steps: 20_000, ..Limits::default() };
    let mut parsed = 0;
    let mut worst = (Duration::ZERO, String::new());
    for (name, data) in samples() {
        // Obfuscated ones have the same headers.
        if data.len() > 20_000 && name != "fat.macho" {
            continue;
        }
        for round in 0..rounds {
            let mut n = mix(round ^ (data.len() as u64) << 32);
            let mut next = |below: u64| {
                n = mix(n);
                n % below.max(1)
            };
            let mut d = data.clone();
            for _ in 0..=next(4) {
                let len = d.len() as u64;
                // Mostly in the headers and tables, half of the time a field of some width.
                let area = [0x200, 0x600, len, len][next(4) as usize].min(len);
                let at = next(area) as usize;
                match next(6) {
                    0 => d[at] ^= 1 << next(8),
                    1 => d[at] = next(256) as u8,
                    2 => {
                        let v = [0, 1, u32::MAX, 0x7fff_ffff, 0x8000_0000, 0x1000][next(6) as usize];
                        let at = at & !3;
                        d.iter_mut().skip(at).take(4).zip(v.to_le_bytes()).for_each(|(a, b)| *a = b);
                    }
                    3 => {
                        let v = [0, u64::MAX, 1 << 63, u64::MAX - 0xfff, 1 << 32, next(u64::MAX)][next(6) as usize];
                        let at = at & !7;
                        d.iter_mut().skip(at).take(8).zip(v.to_le_bytes()).for_each(|(a, b)| *a = b);
                    }
                    4 => {
                        // One field over another.
                        let from = next(area) as usize & !3;
                        let v: Vec<u8> = d.iter().skip(from).take(4).copied().collect();
                        d.iter_mut().skip(at & !3).zip(v).for_each(|(a, b)| *a = b);
                    }
                    _ if next(3) == 0 => d.truncate(at + 1),
                    _ => {}
                }
            }
            let start = Instant::now();
            if let Ok(image) = Image::parse(&d) {
                parsed += 1;
                let all = functions(&image);
                for f in all.iter().take(1) {
                    let _ = cfg(&image, f.addr, &limits);
                    let _ = lift(&image, f.addr, &limits);
                }
                let names: usize = image.symbols.iter().map(|s| s.name.len()).sum();
                assert!(names < 1 << 26);
            }
            let took = start.elapsed();
            if took > worst.0 {
                worst = (took, format!("{name}, round {round}"));
            }
        }
    }
    println!("{parsed} could be read; the slowest took {worst:?}");
    assert!(parsed > 100);
    assert!(worst.0 < Duration::from_secs(20), "{worst:?}");
}

#[test]
fn random_bytes() {
    let mut n = 3;
    for round in 0..3000u64 {
        let magic: &[u8] =
            [&b"\x7fELF\x02\x01\x01"[..], b"MZ", b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b""][round as usize % 5];
        let mut d = magic.to_vec();
        for _ in 0..round % 300 {
            n = mix(n);
            d.extend(if n % 3 == 0 { [0; 8] } else { n.to_le_bytes() });
        }
        let _ = Image::parse(&d);
    }
}
