//! The loaders: the same as the `object` crate says, and nothing worse than an error for damaged files.

use std::collections::BTreeSet;
use std::path::Path;
use std::time::{Duration, Instant};

use firefly_ir::interp::mix;
use firefly_lift::{Arch, Format, Image, Limits, Section, SymbolKind, cfg, functions, lift, universal};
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

fn name_of(n: object::NameOrOrdinal<&[u8]>) -> Option<String> {
    n.name().map(|n| String::from_utf8_lossy(n).into())
}

/// Files that `FIREFLY_FILES` names, separated by colons, are compared as well.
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

fn sample(name: &str) -> Vec<u8> {
    samples().into_iter().find(|s| s.0 == name).unwrap_or_else(|| panic!("no {name}")).1
}

fn put(data: &mut [u8], at: u64, bytes: &[u8]) {
    data[at as usize..][..bytes.len()].copy_from_slice(bytes);
}

fn get(data: &[u8], at: u64, n: usize) -> u64 {
    data[at as usize..][..n].iter().rev().fold(0, |v, b| v << 8 | u64::from(*b))
}

/// Windows writes to places that its tables name, though nobody else may write there: a value in the file is not
/// what the program will find.
#[test]
fn what_windows_writes() {
    let data = sample("suspect.exe");
    let image = Image::parse(&data).unwrap();
    let section = |n: &str| image.sections.iter().find(|s| s.name == n).unwrap();
    let slot = (section(".rdata").addr..).step_by(8).find(|a| image.constant(*a, 24).is_some()).unwrap();
    // The table takes the place of some code.
    let table = (section(".text").addr + section(".text").size - 0x150) & !7;
    let at = image.offset_of(table).unwrap();
    let dirs = get(&data, 0x3c, 4) + 24 + 112;
    let with = |dir: u64, field: u64, value: u64, size: u32| {
        let mut d = data.clone();
        d[at as usize..][..0x148].fill(0);
        put(&mut d, at, &size.to_le_bytes());
        put(&mut d, at + field, &value.to_le_bytes());
        put(&mut d, dirs + 8 * dir, &((table - image.base) as u32).to_le_bytes());
        put(&mut d, dirs + 8 * dir + 4, &40u32.to_le_bytes());
        Image::parse(&d).unwrap()
    };
    // The number of the thread-local storage; the cookie; the checks of indirect calls of three generations.
    for (dir, field) in
        [(9, 16), (10, 0x58), (10, 0x70), (10, 0x78), (10, 0x118), (10, 0x120), (10, 0x128), (10, 0x138)]
    {
        let after = with(dir, field, slot + 8, 0x148);
        assert!(after.constant(slot, 8).is_some() && after.constant(slot + 16, 8).is_some());
        assert_eq!(after.constant(slot + 8, 8), None, "directory {dir}, field {field:#x}");
        assert_eq!(after.constant(slot + 15, 1), None);
    }
    // An older table that ends before the field.
    assert!(with(10, 0x70, slot + 8, 0x70).constant(slot + 8, 8).is_some());
    // Code for two processors.
    let both = with(10, 0xc8, slot, 0x148);
    assert_eq!(both.arch, Arch::Arm64);
    assert!(lift(&both, section(".text").addr, &Limits::default()).unwrap_err().reason.contains("only x86-64"));
    // Behind the bytes of the file.
    let mut d = data.clone();
    let head = (0..).map(|i| dirs + 128 + 40 * i).find(|a| data[*a as usize..].starts_with(b".rdata")).unwrap();
    let raw = get(&data, head + 16, 4);
    put(&mut d, head + 8, &(raw as u32 + 64).to_le_bytes());
    let longer = Image::parse(&d).unwrap();
    let end = section(".rdata").addr + raw;
    assert!(longer.constant(end - 8, 8).is_some() && longer.constant(end - 7, 8).is_none());
}

/// The headers of the segments of an ELF file: where each is, and its type.
fn segments(data: &[u8]) -> Vec<(u64, u64)> {
    let (at, n) = (get(data, 32, 8), get(data, 56, 2));
    (0..n).map(|i| at + 56 * i).map(|p| (p, get(data, p, 4))).collect()
}

/// What the dynamic linker of Linux writes, and when memory is sealed.
#[test]
fn what_the_dynamic_linker_writes() {
    let data = sample("suspect.elf");
    let image = Image::parse(&data).unwrap();
    let segment = |t: u64| segments(&data).into_iter().find(|s| s.1 == t).unwrap().0;
    let (dynamic, relro) = (segment(2), segment(0x6474_e552));
    let list = get(&data, dynamic + 16, 8);
    // The place of the value for a tag: its address, and where it is in the file.
    let value = |tag: u64| {
        let word = |a: u64| get(&data, image.offset_of(a).unwrap(), 8);
        let a = (list..).step_by(16).find(|a| word(*a) == tag).unwrap() + 8;
        (a, image.offset_of(a).unwrap())
    };
    let strings = value(5).0;
    assert!(image.constant(strings, 8).is_some());
    // DT_DEBUG: 0 in the file.
    assert!(image.constant(value(21).0 - 8, 8).is_some());
    assert_eq!(image.constant(value(21).0, 8), None);
    // The global offset table, moved to where nobody may write.
    let quiet = image.sections.iter().find(|s| s.name == ".rodata").map(|s| (s.addr + 7) & !7).unwrap();
    let mut d = data.clone();
    put(&mut d, value(3).1, &quiet.to_le_bytes());
    let moved = Image::parse(&d).unwrap();
    let known: Vec<bool> = (0..4).map(|i| moved.constant(quiet + 8 * i, 8).is_some()).collect();
    assert_eq!(known, [true, false, false, true]);
    assert!(image.constant(quiet, 32).is_some());

    let sealed = |at: u64, bytes: &[u8]| {
        let mut d = data.clone();
        put(&mut d, at, bytes);
        let i = Image::parse(&d).unwrap();
        assert_eq!(i.imports.len(), image.imports.len());
        i.constant(strings, 8).is_some()
    };
    assert!(sealed(0, b"\x7f"));
    // A program that starts itself seals its data itself, after it has changed some of it.
    assert!(!sealed(segment(3), &[0; 4]));
    // A function of the program is asked for an address before that.
    let table = image.offset_of(get(&data, value(7).1, 8)).unwrap();
    assert_eq!(get(&data, table + 8, 8), 8);
    assert!(!sealed(table + 8, &[37]));
    // A range that does not end with a page.
    let size = get(&data, relro + 40, 8);
    assert!(!sealed(relro + 40, &(size - 8).to_le_bytes()));
    // Another place in the file for the dynamic section than for its address.
    let mut d = data.clone();
    put(&mut d, dynamic + 8, &0x40u64.to_le_bytes());
    let other = Image::parse(&d).unwrap();
    assert!(other.notes.iter().any(|n| n.contains("dynamic section")), "{:?}", other.notes);
    assert_eq!(other.imports.len(), image.imports.len());
    assert!(image.notes.is_empty(), "{:?}", image.notes);
    // No dynamic section: nobody but the program itself can seal anything.
    let mut d = data.clone();
    put(&mut d, dynamic, &[0; 4]);
    assert_eq!(Image::parse(&d).unwrap().constant(strings, 8), None);
}

/// Of a file for several processors one program is read, and nobody can take it for all of them.
#[test]
fn the_other_parts_of_a_universal_file_are_named() {
    use object::read::macho::{FatArch, MachOFatFile32};
    let data = sample("fat.macho");
    let image = Image::parse(&data).unwrap();
    let theirs = MachOFatFile32::parse(&*data).unwrap();
    let theirs: Vec<_> = theirs.arches().iter().map(|a| (u64::from(a.offset()), u64::from(a.size()))).collect();
    let ours = universal(&data).unwrap();
    assert_eq!(ours.parts.iter().map(|p| (p.offset, p.size)).collect::<Vec<_>>(), theirs);
    assert_eq!((ours.header, ours.parts.len()), (8 + 2 * 20, 2));
    let other = ours.parts.iter().find(|p| p.offset != image.offset).unwrap();
    assert_eq!((image.arch, other.arch), (Arch::X86_64, Arch::Arm64));
    let note = format!(
        "part 2 of 2 of a universal file, at offset {:#x}; not looked at: part 1 (arm64) at {:#x} with {} bytes",
        image.offset, other.offset, other.size
    );
    assert_eq!(image.notes, [note]);
    // A file for one processor has no such table, and a Java class file another one.
    assert!(universal(&sample("plain-O2.macho")).is_err());
    assert!(universal(&[0xca, 0xfe, 0xba, 0xbe, 0, 0, 0, 65]).is_err());
}

/// Memory is mapped in pages. A segment that ends in the page where the next one begins is not what it seems.
#[test]
fn two_segments_in_one_page() {
    let data = sample("plain-O2.elf");
    let image = Image::parse(&data).unwrap();
    let loads: Vec<u64> = segments(&data).into_iter().filter(|s| s.1 == 1).map(|s| s.0).collect();
    let spare = segments(&data).into_iter().find(|s| s.1 == 0x6474_e551).unwrap().0;
    let (first, code) = (image.segments[0].addr, image.segments[1].addr);
    assert!(image.constant(first, 16).is_some());
    let f = functions(&image).into_iter().find(|f| f.name == "self_test").unwrap().addr;
    assert!(lift(&image, f, &Limits::default()).is_ok());
    // Longer, into the page of the code: which bytes are there depends on who maps last.
    let mut d = data.clone();
    let long = (code & !0xfff) + 0x100 - first;
    for field in [32, 40] {
        put(&mut d, loads[0] + field, &long.to_le_bytes());
    }
    let i = Image::parse(&d).unwrap();
    assert!(i.notes.iter().any(|n| n.contains("one page")), "{:?}", i.notes);
    assert_eq!(i.read(code, &mut [0; 8]), None);
    assert!(i.constant(first, 16).is_some());
    assert!(lift(&i, code, &Limits::default()).is_err());
    // Cut in two, the second half writable: the same bytes, but they can change.
    let mut d = data.clone();
    for field in [32, 40] {
        put(&mut d, loads[0] + field, &0x100u64.to_le_bytes());
    }
    let head = data[loads[0] as usize..][..56].to_vec();
    put(&mut d, spare, &head);
    put(&mut d, spare + 4, &[6]);
    for (field, v) in [(8, 0x100), (16, first + 0x100), (32, 0x80), (40, 0x80)] {
        put(&mut d, spare + field, &u64::to_le_bytes(v));
    }
    let i = Image::parse(&d).unwrap();
    assert!(i.read(first, &mut [0; 16]).is_some() && i.constant(first, 16).is_none());
}

/// Only dyld makes the constants of a Mach-O file read-only, once it has filled in the pointers.
#[test]
fn what_dyld_seals() {
    for name in ["suspect.macho", "chained.macho"] {
        let data = sample(name);
        let image = Image::parse(&data).unwrap();
        let s = image.segments.iter().find(|s| s.name == "__DATA_CONST").unwrap();
        let known = |i: &Image| (s.addr..s.addr + s.size.min(256)).step_by(8).any(|a| i.constant(a, 8).is_some());
        assert!(known(&image), "{name}");
        let (mut at, count) = (32, get(&data, 16, 4));
        for _ in 0..count {
            if get(&data, at, 4) == 0xe {
                break;
            }
            at += get(&data, at + 4, 4);
        }
        // Another number for the command that names dyld.
        let mut d = data.clone();
        put(&mut d, at, &0x1bu32.to_le_bytes());
        assert!(!known(&Image::parse(&d).unwrap()), "{name}");
        // Another name for one of the sections: a list that the Objective-C runtime may change. Its header begins with
        // the name, and that of the segment comes 16 bytes later.
        let words = |x: &Section| (x.addr..x.addr + x.size - 7).step_by(8);
        let some = |x: &&Section| s.contains(x.addr) && x.size >= 8 && words(x).any(|a| image.constant(a, 8).is_some());
        let section = image.sections.iter().find(some).unwrap();
        let names = [section.name.as_bytes(), b"\0"].concat();
        let head = (32..data.len() - 48)
            .find(|a| data[*a..].starts_with(&names) && data[a + 16..].starts_with(b"__DATA_CONST\0"))
            .unwrap();
        let mut d = data.clone();
        put(&mut d, head as u64, b"__objc_classlist");
        let lists = Image::parse(&d).unwrap();
        assert!(words(section).all(|a| lists.constant(a, 8).is_none()), "{name}");
    }
}

/// Compilers for macOS put tables of jumps between the functions, and the file says where. No instructions are read there.
#[test]
fn tables_between_the_functions() {
    use object::macho::{DataInCodeEntry, LC_DATA_IN_CODE, LinkeditDataCommand, MachHeader64};
    use object::read::macho::MachHeader;
    let mut found = 0;
    for (name, data) in samples() {
        let image = Image::parse(&data).unwrap();
        if image.format != Format::MachO {
            continue;
        }
        let data = slice(&image, &data);
        let head = MachHeader64::<object::Endianness>::parse(data, 0).unwrap();
        let end = head.endian().unwrap();
        let mut commands = head.load_commands(end, data, 0).unwrap();
        while let Some(c) = commands.next().unwrap() {
            if c.cmd() != LC_DATA_IN_CODE {
                continue;
            }
            let list = c.data::<LinkeditDataCommand<object::Endianness>>().unwrap().data(end, data).unwrap();
            let list = object::pod::slice_from_bytes::<DataInCodeEntry<object::Endianness>>(list, list.len() / 8);
            for e in list.unwrap().0 {
                let from = image.base + u64::from(e.offset.get(end));
                let to = from + u64::from(e.length.get(end));
                assert!(image.is_code(from - 1) && image.is_code(to), "{name}");
                assert!((from..to).all(|a| image.is_table(a) && !image.is_code(a)), "{name}");
                assert_eq!(image.constant(from, 4).map(|b| b.len()), Some(4), "{name}");
                found += 1;
            }
        }
    }
    assert!(found >= 4, "{found}");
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
