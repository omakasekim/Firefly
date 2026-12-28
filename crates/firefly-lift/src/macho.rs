//! Mach-O: what dyld looks at, with both ways of writing pointers (bind opcodes and chained fixups).
//! One leading underscore is taken off every name, so that `printf` is `printf` in all formats.

use std::collections::{BTreeMap, BTreeSet};

use crate::image::{
    Arch, Export, Fix, Format, How, Image, Import, Kind, LoadError, MAX_FIXES, MAX_NAME, Section, Segment, Symbol,
    SymbolKind, bad,
};
use crate::read::Reader;

const X86_64: u32 = 0x0100_0007;
const ARM64: u32 = 0x0100_000c;

/// A file with programs for several processors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Universal {
    /// How long the table at the beginning is.
    pub header: u64,
    pub parts: Vec<Part>,
}

/// One program in it, as the table names it: it may go past the end of the file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    pub arch: Arch,
    pub offset: u64,
    pub size: u64,
}

fn arch(cpu: u32) -> Arch {
    match cpu {
        X86_64 => Arch::X86_64,
        7 => Arch::X86,
        ARM64 => Arch::Arm64,
        c => Arch::Other(c),
    }
}

/// The table of a universal file.
pub fn universal(data: &[u8]) -> Result<Universal, LoadError> {
    let r = Reader::new(data);
    let wide = match r.u32_be(0) {
        Some(0xcafe_babe) => false,
        Some(0xcafe_babf) => true,
        _ => return bad("not a universal file"),
    };
    let n = u64::from(r.u32_be(4).unwrap_or(0));
    // A Java class file has the same magic and its version here, which is 45 or more.
    if n == 0 || n > 40 {
        return bad("neither ELF, Mach-O nor PE (perhaps a Java class file)");
    }
    let step = if wide { 32 } else { 20 };
    let mut parts = Vec::new();
    for at in (0..n).map(|i| 8 + i * step) {
        let place = if wide {
            r.u64_be(at + 8).zip(r.u64_be(at + 16))
        } else {
            r.u32_be(at + 8).map(u64::from).zip(r.u32_be(at + 12).map(u64::from))
        };
        let (Some(cpu), Some((offset, size))) = (r.u32_be(at), place) else {
            return bad("the header of the universal file is cut short");
        };
        parts.push(Part { arch: arch(cpu), offset, size });
    }
    Ok(Universal { header: 8 + n * step, parts })
}

/// Takes the x86-64 part of a universal file, or else the first one, and says which others there are.
pub fn parse_fat(data: &[u8]) -> Result<Image, LoadError> {
    let parts = universal(data)?.parts;
    let k = parts.iter().position(|p| p.arch == Arch::X86_64).unwrap_or(0);
    let Part { offset, size, .. } = parts[k];
    let Some(slice) = Reader::new(data).slice(offset, size) else {
        return bad("a part of the universal file goes past its end");
    };
    if !matches!(Reader::new(slice).u32(0), Some(0xfeed_facf | 0xfeed_face)) {
        return bad("a part of the universal file is not Mach-O");
    }
    let mut img = parse(slice)?;
    img.offset = offset;
    let name = |(i, p): (usize, &Part)| format!("part {} ({}) at {:#x} with {} bytes", i + 1, p.arch, p.offset, p.size);
    let others: Vec<String> = parts.iter().enumerate().filter(|(i, _)| *i != k).map(name).collect();
    let mut note = format!("part {} of {} of a universal file, at offset {offset:#x}", k + 1, parts.len());
    if !others.is_empty() {
        note += &format!("; not looked at: {}", others.join(", "));
    }
    // The first one, so that no number of other notes keeps it out.
    img.notes.insert(0, note);
    Ok(img)
}

fn plain(name: String) -> String {
    match name.strip_prefix('_') {
        Some(n) if !n.is_empty() => n.into(),
        _ => name,
    }
}

fn library(img: &Image, ordinal: i64) -> Option<String> {
    img.libraries.get(usize::try_from(ordinal).ok()?.checked_sub(1)?).cloned()
}

/// An import whose address is written to `slot`.
fn bind(img: &mut Image, slot: u64, name: &str, ordinal: i64, addend: u64) -> Result<(), LoadError> {
    img.fix(slot, Fix::Unknown)?;
    if addend == 0 && img.take_name(name) {
        let library = library(img, ordinal);
        img.imports.push(Import { name: name.into(), library, slot: Some(slot), delayed: false });
    }
    Ok(())
}

pub fn parse(data: &[u8]) -> Result<Image, LoadError> {
    let r = Reader::new(data);
    let wide = r.u32(0) == Some(0xfeed_facf);
    let mut img = Image::empty(Format::MachO, data);
    let short = || LoadError("the Mach-O header is cut short".into());
    let cpu = r.u32(4).ok_or_else(short)?;
    img.arch = arch(cpu);
    img.kind = match r.u32(12).ok_or_else(short)? {
        1 => Kind::Object,
        2 => Kind::Executable,
        6 | 8 => Kind::Library,
        11 => Kind::Driver,
        _ => Kind::Other,
    };
    let (count, size) = (r.u32(16).ok_or_else(short)?, r.u32(20).ok_or_else(short)?);
    let start = if wide { 32 } else { 28 };
    let limit = start + u64::from(size);
    if limit > r.len() {
        return bad("the load commands go past the end of the file");
    }
    let (mut symtab, mut main, mut pc, mut starts, mut trie, mut chained, mut info, mut old, mut linker) =
        (None, None, None, None, None, None, None, false, false);
    let mut tables = None;
    let mut stubs = Vec::new();
    let mut at = start;
    // The segments as the fixups count them, those left out below as well.
    let mut table: Vec<(u64, u64)> = Vec::new();
    for _ in 0..count {
        let (Some(cmd), Some(len)) = (r.u32(at), r.u32(at + 4)) else { return bad("a load command is cut short") };
        let end = at + u64::from(len);
        if len < 8 || end > limit {
            return bad("a load command has an impossible size");
        }
        let c = r.part(at, len.into());
        let pair = |a: u64| c.u32(a).map(u64::from).zip(c.u32(a + 4).map(u64::from));
        let word = |a64: u64, a32: u64| if wide { c.u64(a64) } else { c.u32(a32).map(u64::from) };
        match cmd {
            0x19 | 1 => segment(&mut img, &c, wide, &mut table, &mut stubs)?,
            2 => symtab = pair(8).zip(pair(16)),
            // Relocations for the linker of old: which pointers they change is not worked out.
            0xb => old = c.u32(68).unwrap_or(0) > 0 || c.u32(76).unwrap_or(0) > 0,
            0xc | 0x20 | 0x8000_0018 | 0x8000_001f | 0x8000_0023 => {
                let name = c.u32(8).and_then(|o| c.text(o.into(), MAX_NAME)).unwrap_or_default();
                img.libraries.push(name);
            }
            0x8000_0028 => main = c.u64(8),
            0xe => linker = true,
            // The program counter in the state of the first thread.
            5 => {
                pc = match c.u32(8) {
                    Some(4) if wide => word(16 + 16 * 8, 0),
                    Some(6) if wide => word(16 + 32 * 8, 0),
                    Some(1) if !wide => c.u32(16 + 40).map(u64::from),
                    _ => None,
                }
            }
            0x26 => starts = pair(8),
            0x29 => tables = pair(8),
            0x21 | 0x2c => {
                if let (Some((off, n)), Some(1..)) = (pair(8), c.u32(16)) {
                    img.note("a part of the code is encrypted");
                    if let Some(a) = img.addr_of(off) {
                        img.copied.add(a, n);
                    }
                }
            }
            0x22 | 0x8000_0022 => {
                info = Some((pair(16), pair(24), pair(32)));
                trie = pair(40);
            }
            0x8000_0033 => trie = pair(8),
            0x8000_0034 => chained = pair(8),
            _ => {}
        }
        at = end;
    }
    // It is dyld that takes the right to write away. Where it does not load the file nobody does.
    if !(img.kind == Kind::Library || img.kind == Kind::Executable && linker) {
        img.sealed.clear();
    }
    let text = img.segments.iter().find(|s| s.name == "__TEXT").map(|s| s.addr);
    img.base = text.or_else(|| img.segments.iter().map(|s| s.addr).min()).unwrap_or(0);
    let base = img.base;
    img.entry = match main {
        Some(off) => text.and_then(|t| t.checked_add(off)),
        None => pc,
    };

    if let Some((off, n)) = starts {
        let s = r.part(off, n);
        let (mut p, mut a) = (0, base);
        while let Some((d, next)) = s.uleb(p) {
            if d == 0 || img.starts.len() >= MAX_FIXES {
                break;
            }
            a = a.wrapping_add(d);
            p = next;
            img.starts.push((a, 0, How::Unwind));
        }
    }
    if let Some((off, n)) = tables.filter(|_| img.kind != Kind::Object) {
        let list = r.part(off, n);
        for k in (0..list.len()).step_by(8).take(MAX_FIXES) {
            let (Some(from), Some(size)) = (list.u32(k), list.u16(k + 4)) else { break };
            if let Some(a) = img.addr_of(from.into()) {
                img.tables.add(a, size.into());
                img.begins.insert(a);
            }
        }
    }
    if img.kind != Kind::Object {
        if let Some((off, n)) = chained {
            chains(&mut img, r.part(off, n), &table)?;
        }
        if let Some((normal, weak, lazy)) = info {
            for (k, range) in [normal, weak, lazy].into_iter().enumerate() {
                let Some((off, n)) = range else { continue };
                opcodes(&mut img, r.part(off, n), &table, k == 2)?;
            }
        }
    }
    if old {
        img.note("relocations of the old kind: the data they may change is not read");
        img.segments.iter().filter(|s| !s.exec).for_each(|s| img.copied.add(s.addr, s.size));
    }
    if let Some(((symoff, nsyms), (stroff, strsize))) = symtab {
        symbols(&mut img, &r, wide, symoff, nsyms, r.part(stroff, strsize));
    }
    if let Some((off, n)) = trie {
        exports(&mut img, r.part(off, n));
    }
    img.name_stubs(&stubs);
    Ok(img)
}

fn segment(
    img: &mut Image,
    c: &Reader,
    wide: bool,
    table: &mut Vec<(u64, u64)>,
    stubs: &mut Vec<(u64, u64, u64)>,
) -> Result<(), LoadError> {
    let short = || LoadError("a segment command is cut short".into());
    let word = |a64: u64, a32: u64| if wide { c.u64(a64) } else { c.u32(a32).map(u64::from) }.ok_or_else(short);
    let name = c.text(8, 16).ok_or_else(short)?;
    let (addr, size) = (word(24, 24)?, word(32, 28)?);
    let (offset, file_size) = (word(40, 32)?, word(48, 36)?);
    let field = |k: u64| c.u32(if wide { 56 } else { 40 } + 4 * k).ok_or_else(short);
    let (prot, sections, flags) = (field(1)?, u64::from(field(2)?), field(3)?);
    if addr.checked_add(size).is_none() || file_size > size {
        return bad(format!("segment {name} has impossible sizes"));
    }
    if table.len() == 256 {
        return bad("more than 256 segments");
    }
    table.push((addr, size));
    let object = img.kind == Kind::Object;
    if prot != 0 || file_size != 0 {
        if Reader::new(&img.data).slice(offset, file_size).is_none() {
            img.note(format!("segment {name} goes past the end of the file"));
        }
        // SG_READ_ONLY: dyld takes the right to write away once the pointers are in.
        if flags & 0x10 != 0 {
            img.sealed.add(addr, size);
        }
        let (read, write, exec) = (prot & 1 != 0, prot & 2 != 0, prot & 4 != 0);
        img.segments.push(Segment { name, addr, size, offset, file_size, read, write, exec });
    }
    let (head, step) = if wide { (72, 80) } else { (56, 68) };
    for i in 0..sections {
        let at = head + i * step;
        if c.slice(at, step).is_none() {
            return bad("the sections of a segment go past its load command");
        }
        let (sect, seg) = (c.text(at, 16).ok_or_else(short)?, c.text(at + 16, 16).ok_or_else(short)?);
        let (addr, size, tail) = if wide {
            (c.u64(at + 32), c.u64(at + 40), at + 48)
        } else {
            (c.u32(at + 32).map(u64::from), c.u32(at + 36).map(u64::from), at + 40)
        };
        let (addr, size) = (addr.ok_or_else(short)?, size.ok_or_else(short)?);
        let offset = u64::from(c.u32(tail).ok_or_else(short)?);
        let flags = c.u32(tail + 16).ok_or_else(short)?;
        let step = u64::from(c.u32(tail + 24).ok_or_else(short)?);
        let exec = flags & 0x8000_0400 != 0;
        if flags & 0xff == 8 && step > 0 && !object {
            stubs.push((addr, size, step));
        }
        // The Objective-C runtime changes lists of methods and classes, also in memory that is read-only otherwise. The
        // names in the segment of the code stay as they are.
        if prot & 2 != 0 && sect.starts_with("__objc") {
            img.loose.add(addr, size);
        }
        img.sections.push(Section {
            name: if object { format!("{seg},{sect}") } else { sect },
            addr,
            size,
            offset,
            // Zero-filled sections have no bytes in the file.
            file_size: if matches!(flags & 0xff, 1 | 12 | 18) { 0 } else { size },
            read: true,
            write: prot & 2 != 0 && !exec,
            exec,
        });
    }
    Ok(())
}

fn symbols(img: &mut Image, r: &Reader, wide: bool, off: u64, n: u64, strings: Reader) {
    let step = if wide { 16 } else { 12 };
    let known: BTreeSet<String> = img.imports.iter().map(|i| i.name.clone()).collect();
    for i in 0..n {
        let at = off + i * step;
        let (Some(name), Some(ty), Some(sect), Some(desc)) = (r.u32(at), r.u8(at + 4), r.u8(at + 5), r.u16(at + 6))
        else {
            img.note("the symbols go past the end of the file");
            break;
        };
        let value = if wide { r.u64(at + 8) } else { r.u32(at + 8).map(u64::from) };
        let Some(value) = value else { break };
        // Not the entries for debuggers.
        if ty & 0xe0 != 0 {
            continue;
        }
        let Some(name) = strings.text(name.into(), MAX_NAME).filter(|n| !n.is_empty()).map(plain) else { continue };
        match ty & 0x0e {
            0 if ty & 1 != 0 && value == 0 && !known.contains(&name) => {
                if !img.take_name(&name) {
                    break;
                }
                let library = library(img, (desc >> 8).into());
                img.imports.push(Import { name, library, slot: None, delayed: false });
            }
            0x0e if img.kind != Kind::Object => {
                if !img.take_name(&name) {
                    break;
                }
                let exec = usize::from(sect)
                    .checked_sub(1)
                    .and_then(|k| img.sections.get(k))
                    .is_some_and(|s| s.exec && value.wrapping_sub(s.addr) < s.size);
                let kind = if exec { SymbolKind::Function } else { SymbolKind::Data };
                if exec {
                    img.starts.push((value, 0, How::Symbol));
                }
                if ty & 0x11 == 1 {
                    img.exports.push(Export { name: name.clone(), addr: value });
                }
                img.symbols.push(Symbol { name, addr: value, size: 0, kind });
            }
            _ => {}
        }
    }
}

/// Walks the trie of exported names. Every node is visited once.
fn exports(img: &mut Image, t: Reader) {
    let known: BTreeSet<u64> = img.exports.iter().map(|e| e.addr).collect();
    let mut seen = BTreeSet::from([0]);
    let mut stack = vec![(0u64, String::new())];
    let mut text = 0usize;
    while let Some((at, name)) = stack.pop() {
        let Some((n, body)) = t.uleb(at) else { continue };
        if n > 0
            && let Some((flags, p)) = t.uleb(body)
        {
            // Not what is passed on from another library, and not absolute or thread-local.
            if flags & 0xb == 0
                && let Some((v, _)) = t.uleb(p)
            {
                let addr = img.base.wrapping_add(v);
                if !known.contains(&addr) && img.take_name(&name) {
                    if img.is_code(addr) {
                        img.starts.push((addr, 0, How::Export));
                    }
                    img.exports.push(Export { name: plain(name.clone()), addr });
                }
            }
        }
        let Some(kids) = body.checked_add(n) else { continue };
        let Some(count) = t.u8(kids) else { continue };
        let mut p = kids + 1;
        for _ in 0..count {
            let Some(edge) = t.text(p, MAX_NAME) else { break };
            // The length in the file: replaced bytes would change that of the text.
            let raw = t.part(p, MAX_NAME);
            let len = (0..raw.len()).find(|i| raw.u8(*i) == Some(0)).unwrap_or(raw.len());
            let Some((child, next)) = t.uleb(p + len + 1) else { break };
            p = next;
            text += name.len() + edge.len();
            if text > crate::image::MAX_NAME_BYTES || name.len() as u64 > MAX_NAME {
                img.note("the exports are damaged or too many: the rest is left out");
                return;
            }
            if seen.insert(child) {
                stack.push((child, format!("{name}{edge}")));
            }
        }
    }
}

/// Chained fixups: in every page a list of pointers, each with the distance to the next.
fn chains(img: &mut Image, t: Reader, table: &[(u64, u64)]) -> Result<(), LoadError> {
    let short = || LoadError("the chained fixups are damaged".into());
    let u32_ = |a: u64| t.u32(a).ok_or_else(short);
    let (starts, imports, names) = (u64::from(u32_(4)?), u64::from(u32_(8)?), u64::from(u32_(12)?));
    let (count, format) = (u64::from(u32_(16)?), u32_(20)?);
    if u32_(24)? != 0 {
        return bad("the names of the chained fixups are compressed");
    }
    // Name, library and addend of one import.
    let import = |i: u64| -> Option<(String, i64, u64)> {
        if i >= count {
            return None;
        }
        let ordinal = |v: u32| if v & 0xff > 0xf0 { i64::from(v as u8 as i8) } else { i64::from(v & 0xff) };
        let (name, ord, add) = match format {
            1 | 2 => {
                let at = imports + i * if format == 1 { 4 } else { 8 };
                let v = t.u32(at)?;
                (u64::from(v >> 9), ordinal(v), if format == 2 { t.u32(at + 4)? as i32 as u64 } else { 0 })
            }
            3 => {
                let v = t.u64(imports + i * 16)?;
                (v >> 32, i64::from(v as u16 as i16), t.u64(imports + i * 16 + 8)?)
            }
            _ => return None,
        };
        Some((plain(t.text(names + name, MAX_NAME)?), ord, add))
    };
    for k in 0..u64::from(u32_(starts)?) {
        let off = u64::from(u32_(starts + 4 + 4 * k)?);
        if off == 0 {
            continue;
        }
        let at = starts + off;
        let page = u64::from(t.u16(at + 4).ok_or_else(short)?);
        let ptr = t.u16(at + 6).ok_or_else(short)?;
        let pages = u64::from(t.u16(at + 20).ok_or_else(short)?);
        let Some((seg, seg_size)) = usize::try_from(k).ok().and_then(|k| table.get(k)).copied() else {
            return Err(short());
        };
        // 2: the target is an address, 6: a distance from the base. The others are for arm64e and 32 bits.
        if !matches!(ptr, 2 | 6) {
            if img.arch == Arch::X86_64 {
                return bad(format!("chained fixups of kind {ptr}"));
            }
            return Ok(());
        }
        for p in 0..pages {
            let first = t.u16(at + 22 + 2 * p).ok_or_else(short)?;
            if first == 0xffff {
                continue;
            }
            let mut place = p * page + u64::from(first);
            loop {
                if place >= seg_size {
                    return Err(short());
                }
                let addr = seg + place;
                let v = img.offset_of(addr).and_then(|o| Reader::new(&img.data).u64(o)).ok_or_else(short)?;
                if v >> 63 == 1 {
                    let (name, ordinal, add) = import(v & 0xff_ffff).ok_or_else(short)?;
                    bind(img, addr, &name, ordinal, add.wrapping_add(v >> 24 & 0xff))?;
                } else {
                    let target = (v & 0xf_ffff_ffff) + if ptr == 6 { img.base } else { 0 };
                    img.fix(addr, Fix::Value(target | (v >> 36 & 0xff) << 56))?;
                }
                let next = v >> 51 & 0xfff;
                if next == 0 {
                    break;
                }
                place += next * 4;
            }
        }
    }
    Ok(())
}

/// The bind opcodes of dyld before chained fixups. (Rebasing changes nothing at the address the file is linked for.)
fn opcodes(img: &mut Image, t: Reader, table: &[(u64, u64)], lazy: bool) -> Result<(), LoadError> {
    let short = || LoadError("the bind opcodes are damaged".into());
    let (mut p, mut place, mut ordinal, mut name, mut addend) = (0u64, 0u64, 0i64, String::new(), 0u64);
    // A name can be bound any number of times; remember which slots are known already (weak ones come twice).
    let mut done: BTreeMap<u64, ()> = BTreeMap::new();
    let mut count = 0;
    let mut one = |img: &mut Image, place: u64, name: &str, ordinal: i64, addend: u64| {
        count += 1;
        if count > MAX_FIXES {
            return bad("too many bindings");
        }
        if done.insert(place, ()).is_some() || img.fixes.contains_key(&place) {
            return Ok(());
        }
        bind(img, place, name, ordinal, addend)
    };
    while let Some(b) = t.u8(p) {
        p += 1;
        let imm = u64::from(b & 15);
        let mut uleb = || -> Result<u64, LoadError> {
            let (v, next) = t.uleb(p).ok_or_else(short)?;
            p = next;
            Ok(v)
        };
        match b >> 4 {
            // In the lazy table this only ends one entry.
            0 if lazy => {}
            0 => break,
            1 => ordinal = imm as i64,
            2 => ordinal = uleb()? as i64,
            3 => ordinal = if imm == 0 { 0 } else { i64::from((0xf0 | imm as u8) as i8) },
            4 => {
                let raw = t.part(p, MAX_NAME);
                let len = (0..raw.len()).find(|i| raw.u8(*i) == Some(0)).ok_or_else(short)?;
                name = plain(raw.text(0, len.max(1)).unwrap_or_default());
                p += len + 1;
            }
            5 => {}
            6 => addend = t.sleb(p).map(|(v, n)| (p = n, v as u64).1).ok_or_else(short)?,
            7 => {
                let seg = table.get(imm as usize).ok_or_else(short)?.0;
                place = seg.wrapping_add(uleb()?);
            }
            8 => place = place.wrapping_add(uleb()?),
            9 => {
                one(img, place, &name, ordinal, addend)?;
                place = place.wrapping_add(8);
            }
            10 => {
                let d = uleb()?;
                one(img, place, &name, ordinal, addend)?;
                place = place.wrapping_add(8).wrapping_add(d);
            }
            11 => {
                one(img, place, &name, ordinal, addend)?;
                place = place.wrapping_add(8 + 8 * imm);
            }
            12 => {
                let (n, skip) = (uleb()?, uleb()?);
                for _ in 0..n {
                    one(img, place, &name, ordinal, addend)?;
                    place = place.wrapping_add(8).wrapping_add(skip);
                }
            }
            _ => return Err(short()),
        }
    }
    Ok(())
}
