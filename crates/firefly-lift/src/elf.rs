//! ELF: what the kernel and the dynamic linker look at (program headers and `PT_DYNAMIC`), then section headers
//! for names, if there are any. The count of the dynamic symbols comes from the hash tables, so a file without
//! section headers keeps its imports.

use std::collections::BTreeMap;

use crate::image::{
    Arch, Export, Fix, Format, How, Image, Import, Kind, LoadError, MAX_NAME, MAX_NAMES, Section, Segment, Symbol,
    SymbolKind, bad,
};
use crate::read::Reader;

struct Elf<'a> {
    r: Reader<'a>,
    wide: bool,
}

impl Elf<'_> {
    /// A field at one place in 64-bit files and at another in 32-bit ones, as wide as an address.
    fn word(&self, at64: u64, at32: u64) -> Option<u64> {
        if self.wide { self.r.u64(at64) } else { self.r.u32(at32).map(u64::from) }
    }

    fn size(&self, wide: u64, narrow: u64) -> u64 {
        if self.wide { wide } else { narrow }
    }
}

const PAGE: u64 = 4096;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_GNU_EH_FRAME: u32 = 0x6474_e550;
const PT_GNU_RELRO: u32 = 0x6474_e552;

struct Sym {
    name: u32,
    kind: u8,
    bind: u8,
    section: u16,
    value: u64,
    size: u64,
}

fn symbol(e: &Elf, at: u64) -> Option<Sym> {
    let r = &e.r;
    let info = r.u8(at + if e.wide { 4 } else { 12 })?;
    Some(Sym {
        name: r.u32(at)?,
        kind: info & 15,
        bind: info >> 4,
        section: r.u16(at + if e.wide { 6 } else { 14 })?,
        value: e.word(at + 8, at + 4)?,
        size: e.word(at + 16, at + 8)?,
    })
}

/// How many symbols a `DT_GNU_HASH` table covers: the last bucket's chain to its end.
fn gnu_hash_count(e: &Elf, at: u64) -> Option<u64> {
    let r = &e.r;
    let (buckets, first, bloom) = (u64::from(r.u32(at)?), u64::from(r.u32(at + 4)?), u64::from(r.u32(at + 8)?));
    let table = at.checked_add(16)?.checked_add(bloom.checked_mul(e.size(8, 4))?)?;
    let bytes = r.slice(table, buckets.checked_mul(4)?)?;
    let last = bytes.as_chunks::<4>().0.iter().map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]])).max().unwrap_or(0);
    let mut i = u64::from(last);
    if i < first {
        return Some(first);
    }
    let chains = table + buckets * 4;
    loop {
        let v = r.u32(chains.checked_add((i - first).checked_mul(4)?)?)?;
        i += 1;
        if v & 1 == 1 {
            return Some(i);
        }
    }
}

pub fn parse(data: &[u8]) -> Result<Image, LoadError> {
    let r = Reader::new(data);
    let wide = match (r.u8(4), r.u8(5)) {
        (Some(2), Some(1)) => true,
        (Some(1), Some(1)) => false,
        (Some(_), Some(2)) => return bad("a big-endian ELF file"),
        _ => return bad("a damaged ELF header"),
    };
    let e = Elf { r, wide };
    let mut img = Image::empty(Format::Elf, data);
    let short = || LoadError("the ELF header is cut short".into());
    let machine = r.u16(18).ok_or_else(short)?;
    img.arch = match (machine, wide) {
        (62, true) => Arch::X86_64,
        (3, false) => Arch::X86,
        (183, true) => Arch::Arm64,
        _ => Arch::Other(machine.into()),
    };
    let kind = r.u16(16).ok_or_else(short)?;
    let entry = e.word(24, 24).ok_or_else(short)?;
    let phoff = e.word(32, 28).ok_or_else(short)?;
    let shoff = e.word(40, 32).ok_or_else(short)?;
    let (tail, ph_size, sh_size) = if wide { (54, 56, 64) } else { (42, 32, 40) };
    let half = |i: u64| r.u16(tail + 2 * i).map(u64::from).ok_or_else(short);
    let (phent, phnum, shent, shnum, shstr) = (half(0)?, half(1)?, half(2)?, half(3)?, half(4)?);
    img.kind = match kind {
        1 => Kind::Object,
        2 => Kind::Executable,
        3 => Kind::Library,
        _ => Kind::Other,
    };

    let (mut dynamic, mut index) = (None, None);
    let mut interpreter = false;
    if phnum > 0 && phent != ph_size {
        return bad(format!("program headers of {phent} bytes"));
    }
    // The kernel takes no more than fit into 64 KiB.
    if phnum * phent > 0x1_0000 {
        return bad(format!("{phnum} program headers"));
    }
    for i in 0..phnum {
        let p = phoff.checked_add(i * phent).ok_or_else(short)?;
        let end = || LoadError("the program headers go past the end of the file".into());
        r.slice(p, phent).ok_or_else(end)?;
        let ty = r.u32(p).ok_or_else(end)?;
        let flags = r.u32(p + if wide { 4 } else { 24 }).ok_or_else(end)?;
        let offset = e.word(p + 8, p + 4).ok_or_else(end)?;
        let addr = e.word(p + 16, p + 8).ok_or_else(end)?;
        let file_size = e.word(p + 32, p + 16).ok_or_else(end)?;
        let size = e.word(p + 40, p + 20).ok_or_else(end)?;
        match ty {
            PT_LOAD => {
                if addr.checked_add(size).is_none() || file_size > size {
                    return bad(format!("load segment {i} has impossible sizes"));
                }
                if r.slice(offset, file_size).is_none() {
                    img.note(format!("load segment {i} goes past the end of the file"));
                }
                if img.segments.len() == 256 {
                    return bad("more than 256 load segments");
                }
                img.segments.push(Segment {
                    name: format!("load{i}"),
                    addr,
                    size,
                    offset,
                    file_size,
                    read: flags & 4 != 0,
                    write: flags & 2 != 0,
                    exec: flags & 1 != 0,
                });
            }
            PT_DYNAMIC => dynamic = Some((offset, addr)),
            3 => interpreter = true,
            PT_GNU_EH_FRAME => index = Some((offset, file_size, addr)),
            // Whole pages become read-only: not the last one if the range ends in the middle of it.
            PT_GNU_RELRO => {
                let end = addr.saturating_add(size) & !(PAGE - 1);
                img.sealed.add(addr, end.saturating_sub(addr));
            }
            _ => {}
        }
    }
    img.base = img.segments.iter().map(|s| s.addr).min().unwrap_or(0);
    if kind == 3 && interpreter {
        img.kind = Kind::Executable;
    }
    if entry != 0 {
        img.entry = Some(entry);
    }
    let tls = |k: u8| k == 6;
    shared_pages(&mut img);
    let mut early = true;
    if let Some((at, addr)) = dynamic {
        // The dynamic linker goes by the address, many tools by the place in the file.
        let there = img.offset_of(addr);
        if there != Some(at) {
            img.note("the dynamic section is not where its header says: the one at its address is read");
        }
        early = read_dynamic(&e, &mut img, there.unwrap_or(at), addr, interpreter)?;
    }
    if early {
        img.sealed.clear();
    }

    if let Some((at, size, addr)) = index {
        eh_frame_index(&mut img, r.part(at, size), addr);
    }

    // Section headers: names only, a wrong one harms nothing but the listing.
    if shnum > 0 && shent == sh_size && shoff != 0 {
        let header = |i: u64| {
            let p = shoff.checked_add(i.checked_mul(shent)?)?;
            r.slice(p, shent)?;
            Some((
                r.u32(p)?,
                r.u32(p + 4)?,
                e.word(p + 8, p + 8)?,
                e.word(p + 16, p + 12)?,
                e.word(p + 24, p + 16)?,
                e.word(p + 32, p + 20)?,
                r.u32(p + if wide { 40 } else { 24 })?,
            ))
        };
        let names = header(shstr).map_or(Reader::new(&[]), |h| r.part(h.4, h.5));
        // One table of each kind, or a small file could have a large one read thousands of times.
        let (mut listed, mut framed) = (false, false);
        for i in 0..shnum {
            let Some((name, ty, flags, addr, offset, size, link)) = header(i) else {
                img.note("the section headers go past the end of the file");
                break;
            };
            if ty == 0 {
                continue;
            }
            let name = names.text(name.into(), MAX_NAME).unwrap_or_default();
            if !img.take_name(&name) {
                break;
            }
            // SHT_SYMTAB; the dynamic one was read above.
            if ty == 2
                && !std::mem::replace(&mut listed, true)
                && let Some(h) = header(link.into())
            {
                let strings = r.part(h.4, h.5);
                let step = e.size(24, 16);
                for k in 1..size.min(r.len()) / step {
                    let Some(s) = offset.checked_add(k * step).and_then(|p| symbol(&e, p)) else { break };
                    if s.section == 0 || s.kind == 3 || s.kind == 4 || tls(s.kind) || img.kind == Kind::Object {
                        continue;
                    }
                    let Some(name) = strings.text(s.name.into(), MAX_NAME).filter(|n| !n.is_empty()) else {
                        continue;
                    };
                    if !img.take_name(&name) {
                        break;
                    }
                    add_symbol(&mut img, name, &s);
                }
            }
            if name == ".eh_frame" && ty != 8 && img.kind != Kind::Object && !std::mem::replace(&mut framed, true) {
                eh_frame(&mut img, r.part(offset, size), addr);
            }
            img.sections.push(Section {
                name,
                addr,
                size,
                offset,
                file_size: if ty == 8 { 0 } else { size },
                read: flags & 2 != 0,
                write: flags & 1 != 0,
                exec: flags & 4 != 0,
            });
        }
    }
    plt(&mut img);
    Ok(img)
}

/// The kernel maps whole pages. If two segments have a part of the same page, one of them gets all of it, with its bytes
/// and its rights.
fn shared_pages(img: &mut Image) {
    let all: Vec<Segment> = img.segments.iter().filter(|s| s.size > 0).cloned().collect();
    let pages = |s: &Segment| (s.addr & !(PAGE - 1), s.addr.saturating_add(s.size - 1) | (PAGE - 1));
    for (n, a) in all.iter().enumerate() {
        for b in &all[n + 1..] {
            let ((from, to), (start, end)) = (pages(a), pages(b));
            let (from, to) = (from.max(start), to.min(end));
            if from > to {
                continue;
            }
            let size = (to - from).saturating_add(1);
            if a.offset.wrapping_sub(a.addr) != b.offset.wrapping_sub(b.addr) {
                img.note("two segments have different parts of the file in one page: what is there is not read");
                img.copied.add(from, size);
            } else if a.write != b.write {
                img.loose.add(from, size);
            }
        }
    }
}

fn add_symbol(img: &mut Image, name: String, s: &Sym) {
    let kind = match s.kind {
        2 | 10 => SymbolKind::Function,
        1 => SymbolKind::Data,
        _ => SymbolKind::Other,
    };
    if kind == SymbolKind::Function {
        img.starts.push((s.value, s.size, How::Symbol));
    }
    img.symbols.push(Symbol { name, addr: s.value, size: s.size, kind });
}

/// Tells whether code of the file runs before the dynamic linker has made its data read-only: then the data may have
/// changed by that time.
fn read_dynamic(e: &Elf, img: &mut Image, at: u64, addr: u64, interpreter: bool) -> Result<bool, LoadError> {
    let r = &e.r;
    let step = e.size(16, 8);
    let mut tags: BTreeMap<u64, u64> = BTreeMap::new();
    let mut needed = Vec::new();
    // To the end mark, whatever size the program header tells: that is how the dynamic linker reads it.
    for i in 0..4096 {
        let Some(p) = at.checked_add(i * step) else { break };
        let (Some(tag), Some(v)) = (e.word(p, p), e.word(p + 8, p + 4)) else { break };
        match tag {
            0 => break,
            1 => needed.push(v),
            _ => {
                // DT_DEBUG: the dynamic linker writes here where its own list of libraries is.
                if tag == 21 && e.wide {
                    img.fix(addr.wrapping_add(i * step + 8), Fix::Unknown)?;
                }
                tags.insert(tag, v);
            }
        }
    }
    // The second and the third entry of the global offset table are for the dynamic linker.
    if let (Some(got), true) = (tags.get(&3), e.wide) {
        img.fix(got.wrapping_add(8), Fix::Unknown)?;
        img.fix(got.wrapping_add(16), Fix::Unknown)?;
    }
    // A program without an interpreter starts itself, and so does the dynamic linker. DF_1_PIE tells that it is a
    // program, not a library.
    let program = img.kind == Kind::Executable || tags.get(&0x6fff_fffb).is_some_and(|f| f & 0x0800_0000 != 0);
    let mut early = !interpreter && (program || needed.is_empty() && img.entry.is_some());
    let off = |img: &Image, tag: u64| tags.get(&tag).and_then(|a| img.offset_of(*a));
    let strings = match off(img, 5) {
        Some(at) => r.part(at, tags.get(&10).copied().unwrap_or(u64::MAX)),
        None => Reader::new(&[]),
    };
    for n in needed {
        if let Some(name) = strings.text(n, MAX_NAME) {
            img.libraries.push(name);
        }
    }
    let step = e.size(24, 16);
    let table = off(img, 6);
    let count = off(img, 4)
        .and_then(|h| r.u32(h + 4).map(u64::from))
        .or_else(|| off(img, 0x6fff_fef5).and_then(|h| gnu_hash_count(e, h)));
    // The relocations name symbols too, past what the GNU hash table covers.
    let sym = |i: u64| symbol(e, table?.checked_add(i.checked_mul(step)?)?);
    let name = |s: &Sym| strings.text(s.name.into(), MAX_NAME).filter(|n| !n.is_empty());
    let room = table.map_or(0, |t| r.len().saturating_sub(t) / step);
    if table.is_some() && count.is_none() {
        img.note("the dynamic symbols have no hash table: only those that relocations name are listed");
    }
    let mut undefined: BTreeMap<u64, usize> = BTreeMap::new();
    for i in 1..count.unwrap_or(0).min(room).min(MAX_NAMES as u64) {
        let Some(s) = sym(i) else { break };
        let Some(n) = name(&s) else { continue };
        if !img.take_name(&n) {
            break;
        }
        if s.section == 0 {
            undefined.insert(i, img.imports.len());
            img.imports.push(Import { name: n, library: None, slot: None, delayed: false });
        } else if s.kind != 6 {
            if s.bind != 0 {
                img.exports.push(Export { name: n.clone(), addr: s.value });
                if matches!(s.kind, 2 | 10) {
                    img.starts.push((s.value, s.size, How::Export));
                }
            }
            add_symbol(img, n, &s);
        }
    }

    // Relocations. Only x86-64 is applied; for other machines nothing is lifted.
    if img.arch == Arch::X86_64 {
        for (tab, len) in [(7, 8), (23, 2)] {
            let (Some(at), Some(n)) = (off(img, tab), tags.get(&len)) else { continue };
            // DT_PLTREL must say RELA on x86-64.
            for i in 0..n / 24 {
                let p = at.saturating_add(i * 24);
                let (Some(place), Some(info), Some(addend)) = (r.u64(p), r.u64(p + 8), r.u64(p + 16)) else {
                    img.note("relocations go past the end of the file");
                    break;
                };
                let index = info >> 32;
                // R_X86_64_IRELATIVE, or a symbol of the kind STT_GNU_IFUNC: a function is called for the address.
                early |= info as u32 == 37 || sym(index).is_some_and(|s| s.kind == 10 && s.section != 0);
                match info as u32 {
                    0 => {}
                    8 => img.fix(place, Fix::Value(addend))?,
                    // The loader copies a variable of a library here.
                    5 => {
                        let n = sym(index).map_or(0, |s| s.size);
                        img.copied.add(place, n.max(8));
                    }
                    ty => {
                        img.fix(place, Fix::Unknown)?;
                        let slot = matches!(ty, 1 | 6 | 7) && addend == 0;
                        if let Some(k) = undefined.get(&index).copied().filter(|_| slot) {
                            if img.imports[k].slot.is_none() {
                                img.imports[k].slot = Some(place);
                            } else {
                                let n = img.imports[k].name.clone();
                                img.slots.insert(place, n);
                            }
                        } else if slot && let Some((s, n)) = sym(index).and_then(|s| name(&s).map(|n| (s, n))) {
                            if s.section == 0 && img.take_name(&n) {
                                undefined.insert(index, img.imports.len());
                                img.imports.push(Import { name: n, library: None, slot: Some(place), delayed: false });
                            } else if img.name_bytes < crate::image::MAX_NAME_BYTES {
                                img.name_bytes += n.len();
                                img.slots.insert(place, n);
                            }
                        }
                    }
                }
            }
        }
        if let (Some(at), Some(n)) = (off(img, 36), tags.get(&35)) {
            relr(img, r, at, *n)?;
        }
    }

    // DT_INIT, DT_FINI, and the arrays.
    for t in [12, 13] {
        if let Some(a) = tags.get(&t).filter(|a| **a != 0) {
            img.starts.push((*a, 0, How::Init));
        }
    }
    for (arr, len) in [(25, 27), (26, 28), (32, 33)] {
        if let (Some(a), Some(n), true) = (tags.get(&arr), tags.get(&len), e.wide) {
            for i in 0..(n / 8).min(4096) {
                let mut b = [0; 8];
                if a.checked_add(i * 8).and_then(|a| img.read(a, &mut b)).is_none() {
                    break;
                }
                let v = u64::from_le_bytes(b);
                if v != 0 && v != u64::MAX {
                    img.starts.push((v, 0, How::Init));
                }
            }
        }
    }
    Ok(early)
}

/// Packed relative relocations: an address, then bit maps of the 63 words after it.
fn relr(img: &mut Image, r: &Reader, at: u64, size: u64) -> Result<(), LoadError> {
    let mut place = 0u64;
    let apply = |img: &mut Image, a: u64| {
        let v = img.offset_of(a).and_then(|o| Reader::new(&img.data.clone()).u64(o));
        img.fix(a, v.map_or(Fix::Unknown, Fix::Value))
    };
    for i in 0..size / 8 {
        let Some(v) = r.u64(at.saturating_add(i * 8)) else {
            img.note("relocations go past the end of the file");
            break;
        };
        if v & 1 == 0 {
            apply(img, v)?;
            place = v.wrapping_add(8);
        } else {
            for k in 0..63u64 {
                if v >> (k + 1) & 1 == 1 {
                    apply(img, place.wrapping_add(8 * k))?;
                }
            }
            place = place.wrapping_add(63 * 8);
        }
    }
    Ok(())
}

/// Names the stubs of the procedure linkage table.
fn plt(img: &mut Image) {
    // Entries are 8 or 16 bytes long and begin at a multiple of 8.
    let ranges: Vec<(u64, u64, u64)> = if img.sections.is_empty() {
        img.segments.iter().filter(|s| s.exec).map(|s| (s.addr, s.file_size, 8)).collect()
    } else {
        img.sections.iter().filter(|s| s.exec && s.name.starts_with(".plt")).map(|s| (s.addr, s.file_size, 8)).collect()
    };
    img.name_stubs(&ranges);
}

/// The table that the unwinder searches: sorted pairs of a function and its description.
fn eh_frame_index(img: &mut Image, s: Reader, addr: u64) {
    // The one form that linkers write: everything in 32 bits, the pairs relative to this table.
    if s.u32(0) != Some(0x3b03_1b01) {
        return;
    }
    for i in 0..u64::from(s.u32(8).unwrap_or(0)) {
        let Some(d) = s.u32(12 + 8 * i) else { break };
        img.starts.push((addr.wrapping_add(d as i32 as u64), 0, How::Unwind));
    }
}

/// The functions that `.eh_frame` describes. Only the two encodings that linkers write are read.
fn eh_frame(img: &mut Image, s: Reader, addr: u64) {
    let mut cies: BTreeMap<u64, Option<u8>> = BTreeMap::new();
    let mut at = 0;
    while let Some(n) = s.u32(at) {
        let (body, len) = if n == u32::MAX {
            let Some(n) = s.u64(at + 4) else { break };
            (at + 12, n)
        } else {
            (at + 4, n.into())
        };
        if len == 0 {
            // A terminator may stand between the parts of several object files.
            at = body;
            continue;
        }
        let Some(end) = body.checked_add(len).filter(|e| *e <= s.len()) else { break };
        let Some(id) = s.u32(body) else { break };
        if id == 0 {
            cies.insert(at, pointer_encoding(&s, body + 4));
        } else if let Some(Some(enc)) = body.checked_sub(id.into()).and_then(|c| cies.get(&c)) {
            let here = addr.wrapping_add(body + 4);
            let v = match enc & 0x0f {
                0 | 4 | 12 => s.u64(body + 4).zip(s.u64(body + 12)),
                3 => s.u32(body + 4).map(u64::from).zip(s.u32(body + 8).map(u64::from)),
                11 => s.u32(body + 4).map(|v| v as i32 as u64).zip(s.u32(body + 8).map(u64::from)),
                _ => None,
            };
            if let Some((start, size)) = v {
                let start = if enc & 0x70 == 0x10 { start.wrapping_add(here) } else { start };
                if enc & 0x80 == 0 && matches!(enc & 0x70, 0 | 0x10) && start != 0 {
                    img.starts.push((start, size, How::Unwind));
                }
            }
        }
        at = end;
    }
}

/// How a CIE says that addresses are written, or None for one that cannot be read.
fn pointer_encoding(s: &Reader, at: u64) -> Option<u8> {
    let version = s.u8(at)?;
    let aug = s.text(at + 1, 32)?;
    let mut p = at + 2 + aug.len() as u64;
    let Some(rest) = aug.strip_prefix('z') else { return if aug.is_empty() { Some(0) } else { None } };
    if version == 4 {
        p += 2;
    }
    p = s.uleb(p)?.1;
    p = s.sleb(p)?.1;
    p = if version == 1 { p + 1 } else { s.uleb(p)?.1 };
    p = s.uleb(p)?.1;
    for c in rest.chars() {
        match c {
            'R' => return s.u8(p),
            'L' => p += 1,
            'P' => {
                let enc = s.u8(p)?;
                p += 1 + match enc & 0x0f {
                    0 | 4 | 12 => 8,
                    2 | 10 => 2,
                    3 | 11 => 4,
                    _ => return None,
                };
            }
            'S' | 'B' | 'G' => {}
            _ => return None,
        }
    }
    Some(0)
}
