//! PE (the 64-bit kind, and enough of the 32-bit one for a triage).

use std::collections::BTreeSet;

use crate::image::{
    Arch, Export, Fix, Format, How, Image, Import, Kind, LoadError, MAX_NAME, MAX_NAMES, Section, Segment, bad,
};
use crate::read::Reader;
use firefly_ir::Abi;

/// Data at an RVA. The headers count as mapped.
struct Map<'a> {
    r: Reader<'a>,
    parts: Vec<(u64, u64, u64)>,
}

impl<'a> Map<'a> {
    fn off(&self, rva: u64) -> Option<u64> {
        self.parts.iter().find(|p| rva >= p.0 && rva - p.0 < p.1).and_then(|p| p.2.checked_add(rva - p.0))
    }

    /// The bytes from an RVA to the end of its section.
    fn at(&self, rva: u64) -> Reader<'a> {
        let part = self.parts.iter().find(|p| rva >= p.0 && rva - p.0 < p.1);
        part.map_or(Reader::new(&[]), |p| self.r.part(p.2.saturating_add(rva - p.0), p.1 - (rva - p.0)))
    }

    fn text(&self, rva: u64) -> Option<String> {
        self.at(rva).text(0, MAX_NAME).filter(|s| !s.is_empty())
    }
}

pub fn parse(data: &[u8]) -> Result<Image, LoadError> {
    let r = Reader::new(data);
    let short = || LoadError("the PE header is cut short".into());
    let pe = u64::from(r.u32(0x3c).ok_or_else(short)?);
    if r.u32(pe) != Some(0x4550) {
        return bad("a DOS program without a PE header");
    }
    let mut img = Image::empty(Format::Pe, data);
    img.abi = Abi::Windows;
    let machine = r.u16(pe + 4).ok_or_else(short)?;
    img.arch = match machine {
        0x8664 => Arch::X86_64,
        0x14c => Arch::X86,
        0xaa64 => Arch::Arm64,
        m => Arch::Other(m.into()),
    };
    let count = u64::from(r.u16(pe + 6).ok_or_else(short)?);
    let opt_size = u64::from(r.u16(pe + 20).ok_or_else(short)?);
    let flags = r.u16(pe + 22).ok_or_else(short)?;
    let opt = pe + 24;
    let o = r.part(opt, opt_size);
    let wide = match o.u16(0) {
        Some(0x20b) => true,
        Some(0x10b) => false,
        _ => return bad("a PE file with an unknown optional header"),
    };
    let entry = u64::from(o.u32(16).ok_or_else(short)?);
    let base = if wide { o.u64(24) } else { o.u32(28).map(u64::from) }.ok_or_else(short)?;
    let align = u64::from(o.u32(32).ok_or_else(short)?);
    let file_align = u64::from(o.u32(36).ok_or_else(short)?);
    let image_size = u64::from(o.u32(56).ok_or_else(short)?);
    let headers = u64::from(o.u32(60).ok_or_else(short)?);
    let subsystem = o.u16(68).ok_or_else(short)?;
    if base.checked_add(1 << 33).is_none() {
        return bad("a PE file linked for the end of the address space");
    }
    img.base = base;
    img.kind = match (flags & 0x2000 != 0, subsystem) {
        (_, 1) => Kind::Driver,
        (true, _) => Kind::Library,
        _ => Kind::Executable,
    };
    if entry != 0 {
        img.entry = Some(base + entry);
    }
    let dirs_at = if wide { 112 } else { 96 };
    let dirs = u64::from(o.u32(dirs_at - 4).ok_or_else(short)?).min(16);
    let dir = |i: u64| -> Option<(u64, u64)> {
        if i >= dirs {
            return None;
        }
        let (a, n) = (o.u32(dirs_at + 8 * i)?, o.u32(dirs_at + 8 * i + 4)?);
        if a == 0 { None } else { Some((a.into(), n.into())) }
    };

    // Windows takes no more than 96 sections.
    if count > 96 {
        return bad(format!("{count} sections"));
    }
    let mut map = Map { r, parts: vec![] };
    let head = headers.min(r.len());
    map.parts.push((0, head, 0));
    img.segments.push(Segment {
        name: "headers".into(),
        addr: base,
        size: head,
        offset: 0,
        file_size: head,
        read: true,
        write: false,
        exec: false,
    });
    for i in 0..count {
        let s = r.part(opt + opt_size + 40 * i, 40);
        let end = || LoadError("the section table goes past the end of the file".into());
        let name = s.text(0, 8).ok_or_else(end)?;
        let field = |a: u64| s.u32(a).map(u64::from).ok_or_else(end);
        let (vsize, rva, raw, ptr, ch) = (field(8)?, field(12)?, field(16)?, field(20)?, field(36)?);
        let size = if vsize == 0 { raw } else { vsize };
        // The loader rounds the place in the file down to a sector.
        let offset = if file_align >= 512 { ptr & !511 } else { ptr };
        let file_size = if ptr == 0 { 0 } else { raw.min(size) };
        let (read, write, exec) = (ch & 0x4000_0000 != 0, ch & 0x8000_0000 != 0, ch & 0x2000_0000 != 0);
        if rva.checked_add(size).is_none_or(|e| e > (1 << 32)) {
            return bad(format!("section {i} has impossible sizes"));
        }
        if r.slice(offset, file_size).is_none() {
            img.note(format!("section {name} goes past the end of the file"));
        }
        map.parts.push((rva, file_size, offset));
        let addr = base + rva;
        img.segments.push(Segment { name: name.clone(), addr, size, offset, file_size, read, write, exec });
        img.sections.push(Section { name, addr, size, offset, file_size, read, write, exec });
    }
    if align < 4096 {
        img.note("sections are aligned to less than a page: Windows gives them all rights");
        for s in &mut img.segments {
            (s.write, s.exec) = (true, true);
        }
    }
    if img.segments.iter().any(|s| s.addr + s.size > base + image_size.next_multiple_of(4096)) {
        img.note("a section goes past the size of the image");
    }

    imports(&mut img, &map, dir(1), wide)?;
    delayed(&mut img, &map, dir(13), wide)?;
    exports(&mut img, &map, dir(0));
    // .pdata, for x86-64: start, end and unwind data of every function.
    if let (Some((rva, n)), Arch::X86_64) = (dir(3), img.arch) {
        let t = map.at(rva);
        for i in 0..n / 12 {
            let (Some(a), Some(e), Some(u)) = (t.u32(12 * i), t.u32(12 * i + 4), t.u32(12 * i + 8)) else { break };
            // A part of a function has unwind data that is chained to that of the whole.
            let chained = u & 1 != 0 || map.at(u.into()).u8(0).is_some_and(|v| v >> 3 & 4 != 0);
            if a != 0 && !chained {
                img.starts.push((base + u64::from(a), e.saturating_sub(a).into(), How::Unwind));
            }
        }
    }
    // Functions for thread-local storage run before the entry point.
    if let Some((rva, _)) = dir(9) {
        let t = map.at(rva);
        let list = if wide { t.u64(24) } else { t.u32(12).map(u64::from) };
        if let Some(l) = list.and_then(|l| l.checked_sub(base)) {
            let t = map.at(l);
            let mut n = 0;
            for i in 0..64 {
                let v = if wide { t.u64(8 * i) } else { t.u32(4 * i).map(u64::from) };
                let Some(v) = v.filter(|v| *v != 0) else { break };
                img.starts.push((v, 0, How::Init));
                n += 1;
            }
            if n > 0 {
                img.note(format!("{n} TLS callbacks run before the entry point"));
            }
        }
    }
    if dir(14).is_some() {
        img.note("a .NET program: most of its code is not machine code");
    }
    // Relocations change nothing at the address the file is linked for, but one of an unknown kind would.
    if let Some((rva, n)) = dir(5) {
        relocations(&mut img, &map.at(rva).part(0, n), base)?;
    }
    let code: Vec<_> = img.segments.iter().filter(|s| s.exec).map(|s| (s.addr, s.file_size, 1)).collect();
    img.name_stubs(&code);
    Ok(img)
}

fn relocations(img: &mut Image, t: &Reader, base: u64) -> Result<(), LoadError> {
    let mut at = 0;
    while let (Some(page), Some(size)) = (t.u32(at), t.u32(at + 4)) {
        if size < 8 {
            break;
        }
        for i in 0..(u64::from(size) - 8) / 2 {
            let Some(e) = t.u16(at + 8 + 2 * i) else { return Ok(()) };
            if !matches!(e >> 12, 0 | 3 | 10) {
                img.fix(base + u64::from(page) + u64::from(e & 0xfff), Fix::Unknown)?;
            }
        }
        at += u64::from(size);
    }
    Ok(())
}

/// Walks one list of names and gives each its slot.
fn thunks(img: &mut Image, map: &Map, library: &str, names: u64, slots: u64, wide: bool) -> Result<(), LoadError> {
    let step = if wide { 8 } else { 4 };
    let list = map.at(names);
    for i in 0..MAX_NAMES as u64 {
        let v = if wide { list.u64(8 * i) } else { list.u32(4 * i).map(u64::from) };
        let Some(v) = v.filter(|v| *v != 0) else { break };
        let ordinal = v >> (if wide { 63 } else { 31 }) == 1;
        let name = if ordinal {
            format!("#{}", v & 0xffff)
        } else {
            match map.text((v & 0x7fff_ffff) + 2) {
                Some(n) => n,
                None => break,
            }
        };
        if !img.take_name(&name) {
            break;
        }
        let slot = img.base.wrapping_add(slots).wrapping_add(i * step);
        if wide {
            img.fix(slot, Fix::Unknown)?;
        }
        img.imports.push(Import { name, library: Some(library.into()), slot: Some(slot) });
    }
    Ok(())
}

fn imports(img: &mut Image, map: &Map, dir: Option<(u64, u64)>, wide: bool) -> Result<(), LoadError> {
    let Some((rva, _)) = dir else { return Ok(()) };
    let t = map.at(rva);
    for i in 0..4096 {
        let at = 20 * i;
        let (Some(names), Some(lib), Some(slots)) = (t.u32(at), t.u32(at + 12), t.u32(at + 16)) else { break };
        if lib == 0 || slots == 0 {
            break;
        }
        let library = map.text(lib.into()).unwrap_or_default();
        thunks(img, map, &library, if names == 0 { slots } else { names }.into(), slots.into(), wide)?;
        img.libraries.push(library);
    }
    Ok(())
}

fn delayed(img: &mut Image, map: &Map, dir: Option<(u64, u64)>, wide: bool) -> Result<(), LoadError> {
    let Some((rva, _)) = dir else { return Ok(()) };
    let t = map.at(rva);
    for i in 0..4096 {
        let at = 32 * i;
        let (Some(attr), Some(lib), Some(slots), Some(names)) =
            (t.u32(at), t.u32(at + 4), t.u32(at + 12), t.u32(at + 16))
        else {
            break;
        };
        if lib == 0 {
            break;
        }
        // Files of long ago have addresses here instead of RVAs.
        if attr & 1 == 0 {
            img.note("a delayed import of the old kind is left out");
            continue;
        }
        let library = map.text(lib.into()).unwrap_or_default();
        thunks(img, map, &library, names.into(), slots.into(), wide)?;
        img.libraries.push(library);
    }
    Ok(())
}

fn exports(img: &mut Image, map: &Map, dir: Option<(u64, u64)>) {
    let Some((rva, size)) = dir else { return };
    let t = map.at(rva);
    let f = |a: u64| t.u32(a).map(u64::from);
    let (Some(first), Some(funcs), Some(names)) = (f(16), f(20), f(24)) else { return };
    let (Some(table), Some(name_table), Some(ordinals)) = (f(28), f(32), f(36)) else { return };
    let (table, name_table, ordinals) = (map.at(table), map.at(name_table), map.at(ordinals));
    let mut named = BTreeSet::new();
    let add = |img: &mut Image, k: u64, name: String| {
        let Some(a) = table.u32(4 * k).map(u64::from).filter(|a| *a != 0) else { return true };
        // An address inside the directory is the name of a function in another library.
        if (a >= rva && a - rva < size) || map.off(a).is_none() {
            return true;
        }
        if !img.take_name(&name) {
            return false;
        }
        let addr = img.base + a;
        if img.is_code(addr) {
            img.starts.push((addr, 0, How::Export));
        }
        img.exports.push(Export { name, addr });
        true
    };
    for i in 0..names.min(MAX_NAMES as u64) {
        let (Some(n), Some(k)) = (name_table.u32(4 * i), ordinals.u16(2 * i)) else { break };
        named.insert(u64::from(k));
        let name = map.text(n.into()).unwrap_or_else(|| format!("#{}", first + u64::from(k)));
        if !add(img, k.into(), name) {
            return;
        }
    }
    for k in 0..funcs.min(65536) {
        if !named.contains(&k) && !add(img, k, format!("#{}", first + k)) {
            return;
        }
    }
}
