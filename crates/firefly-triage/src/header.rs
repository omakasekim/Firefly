//! What the headers say beyond sections and names: time, compiler, protections, signature, data behind the end.

use std::collections::BTreeMap;
use std::sync::LazyLock;

use firefly_lift::read::Reader;
use firefly_lift::{Format, Image, Kind};

use crate::signature::{PARTS, Signature, beginning, describe, filled, holes};
use crate::{Fact, Finding, Triage, entropy, hex, md5, part};

/// Names of functions that programs import by number, as they count for the hash of imports.
static ORDINALS: LazyLock<BTreeMap<(&str, u32), &str>> = LazyLock::new(|| {
    include_str!("ordinals.txt")
        .lines()
        .filter_map(|l| l.split_once(": "))
        .flat_map(|(lib, list)| list.split(' ').map(move |e| (lib, e)))
        .filter_map(|(lib, e)| e.split_once('=').and_then(|(n, name)| Some(((lib, n.parse().ok()?), name))))
        .collect()
});

pub(crate) fn imphash(img: &Image) -> Result<Option<String>, String> {
    let mut all = Vec::new();
    for i in img.imports.iter().filter(|i| !i.delayed) {
        let lib = i.library.clone().unwrap_or_default().to_ascii_lowercase();
        let lib = match lib.rsplit_once('.') {
            Some((stem, "dll" | "ocx" | "sys")) => stem.to_string(),
            _ => lib,
        };
        let name = match i.name.strip_prefix('#').and_then(|n| n.parse::<u32>().ok()) {
            Some(n) => {
                let table = if lib == "wsock32" { "ws2_32" } else { &lib };
                ORDINALS.get(&(table, n)).map_or(format!("ord{n}"), |n| n.to_ascii_lowercase())
            }
            None => i.name.to_ascii_lowercase(),
        };
        all.push(format!("{lib}.{name}"));
    }
    if img.notes.iter().any(|n| n.contains("names")) {
        return Err("no hash of the imports: not all of them were read".into());
    }
    Ok(if all.is_empty() { None } else { Some(md5(all.join(",").as_bytes())) })
}

/// A date from seconds since 1970, in UTC.
fn date(s: u64) -> String {
    let (days, rest) = ((s / 86400) as i64, s % 86400);
    // Days are counted from the 1st of March of year 0, so that the leap day is the last of its year.
    let z = days + 719_468;
    let era = z / 146_097;
    let d = z % 146_097;
    let y = (d - d / 1460 + d / 36_524 - d / 146_096) / 365;
    let doy = d - (365 * y + y / 4 - y / 100);
    let m = (5 * doy + 2) / 153;
    let (day, month) = (doy - (153 * m + 2) / 5 + 1, if m < 10 { m + 3 } else { m - 9 });
    let year = y + era * 400 + i64::from(month <= 2);
    format!("{year:04}-{month:02}-{day:02} {:02}:{:02}:{:02} UTC", rest / 3600, rest / 60 % 60, rest % 60)
}

fn yes(b: bool) -> String {
    if b { "yes" } else { "no" }.into()
}

struct Out<'a>(&'a mut Triage);

impl Out<'_> {
    fn fact(&mut self, name: &str, value: impl Into<String>) {
        self.0.facts.push(Fact { name: name.into(), value: value.into() });
    }

    fn find(&mut self, title: &str, detail: String, offset: Option<u64>, weight: u8, sure: bool) {
        self.0.findings.push(Finding {
            title: title.into(),
            detail,
            addr: None,
            offset,
            weight,
            sure,
            technique: None,
        });
    }
}

pub(crate) fn facts(bytes: &[u8], image: Option<&Image>, t: &mut Triage) -> Signature {
    let Some(img) = image else { return Signature::default() };
    let mut o = Out(t);
    let signature = match img.format {
        Format::Pe => pe(bytes, img, &mut o),
        Format::Elf => elf(img, &mut o),
        Format::MachO => macho(bytes, img, &mut o),
        Format::Raw => Signature::default(),
    };
    writable_code(img, &mut o);
    signature
}

fn writable_code(img: &Image, o: &mut Out) {
    for s in img.segments.iter().filter(|s| s.write && s.exec) {
        let detail = format!("{} is writable and executable: code can be changed while the program runs", s.name);
        o.find("Writable code", detail, Some(img.offset + s.offset), 45, true);
    }
}

/// Data that no header speaks of: behind `end`, where the program ends in the file, and not in a signature.
fn overlay(bytes: &[u8], img: &Image, end: u64, signature: &Signature, o: &mut Out) {
    let len = bytes.len() as u64;
    let last = img.offset.saturating_add(img.data().len() as u64);
    let mut used = vec![0..img.offset.saturating_add(end), last..len];
    used.extend(signature.places.iter().cloned());
    for hole in holes(len, used) {
        let signed = signature.is_before(hole.start);
        // A few bytes are some rounding. Behind a signature there is no reason for any.
        let Some(there) = filled(bytes, hole.clone()).filter(|_| signed || hole.end - hole.start >= 16) else {
            continue;
        };
        let data = part(bytes, hole.start, hole.end - hole.start);
        let (e, (what, known)) = (entropy(data), beginning(part(bytes, there.start, there.end - there.start)));
        o.fact("overlay", format!("{} bytes from {:#x}, entropy {e:.2}", data.len(), hole.start));
        let (title, of) =
            if signed { ("Data behind the signature", "signature") } else { ("Data behind the program", "program") };
        let detail = format!("{} bytes behind the end of the {of}{what}, entropy {e:.2}", data.len());
        let weight = match (signed, known) {
            (false, false) => 25,
            (true, true) => 60,
            _ => 50,
        };
        o.find(title, detail, Some(hole.start), weight, true);
    }
}

fn pe(bytes: &[u8], img: &Image, o: &mut Out) -> Signature {
    let r = Reader::new(bytes);
    let Some(pe) = r.u32(0x3c).map(u64::from) else { return Signature::default() };
    let opt = pe + 24;
    let wide = r.u16(opt) == Some(0x20b);
    let stamp = r.u32(pe + 8).unwrap_or(0);
    let dirs = opt + if wide { 112 } else { 96 };
    let count = r.u32(dirs - 4).unwrap_or(0);
    let dir = |i: u32| {
        let at = dirs + 8 * u64::from(i);
        if i < count { r.u32(at).zip(r.u32(at + 4)).filter(|d| d.0 != 0 && d.1 != 0) } else { None }
    };
    let at = |rva: u32| img.offset_of(img.base.wrapping_add(rva.into()));

    let mut repro = false;
    if let Some((rva, size)) = dir(6)
        && let Some(table) = at(rva)
    {
        for i in 0..u64::from(size / 28).min(64) {
            let e = table + 28 * i;
            match r.u32(e + 12) {
                Some(16) => repro = true,
                Some(2) => {
                    let Some(p) = r.u32(e + 24).map(u64::from) else { continue };
                    if r.slice(p, 4) == Some(b"RSDS")
                        && let Some(path) = r.text(p + 24, 1024)
                    {
                        o.fact("debug file", path);
                    }
                }
                _ => {}
            }
        }
    }
    if repro {
        o.fact("time stamp", format!("none; {stamp:#010x} is a hash of the contents"));
    } else {
        o.fact("time stamp", if stamp == 0 { "none".into() } else { date(stamp.into()) });
    }
    o.fact(
        "subsystem",
        match r.u16(opt + 68) {
            Some(1) => "driver".into(),
            Some(2) => "windows".into(),
            Some(3) => "console".into(),
            Some(10..=13) => "EFI".into(),
            Some(n) => n.to_string(),
            None => "unknown".to_string(),
        },
    );
    let flags = r.u16(opt + 70).unwrap_or(0);
    for (bit, name) in [
        (0x40, "random addresses (ASLR)"),
        (0x20, "random addresses of 64 bits"),
        (0x100, "no execution of data (DEP)"),
        (0x4000, "control flow guard"),
    ] {
        o.fact(name, yes(flags & bit != 0));
    }
    if let Some(rich) = rich(bytes, pe) {
        o.fact("rich header", rich);
    }
    if dir(14).is_some() {
        o.fact("runtime", ".NET");
    }
    // The only one of these tables with an offset in place of an address.
    let signature = dir(4).map_or_else(Signature::default, |(at, n)| Signature::pe(bytes, at.into(), n.into()));
    o.fact("signature", signature.fact());
    if let Some((rva, _)) = dir(9)
        && let Some(table) = at(rva)
    {
        // The list of callbacks, which run before the entry point.
        let list = if wide { r.u64(table + 24) } else { r.u32(table + 12).map(u64::from) };
        let first = list.filter(|l| *l != 0).and_then(|l| img.offset_of(l));
        let n = first.map_or(0, |f| {
            let step = if wide { 8 } else { 4 };
            let there = |i: &u64| if wide { r.u64(f + i * step) } else { r.u32(f + i * step).map(u64::from) };
            (0..64).take_while(|i| there(i).is_some_and(|v| v != 0)).count()
        });
        if n > 0 {
            let detail = format!(
                "{n} functions run before the entry point; compilers use this, and so do anti-debugging tricks"
            );
            o.find("TLS callbacks", detail, Some(table), 20, true);
        }
    }
    let headers = r.u32(opt + 60).unwrap_or(0).into();
    let ends = img.sections.iter().map(|s| s.offset + s.file_size.next_multiple_of(512));
    // Symbols of MinGW are behind the sections and belong to the program.
    let (syms, n) = (u64::from(r.u32(pe + 12).unwrap_or(0)), u64::from(r.u32(pe + 16).unwrap_or(0)));
    let strings = syms + 18 * n;
    let syms_end = if syms == 0 { 0 } else { strings + u64::from(r.u32(strings).unwrap_or(0)) };
    let end = ends.fold(headers, u64::max).max(syms_end);
    overlay(bytes, img, end, &signature, o);
    if let Some(e) = img.entry {
        match img.sections.iter().find(|s| e >= s.addr && e - s.addr < s.size) {
            Some(s) if s.write => {
                let detail = format!("the entry point is in {}, which is writable", s.name);
                o.find("Entry point in a writable section", detail, at((e - img.base) as u32), 55, true);
            }
            None if img.kind != Kind::Library => {
                o.find("Entry point outside of all sections", format!("{e:#x}"), None, 60, true);
            }
            _ => {}
        }
    }
    signature
}

/// Which tools made the objects of the program, as Microsoft's linker notes it, and how the note is damaged.
fn rich(bytes: &[u8], pe: u64) -> Option<String> {
    let head = part(bytes, 0, pe.min(4096));
    let end = head.windows(4).rposition(|w| w == b"Rich")?;
    let r = Reader::new(head);
    let key = r.u32(end as u64 + 4)?;
    let mut tools = Vec::new();
    let mut at = end;
    while at >= 8 {
        at -= 8;
        let (a, b) = (r.u32(at as u64)? ^ key, r.u32(at as u64 + 4)? ^ key);
        if a == 0x536e_6144 {
            tools.reverse();
            return Some(tools.join(", "));
        }
        if a != 0 {
            tools.push(format!("{}.{} x{b}", a >> 16, a & 0xffff));
        }
    }
    None
}

fn elf(img: &Image, o: &mut Out) -> Signature {
    let signature = Signature::default();
    let data = img.data();
    let r = Reader::new(data);
    if r.u8(4) != Some(2) {
        return signature;
    }
    let (at, size, n) = (r.u64(32).unwrap_or(0), r.u16(54).unwrap_or(0), r.u16(56).unwrap_or(0));
    let (mut stack, mut relro, mut dynamic, mut interp) = (None, false, None, None);
    for i in 0..u64::from(n) {
        let p = r.part(at.saturating_add(i * u64::from(size)), size.into());
        let (Some(kind), Some(flags), Some(off), Some(len)) = (p.u32(0), p.u32(4), p.u64(8), p.u64(32)) else { break };
        match kind {
            2 => dynamic = Some((off, len)),
            3 => interp = r.text(off, len.min(256)),
            4 => notes(&r.part(off, len.min(1 << 16)), o),
            0x6474_e551 => stack = Some(flags & 1 != 0),
            0x6474_e552 => relro = true,
            _ => {}
        }
    }
    let mut now = false;
    let mut canary = false;
    if let Some((off, len)) = dynamic {
        let d = r.part(off, len.min(1 << 16));
        for i in 0..len.min(1 << 16) / 16 {
            let (Some(tag), Some(v)) = (d.u64(16 * i), d.u64(16 * i + 8)) else { break };
            match tag {
                0 => break,
                24 => now = true,
                30 => now |= v & 8 != 0,
                0x6fff_fffb => now |= v & 1 != 0,
                _ => {}
            }
        }
    }
    canary |= img.imports.iter().any(|i| i.name.starts_with("__stack_chk_fail"));
    if let Some(i) = interp {
        o.fact("interpreter", i);
    }
    o.fact("linking", if dynamic.is_some() { "dynamic" } else { "static" });
    o.fact("random addresses (PIE)", yes(img.kind == Kind::Library || r.u16(16) == Some(3)));
    // Without the header the kernel allows it on x86.
    o.fact("no execution of data (NX)", yes(stack == Some(false)));
    o.fact(
        "read-only relocations (RELRO)",
        if !relro {
            "no"
        } else if now {
            "full"
        } else {
            "partial"
        },
    );
    o.fact("stack protector", yes(canary));
    o.fact("symbols", if img.symbols.is_empty() { "stripped" } else { "there are some" });
    if stack == Some(true) {
        o.find("Executable stack", "the program asks for a stack that can be executed".into(), None, 35, true);
    }
    if let Some(c) = img.sections.iter().find(|s| s.name == ".comment") {
        let mut seen: Vec<String> = Vec::new();
        for s in part(data, c.offset, c.file_size.min(1 << 16)).split(|b| *b == 0).filter(|s| !s.is_empty()) {
            let s = String::from_utf8_lossy(s).into_owned();
            if !seen.contains(&s) && seen.len() < 16 {
                seen.push(s);
            }
        }
        o.fact("compiler", seen.join("; "));
    }
    if img.sections.is_empty() {
        o.find("No section table", "tools for analysis need it, the kernel does not".into(), None, 25, true);
    }
    let sections = r.u64(40).unwrap_or(0).saturating_add(u64::from(r.u16(60).unwrap_or(0)) * 64);
    let ends = img.segments.iter().map(|s| s.offset.saturating_add(s.file_size));
    let filled = |s: &&firefly_lift::Section| s.file_size > 0;
    let more = img.sections.iter().filter(filled).map(|s| s.offset.saturating_add(s.file_size));
    // Sections outside of memory (symbols, debugging) are not all in the list, but in front of the section table.
    let end = ends.chain(more).fold(sections, u64::max);
    overlay(data, img, end, &signature, o);
    signature
}

fn notes(r: &Reader, o: &mut Out) {
    let mut at = 0;
    while let (Some(name), Some(len), Some(kind)) = (r.u32(at), r.u32(at + 4), r.u32(at + 8)) {
        let start = at + 12 + u64::from(name).next_multiple_of(4);
        if kind == 3
            && r.slice(at + 12, 4) == Some(b"GNU\0")
            && len <= 64
            && let Some(id) = r.slice(start, len.into())
        {
            o.fact("build id", hex(id));
        }
        at = start + u64::from(len).next_multiple_of(4);
    }
}

fn macho(bytes: &[u8], img: &Image, o: &mut Out) -> Signature {
    let data = img.data();
    let r = Reader::new(data);
    let wide = r.u32(0) == Some(0xfeed_facf);
    let flags = r.u32(24).unwrap_or(0);
    o.fact("random addresses (PIE)", yes(flags & 0x20_0000 != 0 || img.kind == Kind::Library));
    let mut at = if wide { 32 } else { 28 };
    let mut signatures = Vec::new();
    // Where the program ends in the file.
    let mut end = 0;
    for _ in 0..r.u32(16).unwrap_or(0).min(4096) {
        let (Some(cmd), Some(size)) = (r.u32(at), r.u32(at + 4)) else { break };
        let version = |v: u32| format!("{}.{}.{}", v >> 16, v >> 8 & 0xff, v & 0xff);
        let word = |a: u64| r.u32(at + a).map_or(0, u64::from);
        match cmd {
            0x19 => end = end.max(r.u64(at + 40).unwrap_or(0).saturating_add(r.u64(at + 48).unwrap_or(0))),
            1 => end = end.max(word(32) + word(36)),
            0x1b => {
                if let Some(id) = r.slice(at + 8, 16) {
                    o.fact("UUID", hex(id));
                }
            }
            0x1d => signatures.push((word(8), word(12))),
            0x24 | 0x32 => {
                let v = if cmd == 0x24 { r.u32(at + 8) } else { r.u32(at + 12) };
                o.fact("lowest system", version(v.unwrap_or(0)));
            }
            0x21 | 0x2c if r.u32(at + 16).is_some_and(|id| id != 0) => {
                o.find(
                    "Encrypted code",
                    "the system decrypts a part of the program".into(),
                    Some(at + img.offset),
                    40,
                    true,
                );
            }
            _ => {}
        }
        if size < 8 {
            break;
        }
        at += u64::from(size);
    }
    let signature = Signature::macho(data, img.offset, &signatures[..signatures.len().min(PARTS)]);
    if signatures.len() > PARTS {
        o.0.notes.push(format!("{} signatures; only the first {PARTS} were read", signatures.len()));
    }
    o.fact("signature", signature.fact());
    let canary = img.imports.iter().any(|i| i.name.contains("__stack_chk_fail"));
    o.fact("stack protector", yes(canary));
    // Object files have symbols and more behind their only segment.
    if !matches!(img.kind, Kind::Object | Kind::Other) {
        overlay(bytes, img, end, &signature, o);
    }
    between(bytes, o);
    signature
}

/// What is in none of the parts of a universal file: nobody else will look at it.
fn between(bytes: &[u8], o: &mut Out) {
    let Ok(all) = firefly_lift::universal(bytes) else { return };
    let parts = all.parts.iter().map(|p| p.offset..p.offset.saturating_add(p.size));
    let used = std::iter::once(0..all.header).chain(parts).collect();
    let there: Vec<_> = holes(bytes.len() as u64, used).into_iter().filter_map(|h| filled(bytes, h)).collect();
    if let Some((at, detail, known)) = describe(bytes, &there) {
        let title = "Data in no part of the universal file";
        o.find(title, detail, Some(at), if known { 60 } else { 50 }, true);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dates() {
        for (s, want) in [
            (0, "1970-01-01 00:00:00 UTC"),
            (951_782_400, "2000-02-29 00:00:00 UTC"),
            (1_000_000_000, "2001-09-09 01:46:40 UTC"),
            (4_294_967_295, "2106-02-07 06:28:15 UTC"),
        ] {
            assert_eq!(date(s), want);
        }
    }

    #[test]
    fn ordinals() {
        assert_eq!(ORDINALS.get(&("ws2_32", 115)), Some(&"WSAStartup"));
        assert_eq!(ORDINALS.get(&("oleaut32", 2)), Some(&"SysAllocString"));
    }
}
