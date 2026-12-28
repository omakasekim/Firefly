//! A program as its loader would put it into memory.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

use firefly_ir::Abi;
use serde::Serialize;

use crate::read::Reader;
use crate::{elf, macho, pe};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Format {
    Elf,
    MachO,
    Pe,
    /// Bytes without a header.
    Raw,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Arch {
    X86_64,
    X86,
    Arm64,
    Other(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
    Executable,
    Library,
    /// Not linked yet: its addresses mean nothing, so nothing in it is lifted.
    Object,
    Driver,
    Raw,
    Other,
}

impl fmt::Display for Format {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self {
            Format::Elf => "ELF",
            Format::MachO => "Mach-O",
            Format::Pe => "PE",
            Format::Raw => "raw",
        })
    }
}

impl fmt::Display for Arch {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Arch::X86_64 => f.write_str("x86-64"),
            Arch::X86 => f.write_str("x86"),
            Arch::Arm64 => f.write_str("arm64"),
            Arch::Other(n) => write!(f, "machine {n:#x}"),
        }
    }
}

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self {
            Kind::Executable => "executable",
            Kind::Library => "library",
            Kind::Object => "object file",
            Kind::Driver => "driver",
            Kind::Raw => "code",
            Kind::Other => "file",
        })
    }
}

/// A range of memory the loader fills.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Segment {
    pub name: String,
    pub addr: u64,
    pub size: u64,
    pub offset: u64,
    /// Bytes that come from the file. The rest is zero.
    pub file_size: u64,
    pub read: bool,
    pub write: bool,
    pub exec: bool,
}

impl Segment {
    pub fn contains(&self, a: u64) -> bool {
        a >= self.addr && a - self.addr < self.size
    }
}

/// A section, where the format has them beside segments. For a PE file they are the same.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Section {
    pub name: String,
    pub addr: u64,
    pub size: u64,
    pub offset: u64,
    pub file_size: u64,
    pub read: bool,
    pub write: bool,
    pub exec: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum SymbolKind {
    Function,
    Data,
    Other,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Symbol {
    pub name: String,
    pub addr: u64,
    pub size: u64,
    pub kind: SymbolKind,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Import {
    /// `#7` where the import is by ordinal.
    pub name: String,
    pub library: Option<String>,
    /// Where the loader writes its address.
    pub slot: Option<u64>,
    /// Loaded only when it is called the first time (PE).
    pub delayed: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Export {
    pub name: String,
    pub addr: u64,
}

/// How a function was found, the surest first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum How {
    Symbol,
    Export,
    Entry,
    /// `.eh_frame`, `.pdata` or `LC_FUNCTION_STARTS`.
    Unwind,
    /// Called by code that was found.
    Call,
    /// `.init_array`, TLS callbacks.
    Init,
}

impl fmt::Display for How {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self {
            How::Symbol => "symbol",
            How::Export => "export",
            How::Entry => "entry",
            How::Unwind => "unwind table",
            How::Call => "call",
            How::Init => "initialiser",
        })
    }
}

/// What the loader writes over the bytes of the file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Fix {
    /// These 8 bytes.
    Value(u64),
    /// 8 bytes nobody knows before the program runs.
    Unknown,
}

/// Limits on what is read from one file. A real program is far below them; a file that is made to be hostile
/// stops here. What is left out is said in [`Image::notes`].
pub(crate) const MAX_NAMES: usize = 1 << 20;
pub(crate) const MAX_NAME_BYTES: usize = 64 << 20;
pub(crate) const MAX_FIXES: usize = 1 << 21;
pub(crate) const MAX_NAME: u64 = 4096;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadError(pub String);

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for LoadError {}

pub(crate) fn bad<T>(what: impl Into<String>) -> Result<T, LoadError> {
    Err(LoadError(what.into()))
}

/// Ranges of addresses: in order, and none touches the next one. So a question takes no longer for a file that names
/// very many of them.
#[derive(Clone, Debug, Default)]
pub(crate) struct Ranges(BTreeMap<u64, u64>);

impl Ranges {
    pub fn add(&mut self, mut from: u64, size: u64) {
        let mut end = from.saturating_add(size);
        if end == from {
            return;
        }
        while let Some((s, e)) = self.0.range(..=end).next_back().map(|(s, e)| (*s, *e))
            && e >= from
        {
            (from, end) = (from.min(s), end.max(e));
            self.0.remove(&s);
        }
        self.0.insert(from, end);
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    /// Whether a part of `from..end` is in one of them.
    fn meet(&self, from: u64, end: u64) -> bool {
        self.0.range(..end).next_back().is_some_and(|(_, e)| *e > from)
    }

    /// Whether `from..end` is in them as a whole.
    fn cover(&self, from: u64, end: u64) -> bool {
        self.0.range(..=from).next_back().is_some_and(|(_, e)| *e >= end)
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct Image {
    pub format: Format,
    pub arch: Arch,
    pub kind: Kind,
    #[serde(serialize_with = "abi_name")]
    pub abi: Abi,
    /// The address the file is linked for. Everything Firefly says about it is said for this address.
    pub base: u64,
    /// Where the image begins in the file it was read from: not 0 for a part of a universal file.
    pub offset: u64,
    pub entry: Option<u64>,
    pub segments: Vec<Segment>,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
    pub imports: Vec<Import>,
    pub exports: Vec<Export>,
    pub libraries: Vec<String>,
    /// What was odd in the file, and what was left out.
    pub notes: Vec<String>,
    /// Starts of functions from tables of the file: address, size (0 if unknown), how.
    #[serde(skip)]
    pub(crate) starts: Vec<(u64, u64, How)>,
    /// Ranges that are read-only once the program runs, though their segment is writable.
    #[serde(skip)]
    pub(crate) sealed: Ranges,
    /// Ranges that can change, though their segment is read-only or sealed.
    #[serde(skip)]
    pub(crate) loose: Ranges,
    /// Tables between the functions, of which the file says so.
    #[serde(skip)]
    pub(crate) tables: Ranges,
    /// Where each of these places begins; one can hold several tables.
    #[serde(skip)]
    pub(crate) begins: BTreeSet<u64>,
    #[serde(skip)]
    pub(crate) fixes: BTreeMap<u64, Fix>,
    /// Ranges that the loader fills with something that is not known from the file.
    #[serde(skip)]
    pub(crate) copied: Ranges,
    /// Names of code that only jumps to an import, and of the slots of imports.
    #[serde(skip)]
    pub(crate) stubs: BTreeMap<u64, String>,
    #[serde(skip)]
    pub(crate) slots: BTreeMap<u64, String>,
    #[serde(skip)]
    pub(crate) names: BTreeMap<u64, String>,
    #[serde(skip)]
    pub(crate) name_bytes: usize,
    #[serde(skip)]
    pub(crate) data: Arc<[u8]>,
}

fn abi_name<S: serde::Serializer>(a: &Abi, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(match a {
        Abi::SysV => "sysv",
        Abi::Windows => "windows",
    })
}

impl Image {
    pub(crate) fn empty(format: Format, data: &[u8]) -> Image {
        Image {
            format,
            arch: Arch::X86_64,
            kind: Kind::Other,
            abi: Abi::SysV,
            base: 0,
            offset: 0,
            entry: None,
            segments: vec![],
            sections: vec![],
            symbols: vec![],
            imports: vec![],
            exports: vec![],
            libraries: vec![],
            notes: vec![],
            starts: vec![],
            sealed: Ranges::default(),
            loose: Ranges::default(),
            tables: Ranges::default(),
            begins: BTreeSet::new(),
            fixes: BTreeMap::new(),
            copied: Ranges::default(),
            stubs: BTreeMap::new(),
            slots: BTreeMap::new(),
            names: BTreeMap::new(),
            name_bytes: 0,
            data: data.into(),
        }
    }

    /// Reads an ELF, Mach-O (a universal file: its x86-64 part) or PE file.
    pub fn parse(data: &[u8]) -> Result<Image, LoadError> {
        let r = Reader::new(data);
        let mut img = match (r.u32(0), r.u32_be(0)) {
            (Some(0x464c_457f), _) => elf::parse(data)?,
            (Some(0xfeed_facf | 0xfeed_face), _) => macho::parse(data)?,
            (_, Some(0xcafe_babe | 0xcafe_babf)) => macho::parse_fat(data)?,
            (Some(m), _) if m & 0xffff == 0x5a4d => pe::parse(data)?,
            (_, Some(0xfeed_facf | 0xfeed_face)) => return bad("a big-endian Mach-O file"),
            _ => return bad("neither ELF, Mach-O nor PE; give raw code with its address"),
        };
        img.finish();
        Ok(img)
    }

    /// Code without a header, at the address `base`.
    pub fn raw(code: &[u8], base: u64, abi: Abi) -> Result<Image, LoadError> {
        if code.is_empty() {
            return bad("no code");
        }
        if base.checked_add(code.len() as u64).is_none() {
            return bad("the code would go past the end of the address space");
        }
        let mut img = Image::empty(Format::Raw, code);
        let size = code.len() as u64;
        img.kind = Kind::Raw;
        img.abi = abi;
        img.base = base;
        img.entry = Some(base);
        img.segments.push(Segment {
            name: "code".into(),
            addr: base,
            size,
            offset: 0,
            file_size: size,
            read: true,
            write: false,
            exec: true,
        });
        img.finish();
        Ok(img)
    }

    /// Says that a function begins there, as a symbol does. For tests with code that has none.
    #[doc(hidden)]
    pub fn begin(&mut self, addr: u64) {
        self.starts.push((addr, 0, How::Symbol));
    }

    /// The bytes of the program: of the file, or of its part for one processor, which begins at [`Image::offset`].
    pub fn data(&self) -> &[u8] {
        &self.data
    }

    /// Takes a name unless the file has too many of them.
    pub(crate) fn take_name(&mut self, name: &str) -> bool {
        self.name_bytes += name.len();
        let n = self.symbols.len() + self.imports.len() + self.exports.len();
        let ok = self.name_bytes <= MAX_NAME_BYTES && n < MAX_NAMES;
        if !ok {
            self.note("too many names: the rest is left out");
        }
        ok
    }

    pub(crate) fn note(&mut self, what: impl Into<String>) {
        let what = what.into();
        if self.notes.len() < 100 && !self.notes.contains(&what) {
            self.notes.push(what);
        }
    }

    /// Two that lie over each other are both unknown: the result depends on the order of the loader.
    pub(crate) fn fix(&mut self, addr: u64, f: Fix) -> Result<(), LoadError> {
        if self.fixes.len() >= MAX_FIXES {
            return bad("too many relocations");
        }
        let mut clash = false;
        for (_, old) in self.fixes.range_mut(addr.saturating_sub(7)..=addr.saturating_add(7)) {
            *old = Fix::Unknown;
            clash = true;
        }
        self.fixes.insert(addr, if clash { Fix::Unknown } else { f });
        Ok(())
    }

    /// Finds code that only jumps to an import, `jmp [slot]`, perhaps after `endbr64`. Of every range: address,
    /// length, and the distance between two entries.
    pub(crate) fn name_stubs(&mut self, ranges: &[(u64, u64, u64)]) {
        if self.arch != Arch::X86_64 {
            return;
        }
        for i in &self.imports {
            if let Some(s) = i.slot {
                self.slots.entry(s).or_insert_with(|| i.name.clone());
            }
        }
        if self.slots.is_empty() {
            return;
        }
        let mut found = Vec::new();
        for (addr, size, step) in ranges {
            let Some(off) = self.offset_of(*addr) else { continue };
            let code = Reader::new(&self.data).part(off, *size);
            for at in (0..code.len()).step_by((*step).max(1) as usize) {
                let mut p = at;
                if code.u32(p) == Some(0xfa1e_0ff3) {
                    p += 4;
                }
                if code.u8(p) == Some(0xf2) {
                    p += 1;
                }
                if code.u16(p) != Some(0x25ff) {
                    continue;
                }
                let Some(d) = code.u32(p + 2) else { break };
                let slot = addr.wrapping_add(p + 6).wrapping_add(d as i32 as u64);
                if let Some(n) = self.slots.get(&slot) {
                    found.push((addr + at, n.clone()));
                }
            }
        }
        self.stubs.extend(found);
    }

    fn finish(&mut self) {
        self.segments.retain(|s| s.size > 0);
        let mut by_addr: Vec<(u64, u64)> = self.segments.iter().map(|s| (s.addr, s.size)).collect();
        by_addr.sort_unstable();
        if by_addr.windows(2).any(|w| w[0].0.saturating_add(w[0].1) > w[1].0) {
            self.note("segments lie over each other: what is in both is not read");
        }
        for s in &self.segments {
            if s.write && s.exec {
                self.notes.push(format!("segment {} is writable and executable", s.name));
            }
        }
        for i in &self.imports {
            if let Some(s) = i.slot {
                self.slots.entry(s).or_insert_with(|| i.name.clone());
            }
        }
        for (a, n) in &self.stubs {
            self.names.insert(*a, n.clone());
        }
        // Of several names for one address the first function wins, then the shorter name.
        let mut syms: Vec<&Symbol> = self.symbols.iter().filter(|s| s.kind != SymbolKind::Other).collect();
        syms.sort_by_key(|s| (s.kind != SymbolKind::Function, s.name.len()));
        for s in syms {
            self.names.entry(s.addr).or_insert_with(|| s.name.clone());
        }
        for e in &self.exports {
            self.names.entry(e.addr).or_insert_with(|| e.name.clone());
        }
    }

    /// The one segment that has the address. None if two have it: loaders differ in what they do then.
    pub fn segment_at(&self, a: u64) -> Option<&Segment> {
        let mut it = self.segments.iter().filter(|s| s.contains(a));
        let first = it.next()?;
        if it.next().is_some() { None } else { Some(first) }
    }

    pub fn section_at(&self, a: u64) -> Option<&Section> {
        self.sections.iter().find(|s| a >= s.addr && a - s.addr < s.size)
    }

    /// Whether all of these bytes, at least one, are in the memory of the file.
    pub(crate) fn holds(&self, a: u64, bytes: u8) -> bool {
        let last = a.checked_add(u64::from(bytes) - 1);
        last.is_some_and(|z| self.segment_at(a).is_some() && self.segment_at(z).is_some())
    }

    pub fn is_code(&self, a: u64) -> bool {
        self.segment_at(a).is_some_and(|s| s.exec && a - s.addr < s.file_size) && !self.is_table(a)
    }

    /// Whether a byte belongs to a table that lies between the functions. Only Mach-O files say so.
    pub fn is_table(&self, a: u64) -> bool {
        self.tables.meet(a, a.saturating_add(1))
    }

    /// Where the byte at an address is in [`Image::data`].
    pub fn offset_of(&self, a: u64) -> Option<u64> {
        let s = self.segment_at(a)?;
        let d = a - s.addr;
        if d < s.file_size { s.offset.checked_add(d) } else { None }
    }

    /// The address of a byte of [`Image::data`].
    pub fn addr_of(&self, offset: u64) -> Option<u64> {
        let s = self.segments.iter().find(|s| offset >= s.offset && offset - s.offset < s.file_size.min(s.size))?;
        s.addr.checked_add(offset - s.offset)
    }

    /// What is at `a` once the program is loaded and before it runs. None where nothing is mapped or the loader
    /// writes something the file does not tell.
    pub fn read(&self, a: u64, out: &mut [u8]) -> Option<()> {
        let s = self.segment_at(a)?;
        let end = a.checked_add(out.len() as u64)?;
        if end - s.addr > s.size {
            return None;
        }
        for (i, b) in out.iter_mut().enumerate() {
            let d = a - s.addr + i as u64;
            if i > 0 && self.segments.len() > 1 && self.segment_at(a + i as u64).is_none() {
                return None;
            }
            *b = if d < s.file_size { *self.data.get(usize::try_from(s.offset.checked_add(d)?).ok()?)? } else { 0 };
        }
        self.apply_fixes(a, end, out)
    }

    fn apply_fixes(&self, a: u64, end: u64, out: &mut [u8]) -> Option<()> {
        if self.copied.meet(a, end) {
            return None;
        }
        for (at, f) in self.fixes.range(a.saturating_sub(7)..end) {
            match f {
                Fix::Unknown => return None,
                Fix::Value(v) => {
                    for (i, b) in v.to_le_bytes().iter().enumerate() {
                        if let Some(d) = at.wrapping_add(i as u64).checked_sub(a)
                            && let Some(o) = usize::try_from(d).ok().and_then(|d| out.get_mut(d))
                        {
                            *o = *b;
                        }
                    }
                }
            }
        }
        Some(())
    }

    /// Bytes that are the same whenever the program runs: they are in memory nobody may write to, and the loader puts
    /// there what the file tells. Behind the bytes of the file there are none: a segment that is not writable may have
    /// something else than zeros there, whatever comes next in the file.
    pub fn constant(&self, a: u64, len: usize) -> Option<Vec<u8>> {
        let s = self.segment_at(a)?;
        let end = a.checked_add(len as u64)?;
        if s.write && !self.sealed.cover(a, end) {
            return None;
        }
        if end - s.addr > s.file_size || self.loose.meet(a, end) {
            return None;
        }
        let mut out = vec![0; len];
        self.read(a, &mut out)?;
        Some(out)
    }

    /// The name of what is at an address: a symbol, or an import behind a stub.
    pub fn name_at(&self, a: u64) -> Option<&str> {
        self.names.get(&a).map(String::as_str)
    }

    /// The import whose address the loader writes to this place.
    pub fn import_at_slot(&self, a: u64) -> Option<&str> {
        self.slots.get(&a).map(String::as_str)
    }

    /// The same, for a call through a stub.
    pub fn import_at_stub(&self, a: u64) -> Option<&str> {
        self.stubs.get(&a).map(String::as_str)
    }

    /// Whether the program was made by the Go compiler, whose functions have a calling convention of their own.
    pub fn is_go(&self) -> bool {
        self.sections.iter().any(|s| matches!(s.name.as_str(), ".gopclntab" | "__gopclntab" | ".go.buildinfo"))
    }
}

/// Reads code written as hexadecimal digits, with or without spaces, commas, `0x` and `\x`.
pub fn from_hex(text: &str) -> Result<Vec<u8>, LoadError> {
    let mut out = Vec::new();
    for word in text.split(|c: char| c.is_whitespace() || c == ',' || c == ';').filter(|w| !w.is_empty()) {
        for part in word.split("\\x").flat_map(|p| p.split("0x")).filter(|p| !p.is_empty()) {
            if part.len() % 2 != 0 || !part.bytes().all(|b| b.is_ascii_hexdigit()) {
                return bad(format!("not whole bytes in hexadecimal: `{}`", part.chars().take(40).collect::<String>()));
            }
            out.extend((0..part.len()).step_by(2).filter_map(|i| u8::from_str_radix(&part[i..i + 2], 16).ok()));
        }
    }
    if out.is_empty() { bad("no code") } else { Ok(out) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hex() {
        assert_eq!(from_hex("48 89,0xc3 \\x90\\xcc 4889c3").unwrap(), [0x48, 0x89, 0xc3, 0x90, 0xcc, 0x48, 0x89, 0xc3]);
        for bad in ["", "4", "zz", "48 8", "é"] {
            assert!(from_hex(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn fixes_and_constants() {
        let mut i = Image::raw(&[1; 64], 0x1000, Abi::SysV).unwrap();
        i.fix(0x1010, Fix::Value(0x0807_0605_0403_0201)).unwrap();
        i.fix(0x1020, Fix::Unknown).unwrap();
        i.copied.add(0x1028, 8);
        assert_eq!(i.constant(0x100f, 3).unwrap(), [1, 1, 2]);
        assert_eq!(i.constant(0x1014, 4).unwrap(), [5, 6, 7, 8]);
        assert_eq!(i.constant(0x1018, 8).unwrap(), [1; 8]);
        assert_eq!(i.constant(0x1019, 8), None);
        assert_eq!(i.constant(0x102f, 1), None);
        assert_eq!(i.constant(0x1030, 16).unwrap(), [1; 16]);
        assert_eq!(i.constant(0x1030, 17), None);
        assert_eq!(i.constant(u64::MAX, 2), None);
        i.fix(0x1014, Fix::Value(0)).unwrap();
        assert_eq!(i.constant(0x1010, 1), None);
        i.segments[0].write = true;
        assert_eq!(i.constant(0x1000, 1), None);
        i.sealed.add(0x1000, 8);
        assert!(i.constant(0x1000, 8).is_some());
        assert!(i.constant(0x1000, 9).is_none());
        i.loose.add(0x1004, 1);
        assert!(i.constant(0x1000, 4).is_some());
        assert!(i.constant(0x1000, 5).is_none() && i.constant(0x1004, 1).is_none());
        assert!(i.constant(0x1005, 3).is_some());
        i.segments[0].file_size = 6;
        assert!(i.constant(0x1005, 1).is_some());
        assert!(i.constant(0x1005, 2).is_none());
    }

    /// Against a list of single bytes.
    #[test]
    fn ranges() {
        let mut seed = 1u64;
        let mut next = |n: u64| {
            seed = seed.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
            (seed >> 33) % n
        };
        for _ in 0..200 {
            let (mut r, mut bytes) = (Ranges::default(), [false; 80]);
            for _ in 0..next(12) {
                let (from, size) = (next(60), next(12));
                r.add(from, size);
                bytes[from as usize..(from + size) as usize].fill(true);
            }
            for from in 0..70 {
                for end in from + 1..75 {
                    let part = &bytes[from as usize..end as usize];
                    assert_eq!(r.meet(from, end), part.contains(&true), "{r:?} {from} {end}");
                    assert_eq!(r.cover(from, end), !part.contains(&false), "{r:?} {from} {end}");
                }
            }
            let all: Vec<_> = r.0.iter().collect();
            assert!(all.windows(2).all(|w| w[0].1 < w[1].0), "{r:?}");
        }
        let mut r = Ranges::default();
        r.add(u64::MAX - 1, 9);
        assert!(r.meet(u64::MAX - 1, u64::MAX) && !r.meet(0, u64::MAX - 1));
    }

    #[test]
    fn two_segments_at_one_address() {
        let mut i = Image::raw(&[1; 64], 0x1000, Abi::SysV).unwrap();
        let mut s = i.segments[0].clone();
        s.addr += 32;
        i.segments.push(s);
        assert!(i.constant(0x1000, 32).is_some());
        assert!(i.constant(0x1000, 33).is_none());
        assert!(!i.is_code(0x1030));
        assert!(i.is_code(0x1050));
        assert!(i.holds(0x1010, 8) && i.holds(0x1058, 8) && !i.holds(0x1059, 8));
        assert!(!i.holds(0xfff, 2) && !i.holds(u64::MAX, 2) && !i.holds(0x1060, 1));
    }
}
