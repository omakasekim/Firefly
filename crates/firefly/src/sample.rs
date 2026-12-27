//! Reads the file that is analysed. It is opened for reading only, read once, and never started; at the end its
//! hash is taken again.

use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use firefly_ir::Abi;
use firefly_lift::{Format, Image};
use firefly_store::sha256;

/// Larger files are refused.
pub const LARGEST: u64 = 512 << 20;

pub struct Loaded {
    pub path: PathBuf,
    pub image: Arc<Image>,
    /// The whole file, or the code where it holds hexadecimal digits.
    pub data: Vec<u8>,
    pub decoded: bool,
    pub about: firefly_store::Sample,
}

/// How bytes without a header are to be understood.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Raw {
    pub base: u64,
    pub abi: Abi,
    /// The file holds hexadecimal digits.
    pub hex: bool,
}

pub fn read(path: &Path) -> Result<Vec<u8>, String> {
    let at = |e: std::io::Error| format!("{}: {e}", path.display());
    // Looked at before it is opened: opening a pipe could wait for ever.
    let meta = std::fs::metadata(path).map_err(at)?;
    if !meta.is_file() {
        return Err(format!("{}: not a file", path.display()));
    }
    let too_large = || format!("{}: larger than {} MiB", path.display(), LARGEST >> 20);
    if meta.len() > LARGEST {
        return Err(too_large());
    }
    let mut data = Vec::new();
    File::open(path).map_err(at)?.take(LARGEST + 1).read_to_end(&mut data).map_err(at)?;
    // It may have grown meanwhile.
    if data.len() as u64 > LARGEST { Err(too_large()) } else { Ok(data) }
}

pub fn load(path: &Path, raw: Option<Raw>) -> Result<Loaded, String> {
    let mut data = read(path)?;
    let about = firefly_store::Sample {
        name: path.file_name().map(|n| crate::text::short(&n.to_string_lossy(), 200)).unwrap_or_default(),
        size: data.len() as u64,
        sha256: sha256(&data),
    };
    let image = match raw {
        Some(r) => {
            if r.hex {
                let text =
                    std::str::from_utf8(&data).map_err(|_| format!("{}: not hexadecimal text", path.display()))?;
                data = firefly_lift::from_hex(text).map_err(|e| format!("{}: {e}", path.display()))?;
            }
            Image::raw(&data, r.base, r.abi)
        }
        None => Image::parse(&data),
    };
    let image = image.map_err(|e| {
        let hint = if raw.is_none() { ". For bytes without a header use --raw ADDRESS" } else { "" };
        format!("{}: {e}{hint}", path.display())
    })?;
    Ok(Loaded { path: path.into(), image: Arc::new(image), data, decoded: raw.is_some_and(|r| r.hex), about })
}

impl Loaded {
    /// Fails if the file is not the one that was read any more.
    pub fn unchanged(&self) -> Result<(), String> {
        let now = sha256(&read(&self.path)?);
        if now == self.about.sha256 {
            return Ok(());
        }
        Err(format!(
            "{} was changed during the analysis: its sha256 was {} and is {now}. The results are about the first one",
            self.path.display(),
            self.about.sha256
        ))
    }
}

fn hexadecimal(what: &str) -> bool {
    what.starts_with("0x") || what.starts_with("0X")
}

/// Which of these functions somebody means, each of which has an address and a name: the one with this name, or else at this
/// address. `0x...` is always an address, but `add` and `f30` are names too.
///
/// Some systems put a `_` in front of names. It can be left out, and in a Mach-O file, where the loader takes it off, it can be
/// there: `nm` and `otool` show it.
pub fn named<'a, T>(
    all: &'a [T],
    of: impl Fn(&'a T) -> (u64, &'a str),
    format: &str,
    what: &str,
) -> Result<Option<&'a T>, String> {
    let is = |n: &str| n == what;
    let shown = |n: &str| format == Format::MachO.to_string() && Some(n) == what.strip_prefix('_');
    let short = |n: &str| n.strip_prefix('_') == Some(what);
    let ways: [&dyn Fn(&str) -> bool; 3] = [&is, &shown, &short];
    for same in ways.into_iter().filter(|_| !hexadecimal(what)) {
        let hits: Vec<&T> = all.iter().filter(|f| same(of(f).1)).collect();
        if let [one] = hits.as_slice() {
            return Ok(Some(one));
        }
        if !hits.is_empty() {
            let more = if hits.len() > 20 { ", ..." } else { "" };
            let addresses: Vec<String> = hits.iter().take(20).map(|f| format!("{:#x}", of(f).0)).collect();
            return Err(format!(
                "{} functions have the name `{}`. Give the address of the one that you mean: {}{more}",
                hits.len(),
                crate::text::short(what, 80),
                addresses.join(", ")
            ));
        }
    }
    Ok(crate::text::address(what).and_then(|a| all.iter().find(|f| of(f).0 == a)))
}

/// Finds a function by its name or its address.
pub fn find(image: &Image, what: &str) -> Result<firefly_lift::Found, String> {
    let all = firefly_lift::functions(image);
    if let Some(f) = named(&all, |f| (f.addr, &f.name), &image.format.to_string(), what)? {
        return Ok(f.clone());
    }
    match crate::text::address(what) {
        Some(a) if hexadecimal(what) => unlisted(image, a).ok_or_else(|| format!("no code at {what}")),
        Some(_) => Err(format!("no code at {what}")),
        None => Err(format!("no function `{}`. `firefly functions FILE` lists them", crate::text::short(what, 80))),
    }
}

/// A function that is in no list. The user knows better than the tables of the file.
pub fn unlisted(image: &Image, addr: u64) -> Option<firefly_lift::Found> {
    image.is_code(addr).then(|| firefly_lift::Found {
        addr,
        name: image.name_at(addr).map_or_else(|| format!("sub_{addr:x}"), Into::into),
        size: None,
        how: firefly_lift::How::Call,
        stub: false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn which_one_is_meant() {
        let all = [
            (0xf30, "m21"),
            (0x10, "f30"),
            (0x20, "_add"),
            (0x30, "add"),
            (0x40, "_only"),
            (0xadd, "two"),
            (0x50, "two"),
        ];
        let find = |format: &str, what: &str| named(&all, |f| *f, format, what).map(|f| f.map(|f| f.0));
        let at = |what: &str| find("ELF", what);
        // A name that is a number too, and the address.
        assert_eq!((at("f30"), at("0xf30"), at("F30")), (Ok(Some(0x10)), Ok(Some(0xf30)), Ok(Some(0xf30))));
        // The exact name first, wherever it stands.
        assert_eq!((at("add"), at("_add"), at("only")), (Ok(Some(0x30)), Ok(Some(0x20)), Ok(Some(0x40))));
        assert_eq!((at("0xadd"), at("0x99"), at("nobody")), (Ok(Some(0xadd)), Ok(None), Ok(None)));
        // As the tools of a Mac show it.
        assert_eq!((at("_f30"), find("Mach-O", "_f30")), (Ok(None), Ok(Some(0x10))));
        assert_eq!((find("Mach-O", "_add"), find("Mach-O", "__add")), (Ok(Some(0x20)), Ok(Some(0x20))));
        assert_eq!((find("Mach-O", "_only"), find("Mach-O", "only")), (Ok(Some(0x40)), Ok(Some(0x40))));
        // Two of them.
        assert!(at("two").unwrap_err().ends_with("0xadd, 0x50") && find("Mach-O", "_two").is_err());
        let many = [(1u64, "x"); 30];
        let of = |what: &str| named(&many, |f| *f, "ELF", what);
        assert!(of("x").unwrap_err().starts_with("30 functions") && of("1").is_ok());
    }

    #[test]
    fn a_changed_file_is_noticed() {
        let d = tempfile::tempdir().unwrap();
        let p = d.path().join("x.bin");
        // mov eax, edi; ret
        std::fs::write(&p, [0x89, 0xf8, 0xc3]).unwrap();
        let raw = Raw { base: 0x1000, abi: Abi::SysV, hex: false };
        let l = load(&p, Some(raw)).unwrap();
        l.unchanged().unwrap();
        assert_eq!(find(&l.image, "0x1000").unwrap().addr, 0x1000);
        assert!(find(&l.image, "0x9000").is_err() && find(&l.image, "nobody").is_err());
        std::fs::write(&p, [0xc3]).unwrap();
        assert!(l.unchanged().unwrap_err().contains("was changed"));
        std::fs::write(&p, "89 f8 c3").unwrap();
        assert!(load(&p, Some(Raw { hex: true, ..raw })).is_ok());
        assert!(load(&p, None).err().unwrap().contains("--raw"));
        assert!(load(d.path(), None).err().unwrap().contains("not a file"));
    }
}
