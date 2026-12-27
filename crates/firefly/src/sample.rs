//! Reads the file that is analysed. It is opened for reading only, read once, and never started; at the end its
//! hash is taken again.

use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use firefly_ir::Abi;
use firefly_lift::Image;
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

/// Finds a function by its address or its name.
pub fn find(image: &Image, what: &str) -> Result<firefly_lift::Found, String> {
    let all = firefly_lift::functions(image);
    if let Some(f) = all.iter().find(|f| f.name == what || f.name.strip_prefix('_') == Some(what)) {
        return Ok(f.clone());
    }
    let hex = what.starts_with("0x") || what.starts_with("0X");
    match crate::text::address(what) {
        Some(a) => {
            if let Some(f) = all.iter().find(|f| f.addr == a) {
                return Ok(f.clone());
            }
            if hex && image.is_code(a) {
                // The user knows better than the tables of the file.
                return Ok(firefly_lift::Found {
                    addr: a,
                    name: image.name_at(a).map_or_else(|| format!("sub_{a:x}"), Into::into),
                    size: None,
                    how: firefly_lift::How::Call,
                    stub: false,
                });
            }
            Err(format!("no code at {what}"))
        }
        None => Err(format!("no function `{}`. `firefly functions FILE` lists them", crate::text::short(what, 80))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
