//! Triage: what a program file is, what it holds and what it hides, read from its bytes.
//!
//! Nothing is run, unpacked or sent anywhere. The input is taken for hostile: every table has a limit, and where one
//! was reached [`Triage::notes`] says so.
//!
//! A [`Finding`] that is `sure` states what is in the file (a table, a string, a flag). The others are signs, which
//! harmless programs show too: none of them says that a file is malicious, and nothing found does not say that it is
//! harmless.
//!
//! ```
//! let image = firefly_lift::Image::raw(&[0xc3], 0x1000, firefly_ir::Abi::SysV).unwrap();
//! let t = firefly_triage::analyse(&[0xc3], Some(&image), &firefly_triage::Options::default());
//! assert_eq!(t.hashes.md5, "d78276f56f8ec8d4f8cca375e4534366");
//! ```

mod apihash;
mod code;
mod crypto;
mod decode;
mod findings;
mod header;
mod ioc;
mod packer;
mod signature;
mod strings;
mod yara;

use firefly_lift::{Image, functions};
use serde::{Deserialize, Serialize};
use sha2::Digest;

pub use yara::{HAS_YARA, YARA_HELP};

/// What to look for, and how much of it to keep.
#[derive(Clone, Debug)]
pub struct Options {
    /// The shortest string that is kept.
    pub min_string: usize,
    pub max_strings: usize,
    /// YARA rules: a name for messages (such as the file) and the text of the rules.
    pub rules: Vec<(String, String)>,
    /// How long the rules may run, in seconds.
    pub yara_seconds: u64,
}

impl Default for Options {
    fn default() -> Options {
        Options { min_string: 5, max_strings: 50_000, rules: vec![], yara_seconds: 30 }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Triage {
    pub file: FileInfo,
    pub hashes: Hashes,
    /// What the headers say: time stamps, protections, compiler.
    pub facts: Vec<Fact>,
    pub sections: Vec<SectionInfo>,
    pub imports: Vec<Imported>,
    pub exports: Vec<Exported>,
    /// By offset; strings that were decoded or put together by code are at the end.
    pub strings: Vec<Text>,
    pub iocs: Vec<Ioc>,
    pub crypto: Vec<Constant>,
    pub api_hashes: Vec<ApiHash>,
    /// None if no rules were given.
    pub yara: Option<YaraResult>,
    /// Everything worth a look in one list, the weightiest first.
    pub findings: Vec<Finding>,
    /// Limits that were reached, and what could not be read.
    pub notes: Vec<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct FileInfo {
    pub size: u64,
    /// As `Format`, `Arch` and `Kind` of firefly-lift print; "unknown" if no loader takes the file.
    pub format: String,
    pub arch: String,
    pub kind: String,
    pub base: Option<u64>,
    pub entry: Option<u64>,
    pub functions: usize,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Hashes {
    pub md5: String,
    pub sha1: String,
    pub sha256: String,
    pub crc32: String,
    /// The usual hash of a PE file's imports.
    pub imphash: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Fact {
    pub name: String,
    pub value: String,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SectionInfo {
    pub name: String,
    pub addr: u64,
    pub size: u64,
    pub offset: u64,
    pub file_size: u64,
    /// `rwx`, with `-` for what is not allowed.
    pub rights: String,
    /// Bits per byte of what is in the file: 0 to 8.
    pub entropy: f64,
    pub md5: String,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Imported {
    pub library: Option<String>,
    pub name: String,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Exported {
    pub name: String,
    pub addr: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Encoding {
    Ascii,
    Utf8,
    Utf16,
    /// Written to the stack by instructions.
    Stack,
    StackUtf16,
    Base64,
    /// Every byte xor the key.
    Xor(u8),
    /// The key added to every byte.
    Add(u8),
    Rot13,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Text {
    pub text: String,
    pub encoding: Encoding,
    /// Where it is in the file; of a string on the stack, where the first instruction is that writes it.
    pub offset: u64,
    pub addr: Option<u64>,
    /// It goes on, but is longer than what is kept.
    pub cut: bool,
    /// Functions with an instruction that names its address, or that builds it.
    pub used_by: Vec<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IocKind {
    Url,
    Domain,
    Ipv4,
    Ipv6,
    Email,
    Path,
    Registry,
    Mutex,
    Pipe,
    UserAgent,
    Command,
    Wallet,
    Pdb,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Ioc {
    pub kind: IocKind,
    pub raw: String,
    /// Written so that nothing makes a link of it.
    pub defanged: String,
    pub offset: u64,
    pub addr: Option<u64>,
    /// How the string was hidden that has it, or how it was stored.
    pub encoding: Encoding,
    /// Belongs to a standard, a certificate authority or the like: in many harmless programs.
    pub common: bool,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Constant {
    /// Such as "AES".
    pub algorithm: String,
    /// Such as "S-box".
    pub what: String,
    pub offset: u64,
    pub addr: Option<u64>,
    /// In the instructions of this function, not in a table.
    pub function: Option<u64>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ApiHash {
    pub hash: u32,
    pub name: String,
    pub algorithm: String,
    /// Where the number is: the instruction, or the place in a table.
    pub addr: Option<u64>,
    pub offset: u64,
    /// More numbers of the same algorithm were found, which chance does not do.
    pub sure: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct YaraResult {
    pub matches: Vec<YaraMatch>,
    /// Rules that could not be compiled, a time limit, or that this build is without YARA.
    pub errors: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct YaraMatch {
    pub rule: String,
    pub namespace: String,
    pub tags: Vec<String>,
    pub meta: Vec<(String, String)>,
    /// The name of the pattern, and where it matched.
    pub places: Vec<(String, u64)>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Finding {
    pub title: String,
    pub detail: String,
    pub addr: Option<u64>,
    pub offset: Option<u64>,
    /// From 0 to 100: what to look at first. Not a chance that the file is malicious.
    pub weight: u8,
    /// It is in the file; otherwise it is a sign that can have another reason.
    pub sure: bool,
    /// The technique in MITRE ATT&CK that the sign belongs to.
    pub technique: Option<String>,
}

/// Looks at a file. `bytes` is the whole file, `image` what a loader made of it, if one could.
pub fn analyse(bytes: &[u8], image: Option<&Image>, options: &Options) -> Triage {
    let mut t = Triage { hashes: hashes(bytes), ..Triage::default() };
    t.file.size = bytes.len() as u64;
    let start = image.map_or(0, |i| i.offset);
    let data = part(bytes, start, image.map_or(u64::MAX, |i| i.data().len() as u64));
    let place = Place { image, data, start };
    let mut code = code::Code::default();
    match image {
        Some(i) => {
            let found = functions(i);
            t.file = FileInfo {
                size: bytes.len() as u64,
                format: i.format.to_string(),
                arch: i.arch.to_string(),
                kind: i.kind.to_string(),
                base: Some(i.base),
                entry: i.entry,
                functions: found.iter().filter(|f| !f.stub).count(),
            };
            t.notes.extend(i.notes.iter().cloned());
            t.sections = i.sections.iter().map(|s| section(bytes, start, s)).collect();
            t.imports =
                i.imports.iter().map(|m| Imported { library: m.library.clone(), name: m.name.clone() }).collect();
            t.exports = i.exports.iter().map(|e| Exported { name: e.name.clone(), addr: e.addr }).collect();
            if i.format == firefly_lift::Format::Pe {
                match header::imphash(i) {
                    Ok(h) => t.hashes.imphash = h,
                    Err(why) => t.notes.push(why),
                }
            }
            code = code::sweep(i, &found);
            t.notes.append(&mut code.notes);
        }
        None => {
            for v in [&mut t.file.format, &mut t.file.arch, &mut t.file.kind] {
                *v = "unknown".into();
            }
        }
    }
    let signature = header::facts(bytes, image, &mut t);
    strings::collect(&place, &code, options, &mut t);
    decode::collect(&place, &mut t);
    crypto::collect(&place, &code, &signature, &mut t);
    apihash::collect(&place, &code, &mut t);
    ioc::collect(&mut t);
    if !options.rules.is_empty() {
        t.yara = Some(yara::scan(bytes, options));
    }
    packer::look(&place, &signature, &mut t);
    findings::collect(image, &code, &signature, &mut t);
    signature.report(bytes, &mut t);
    findings::rules(&signature, &mut t);
    t.findings
        .sort_by(|a, b| b.weight.cmp(&a.weight).then_with(|| a.title.cmp(&b.title)).then(a.offset.cmp(&b.offset)));
    t
}

/// What is searched, and where its bytes are.
struct Place<'a> {
    image: Option<&'a Image>,
    /// The program: of a file for several processors only the part that was read, for the others are programs of their
    /// own, and what is in them says nothing about this one.
    data: &'a [u8],
    /// Where `data` begins in the file.
    start: u64,
}

impl Place<'_> {
    /// Offset in the file and address of a byte of `data`.
    fn of(&self, i: usize) -> (u64, Option<u64>) {
        (self.start + i as u64, self.image.and_then(|m| m.addr_of(i as u64)))
    }

    /// The offset in the file.
    fn offset(&self, addr: u64) -> Option<u64> {
        Some(self.image?.offset_of(addr)? + self.start)
    }
}

pub(crate) fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

pub(crate) fn md5(b: &[u8]) -> String {
    hex(&md5::Md5::digest(b))
}

fn hashes(b: &[u8]) -> Hashes {
    Hashes {
        md5: md5(b),
        sha1: hex(&sha1::Sha1::digest(b)),
        sha256: hex(&sha2::Sha256::digest(b)),
        crc32: format!("{:08x}", crc32fast::hash(b)),
        imphash: None,
    }
}

/// Bits per byte.
pub(crate) fn entropy(b: &[u8]) -> f64 {
    let mut count = [0u64; 256];
    b.iter().for_each(|b| count[usize::from(*b)] += 1);
    let n = b.len().max(1) as f64;
    let part = |c: &u64| {
        let p = *c as f64 / n;
        if *c == 0 { 0.0 } else { -p * p.log2() }
    };
    let e: f64 = count.iter().map(part).sum();
    // Two digits are all it means.
    (e * 100.0).round() / 100.0
}

/// The bytes from `offset`, as many as there are.
pub(crate) fn part(b: &[u8], offset: u64, len: u64) -> &[u8] {
    let at = usize::try_from(offset).unwrap_or(usize::MAX).min(b.len());
    let len = usize::try_from(len).unwrap_or(usize::MAX).min(b.len() - at);
    &b[at..at + len]
}

fn section(bytes: &[u8], start: u64, s: &firefly_lift::Section) -> SectionInfo {
    let offset = start.saturating_add(s.offset);
    let data = part(bytes, offset, s.file_size);
    let right = |on: bool, c: char| if on { c } else { '-' };
    SectionInfo {
        name: s.name.clone(),
        addr: s.addr,
        size: s.size,
        offset,
        file_size: s.file_size,
        rights: [right(s.read, 'r'), right(s.write, 'w'), right(s.exec, 'x')].iter().collect(),
        entropy: entropy(data),
        md5: md5(data),
    }
}
