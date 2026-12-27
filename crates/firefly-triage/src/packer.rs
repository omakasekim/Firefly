//! Signs that the code in the file is not the code that runs.

use firefly_lift::{Arch, Format, Image, Kind};

use crate::{Finding, Triage, part};

/// Beginnings of names of sections; as in most tools, from the packers' own output.
const SECTIONS: [(&str, &str); 24] = [
    ("UPX", "UPX"),
    (".aspack", "ASPack"),
    (".adata", "ASPack"),
    (".MPRESS", "MPRESS"),
    ("__MPRESS", "MPRESS"),
    (".themida", "Themida or WinLicense"),
    (".winlice", "Themida or WinLicense"),
    (".vmp", "VMProtect"),
    (".enigma", "Enigma Protector"),
    (".petite", "Petite"),
    ("petite", "Petite"),
    (".nsp", "NsPack"),
    ("nsp", "NsPack"),
    ("pec1", "PECompact"),
    ("pec2", "PECompact"),
    ("PEC2", "PECompact"),
    ("FSG!", "FSG"),
    (".MaskPE", "MaskPE"),
    (".perplex", "Perplex"),
    (".y0da", "Yoda's Protector"),
    (".yP", "Yoda's Protector"),
    (".svkp", "SVK Protector"),
    ("WinLicen", "Themida or WinLicense"),
    (".packed", "an unknown packer"),
];

const MARKS: [(&[u8], &str, &str); 7] = [
    (b"UPX!", "UPX", "the mark UPX!"),
    (b"$Info: This file is packed with the UPX", "UPX", "UPX's note"),
    (b"MEI\x0c\x0b\x0a\x0b\x0e", "PyInstaller", "its archive"),
    (b"Nullsoft.NSIS.exehead", "NSIS installer", "its manifest"),
    (b"Inno Setup Setup Data", "Inno Setup installer", "its data"),
    (b"AU3!EA06", "AutoIt", "a compiled script"),
    (b"PECompact2", "PECompact", "its name"),
];

fn sign(title: String, detail: String, offset: Option<u64>, addr: Option<u64>, weight: u8) -> Finding {
    let technique = Some("T1027.002 Software Packing".into());
    Finding { title, detail, addr, offset, weight, sure: false, technique }
}

pub(crate) fn look(bytes: &[u8], image: Option<&Image>, t: &mut Triage) {
    let mut out: Vec<Finding> = Vec::new();
    let Some(img) = image else {
        if t.file.size >= 4096 && crate::entropy(bytes) > 7.5 {
            let detail = "no known format, and the bytes look random".to_string();
            out.push(sign("Compressed or encrypted data".into(), detail, Some(0), None, 30));
        }
        t.findings.append(&mut out);
        return;
    };
    let mut named: Vec<&str> = Vec::new();
    for s in &t.sections {
        if let Some((_, who)) = SECTIONS.iter().find(|p| s.name.starts_with(p.0))
            && !named.contains(who)
        {
            named.push(who);
            let detail = format!("the section {} has the name this packer gives", s.name);
            out.push(sign(format!("Packed with {who}"), detail, Some(s.offset), Some(s.addr), 70));
        }
    }
    if img.format != Format::Raw {
        for (mark, who, what) in MARKS {
            if !named.contains(&who)
                && let Some(at) = find(bytes, mark)
            {
                named.push(who);
                out.push(sign(format!("Made with {who}"), format!("{what} is in the file"), Some(at), None, 50));
            }
        }
    }
    for s in &t.sections {
        if s.rights.ends_with('x') && s.file_size >= 4096 && s.entropy > 7.2 {
            let detail = format!("{} has {:.2} bits per byte; compiled code has 5 to 6.5", s.name, s.entropy);
            out.push(sign("Compressed or encrypted code".into(), detail, Some(s.offset), Some(s.addr), 60));
        } else if s.file_size >= 16384 && s.entropy > 7.8 && !s.name.starts_with(".debug") {
            let detail =
                format!("{} has {:.2} bits per byte: keys, media, archives or a hidden program", s.name, s.entropy);
            out.push(sign("Data that looks random".into(), detail, Some(s.offset), Some(s.addr), 25));
        }
        // Room for code that something writes there first.
        if s.rights.ends_with('x') && s.file_size == 0 && s.size >= 4096 {
            let detail = format!("{} has {} bytes in memory and none in the file", s.name, s.size);
            out.push(sign("Empty section for code".into(), detail, None, Some(s.addr), 60));
        }
    }
    if img.format == Format::Pe && img.kind == Kind::Executable && img.arch != Arch::Arm64 {
        let has = |n: &str| t.imports.iter().any(|i| i.name.starts_with(n));
        let code: u64 = t.sections.iter().filter(|s| s.rights.ends_with('x')).map(|s| s.file_size).sum();
        if t.imports.len() <= 10 && has("LoadLibrary") && has("GetProcAddress") {
            let detail = format!(
                "{} imports, among them LoadLibrary and GetProcAddress: the rest is looked up later",
                t.imports.len()
            );
            out.push(sign("Hardly any imports".into(), detail, None, None, 50));
        } else if t.imports.is_empty() && code > 4096 {
            out.push(sign("No imports".into(), "the program finds its functions itself".into(), None, None, 50));
        }
    }
    // A program inside another one. The first is the file itself.
    for (at, what) in programs(bytes) {
        if at == 0 || at == img.offset {
            continue;
        }
        let place = t.sections.iter().find(|s| at >= s.offset && at - s.offset < s.file_size);
        let detail = match place {
            Some(s) => format!("a whole {what} header in {}", s.name),
            None => format!("a whole {what} header"),
        };
        // The other parts of a universal file are no surprise.
        let fat = bytes.starts_with(&[0xca, 0xfe, 0xba]);
        if !fat {
            let mut f = sign("A program inside the file".into(), detail, Some(at), None, 55);
            f.technique = Some("T1027.009 Embedded Payloads".into());
            f.sure = true;
            out.push(f);
        }
    }
    t.findings.append(&mut out);
}

fn find(bytes: &[u8], what: &[u8]) -> Option<u64> {
    let first = what[0];
    let mut from = 0;
    while let Some(n) = bytes[from..].iter().position(|b| *b == first) {
        if bytes[from + n..].starts_with(what) {
            return Some((from + n) as u64);
        }
        from += n + 1;
    }
    None
}

/// Where the headers of programs are, checked further than their first letters.
fn programs(bytes: &[u8]) -> Vec<(u64, &'static str)> {
    let mut out = Vec::new();
    for (i, w) in bytes.windows(4).enumerate() {
        let rest = &bytes[i..];
        let what = match w {
            [b'M', b'Z', ..] => {
                let pe = rest.get(0x3c..0x40).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]));
                let head = part(rest, pe.unwrap_or(0).into(), 6);
                if !(0x40..0x1000).contains(&pe.unwrap_or(0)) || !head.starts_with(b"PE\0\0") {
                    continue;
                }
                "PE"
            }
            [0x7f, b'E', b'L', b'F'] if matches!(rest.get(4..7), Some([1 | 2, 1 | 2, 1])) => "ELF",
            [0xcf, 0xfa, 0xed, 0xfe]
                if rest.get(12..16).is_some_and(|t| (1..12).contains(&t[0]) && t[1..] == [0; 3]) =>
            {
                "Mach-O"
            }
            _ => continue,
        };
        out.push((i as u64, what));
        if out.len() >= 64 {
            break;
        }
    }
    out
}
