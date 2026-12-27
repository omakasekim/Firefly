//! Strings behind simple encodings: Base64, one key for every byte (xor or add), ROT13.

use std::collections::BTreeSet;

use crate::strings::printable;
use crate::{Encoding, Place, Text, Triage};

const MOST: usize = 2000;

/// What programs hide. Long enough that chance does not make them: the differences between the bytes must agree.
const WORDS: [&str; 34] = [
    "http://",
    "https://",
    "This program",
    "kernel32",
    "KERNEL32",
    "ntdll.dll",
    "user32.dll",
    "advapi32",
    "ws2_32",
    "wininet",
    "urlmon",
    "LoadLibrary",
    "GetProcAddress",
    "VirtualAlloc",
    "CreateProcess",
    "CreateRemoteThread",
    "WriteProcessMemory",
    "InternetOpen",
    "User-Agent",
    "Mozilla/",
    "HTTP/1.",
    "cmd.exe",
    "powershell",
    "/bin/sh",
    "/bin/bash",
    "SOFTWARE\\",
    "Software\\",
    "\\Windows\\",
    "\\Microsoft\\",
    "Content-Type",
    "password",
    "/proc/self",
    "LD_PRELOAD",
    "ssh-rsa",
];

pub(crate) fn collect(bytes: &[u8], place: &Place, t: &mut Triage) {
    let mut out: Vec<Text> = Vec::new();
    base64(t, &mut out);
    keys(bytes, place, &mut out);
    rot13(t, &mut out);
    if out.len() >= MOST {
        t.notes.push(format!("more than {MOST} decoded strings; the rest is not listed"));
        out.truncate(MOST);
    }
    t.strings.append(&mut out);
}

fn sextet(c: u8) -> Option<u8> {
    Some(match c {
        b'A'..=b'Z' => c - b'A',
        b'a'..=b'z' => c - b'a' + 26,
        b'0'..=b'9' => c - b'0' + 52,
        b'+' | b'-' => 62,
        b'/' | b'_' => 63,
        _ => return None,
    })
}

fn unbase64(s: &str) -> Option<Vec<u8>> {
    let body = s.trim_end_matches('=');
    if body.len() < 12
        || s.len() - body.len() > 2
        || body.len() % 4 == 1
        || (s.len() != body.len() && !s.len().is_multiple_of(4))
    {
        return None;
    }
    let mut out = Vec::with_capacity(body.len() * 3 / 4);
    let (mut acc, mut n) = (0u32, 0);
    for c in body.bytes() {
        acc = acc << 6 | u32::from(sextet(c)?);
        n += 6;
        if n >= 8 {
            n -= 8;
            out.push((acc >> n) as u8);
        }
    }
    // What is left over is zero in real Base64.
    if acc & ((1 << n) - 1) != 0 { None } else { Some(out) }
}

/// Text, if it is nothing else.
fn as_text(b: &[u8]) -> Option<String> {
    let narrow = |b: &[u8]| b.len() >= 5 && b.iter().all(|c| printable(*c) || matches!(c, b'\n' | b'\r'));
    let text = b.strip_suffix(b"\0").unwrap_or(b);
    if narrow(text) {
        return Some(text.iter().map(|c| char::from(*c)).collect());
    }
    // PowerShell takes UTF-16.
    let (pairs, rest) = b.as_chunks::<2>();
    let low: Vec<u8> = pairs.iter().filter(|p| p[1] == 0).map(|p| p[0]).collect();
    if rest.is_empty() && low.len() == pairs.len() && narrow(&low) {
        return Some(low.iter().map(|c| char::from(*c)).collect());
    }
    None
}

fn derived(from: &Text, text: String, encoding: Encoding) -> Text {
    Text { text, encoding, cut: false, ..from.clone() }
}

fn base64(t: &Triage, out: &mut Vec<Text>) {
    for s in t.strings.iter().filter(|s| !s.cut) {
        // Also inside a command: `powershell -enc ...`.
        for word in s.text.split(|c: char| !(c.is_ascii_alphanumeric() || "+/=-_".contains(c))) {
            if out.len() >= MOST {
                return;
            }
            // Words of plain language and paths are valid Base64 now and then, but seldom of text.
            if let Some(v) = unbase64(word)
                && let Some(text) = as_text(&v)
            {
                // Twice is not rare.
                if let Some(w) = unbase64(&text).as_deref().and_then(as_text) {
                    out.push(derived(s, w, Encoding::Base64));
                }
                out.push(derived(s, text, Encoding::Base64));
            }
        }
    }
}

fn rot13(t: &Triage, out: &mut Vec<Text>) {
    let turn = |c: char| match c {
        'a'..='m' | 'A'..='M' => (c as u8 + 13) as char,
        'n'..='z' | 'N'..='Z' => (c as u8 - 13) as char,
        c => c,
    };
    for s in &t.strings {
        if out.len() >= MOST {
            return;
        }
        let text: String = s.text.chars().map(turn).collect();
        let hit = |w: &&&str| w.bytes().any(|c| c.is_ascii_alphabetic()) && text.contains(**w) && !s.text.contains(**w);
        if WORDS.iter().find(hit).is_some() {
            out.push(derived(s, text, Encoding::Rot13));
        }
    }
}

/// Searches the words by the differences between neighbouring bytes, which do not depend on the key.
fn keys(bytes: &[u8], place: &Place, out: &mut Vec<Text>) {
    let mut done: BTreeSet<(usize, bool)> = BTreeSet::new();
    for add in [false, true] {
        let step = |a: u8, b: u8| if add { b.wrapping_sub(a) } else { a ^ b };
        // Words by their first two differences.
        let mut first: Vec<Vec<&[u8]>> = vec![Vec::new(); 1 << 16];
        for w in WORDS {
            let w = w.as_bytes();
            first[usize::from(step(w[0], w[1])) << 8 | usize::from(step(w[1], w[2]))].push(w);
        }
        for (i, b) in bytes.windows(3).enumerate() {
            let list = &first[usize::from(step(b[0], b[1])) << 8 | usize::from(step(b[1], b[2]))];
            for w in list {
                let Some(there) = bytes.get(i..i + w.len()) else { continue };
                let key = if add { there[0].wrapping_sub(w[0]) } else { there[0] ^ w[0] };
                // With 0x20 only the case is another one.
                if key == 0 || (key == 0x20 && !add) {
                    continue;
                }
                // A zero is the end of a string or space between them, not a letter that is the same as the key.
                let part = |c: u8| c != 0 && printable(if add { c.wrapping_sub(key) } else { c ^ key });
                let plain = |c: u8| if add { c.wrapping_sub(key) } else { c ^ key };
                if there.iter().zip(w.iter()).any(|(c, p)| plain(*c) != *p) {
                    continue;
                }
                let mut from = i;
                while from > 0 && i - from < 512 && part(bytes[from - 1]) {
                    from -= 1;
                }
                let len = bytes[from..].iter().take(2048).take_while(|c| part(**c)).count();
                if !done.insert((from, add)) {
                    continue;
                }
                let offset = from as u64;
                out.push(Text {
                    text: bytes[from..from + len].iter().map(|c| char::from(plain(*c))).collect(),
                    encoding: if add { Encoding::Add(key) } else { Encoding::Xor(key) },
                    offset,
                    addr: place.addr(offset),
                    cut: len == 2048,
                    used_by: vec![],
                });
                if out.len() >= MOST {
                    return;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(bytes: &[u8]) -> Vec<(String, Encoding)> {
        let t = crate::analyse(bytes, None, &crate::Options::default());
        let plain = |t: &Text| !matches!(t.encoding, Encoding::Ascii | Encoding::Utf16 | Encoding::Utf8);
        t.strings.into_iter().filter(plain).map(|t| (t.text, t.encoding)).collect()
    }

    #[test]
    fn encodings() {
        assert_eq!(
            found(b"\0aHR0cDovLzIwMy4wLjExMy43L2Jpbg==\0"),
            [("http://203.0.113.7/bin".into(), Encoding::Base64)]
        );
        // Unpadded, UTF-16, in a command.
        assert_eq!(found(b"powershell -enc dwBoAG8AYQBtAGkA\0"), [("whoami".into(), Encoding::Base64)]);
        let xor: Vec<u8> = b"\0see http://a.example/x\0".iter().map(|b| b ^ 0x5a).collect();
        assert_eq!(found(&xor), [("see http://a.example/x".into(), Encoding::Xor(0x5a))]);
        let add: Vec<u8> = b"\0GetProcAddress\0".iter().map(|b| b.wrapping_add(200)).collect();
        assert_eq!(found(&add), [("GetProcAddress".into(), Encoding::Add(200))]);
        assert_eq!(found(b"uggcf://n.rknzcyr"), [("https://a.example".into(), Encoding::Rot13)]);
    }

    #[test]
    fn plain_text_is_not_decoded() {
        assert!(found(b"http://a.example/x\0The quick brown fox jumps\0InitializeCriticalSection\0").is_empty());
        assert_eq!(unbase64("QUJDREVGR0hJSktM"), Some(b"ABCDEFGHIJKL".to_vec()));
        assert_eq!(unbase64("QUJDREVGR0hJSktN="), None);
    }
}
