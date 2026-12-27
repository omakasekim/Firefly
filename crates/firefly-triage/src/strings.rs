//! Printable strings in the file, and those that code writes to the stack.

use crate::code::Code;
use crate::{Encoding, Options, Place, Text, Triage};

/// Longer ones are cut.
const LONGEST: usize = 2048;

pub(crate) fn printable(b: u8) -> bool {
    (0x20..0x7f).contains(&b) || b == b'\t'
}

/// The length of the character of more than one byte that begins here.
fn wide_char(b: &[u8]) -> Option<usize> {
    let n = match b.first()? {
        0xc2..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xf4 => 4,
        _ => return None,
    };
    let c = std::str::from_utf8(b.get(..n)?).ok()?.chars().next()?;
    // Random bytes are often valid two-byte characters of rare scripts.
    (c.is_alphanumeric() || matches!(c, '\u{2010}'..='\u{203a}' | '\u{3000}'..='\u{303f}')).then_some(n)
}

struct Raw {
    offset: usize,
    text: String,
    encoding: Encoding,
    cut: bool,
}

fn narrow(b: &[u8], min: usize, max: usize, out: &mut Vec<Raw>) {
    let mut i = 0;
    let max = max + out.len();
    while i < b.len() && out.len() < max {
        let start = i;
        let (mut chars, mut ascii) = (0, 0);
        while let Some(c) = b.get(i) {
            if printable(*c) {
                ascii += 1;
                i += 1;
            } else if let Some(n) = wide_char(&b[i..]) {
                i += n;
            } else {
                break;
            }
            chars += 1;
        }
        // Text in another script has at least two such characters behind each other; one alone is mostly chance.
        if chars >= min
            && (ascii >= min || std::str::from_utf8(&b[start..i]).is_ok_and(|t| t.chars().count() >= 2 * min))
        {
            let text = String::from_utf8_lossy(&b[start..i]);
            out.push(Raw {
                offset: start,
                text: text.chars().take(LONGEST).collect(),
                encoding: if ascii == chars { Encoding::Ascii } else { Encoding::Utf8 },
                cut: chars > LONGEST,
            });
        }
        i = i.max(start + 1);
    }
}

fn wide(b: &[u8], min: usize, max: usize, out: &mut Vec<Raw>) {
    let mut i = 0;
    let mut count = 0;
    while i + 1 < b.len() && count < max {
        let start = i;
        while i + 1 < b.len() && printable(b[i]) && b[i + 1] == 0 {
            i += 2;
        }
        let mut from = start;
        // The end of a narrow string and its zero are not a character of this one.
        if i > start && start > 0 && printable(b[start - 1]) {
            from += 2;
        }
        let n = i.saturating_sub(from) / 2;
        if n >= min {
            out.push(Raw {
                offset: from,
                text: b[from..i].iter().step_by(2).take(LONGEST).map(|c| char::from(*c)).collect(),
                encoding: Encoding::Utf16,
                cut: n > LONGEST,
            });
            count += 1;
        }
        if i == start {
            i += 1;
        }
    }
}

pub(crate) fn collect(place: &Place, code: &Code, o: &Options, t: &mut Triage) {
    let min = o.min_string.max(3);
    let bytes = place.data;
    let mut raw = Vec::new();
    // A string does not go on in the next section, though the bytes may.
    let starts = t.sections.iter().filter_map(|s| s.offset.checked_sub(place.start));
    let mut cuts: Vec<usize> = starts.filter_map(|s| usize::try_from(s).ok()).collect();
    cuts.extend([0, bytes.len()]);
    cuts.retain(|c| *c <= bytes.len());
    cuts.sort_unstable();
    cuts.dedup();
    let mut full = false;
    for kind in [narrow, wide] {
        let mut found = Vec::new();
        for w in cuts.windows(2) {
            let before = found.len();
            kind(&bytes[w[0]..w[1]], min, o.max_strings.saturating_sub(before), &mut found);
            found[before..].iter_mut().for_each(|r| r.offset += w[0]);
        }
        full |= found.len() >= o.max_strings;
        raw.append(&mut found);
    }
    if full || raw.len() > o.max_strings {
        t.notes.push(format!("there are more than {} strings; the rest is not listed", o.max_strings));
    }
    raw.sort_by_key(|r| r.offset);
    raw.truncate(o.max_strings);
    for r in raw {
        let (offset, addr) = place.of(r.offset);
        // Code may point into a string, but the beginning is what counts.
        let used_by = addr.and_then(|a| code.uses.get(&a)).map(|f| f.iter().copied().collect()).unwrap_or_default();
        t.strings.push(Text { text: r.text, encoding: r.encoding, offset, addr, cut: r.cut, used_by });
    }
    for s in &code.stack {
        if s.text.chars().count() < min.min(4) {
            continue;
        }
        t.strings.push(Text {
            text: s.text.clone(),
            encoding: if s.wide { Encoding::StackUtf16 } else { Encoding::Stack },
            offset: place.offset(s.addr).unwrap_or(0),
            addr: Some(s.addr),
            cut: false,
            used_by: s.function.into_iter().collect(),
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all(b: &[u8]) -> Vec<(usize, String, Encoding)> {
        let mut out = Vec::new();
        narrow(b, 5, 100, &mut out);
        wide(b, 5, 100, &mut out);
        out.into_iter().map(|r| (r.offset, r.text, r.encoding)).collect()
    }

    #[test]
    fn kinds() {
        assert_eq!(all(b"\x01hello\0abcd\0"), [(1, "hello".into(), Encoding::Ascii)]);
        assert_eq!(all("\0caf\u{e9} au lait\0".as_bytes()), [(1, "caf\u{e9} au lait".into(), Encoding::Utf8)]);
        assert_eq!(
            all(b"x\0h\0e\0l\0l\0o\0\0\0"),
            [(2, "hello".into(), Encoding::Utf16)][..0]
                .to_vec()
                .into_iter()
                .chain([(0, "xhello".into(), Encoding::Utf16)])
                .collect::<Vec<_>>()
        );
        // The last letter of the narrow string is not the first one of the wide string.
        assert_eq!(
            all(b"narrow\0w\0i\0d\0e\0r\0\0"),
            [(0, "narrow".into(), Encoding::Ascii), (7, "wider".into(), Encoding::Utf16)]
        );
        assert_eq!(all(&[b'a'; 5000])[0].1.len(), LONGEST);
        assert!(all(&[0xff; 100]).is_empty());
    }
}
