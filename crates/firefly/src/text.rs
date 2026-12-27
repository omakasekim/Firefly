//! Text that comes from a sample or from an agent, made fit to be shown.

use serde_json::Value;

/// One line without control characters, not longer than `max` characters.
pub fn short(s: &str, max: usize) -> String {
    let mut out = String::new();
    for (n, c) in s.chars().enumerate() {
        if n == max {
            out.push_str("...");
            break;
        }
        out.push(if hidden(c) { ' ' } else { c });
    }
    out
}

/// Characters that are not seen, or that change how others are seen: a name could hide what it is with them.
fn hidden(c: char) -> bool {
    c.is_control()
        || matches!(c, '\u{200b}'..='\u{200f}' | '\u{2028}'..='\u{202e}' | '\u{2060}'..='\u{206f}' | '\u{feff}')
        || matches!(c, '\u{e0000}'..='\u{e007f}')
}

/// For a comment in C: nothing in it ends the comment, or looks as if another one began.
pub fn comment(s: &str) -> String {
    short(s, 200).replace("*/", "* /").replace("/*", "/ *")
}

/// For Markdown, outside of code.
pub fn markdown(s: &str) -> String {
    let mut out = String::new();
    for c in short(s, 2000).chars() {
        if "\\`*_[]<>|#!~".contains(c) {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

/// Code between backticks: a backtick inside would end it.
pub fn code(s: &str) -> String {
    let s = short(s, 400).replace('`', "'").replace('|', "\u{a6}");
    format!("`{s}`")
}

pub fn html(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            '\n' | '\t' => out.push(c),
            c if hidden(c) => out.push('\u{fffd}'),
            c => out.push(c),
        }
    }
    out
}

/// `1 function`, `2 functions`.
pub fn count(n: usize, what: &str) -> String {
    format!("{n} {what}{}", if n == 1 { "" } else { "s" })
}

/// JSON for others, with every address as hexadecimal text, as in all other output. Not every reader keeps a number
/// above 2^53 as it is.
pub fn hex_addresses(v: Value) -> Value {
    fn walk(v: Value, address: bool) -> Value {
        match v {
            Value::Number(n) => match n.as_u64() {
                Some(a) if address => format!("{a:#x}").into(),
                _ => Value::Number(n),
            },
            Value::Array(a) => a.into_iter().map(|v| walk(v, address)).collect(),
            Value::Object(o) => o.into_iter().map(|(k, v)| (k.clone(), walk(v, ADDRESSES.contains(&&*k)))).collect(),
            v => v,
        }
    }
    walk(v, false)
}

const ADDRESSES: [&str; 12] = [
    "addr",
    "base",
    "block",
    "entry",
    "function",
    "hash",
    "only_firefly",
    "only_tool",
    "tail",
    "target",
    "targets",
    "used_by",
];

/// An address, with or without `0x`.
pub fn address(s: &str) -> Option<u64> {
    let t = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X"));
    u64::from_str_radix(t.unwrap_or(s), 16).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hostile_names() {
        assert_eq!(short("a\nb\u{202e}c", 9), "a b c");
        assert_eq!(short("abcdef", 3), "abc...");
        assert_eq!(comment("a */ b(); /* c /*/ \n"), "a * / b(); / * c / * /  ");
        assert_eq!(markdown("[x](http://y) `z`"), "\\[x\\](http://y) \\`z\\`");
        assert_eq!(code("a`b|c"), "`a'b\u{a6}c`");
        assert_eq!(html("<script>\"'&\u{1b}"), "&lt;script&gt;&quot;&#39;&amp;\u{fffd}");
        assert_eq!((address("0x10"), address("ff"), address("main")), (Some(16), Some(255), None));
    }

    #[test]
    fn addresses_in_json() {
        let v = serde_json::json!({
            "addr": 16, "size": 16, "next": [{"block": 0xffff_ffff_8000_0000u64}, {"tail": 1}, "computed"],
            "calls": [{"tail": true, "target": null}, {"target": 2, "name": "2"}], "used_by": [3, 4],
        });
        let w = serde_json::json!({
            "addr": "0x10", "size": 16, "next": [{"block": "0xffffffff80000000"}, {"tail": "0x1"}, "computed"],
            "calls": [{"tail": true, "target": null}, {"target": "0x2", "name": "2"}], "used_by": ["0x3", "0x4"],
        });
        assert_eq!(hex_addresses(v), w);
    }
}
