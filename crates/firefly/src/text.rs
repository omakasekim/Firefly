//! Text that comes from a sample or from an agent, made fit to be shown.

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
        assert_eq!(markdown("[x](http://y) `z`"), "\\[x\\](http://y) \\`z\\`");
        assert_eq!(code("a`b|c"), "`a'b\u{a6}c`");
        assert_eq!(html("<script>\"'&\u{1b}"), "&lt;script&gt;&quot;&#39;&amp;\u{fffd}");
        assert_eq!((address("0x10"), address("ff"), address("main")), (Some(16), Some(255), None));
    }
}
