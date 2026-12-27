//! What the triage found, for the command line, the reports and the agents.

use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::PathBuf;

use firefly_triage::{Encoding, IocKind, Options, Triage};

use crate::sample::{self, Loaded};
use crate::text::{code, count, html, markdown, short};

/// Rows of one table in a report for people. All of them are in the JSON.
const ROWS: usize = 200;
/// Strings of one function that are shown to an agent.
const FACTS: usize = 20;

/// Reads files with YARA rules.
pub fn rules(files: &[PathBuf]) -> Result<Vec<(String, String)>, String> {
    if !files.is_empty() && !firefly_triage::HAS_YARA {
        return Err(format!("--rules: {}", firefly_triage::YARA_HELP));
    }
    let read = |p: &PathBuf| {
        let text = String::from_utf8(sample::read(p)?).map_err(|_| format!("{}: not text", p.display()))?;
        Ok((p.display().to_string(), text))
    };
    files.iter().map(read).collect()
}

pub fn run(l: &Loaded, rules: Vec<(String, String)>) -> Triage {
    let mut t = firefly_triage::analyse(&l.data, Some(&l.image), &Options { rules, ..Options::default() });
    if l.decoded {
        t.notes.push("the hashes are of the code, not of the text file that holds it as hexadecimal digits".into());
    }
    t
}

fn word(e: Encoding) -> String {
    match e {
        Encoding::Ascii => "ASCII".into(),
        Encoding::Utf8 => "UTF-8".into(),
        Encoding::Utf16 => "UTF-16".into(),
        Encoding::Stack => "built on the stack".into(),
        Encoding::StackUtf16 => "UTF-16, built on the stack".into(),
        Encoding::Base64 => "Base64".into(),
        Encoding::Xor(k) => format!("xor {k:#04x}"),
        Encoding::Add(k) => format!("add {k:#04x}"),
        Encoding::Rot13 => "ROT13".into(),
    }
}

fn kind(k: IocKind) -> &'static str {
    match k {
        IocKind::Url => "URL",
        IocKind::Domain => "domain",
        IocKind::Ipv4 => "IPv4",
        IocKind::Ipv6 => "IPv6",
        IocKind::Email => "e-mail",
        IocKind::Path => "path",
        IocKind::Registry => "registry",
        IocKind::Mutex => "mutex",
        IocKind::Pipe => "pipe",
        IocKind::UserAgent => "user agent",
        IocKind::Command => "command",
        IocKind::Wallet => "wallet",
        IocKind::Pdb => "debug file",
    }
}

fn place(addr: Option<u64>, offset: Option<u64>) -> String {
    match (addr, offset) {
        (Some(a), _) => format!("{a:#x}"),
        (None, Some(o)) => format!("file+{o:#x}"),
        (None, None) => String::new(),
    }
}

/// What is known about one function beside its code, for a report and for an agent: strings, numbers, hashes.
pub fn facts(t: &Triage, addr: u64, size: Option<u64>) -> Vec<String> {
    let inside = |a: Option<u64>| a.is_some_and(|a| a >= addr && a - addr < size.unwrap_or(1));
    let strings = t.strings.iter().filter(|s| s.used_by.contains(&addr));
    let mut out: Vec<String> = strings
        .take(FACTS)
        .map(|s| {
            let how = if matches!(s.encoding, Encoding::Ascii | Encoding::Utf8) {
                String::new()
            } else {
                format!(" ({})", word(s.encoding))
            };
            format!("it uses the string \"{}\"{how}", short(&s.text, 200))
        })
        .collect();
    for c in t.crypto.iter().filter(|c| c.function == Some(addr) || inside(c.addr)) {
        out.push(format!("it has constants of {} ({})", c.algorithm, c.what));
    }
    for h in t.api_hashes.iter().filter(|h| inside(h.addr)) {
        let sure = if h.sure { "" } else { ", which may be chance" };
        out.push(format!("{:#x} is the hash of the API name {} by {}{sure}", h.hash, h.name, h.algorithm));
    }
    out.dedup();
    out
}

/// What stands behind the numbers in the code of these functions (address and size): the text at an address, or the name
/// behind a hash. It becomes a remark in the C text, so nothing in it may end one.
pub fn notes(t: &Triage, functions: &[(u64, Option<u64>)]) -> BTreeMap<(u64, u128), String> {
    let safe = |s: &str| short(s, 60).replace("*/", "* /");
    let mut out = BTreeMap::new();
    for s in &t.strings {
        // What is built on the stack has no address.
        let (Some(at), false) = (s.addr, matches!(s.encoding, Encoding::Stack | Encoding::StackUtf16)) else {
            continue;
        };
        let mut note = format!("\"{}\"", safe(&s.text));
        if !matches!(s.encoding, Encoding::Ascii | Encoding::Utf8) {
            note += &format!(", {}", word(s.encoding));
        }
        out.extend(s.used_by.iter().map(|f| ((*f, at.into()), note.clone())));
    }
    let mut functions = functions.to_vec();
    functions.sort_unstable();
    for h in &t.api_hashes {
        let Some(at) = h.addr else { continue };
        let before = functions.partition_point(|f| f.0 <= at);
        let Some((f, size)) = before.checked_sub(1).map(|n| functions[n]) else { continue };
        if at - f < size.unwrap_or(1) {
            let sure = if h.sure { "" } else { ", or by chance" };
            out.insert((f, h.hash.into()), format!("{} by {}{sure}", safe(&h.name), safe(&h.algorithm)));
        }
    }
    out
}

/// A table for a report.
struct Table {
    title: &'static str,
    head: Vec<&'static str>,
    rows: Vec<Vec<Cell>>,
    all: usize,
    /// Shown closed, because it is long and seldom the first thing to read.
    closed: bool,
}

/// Text from the sample, or words of ours.
enum Cell {
    Ours(String),
    Theirs(String),
}

use Cell::{Ours, Theirs};

fn table(title: &'static str, head: &[&'static str], closed: bool, all: Vec<Vec<Cell>>) -> Table {
    let n = all.len();
    Table { title, head: head.to_vec(), rows: all.into_iter().take(ROWS).collect(), all: n, closed }
}

fn tables(t: &Triage) -> Vec<Table> {
    let mut out = vec![];
    out.push(table(
        "What stands out",
        &["Weight", "Sure", "What", "Where", "Technique", "Detail"],
        false,
        t.findings
            .iter()
            .map(|f| {
                vec![
                    Ours(f.weight.to_string()),
                    Ours(if f.sure { "a fact" } else { "a sign" }.into()),
                    Ours(f.title.clone()),
                    Ours(place(f.addr, f.offset)),
                    Ours(f.technique.clone().unwrap_or_default()),
                    Theirs(f.detail.clone()),
                ]
            })
            .collect(),
    ));
    out.push(table(
        "Indicators",
        &["Kind", "Value, made harmless", "Hidden as", "Where"],
        false,
        t.iocs
            .iter()
            .filter(|i| !i.common)
            .map(|i| {
                vec![
                    Ours(kind(i.kind).into()),
                    Theirs(i.defanged.clone()),
                    Ours(word(i.encoding)),
                    Ours(place(i.addr, Some(i.offset))),
                ]
            })
            .collect(),
    ));
    out.push(table(
        "Constants of known algorithms",
        &["Algorithm", "What", "Where"],
        false,
        t.crypto
            .iter()
            .map(|c| vec![Ours(c.algorithm.clone()), Ours(c.what.clone()), Ours(place(c.addr, Some(c.offset)))])
            .collect(),
    ));
    out.push(table(
        "Names of functions behind hashes",
        &["Hash", "Name", "Algorithm", "Where"],
        false,
        t.api_hashes
            .iter()
            .map(|h| {
                let sure = if h.sure { "" } else { " (may be chance)" };
                vec![
                    Ours(format!("{:#010x}", h.hash)),
                    Ours(format!("{}{sure}", h.name)),
                    Ours(h.algorithm.clone()),
                    Ours(place(h.addr, Some(h.offset))),
                ]
            })
            .collect(),
    ));
    if let Some(y) = &t.yara {
        let mut rows: Vec<Vec<Cell>> = y
            .matches
            .iter()
            .map(|m| {
                let places: Vec<String> = m.places.iter().take(5).map(|(n, o)| format!("{n} at file+{o:#x}")).collect();
                vec![Theirs(m.rule.clone()), Theirs(m.tags.join(", ")), Theirs(places.join("; "))]
            })
            .collect();
        rows.extend(y.errors.iter().map(|e| vec![Ours("error".into()), Ours(String::new()), Theirs(e.clone())]));
        out.push(table("YARA", &["Rule", "Tags", "Places"], false, rows));
    }
    let fact = |f: &firefly_triage::Fact| vec![Ours(f.name.clone()), Theirs(f.value.clone())];
    out.push(table("Headers", &["What", "Value"], true, t.facts.iter().map(fact).collect()));
    out.push(table(
        "Sections",
        &["Name", "Address", "Size", "Rights", "Entropy"],
        true,
        t.sections
            .iter()
            .map(|s| {
                vec![
                    Theirs(s.name.clone()),
                    Ours(format!("{:#x}", s.addr)),
                    Ours(s.size.to_string()),
                    Ours(s.rights.clone()),
                    Ours(format!("{:.2}", s.entropy)),
                ]
            })
            .collect(),
    ));
    out.push(table(
        "Imports",
        &["Library", "Name"],
        true,
        t.imports.iter().map(|i| vec![Theirs(i.library.clone().unwrap_or_default()), Theirs(i.name.clone())]).collect(),
    ));
    out.push(table(
        "Strings",
        &["Where", "Text", "Stored as"],
        true,
        t.strings
            .iter()
            .map(|s| vec![Ours(place(s.addr, Some(s.offset))), Theirs(s.text.clone()), Ours(word(s.encoding))])
            .collect(),
    ));
    out.retain(|t| t.all > 0);
    out
}

fn more(t: &Table) -> Option<String> {
    (t.all > t.rows.len()).then(|| format!("{} more are in report.json.", t.all - t.rows.len()))
}

pub fn to_markdown(t: &Triage) -> String {
    let mut o = String::new();
    for t in tables(t) {
        let _ = writeln!(o, "## {}\n\n| {} |\n|{}", t.title, t.head.join(" | "), "---|".repeat(t.head.len()));
        for r in &t.rows {
            let cell = |c: &Cell| match c {
                Ours(s) => markdown(&short(s, 300)),
                Theirs(s) if s.is_empty() => String::new(),
                // A bar ends the cell, in code too.
                Theirs(s) => code(&short(s, 300)).replace('|', "\\|"),
            };
            let _ = writeln!(o, "| {} |", r.iter().map(cell).collect::<Vec<_>>().join(" | "));
        }
        if let Some(m) = more(&t) {
            let _ = writeln!(o, "\n{m}");
        }
        o.push('\n');
    }
    for n in &t.notes {
        let _ = writeln!(o, "- Note: {}", markdown(&short(n, 300)));
    }
    if !t.notes.is_empty() {
        o.push('\n');
    }
    o
}

pub fn to_html(t: &Triage) -> String {
    let mut o = String::new();
    let mut closed = String::new();
    for t in tables(t) {
        let mut b = String::from("<div class=\"wide\"><table><tr>");
        t.head.iter().for_each(|h| {
            let _ = write!(b, "<th>{h}</th>");
        });
        b += "</tr>\n";
        for r in &t.rows {
            b += "<tr>";
            for c in r {
                let _ = match c {
                    Ours(s) => write!(b, "<td>{}</td>", html(&short(s, 300))),
                    Theirs(s) => write!(b, "<td class=\"mono\">{}</td>", html(&short(s, 300))),
                };
            }
            b += "</tr>\n";
        }
        b += "</table></div>\n";
        if let Some(m) = more(&t) {
            let _ = writeln!(b, "<p class=\"dim\">{m}</p>");
        }
        if t.closed {
            let _ = writeln!(closed, "<details><summary>{} ({})</summary><div>{b}</div></details>", t.title, t.all);
        } else {
            let _ = writeln!(o, "<h2>{}</h2>\n{b}", t.title);
        }
    }
    if !closed.is_empty() {
        let _ = writeln!(o, "<h2>The file</h2>\n{closed}");
    }
    for n in &t.notes {
        let _ = writeln!(o, "<p class=\"dim\">Note: {}</p>", html(&short(n, 300)));
    }
    o
}

/// For a terminal.
pub fn to_text(t: &Triage) -> String {
    let (f, h) = (&t.file, &t.hashes);
    let mut o = format!("{} {} for {}, {} bytes", f.format, f.kind, f.arch, f.size);
    let _ = writeln!(o, ", {}\n", count(f.functions, "function"));
    let _ = writeln!(o, "md5      {}\nsha1     {}\nsha256   {}", h.md5, h.sha1, h.sha256);
    if let Some(i) = &h.imphash {
        let _ = writeln!(o, "imphash  {i}");
    }
    for t in tables(t).iter().filter(|t| !t.closed || t.title == "Sections" || t.title == "Headers") {
        let _ = writeln!(o, "\n{}", t.title);
        let cells: Vec<Vec<String>> = t
            .rows
            .iter()
            .map(|r| {
                let text = |c: &Cell| match c {
                    Ours(s) | Theirs(s) => short(s, 100),
                };
                r.iter().map(text).collect()
            })
            .collect();
        let wide: Vec<usize> =
            (0..t.head.len()).map(|c| cells.iter().map(|r| r[c].chars().count()).max().unwrap_or(0)).collect();
        for r in &cells {
            let line: Vec<String> = r.iter().zip(&wide).map(|(c, w)| format!("{c:<w$}")).collect();
            let _ = writeln!(o, "  {}", line.join("  ").trim_end());
        }
        if let Some(m) = more(t) {
            let _ = writeln!(o, "  {}", m.replace("report.json", "the output of --json"));
        }
    }
    if t.findings.is_empty() {
        o += "\nNothing stands out. That does not say that the file is harmless.\n";
    }
    let _ = writeln!(o, "\n{} in the output of --json", count(t.strings.len(), "string"));
    t.notes.iter().for_each(|n| {
        let _ = writeln!(o, "note: {}", short(n, 300));
    });
    o
}
