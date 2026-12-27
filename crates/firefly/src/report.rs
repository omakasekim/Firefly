//! What is known, written down for people (Markdown, HTML), for programs (JSON), and as a log that says of every
//! statement how sure it is.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use firefly_ir::text;
use firefly_store::{Exchange, Level, Manifest, Note, Rejected, Sample, Status, Store};
use firefly_triage::Triage;
use serde::Serialize;

use crate::pseudo::{Names, pseudo_c};
use crate::text::{code, count, hex_addresses, html, markdown, short};
use crate::{triage, work};

pub const TOOL: &str = concat!("firefly ", env!("CARGO_PKG_VERSION"));

#[derive(Debug, Serialize)]
pub struct Report {
    pub format: &'static str,
    pub tool: &'static str,
    pub solver: String,
    pub sample: Sample,
    pub counts: Counts,
    /// What the file is and what stands out in it.
    #[serde(serialize_with = "with_hex")]
    pub triage: Option<Triage>,
    pub functions: Vec<Item>,
    pub rejected: Vec<Rejected>,
    pub agent_calls: usize,
}

#[derive(Debug, Default, Serialize)]
pub struct Counts {
    pub functions: usize,
    pub lifted: usize,
    pub refused: usize,
    /// Simplified, by how sure it is.
    pub proven: usize,
    pub bounded: usize,
    pub tested: usize,
    /// Rewrites that were shown to be wrong.
    pub refuted: usize,
    pub guesses: usize,
}

#[derive(Debug, Serialize)]
pub struct Item {
    pub addr: String,
    pub name: String,
    pub how: String,
    pub size: Option<u64>,
    pub status: Status,
    pub reason: Option<String>,
    /// Blocks and nodes of expressions, before and after.
    pub before: Option<(usize, usize)>,
    pub after: Option<(usize, usize)>,
    /// What is known about the form that is shown being the same as the lifted one. Nothing: it is the lifted one.
    pub level: Option<Level>,
    pub source: Option<String>,
    pub patterns: Vec<String>,
    pub summary: String,
    pub assumptions: Vec<String>,
    pub limit: Option<String>,
    pub runs: u32,
    /// A rewrite that is only tested or bounded and was not taken.
    pub open: Option<Open>,
    pub pseudo_c: Option<String>,
    pub ir: Option<String>,
    pub folder: Option<String>,
    pub calls: Vec<Target>,
    pub called_by: Vec<Target>,
    /// Strings, constants and hashes that the triage found in it.
    pub facts: Vec<String>,
    pub notes: Vec<Note>,
    /// What was said about the work on it, by stage.
    pub work: Vec<(String, String)>,
}

#[derive(Debug, Serialize)]
pub struct Open {
    pub level: Level,
    pub source: String,
    pub why: String,
    pub runs: u32,
    pub pseudo_c: String,
    pub ir: String,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Target {
    pub addr: Option<String>,
    pub name: String,
}

fn with_hex<S: serde::Serializer>(t: &Option<Triage>, s: S) -> Result<S::Ok, S::Error> {
    let v = serde_json::to_value(t).map_err(serde::ser::Error::custom)?;
    hex_addresses(v).serialize(s)
}

pub fn make(store: &Store) -> Result<Report, String> {
    let e = |e: firefly_store::Error| e.to_string();
    let sample = store.sample().map_err(e)?.ok_or("the analysis has no sample")?;
    let functions = store.functions().map_err(e)?;
    let calls = store.calls().map_err(e)?;
    let notes = store.notes().map_err(e)?;
    let rewrites = store.rewrites().map_err(e)?;
    let rejected = store.rejected().map_err(e)?;
    let names: Names = work::names(store).map_err(e)?;
    let own: BTreeMap<u64, &str> = functions.iter().map(|f| (f.addr, &*f.name)).collect();
    let name = |a: u64| own.get(&a).map_or_else(|| format!("sub_{a:x}"), |n| short(n, 200));
    let triage = work::stored_triage(store)?;
    let mut counts = Counts { functions: functions.len(), guesses: notes.len(), ..Counts::default() };
    counts.refuted = rejected.iter().filter(|r| r.outcome == "refuted").count();
    let mut items = Vec::new();
    for f in &functions {
        match f.status {
            Status::Lifted => counts.lifted += 1,
            Status::Refused => counts.refused += 1,
            Status::Found => {}
        }
        let mine: Vec<_> = rewrites.iter().filter(|r| r.function == f.addr).collect();
        let now = mine.iter().find(|r| r.current).copied();
        // The best of those that were not taken.
        let open = if now.is_none() { mine.iter().min_by_key(|r| r.level).copied() } else { None };
        match now.or(open).map(|r| r.level) {
            Some(Level::Proven) => counts.proven += 1,
            Some(Level::Bounded) => counts.bounded += 1,
            Some(Level::Tested) => counts.tested += 1,
            _ => {}
        }
        let read = |t: &str| text::parse(t).map_err(|e| format!("the stored function {} cannot be read: {e}", f.name));
        let original = f.original.as_deref().map(read).transpose()?;
        let simple = now.map(|r| read(&r.text)).transpose()?;
        let size = |f: &firefly_ir::Function| {
            let s = firefly_simplify::size(f);
            (s.blocks, s.nodes)
        };
        let shown = simple.as_ref().or(original.as_ref());
        let targets: BTreeSet<Target> = calls
            .iter()
            .filter(|c| c.from == f.addr)
            .map(|c| Target {
                addr: c.to.map(|t| format!("{t:#x}")),
                name: match (&c.name, c.to) {
                    (Some(n), _) => short(n, 200),
                    (None, Some(t)) => name(t),
                    (None, None) => "computed".into(),
                },
            })
            .collect();
        let sources: BTreeSet<Target> = calls
            .iter()
            .filter(|c| c.to == Some(f.addr))
            .map(|c| Target { addr: Some(format!("{:#x}", c.from)), name: name(c.from) })
            .collect();
        items.push(Item {
            addr: format!("{:#x}", f.addr),
            name: f.name.clone(),
            how: f.how.clone(),
            size: f.size,
            status: f.status,
            reason: f.reason.clone(),
            before: original.as_ref().map(size),
            after: simple.as_ref().map(size),
            level: now.map(|r| r.level),
            source: now.map(|r| r.source.clone()),
            patterns: now.map(|r| r.patterns.clone()).unwrap_or_default(),
            summary: now.map(|r| r.summary.clone()).unwrap_or_default(),
            assumptions: work::assumptions(f, now),
            limit: now.and_then(|r| r.limit.clone()),
            runs: now.map_or(0, |r| r.runs),
            open: match open {
                Some(r) => Some(Open {
                    level: r.level,
                    source: r.source.clone(),
                    why: r.limit.clone().unwrap_or_default(),
                    runs: r.runs,
                    pseudo_c: pseudo_c(&read(&r.text)?, &names),
                    ir: r.text.clone(),
                }),
                None => None,
            },
            pseudo_c: shown.map(|f| pseudo_c(f, &names)),
            ir: shown.map(ToString::to_string),
            folder: original.as_ref().map(|_| Store::folder(f).to_string_lossy().into_owned()),
            calls: targets.into_iter().collect(),
            called_by: sources.into_iter().collect(),
            facts: triage.as_ref().map(|t| triage::facts(t, f.addr, f.size)).unwrap_or_default(),
            notes: notes.iter().filter(|n| n.addr == f.addr).cloned().collect(),
            work: store.task_notes(f.addr).map_err(e)?,
        });
    }
    Ok(Report {
        format: "firefly-report/1",
        tool: TOOL,
        solver: store.meta("solver").map_err(e)?.unwrap_or_default(),
        sample,
        counts,
        triage,
        functions: items,
        rejected,
        agent_calls: store.exchanges().map_err(e)?.len(),
    })
}

/// The reports, the log, the call graph and the transcript.
fn files(store: &Store, r: &Report) -> Result<Vec<(&'static str, String)>, String> {
    let mut json = serde_json::to_string_pretty(r).map_err(|e| e.to_string())?;
    json.push('\n');
    let mut files = vec![
        ("report.json", json),
        ("report.md", to_markdown(r)),
        ("report.html", to_html(r)),
        ("verification.log", log(r)),
        ("callgraph.dot", dot(r)),
    ];
    let talks = store.exchanges().map_err(|e| e.to_string())?;
    if !talks.is_empty() {
        files.push(("transcript.jsonl", transcript(&talks)?));
    }
    Ok(files)
}

/// Writes all files of a folder: the reports, the functions and the manifest.
pub fn write(store: &Store) -> Result<(Report, Manifest), String> {
    let r = make(store)?;
    let m = store.export(TOOL, &files(store, &r)?).map_err(|e| e.to_string())?;
    Ok((r, m))
}

/// How many files there should be, and which of them are missing or say something else than the database.
pub fn compare(store: &Store) -> Result<(usize, Vec<String>), String> {
    store.compare(TOOL, &files(store, &make(store)?)?).map_err(|e| e.to_string())
}

fn transcript(all: &[Exchange]) -> Result<String, String> {
    let mut out = String::new();
    for x in all {
        out += &serde_json::to_string(x).map_err(|e| e.to_string())?;
        out.push('\n');
    }
    Ok(out)
}

pub fn level_word(i: &Item) -> &'static str {
    match (i.status, i.level, &i.open) {
        (Status::Refused, ..) => "not lifted",
        (Status::Found, ..) => "not done",
        (_, Some(l), _) => l.word(),
        (_, None, Some(o)) if o.level == Level::Bounded => "bounded only",
        (_, None, Some(_)) => "tested only",
        (_, None, None) => "as lifted",
    }
}

pub fn change(i: &Item) -> String {
    match (i.before, i.after) {
        (Some(b), Some(a)) => format!("{} to {} blocks, {} to {} nodes", b.0, a.0, b.1, a.1),
        (Some(b), None) => format!("{}, {}", count(b.0, "block"), count(b.1, "node")),
        _ => String::new(),
    }
}

/// What the words mean; the same text stands in every report.
const LEVELS: [(&str, &str); 6] = [
    (
        "proven",
        "the simplified function does the same as the lifted one for all inputs, under the listed assumptions. A \
         certificate is stored and can be checked again with `firefly verify`.",
    ),
    ("bounded", "shown only up to a bound that is named, for example a number of rounds of a loop. This is no proof."),
    ("tested", "no difference on any input that was tried, and no proof. Not taken: the lifted form is shown."),
    ("guess", "a name or remark of an agent. Nothing has checked it, or only another agent."),
    ("as lifted", "there was nothing to simplify, or nothing passed. The lifted function is shown."),
    ("not lifted", "the function has something that Firefly does not model. The report says what and where."),
];

// ----- the log -----

/// One line for each statement, the surest first.
pub fn log(r: &Report) -> String {
    let mut lines: Vec<(u8, String)> = Vec::new();
    for i in &r.functions {
        let who = format!("{} {}", i.addr, short(&i.name, 80));
        if let Some(l) = i.level {
            let by = i.source.as_deref().unwrap_or("");
            let mut line = format!("{:<8} {who}: simplified by {by}: {}", l.word(), change(i));
            if !i.patterns.is_empty() {
                let _ = write!(line, " ({})", short(&i.patterns.join(", "), 200));
            }
            if let Some(x) = &i.limit {
                let _ = write!(line, "; {}", short(x, 300));
            }
            lines.push((l as u8, line));
        }
        if let Some(o) = &i.open {
            let (word, why) = (o.level.word(), short(&o.why, 300));
            let line = format!(
                "{word:<8} {who}: a form by {} is the same in {} runs and was not taken: {why}",
                o.source, o.runs
            );
            lines.push((o.level as u8, line));
        }
        if let Some(x) = &i.reason {
            lines.push((6, format!("{:<8} {who}: not lifted: {}", "refused", short(x, 300))));
        }
        for n in &i.notes {
            let review = match n.agreed {
                None => "not reviewed",
                Some(true) => "a reviewer agrees",
                Some(false) => "a reviewer disagrees",
            };
            let text = short(&n.text, 200);
            lines.push((3, format!("{:<8} {who}: {} `{text}` by {} ({review})", "guess", n.kind, n.source)));
        }
    }
    for x in r.rejected.iter().filter(|x| x.outcome == "refuted") {
        lines.push((5, format!("{:<8} {:#x}: a form by {}: {}", "refuted", x.function, x.source, short(&x.why, 300))));
    }
    lines.sort_by_key(|l| l.0);
    let mut out = format!("# {} | {} | sha256 {}\n", r.tool, short(&r.sample.name, 100), r.sample.sha256);
    for (_, l) in lines {
        out += l.trim_end();
        out.push('\n');
    }
    out
}

// ----- Markdown -----

pub fn to_markdown(r: &Report) -> String {
    let mut o = String::new();
    let _ = writeln!(o, "# Analysis of {}\n", markdown(&r.sample.name));
    let _ = writeln!(o, "- SHA-256: `{}`\n- Size: {} bytes", r.sample.sha256, r.sample.size);
    let _ = writeln!(o, "- Made by: {}, {}", r.tool, markdown(&r.solver));
    let c = &r.counts;
    let _ = writeln!(o, "- Functions: {} ({} lifted, {} not lifted)", c.functions, c.lifted, c.refused);
    let _ = writeln!(o, "- Simplified: {} proven, {} bounded, {} tested only", c.proven, c.bounded, c.tested);
    let _ = writeln!(o, "- Refuted rewrites: {}", c.refuted);
    let _ = writeln!(o, "- Guesses of agents: {} ({})\n", c.guesses, count(r.agent_calls, "call"));
    o += "## What the words mean\n\n";
    for (w, m) in LEVELS {
        let _ = writeln!(o, "- **{w}**: {m}");
    }
    o.push('\n');
    if let Some(t) = &r.triage {
        o += &triage::to_markdown(t);
    }
    o += "## Functions\n\n| Address | Name | Result | Size | Patterns |\n|---|---|---|---|---|\n";
    for i in &r.functions {
        let patterns = markdown(&i.patterns.join(", "));
        let _ = writeln!(o, "| `{}` | {} | {} | {} | {patterns} |", i.addr, code(&i.name), level_word(i), change(i));
    }
    for i in &r.functions {
        let _ = writeln!(o, "\n### {} at {}\n", code(&i.name), i.addr);
        let size = change(i);
        let _ = writeln!(o, "Result: **{}**{}{size}", level_word(i), if size.is_empty() { "" } else { ", " });
        if let Some(x) = &i.reason {
            let _ = writeln!(o, "\nNot lifted: {}", code(x));
        }
        if let Some(s) = &i.source {
            let patterns = markdown(&i.patterns.join(", "));
            let colon = if patterns.is_empty() { "" } else { ": " };
            let _ = writeln!(o, "\nSimplified by {}{colon}{patterns}.", markdown(s));
        }
        if let Some(x) = &i.limit {
            let _ = writeln!(o, "\nLimit: {}", markdown(x));
        }
        if let Some(x) = &i.open {
            let (by, why) = (markdown(&x.source), markdown(&x.why));
            let _ = writeln!(o, "\nA simpler form by {by} was the same in {} runs, but was not taken: {why}", x.runs);
        }
        if !i.assumptions.is_empty() {
            o += "\nAssumptions:\n\n";
            for a in &i.assumptions {
                let _ = writeln!(o, "- {}", markdown(a));
            }
        }
        if !i.facts.is_empty() {
            o += "\nSeen in it:\n\n";
            for f in &i.facts {
                let _ = writeln!(o, "- {}", markdown(f));
            }
        }
        if !i.notes.is_empty() {
            o += "\nGuesses:\n\n";
            for n in &i.notes {
                let _ = writeln!(o, "- {} {} ({})", n.kind, code(&n.text), markdown(&review(n)));
            }
        }
        let list = |l: &[Target]| l.iter().map(|t| code(&t.name)).collect::<Vec<_>>().join(", ");
        if !i.calls.is_empty() {
            let _ = writeln!(o, "\nCalls: {}", list(&i.calls));
        }
        if !i.called_by.is_empty() {
            let _ = writeln!(o, "\nCalled by: {}", list(&i.called_by));
        }
        if let Some(c) = &i.pseudo_c {
            // Nothing inside can end the block.
            let _ = writeln!(o, "\n```c\n{}```", c.replace('`', "'"));
        }
        if let Some(x) = &i.open {
            let _ = writeln!(o, "\n{}:\n\n```c\n{}```", unproven(x), x.pseudo_c.replace('`', "'"));
        }
    }
    if !r.rejected.is_empty() {
        o += "\n## Rewrites that did not pass\n\n";
        for x in &r.rejected {
            let (by, why) = (markdown(&x.source), markdown(&short(&x.why, 400)));
            let _ = writeln!(o, "- `{:#x}`, by {by}: {}: {why}", x.function, x.outcome);
        }
    }
    o
}

/// What stands above a form that was not taken.
pub fn unproven(o: &Open) -> String {
    match o.level {
        Level::Bounded => "The simpler form, which is only shown up to a bound".into(),
        _ => format!("The simpler form, which is only tested, on {}", count(o.runs as usize, "input")),
    }
}

fn review(n: &Note) -> String {
    match n.agreed {
        None => format!("by {}, not reviewed", n.source),
        Some(true) => format!("by {}, a reviewer agrees", n.source),
        Some(false) => format!("by {}, a reviewer disagrees: {}", n.source, n.review),
    }
}

// ----- the call graph -----

/// All edges of the call graph that have a known target.
fn edges(r: &Report) -> Vec<(String, String)> {
    let e = |i: &Item| i.calls.iter().filter_map(|t| Some((i.addr.clone(), t.addr.clone()?))).collect::<Vec<_>>();
    r.functions.iter().flat_map(e).collect()
}

fn nodes(r: &Report) -> BTreeMap<String, (String, &'static str)> {
    let mut all: BTreeMap<String, (String, &'static str)> = BTreeMap::new();
    for t in r.functions.iter().flat_map(|i| &i.calls) {
        if let Some(a) = &t.addr {
            all.entry(a.clone()).or_insert((t.name.clone(), "outside"));
        }
    }
    for i in &r.functions {
        all.insert(i.addr.clone(), (i.name.clone(), level_word(i)));
    }
    all
}

/// The call graph for Graphviz.
pub fn dot(r: &Report) -> String {
    let quote = |s: &str| short(s, 80).replace('\\', "\\\\").replace('"', "\\\"");
    let mut o = String::from("digraph calls {\n  node [shape=box, fontname=\"monospace\"];\n");
    for (a, (name, word)) in nodes(r) {
        let style = match class(word) {
            "proven" => "style=filled, fillcolor=\"#d6f0dd\"",
            "bounded" | "tested" => "style=filled, fillcolor=\"#fbeccb\"",
            "refused" => "style=filled, fillcolor=\"#f6d5d2\"",
            "outside" => "style=dashed",
            _ => "style=solid",
        };
        let _ = writeln!(o, "  \"{a}\" [label=\"{}\\n{word}\", {style}];", quote(&name));
    }
    for (a, b) in edges(r) {
        let _ = writeln!(o, "  \"{a}\" -> \"{b}\";");
    }
    o + "}\n"
}

/// More functions than this make a picture that nobody can read.
const DRAWN: usize = 80;
/// Functions beside each other in it: the width of the page.
const ACROSS: usize = 6;
/// The size of a function in it, the space between two of them, and how far the next line is below.
const WIDE: i64 = 150;
const HIGH: i64 = 34;
const GAP: i64 = 18;
const DOWN: i64 = 74;

/// Where the functions stand in the picture of the call graph: callers above those that they call.
struct Layout {
    /// The left side and the line of each.
    place: Vec<(i64, usize)>,
    /// Where each line begins, and how many functions there are in it.
    lines: Vec<(i64, i64)>,
    width: i64,
}

impl Layout {
    /// For so many functions and the calls between them.
    fn new(count: usize, calls: &BTreeSet<(usize, usize)>) -> Layout {
        // The longest way from the top. As many rounds as there are functions are enough, and cycles end with them.
        let mut level = vec![0usize; count];
        let lowest = count.min(12);
        for _ in 0..count {
            let mut changed = false;
            for (a, b) in calls {
                if level[*b] <= level[*a] && level[*a] + 1 < lowest {
                    level[*b] = level[*a] + 1;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut levels: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        (0..count).for_each(|n| levels.entry(level[n]).or_default().push(n));
        let most = levels.values().map(|l| l.len().min(ACROSS)).max().unwrap_or(1) as i64;
        let mut out = Layout { place: vec![(0, 0); count], lines: Vec::new(), width: most * (WIDE + GAP) + GAP };
        for all in levels.values() {
            // Below the middle of those that call it.
            let middle = |n: usize| {
                let above = calls.iter().filter(|(a, b)| *b == n && level[*a] < level[n]);
                let above: Vec<i64> = above.map(|(a, _)| out.place[*a].0).collect();
                above.iter().sum::<i64>() / above.len().max(1) as i64
            };
            let mut all: Vec<(i64, usize)> = all.iter().map(|n| (middle(*n), *n)).collect();
            all.sort_unstable();
            // What does not fit beside each other goes into the next line.
            for line in all.chunks(ACROSS) {
                let left = (out.width - line.len() as i64 * (WIDE + GAP) + GAP) / 2;
                for (k, (_, n)) in line.iter().enumerate() {
                    out.place[*n] = (left + k as i64 * (WIDE + GAP), out.lines.len());
                }
                out.lines.push((left, line.len() as i64));
            }
        }
        out
    }

    fn top(line: usize) -> i64 {
        GAP + line as i64 * DOWN
    }

    fn height(&self) -> i64 {
        Self::top(self.lines.len()) - DOWN + HIGH + GAP
    }

    /// The lines between a function and one that it calls, and where the way goes through each: between two others, so that
    /// it does not look like one of their calls.
    fn between(&self, a: usize, b: usize) -> Vec<(usize, i64)> {
        let ((x1, from), (x2, to)) = (self.place[a], self.place[b]);
        let (x1, x2) = (x1 + WIDE / 2, x2 + WIDE / 2);
        let all: Vec<usize> = if from < to { (from + 1..to).collect() } else { (to + 1..from).rev().collect() };
        let steps = all.len() as i64 + 1;
        let through = |(k, line): (usize, usize)| {
            let straight = x1 + (x2 - x1) * (k as i64 + 1) / steps;
            let (left, n) = self.lines[line];
            let first = left - GAP / 2;
            let nearest = (straight - first + (WIDE + GAP) / 2).div_euclid(WIDE + GAP);
            // Beside the line there is nothing in the way.
            (line, if (0..=n).contains(&nearest) { first + nearest * (WIDE + GAP) } else { straight })
        };
        all.into_iter().enumerate().map(through).collect()
    }

    /// The way from a function to one that it calls.
    fn way(&self, a: usize, b: usize) -> String {
        let ((x1, from), (x2, to)) = (self.place[a], self.place[b]);
        let (mut x, x2) = (x1 + WIDE / 2, x2 + WIDE / 2);
        if from == to {
            let y = Self::top(from) + HIGH;
            let low = y + DOWN - HIGH;
            return format!("M{x} {y}C{x} {low} {x2} {low} {x2} {y}");
        }
        let near = |line: usize| Self::top(line) + if from < to { 0 } else { HIGH };
        let far = |line: usize| Self::top(line) + if from < to { HIGH } else { 0 };
        let mut y = far(from);
        let mut out = format!("M{x} {y}");
        for (line, next) in self.between(a, b) {
            let m = (y + near(line)) / 2;
            let _ = write!(out, "C{x} {m} {next} {m} {next} {}V{}", near(line), far(line));
            (x, y) = (next, far(line));
        }
        let m = (y + near(to)) / 2;
        let _ = write!(out, "C{x} {m} {x2} {m} {x2} {}", near(to));
        out
    }
}

/// The call graph as a picture.
fn picture(r: &Report) -> String {
    let edges = edges(r);
    let all = nodes(r);
    let used: BTreeSet<&String> = edges.iter().flat_map(|(a, b)| [a, b]).collect();
    if used.is_empty() || used.len() > DRAWN {
        return String::new();
    }
    let keys: Vec<&String> = used.into_iter().collect();
    let at = |a: &String| keys.iter().position(|k| *k == a).unwrap_or(0);
    let calls: BTreeSet<(usize, usize)> = edges.iter().map(|(a, b)| (at(a), at(b))).filter(|(a, b)| a != b).collect();
    let layout = Layout::new(keys.len(), &calls);
    let (width, height) = (layout.width, layout.height());
    let mut o = format!(
        "<div class=\"graph\"><svg viewBox=\"0 0 {width} {height}\" width=\"{width}\" height=\"{height}\" role=\"img\" \
         aria-label=\"call graph\"><defs><marker id=\"tip\" viewBox=\"0 0 8 8\" refX=\"7\" refY=\"4\" \
         markerWidth=\"7\" markerHeight=\"7\" orient=\"auto\"><path d=\"M0 0L8 4L0 8z\"/></marker></defs>\n"
    );
    for (a, b) in &calls {
        let _ = writeln!(o, "<path class=\"edge\" d=\"{}\" marker-end=\"url(#tip)\"/>", layout.way(*a, *b));
    }
    for (n, k) in keys.iter().enumerate() {
        let (name, word) = &all[*k];
        let (x, line) = layout.place[n];
        let y = Layout::top(line);
        let (tx, ty) = (x + WIDE / 2, y + 21);
        let (whole, cut) = (html(&short(name, 200)), html(&short(name, 18)));
        let body = format!(
            "<g class=\"node {}\"><title>{whole} at {k}: {word}</title><rect x=\"{x}\" y=\"{y}\" width=\"{WIDE}\" \
             height=\"{HIGH}\" rx=\"5\"/><text x=\"{tx}\" y=\"{ty}\">{cut}</text></g>",
            class(word)
        );
        let _ = if *word == "outside" { writeln!(o, "{body}") } else { writeln!(o, "<a href=\"#f{k}\">{body}</a>") };
    }
    o + "</svg></div>\n"
}

fn class(word: &str) -> &'static str {
    match word {
        "proven" => "proven",
        "bounded" | "bounded only" => "bounded",
        "tested only" => "tested",
        "not lifted" => "refused",
        "outside" => "outside",
        _ => "plain",
    }
}

// ----- HTML -----

const STYLE: &str = include_str!("report.css");

pub fn to_html(r: &Report) -> String {
    let c = &r.counts;
    let title = html(&short(&r.sample.name, 200));
    let mut o = format!(
        "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\n\
         <meta http-equiv=\"Content-Security-Policy\" content=\"default-src 'none'; style-src 'unsafe-inline'\">\n\
         <meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">\n<title>{title}: Firefly</title>\n\
         <style>\n{STYLE}</style></head>\n<body><main>\n<h1>{title}</h1>\n\
         <div class=\"dim hash\">sha256 <span class=\"mono\">{}</span>, {} bytes. Made by {}, {}.</div>\n",
        r.sample.sha256,
        r.sample.size,
        r.tool,
        html(&r.solver)
    );
    o += "<div class=\"tiles\">";
    for (n, what) in [
        (c.functions, "functions"),
        (c.proven, "simplified, proven"),
        (c.bounded, "bounded"),
        (c.tested, "tested only"),
        (c.refuted, "refuted rewrites"),
        (c.refused, "not lifted"),
        (c.guesses, "guesses"),
    ] {
        let _ = write!(o, "<div class=\"tile\"><b>{n}</b><span class=\"dim\">{what}</span></div>");
    }
    o += "</div>\n<details><summary>What the words mean</summary><div><dl>";
    for (w, m) in LEVELS {
        let _ = write!(o, "<dt>{w}</dt><dd>{}</dd>", html(&m.replace('`', "")));
    }
    o += "</dl></div></details>\n";
    if let Some(t) = &r.triage {
        o += &triage::to_html(t);
    }
    let graph = picture(r);
    if !graph.is_empty() {
        let _ = write!(o, "<h2>Call graph</h2>\n{graph}");
    }
    o += "<h2>Functions</h2>\n<div class=\"wide\"><table><tr><th>Address</th><th>Name</th><th>Result</th>\
          <th>Size</th><th>Patterns</th></tr>\n";
    for i in &r.functions {
        let _ = writeln!(
            o,
            "<tr><td class=\"mono\"><a href=\"#f{0}\">{0}</a></td><td class=\"mono\">{1}</td><td>{2}</td>\
             <td>{3}</td><td>{4}</td></tr>",
            i.addr,
            html(&short(&i.name, 120)),
            tag(level_word(i)),
            change(i),
            html(&short(&i.patterns.join(", "), 200))
        );
    }
    o += "</table></div>\n<h2>Code</h2>\n";
    r.functions.iter().for_each(|i| html_function(&mut o, r, i));
    if !r.rejected.is_empty() {
        o += "<h2>Rewrites that did not pass</h2>\n<div class=\"wide\"><table><tr><th>Function</th><th>By</th>\
              <th>Result</th><th>Why</th></tr>\n";
        for x in &r.rejected {
            let (by, why) = (html(&x.source), html(&short(&x.why, 400)));
            let _ = writeln!(
                o,
                "<tr><td class=\"mono\">{:#x}</td><td>{by}</td><td>{}</td><td>{why}</td></tr>",
                x.function,
                html(&x.outcome)
            );
        }
        o += "</table></div>\n";
    }
    o + "</main></body></html>\n"
}

fn tag(word: &str) -> String {
    format!("<span class=\"tag {}\">{word}</span>", class(word))
}

fn html_function(o: &mut String, r: &Report, i: &Item) {
    let guess = i.notes.iter().find(|n| n.kind == "name" && n.agreed != Some(false));
    let guess = guess.map_or(String::new(), |n| format!(" <span class=\"dim\">guess: {}</span>", html(&n.text)));
    let _ = writeln!(
        o,
        "<details id=\"f{0}\"><summary><span class=\"mono\">{0} {1}</span> {2}{guess}</summary><div>",
        i.addr,
        html(&short(&i.name, 200)),
        tag(level_word(i))
    );
    if let Some(x) = &i.reason {
        let _ = writeln!(o, "<p>Not lifted: <code>{}</code></p>", html(x));
    }
    if let Some(s) = &i.source {
        let _ = writeln!(o, "<p>Simplified by {}: {}. {}</p>", html(s), change(i), html(&i.patterns.join(", ")));
    }
    if let Some(x) = &i.limit {
        let _ = writeln!(o, "<p>Limit: {}</p>", html(x));
    }
    if let Some(x) = &i.open {
        let (by, why) = (html(&x.source), html(&x.why));
        let _ = writeln!(o, "<p>A simpler form by {by} was the same in {} runs, but was not taken: {why}</p>", x.runs);
    }
    if let Some(p) = &i.pseudo_c {
        let _ = writeln!(o, "<pre>{}</pre>", html(p));
    }
    if let Some(x) = &i.open {
        let (head, code) = (unproven(x), html(&x.pseudo_c));
        let _ = writeln!(o, "<details><summary>{head}</summary><div><pre>{code}</pre></div></details>");
    }
    if !i.facts.is_empty() {
        let all: String = i.facts.iter().map(|f| format!("<li>{}</li>", html(f))).collect();
        let _ = writeln!(o, "<ul>{all}</ul>");
    }
    if !i.notes.is_empty() {
        o.push_str("<ul>");
        for n in &i.notes {
            let _ = write!(
                o,
                "<li><span class=\"tag guess\">guess</span> {}: <code>{}</code> <span class=\"dim\">{}</span></li>",
                n.kind,
                html(&n.text),
                html(&review(n))
            );
        }
        o.push_str("</ul>\n");
    }
    let link = |t: &Target| match &t.addr {
        Some(a) if r.functions.iter().any(|f| f.addr == *a) => {
            format!("<a href=\"#f{a}\"><code>{}</code></a>", html(&t.name))
        }
        _ => format!("<code>{}</code>", html(&t.name)),
    };
    let list = |l: &[Target]| l.iter().map(link).collect::<Vec<_>>().join(", ");
    if !i.calls.is_empty() {
        let _ = writeln!(o, "<p>Calls {}</p>", list(&i.calls));
    }
    if !i.called_by.is_empty() {
        let _ = writeln!(o, "<p>Called by {}</p>", list(&i.called_by));
    }
    if !i.assumptions.is_empty() {
        let all: String = i.assumptions.iter().map(|a| format!("<li>{}</li>", html(a))).collect();
        let _ = writeln!(o, "<p class=\"dim\">Assumptions</p><ul class=\"dim\">{all}</ul>");
    }
    if let Some(t) = &i.ir {
        let _ = writeln!(o, "<details><summary>Intermediate form</summary><div><pre>{}</pre></div></details>", html(t));
    }
    o.push_str("</div></details>\n");
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One function calls 15 others, some of these the last one, and that the first again.
    #[test]
    fn calls_pass_between_the_functions() {
        let mut calls: BTreeSet<(usize, usize)> = (1..16).map(|n| (0, n)).collect();
        calls.extend([(1, 16), (7, 16), (15, 16), (0, 16), (16, 0), (2, 3)]);
        let l = Layout::new(17, &calls);
        for (a, b) in &calls {
            for (line, x) in l.between(*a, *b) {
                let hit = l.place.iter().find(|p| p.1 == line && (p.0..=p.0 + WIDE).contains(&x));
                assert!(hit.is_none() && (0..=l.width).contains(&x), "{a} {b}: {x} in line {line}: {hit:?}");
            }
            assert!(l.way(*a, *b).starts_with('M'));
        }
        // Nobody stands on somebody else, and callers are above.
        let all: BTreeSet<(i64, usize)> = l.place.iter().copied().collect();
        assert_eq!(all.len(), 17);
        assert!(l.place[0].1 < l.place[1].1 && l.place[1].1 < l.place[16].1, "{:?}", l.place);
        assert_eq!(l.lines.iter().map(|l| l.1).sum::<i64>(), 17);
    }
}
