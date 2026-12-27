//! Rizin and radare2, which parted ways in 2020 and still understand the same commands where it matters here.

use std::path::PathBuf;
use std::process::Command;

use firefly_lift::{CfgBlock, Edge, Format, Image, Line};
use serde_json::Value;

use crate::process::{Folder, Output, run, tail, which};
use crate::{Function, Options, Tool};

/// Printed between the answers. JSON is one line, and a name in the file cannot begin a line.
const MARK: &str = "=firefly=";

fn names(tool: Tool) -> &'static [&'static str] {
    if tool == Tool::Rizin { &["rizin"] } else { &["radare2", "r2"] }
}

pub(crate) fn find(tool: Tool) -> Result<(PathBuf, String), String> {
    let help = match tool {
        Tool::Rizin => {
            "Rizin is missing: https://rizin.re, `brew install rizin`, or the package `rizin` of your system"
        }
        _ => "radare2 is missing: https://radare.org, `brew install radare2`, or the package `radare2` of your system",
    };
    let path = names(tool).iter().find_map(|n| which(n)).ok_or(help)?;
    let mut c = Command::new(&path);
    c.arg("-v");
    let o = run(c, &Options { timeout: std::time::Duration::from_secs(10), ..Options::default() })?;
    // `rizin 0.8.1 @ darwin-arm-64`
    let text = String::from_utf8_lossy(&o.stdout).into_owned();
    let version = text.split_ascii_whitespace().nth(1).filter(|v| v.starts_with(|c: char| c.is_ascii_digit()));
    let version = version.ok_or_else(|| format!("{} does not say its version: {}", path.display(), tail(&o.stderr)))?;
    Ok((path, version.to_string()))
}

/// Runs commands on a copy of the program and gives what each printed.
fn ask(tool: Tool, img: &Image, commands: &[String], o: &Options) -> Result<Vec<String>, String> {
    let (path, _) = find(tool)?;
    let dir = Folder::new()?;
    let file = dir.write("program", img.data())?;
    let mut c = Command::new(path);
    // Without the user's settings and plugins, without colours, reading only.
    c.args(["-N", "-2", "-q", "-e", "scr.color=0", "-e", "scr.interactive=false", "-a", "x86", "-b", "64"]);
    if img.format == Format::Raw {
        c.args(["-n", "-m", &img.base.to_string()]);
    }
    for q in commands {
        c.args(["-c", q, "-c", &format!("echo {MARK}")]);
    }
    c.arg(&file).current_dir(dir.path());
    c.env("HOME", dir.path()).env("XDG_CONFIG_HOME", dir.path()).env("XDG_CACHE_HOME", dir.path());
    c.env("XDG_DATA_HOME", dir.path()).env_remove("R2_RCFILE").env_remove("RZ_RCFILE");
    let Output { stdout, stderr, ok } = run(c, o)?;
    let text = String::from_utf8_lossy(&stdout);
    let mut out = vec![String::new()];
    for l in text.lines() {
        if l == MARK {
            out.push(String::new());
        } else if let Some(last) = out.last_mut() {
            last.push_str(l);
            last.push('\n');
        }
    }
    if out.len() <= commands.len() {
        let how = if ok { "stopped early" } else { "failed" };
        return Err(format!("it {how}: {}", tail(&stderr)));
    }
    Ok(out)
}

fn list(text: &str) -> Result<Vec<Value>, String> {
    let line = text.lines().find(|l| l.starts_with('[')).unwrap_or("[]");
    serde_json::from_str(line).map_err(|e| format!("an answer that is not JSON: {e}"))
}

/// A field that has another name in the other tool.
fn num(v: &Value, names: &[&str]) -> Option<u64> {
    names.iter().find_map(|n| v.get(n)?.as_u64())
}

fn text(v: &Value, name: &str) -> String {
    v.get(name).and_then(Value::as_str).unwrap_or_default().to_string()
}

pub(crate) fn functions(tool: Tool, img: &Image, o: &Options) -> Result<Vec<Function>, String> {
    let out = ask(tool, img, &["aaa".into(), "aflj".into()], o)?;
    let one = |v: &Value| {
        let size = num(v, &["realsz", "size"])?;
        Some(Function { addr: num(v, &["offset", "addr"])?, name: text(v, "name"), size })
    };
    Ok(list(&out[1])?.iter().filter_map(one).collect())
}

pub(crate) fn graph(tool: Tool, img: &Image, addr: u64, o: &Options) -> Result<(String, Vec<CfgBlock>), String> {
    let commands = [format!("af @ {addr}"), format!("afij @ {addr}"), format!("afbj @ {addr}")];
    let out = ask(tool, img, &commands, o)?;
    let info = list(&out[1])?;
    let raw = list(&out[2])?;
    // `af` on an address inside of a function shows the whole of it.
    if info.first().and_then(|i| num(i, &["offset", "addr"])).is_some_and(|a| a != addr) {
        return Err(format!("{addr:#x} is inside of another function for it"));
    }
    let mut ranges = Vec::new();
    let mut blocks = Vec::new();
    for b in &raw {
        let (Some(at), Some(size)) = (num(b, &["addr"]), num(b, &["size"])) else { continue };
        let mut next: Vec<Edge> = ["jump", "fail"].iter().filter_map(|n| num(b, &[n])).map(Edge::Block).collect();
        // The cases of a table. The name of the list differs, too.
        let cases = b.get("switch_op").or_else(|| b.get("switchop")).and_then(|s| s.get("cases"));
        for c in cases.and_then(Value::as_array).into_iter().flatten() {
            next.extend(num(c, &["jump", "addr"]).map(Edge::Block));
        }
        ranges.push(format!("pDj {} @ {at}", size.min(1 << 20)));
        blocks.push(CfgBlock { addr: at, lines: vec![], next });
    }
    let mut texts = Vec::new();
    // The length of a command line has limits.
    for part in ranges.chunks(1000) {
        let mut all = ask(tool, img, part, o)?;
        all.truncate(part.len());
        texts.append(&mut all);
    }
    for (b, t) in blocks.iter_mut().zip(&texts) {
        for v in list(t)? {
            if let Some(addr) = num(&v, &["offset", "addr"]) {
                b.lines.push(Line { addr, bytes: text(&v, "bytes"), text: text(&v, "opcode") });
            }
        }
    }
    Ok((info.first().map(|i| text(i, "name")).unwrap_or_default(), blocks))
}
