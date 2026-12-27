//! Ghidra without its window, with a small script of ours that writes JSON.

use std::path::{Path, PathBuf};
use std::process::Command;

use firefly_lift::{CfgBlock, Edge, Format, Image, Line};
use serde::Deserialize;

use crate::process::{Folder, run, tail, which};
use crate::{Function, Options};

const SCRIPT: &str = include_str!("FireflyExport.java");
const HELP: &str = "Ghidra is missing: https://ghidra-sre.org or `brew install ghidra`; \
    set GHIDRA_INSTALL_DIR if it is in an unusual place";

#[derive(Deserialize)]
struct Answer {
    error: Option<String>,
    #[serde(default)]
    name: String,
    #[serde(default)]
    functions: Vec<Function>,
    #[serde(default)]
    blocks: Vec<Block>,
}

#[derive(Deserialize)]
struct Block {
    addr: u64,
    lines: Vec<Row>,
    next: Vec<u64>,
}

#[derive(Deserialize)]
struct Row {
    addr: u64,
    bytes: String,
    text: String,
}

fn headless(root: &Path) -> Option<PathBuf> {
    let name = if cfg!(windows) { "analyzeHeadless.bat" } else { "analyzeHeadless" };
    [root.join("support"), root.join("libexec/support")].map(|d| d.join(name)).into_iter().find(|p| p.is_file())
}

pub(crate) fn find() -> Result<(PathBuf, String), String> {
    let path = match std::env::var_os("GHIDRA_INSTALL_DIR").map(PathBuf::from) {
        Some(d) => headless(&d).ok_or_else(|| format!("no support/analyzeHeadless in {}", d.display()))?,
        None => {
            let usual = ["/opt/homebrew/opt/ghidra", "/usr/local/opt/ghidra", "/opt/ghidra", "/usr/share/ghidra"];
            let there = usual.iter().find_map(|d| headless(Path::new(d)));
            // `ghidraRun` is often a link into the folder of Ghidra.
            let linked = || headless(which("ghidraRun")?.canonicalize().ok()?.parent()?);
            there.or_else(|| which("analyzeHeadless")).or_else(linked).ok_or(HELP)?
        }
    };
    let file = path.canonicalize().ok().and_then(|p| Some(p.parent()?.parent()?.join("Ghidra/application.properties")));
    let text = file.and_then(|f| std::fs::read_to_string(f).ok()).unwrap_or_default();
    let version = text.lines().find_map(|l| l.strip_prefix("application.version=")).unwrap_or("unknown");
    Ok((path, version.trim().to_string()))
}

/// Homebrew's Java is not where Ghidra looks for one.
fn java() -> Option<PathBuf> {
    if std::env::var_os("JAVA_HOME").is_some() {
        return None;
    }
    let brew = ["/opt/homebrew/opt", "/usr/local/opt"];
    let names = ["openjdk@25", "openjdk@21", "openjdk"];
    let mut all =
        brew.iter().flat_map(|b| names.map(|n| Path::new(b).join(n).join("libexec/openjdk.jdk/Contents/Home")));
    all.find(|p| p.is_dir())
}

fn ask(img: &Image, addr: Option<u64>, o: &Options) -> Result<Answer, String> {
    let (path, _) = find()?;
    let dir = Folder::new()?;
    let file = dir.write("program", img.data())?;
    let d = dir.path();
    for name in ["project", "home", "script"] {
        std::fs::create_dir(d.join(name)).map_err(|e| format!("no folder for the {name}: {e}"))?;
    }
    dir.write("script/FireflyExport.java", SCRIPT.as_bytes())?;
    let result = d.join("result.json");
    let mut c = Command::new(path);
    c.arg(d.join("project")).arg("firefly").arg("-import").arg(&file);
    if img.format == Format::Raw {
        c.args(["-loader", "BinaryLoader", "-loader-baseAddr", &format!("{:#x}", img.base)]);
        c.args(["-processor", "x86:LE:64:default"]);
        c.args(["-cspec", if img.abi == firefly_ir::Abi::Windows { "windows" } else { "gcc" }]);
    }
    c.args(["-analysisTimeoutPerFile", &o.timeout.as_secs().max(1).to_string()]);
    c.arg("-scriptPath").arg(d.join("script")).args(["-postScript", "FireflyExport.java"]).arg(&result);
    if let Some(a) = addr {
        c.arg(a.to_string());
    }
    c.arg("-deleteProject").current_dir(d);
    // Its settings, caches and logs go into our folder and away with it.
    let home = d.join("home");
    c.env("HOME", &home).env("XDG_CONFIG_HOME", &home).env("XDG_CACHE_HOME", &home);
    c.env("JAVA_TOOL_OPTIONS", format!("-Duser.home={} -Djava.awt.headless=true", home.display()));
    c.env("GHIDRA_HEADLESS_MAXMEM", format!("{}M", (o.memory >> 20).max(512)));
    if let Some(j) = java() {
        c.env("JAVA_HOME", j);
    }
    let out = run(c, o)?;
    if std::fs::metadata(&result).is_ok_and(|m| m.len() > o.output as u64) {
        return Err("it wrote too much".into());
    }
    let Ok(text) = std::fs::read(&result) else {
        let said = String::from_utf8_lossy(&out.stdout).into_owned() + &out.stderr;
        let bad: Vec<&str> = said.lines().filter(|l| l.contains("ERROR") || l.contains("Exception")).collect();
        return Err(format!("no result: {}", if bad.is_empty() { tail(&said) } else { tail(&bad.join("\n")) }));
    };
    let a: Answer = serde_json::from_slice(&text).map_err(|e| format!("a result that is not whole: {e}"))?;
    match a.error {
        Some(e) => Err(e),
        None => Ok(a),
    }
}

pub(crate) fn functions(img: &Image, o: &Options) -> Result<Vec<Function>, String> {
    // It puts functions of other files at addresses that the program does not have.
    let mut all = ask(img, None, o)?.functions;
    all.retain(|f| img.segments.iter().any(|s| s.contains(f.addr)));
    Ok(all)
}

pub(crate) fn graph(img: &Image, addr: u64, o: &Options) -> Result<(String, Vec<CfgBlock>), String> {
    let a = ask(img, Some(addr), o)?;
    let blocks = a.blocks.into_iter().map(|b| CfgBlock {
        addr: b.addr,
        lines: b.lines.into_iter().map(|l| Line { addr: l.addr, bytes: l.bytes, text: l.text }).collect(),
        next: b.next.into_iter().map(Edge::Block).collect(),
    });
    Ok((a.name, blocks.collect()))
}
