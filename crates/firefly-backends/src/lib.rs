//! Second opinions: Rizin, radare2 and Ghidra are asked for the functions of a program and for the control flow graph
//! of one, and what they say is compared with Firefly's own graph.
//!
//! They are separate programs, which the user installs. Each gets a copy of the bytes in a folder of its own, no
//! input, no settings of the user, a time limit and a limit on what it may write; it is started without a shell, and
//! everything it started is ended with it. The program under test is never run: neither debuggers nor emulators of
//! the tools are asked for.
//!
//! No proof relies on anything here. A difference is a reason to look, whoever is right.

mod compare;
mod ghidra;
mod process;
mod rizin;

use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use firefly_lift::{CfgBlock, Image};
use serde::{Deserialize, Serialize};

pub use compare::{Difference, Kind, differences, missing};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Tool {
    Rizin,
    Radare2,
    Ghidra,
}

impl Tool {
    pub const ALL: [Tool; 3] = [Tool::Rizin, Tool::Radare2, Tool::Ghidra];
}

impl std::fmt::Display for Tool {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(match self {
            Tool::Rizin => "rizin",
            Tool::Radare2 => "radare2",
            Tool::Ghidra => "ghidra",
        })
    }
}

impl std::str::FromStr for Tool {
    type Err = String;

    fn from_str(s: &str) -> Result<Tool, String> {
        match s.to_ascii_lowercase().as_str() {
            "rizin" | "rz" => Ok(Tool::Rizin),
            "radare2" | "r2" => Ok(Tool::Radare2),
            "ghidra" => Ok(Tool::Ghidra),
            _ => Err(format!("{s:?} is none of rizin, radare2, ghidra")),
        }
    }
}

/// Whether a tool is there.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Backend {
    pub tool: Tool,
    pub path: Option<PathBuf>,
    pub version: Option<String>,
    /// How to get it, where it is missing or does not start.
    pub help: Option<String>,
}

#[derive(Clone, Debug)]
pub struct Options {
    /// For one question, with the analysis that it needs.
    pub timeout: Duration,
    /// Bytes a tool may write before it is ended.
    pub output: usize,
    /// Bytes of memory. Only Ghidra (everywhere) and tools on Linux can be held to it.
    pub memory: u64,
    /// Ends the tool when it becomes true.
    pub cancel: Option<Arc<AtomicBool>>,
}

impl Default for Options {
    fn default() -> Options {
        Options { timeout: Duration::from_secs(120), output: 64 << 20, memory: 4 << 30, cancel: None }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Function {
    pub addr: u64,
    pub name: String,
    pub size: u64,
}

/// A control flow graph in the form of [`firefly_lift::Cfg`], with the addresses of the file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Graph {
    pub tool: Tool,
    pub addr: u64,
    pub name: String,
    pub blocks: Vec<CfgBlock>,
}

/// Looks for the tools and asks them for their versions.
pub fn available() -> Vec<Backend> {
    Tool::ALL.into_iter().map(look).collect()
}

fn look(tool: Tool) -> Backend {
    let found = match tool {
        Tool::Ghidra => ghidra::find(),
        _ => rizin::find(tool),
    };
    match found {
        Ok((path, version)) => Backend { tool, path: Some(path), version: Some(version), help: None },
        Err(help) => Backend { tool, path: None, version: None, help: Some(help) },
    }
}

/// The functions a tool finds, by address.
pub fn functions(tool: Tool, image: &Image, options: &Options) -> Result<Vec<Function>, String> {
    let mut out = match tool {
        Tool::Ghidra => ghidra::functions(image, options),
        _ => rizin::functions(tool, image, options),
    }
    .map_err(|e| format!("{tool}: {e}"))?;
    out.sort_by(|a, b| (a.addr, &a.name).cmp(&(b.addr, &b.name)));
    out.dedup_by_key(|f| f.addr);
    Ok(out)
}

/// The graph a tool makes of the function at an address.
pub fn cfg(tool: Tool, image: &Image, addr: u64, options: &Options) -> Result<Graph, String> {
    if !image.segments.iter().any(|s| s.exec && s.contains(addr)) {
        return Err(format!("{addr:#x} is not in the code of the program"));
    }
    let (name, mut blocks) = match tool {
        Tool::Ghidra => ghidra::graph(image, addr, options),
        _ => rizin::graph(tool, image, addr, options),
    }
    .map_err(|e| format!("{tool}: {e}"))?;
    compare::normalise(&mut blocks, image);
    if blocks.is_empty() {
        return Err(format!("{tool} makes no function of {addr:#x}"));
    }
    Ok(Graph { tool, addr, name, blocks })
}
