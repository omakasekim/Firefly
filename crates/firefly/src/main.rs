//! The command line.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{IsTerminal, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use clap::{Args, CommandFactory, Parser, Subcommand, ValueEnum};
use firefly::agent::Agent;
use firefly::builtin::builtin;
use firefly::contract::Role;
use firefly::gate::{self, Doubt, Settings};
use firefly::report::{self, Report};
use firefly::sample::{self, Loaded, Raw};
use firefly::text::{count, hex_addresses, short};
use firefly::work::{self, Ended, Plan};
use firefly::{contract, emulate, mcp, pseudo, triage};
use firefly_backends::Tool;
use firefly_ir::{Abi, Function, text};
use firefly_lift::Limits;
use firefly_prove::{Certificate, Solver};
use firefly_store::{Level, Store};
use serde_json::json;

const AFTER: &str = "\
Exit codes: 0 all is well; 1 the answer is no (not proven, a file was changed, a certificate does not hold or was not
confirmed); 2 the command could not be carried out; 3 the analysis was stopped with work left, and the same command goes on.

The sample is opened for reading only and is never run.";

#[derive(Parser)]
#[command(name = "firefly", version, about = "Binary triage and deobfuscation in which every rewrite is checked", after_help = AFTER)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Analyse a binary: lift, simplify, prove, and write a report. Goes on where an earlier run stopped
    Run(Box<Run>),
    /// Say what a file is, what it holds and what stands out: hashes, strings, indicators, constants, packers
    Triage {
        #[command(flatten)]
        input: Input,
        /// Rules for YARA. Can be given several times
        #[arg(long, value_name = "FILE")]
        rules: Vec<PathBuf>,
        /// Print JSON, with all strings and imports
        #[arg(long)]
        json: bool,
    },
    /// List the functions of a binary
    Functions {
        #[command(flatten)]
        input: Input,
        /// Print JSON
        #[arg(long)]
        json: bool,
    },
    /// Show the disassembly of a function by blocks
    Cfg {
        #[command(flatten)]
        input: Input,
        /// Name, or address (0x...)
        function: String,
        /// Print JSON
        #[arg(long)]
        json: bool,
    },
    /// Compare Firefly's view of a binary with that of Rizin, radare2 or Ghidra
    Compare {
        #[command(flatten)]
        input: Input,
        /// Name or address (0x...): compare its control flow graph. Without it: the lists of functions
        function: Option<String>,
        /// The other tool (default: the first that is installed)
        #[arg(long, value_enum)]
        tool: Option<ToolArg>,
        /// Seconds for the other tool
        #[arg(long, default_value_t = 120.0, value_name = "SECONDS")]
        time: f64,
        /// Print JSON
        #[arg(long)]
        json: bool,
    },
    /// Lift a function to the intermediate form and print it
    Lift {
        #[command(flatten)]
        input: Input,
        /// Name, or address (0x...)
        function: String,
        /// Refuse a function with instructions that are not modelled, instead of leaving them out
        #[arg(long)]
        strict: bool,
    },
    /// Simplify one function with the built-in simplifier, check the result, and print it
    Simplify {
        #[command(flatten)]
        input: Input,
        /// Name, or address (0x...). Not needed if the file holds a function in the intermediate form (.ffir)
        function: Option<String>,
        /// How to print it
        #[arg(long, value_enum, default_value = "c")]
        form: Form,
        #[command(flatten)]
        check: Check,
    },
    /// Decide whether two functions in the intermediate form do the same
    Prove {
        original: PathBuf,
        candidate: PathBuf,
        /// Write the certificate and its questions into this folder
        #[arg(long, value_name = "DIR")]
        certificate: Option<PathBuf>,
        /// Print JSON
        #[arg(long)]
        json: bool,
        #[command(flatten)]
        check: Check,
    },
    /// Run a function in the interpreter for one input
    Emulate {
        #[command(flatten)]
        input: Input,
        /// Name, or address (0x...). Not needed for a file in the intermediate form (.ffir)
        function: Option<String>,
        /// A register at the entry, such as rdi=0x10. Others are 0
        #[arg(long = "set", value_name = "REGISTER=NUMBER")]
        set: Vec<String>,
        /// Bytes in memory at the entry, such as 0x1000=48656c6c6f
        #[arg(long = "memory", value_name = "ADDRESS=HEX")]
        memory: Vec<String>,
        /// What the next call returns; can be given several times
        #[arg(long = "return", value_name = "NUMBER")]
        returns: Vec<String>,
        /// Stop after this many blocks
        #[arg(long, default_value_t = 100_000)]
        steps: usize,
    },
    /// Show a function of an analysis
    Show {
        dir: PathBuf,
        /// Name, or address (0x...). Without it: the list of all
        function: Option<String>,
        #[arg(long, value_enum, default_value = "c")]
        form: Form,
    },
    /// Say how far an analysis is
    Status { dir: PathBuf },
    /// Write the reports of an analysis again
    Report {
        dir: PathBuf,
        /// Print one of them instead
        #[arg(long, value_enum)]
        print: Option<Format>,
    },
    /// Check an analysis again: the files, and every certificate with the solver
    Verify {
        dir: PathBuf,
        /// The sample: lift it again too, and compare what the analysis says about it
        #[arg(long, value_name = "FILE")]
        sample: Option<PathBuf>,
        #[command(flatten)]
        raw: RawArgs,
        #[command(flatten)]
        solver: SolverArgs,
    },
    /// Print the prompt that an agent would get for a function of an analysis
    Prompt {
        dir: PathBuf,
        /// Name, or address (0x...)
        function: String,
        #[arg(long, value_enum, default_value = "simplifier")]
        role: RoleArg,
    },
    /// Serve the tools to an agent over MCP, on standard input and output
    Mcp {
        /// Files in this folder may be read. Can be given several times
        #[arg(long, value_name = "DIR", required = true)]
        allow: Vec<PathBuf>,
        /// Keep analyses in this folder. Without it nothing is written
        #[arg(long, value_name = "DIR")]
        sessions: Option<PathBuf>,
        /// Allow the tool second_opinion, which starts Rizin, radare2 or Ghidra on a sample
        #[arg(long)]
        backends: bool,
        #[command(flatten)]
        check: Check,
    },
    /// Check whether all that is needed is there
    Doctor {
        #[command(flatten)]
        solver: SolverArgs,
    },
    /// Print a completion script for a shell
    Completions { shell: clap_complete::Shell },
}

#[derive(Args)]
struct Input {
    /// The binary (ELF, Mach-O or PE for x86-64)
    file: PathBuf,
    #[command(flatten)]
    raw: RawArgs,
}

/// For files without a header.
#[derive(Args)]
struct RawArgs {
    /// The file is code without a header, to be loaded at this address
    #[arg(long, value_name = "ADDRESS")]
    raw: Option<String>,
    /// With --raw: the file holds hexadecimal digits
    #[arg(long, requires = "raw")]
    hex: bool,
    /// With --raw: the calling convention
    #[arg(long, value_enum, default_value = "sysv", requires = "raw")]
    abi: AbiArg,
}

#[derive(Clone, Copy, ValueEnum)]
enum AbiArg {
    Sysv,
    Windows,
}

#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
enum Form {
    /// C-like text
    C,
    /// The intermediate form
    Ir,
    /// The intermediate form as it was lifted
    Original,
    /// The difference between the lifted and the simplified function
    Diff,
    /// The simpler form that was not taken, because it is only tested: C-like text
    Tested,
}

#[derive(Clone, Copy, ValueEnum)]
enum ToolArg {
    Rizin,
    Radare2,
    Ghidra,
}

#[derive(Clone, Copy, ValueEnum)]
enum Format {
    Md,
    Json,
    Html,
    Log,
    Dot,
}

#[derive(Clone, Copy, ValueEnum)]
enum RoleArg {
    Simplifier,
    Annotator,
    Reviewer,
}

#[derive(Args)]
struct SolverArgs {
    /// The SMT solver: z3 or cvc5, by name or path
    #[arg(long, default_value = "z3", value_name = "PROGRAM")]
    solver: String,
    /// Seconds for one question to the solver
    #[arg(long, default_value_t = 5.0, value_name = "SECONDS")]
    solver_time: f64,
    /// Megabytes for one solver
    #[arg(long, default_value_t = 2048, value_name = "MB")]
    solver_memory: u64,
}

#[derive(Args)]
struct Check {
    #[command(flatten)]
    solver: SolverArgs,
    /// Seconds for one function. If no form is proven by then, plainer ones get up to 20 more
    #[arg(long, default_value_t = 60.0, value_name = "SECONDS")]
    time: f64,
    /// Inputs on which both functions are run before anything is proven
    #[arg(long, default_value_t = 1500, value_parser = clap::value_parser!(u32).range(100..=1_000_000))]
    runs: u32,
}

#[derive(Args)]
struct Run {
    #[command(flatten)]
    input: Input,
    /// Where the analysis is kept (default: the name of the file with .firefly, in this folder)
    #[arg(short, long, value_name = "DIR")]
    out: Option<PathBuf>,
    /// Only this function, by name or address (0x...). Can be given several times
    #[arg(short, long, value_name = "NAME")]
    function: Vec<String>,
    /// No more functions than this
    #[arg(long, value_name = "N")]
    limit: Option<usize>,
    /// Functions that are worked on at the same time [default: half of the processors, 4 at most]
    #[arg(short, long, value_parser = clap::value_parser!(u16).range(1..=64))]
    jobs: Option<u16>,
    /// Seconds for the whole run; what is left is done by the next one
    #[arg(long, value_name = "SECONDS")]
    total_time: Option<f64>,
    /// Show the simplified form also where it was only checked up to a bound
    #[arg(long)]
    accept_bounded: bool,
    /// Refuse functions with instructions that are not modelled, instead of leaving these out
    #[arg(long)]
    strict: bool,
    /// Simplify again what an earlier run did
    #[arg(long)]
    again: bool,
    /// Rules for YARA. Can be given several times
    #[arg(long, value_name = "FILE")]
    rules: Vec<PathBuf>,
    #[command(flatten)]
    check: Check,
    #[command(flatten)]
    agents: Agents,
}

#[derive(Args)]
#[command(next_help_heading = "Agents")]
struct Agents {
    /// A command that reads a prompt and prints an answer, for all three roles. The prompt comes on standard input,
    /// or in the place of {prompt}, or in a file whose path is put in the place of {file}
    #[arg(long, value_name = "COMMAND")]
    agent: Option<String>,
    /// The agent that proposes simpler functions
    #[arg(long, value_name = "COMMAND")]
    simplifier: Option<String>,
    /// The agent that proposes names and remarks
    #[arg(long, value_name = "COMMAND")]
    annotator: Option<String>,
    /// The agent that checks names and remarks
    #[arg(long, value_name = "COMMAND")]
    reviewer: Option<String>,
    /// Seconds for one answer
    #[arg(long, default_value_t = 300.0, value_name = "SECONDS")]
    agent_time: f64,
    /// Answers of the simplifier for one function
    #[arg(long, default_value_t = 3, value_name = "N", value_parser = clap::value_parser!(u32).range(1..=20))]
    attempts: u32,
    /// Calls of agents in this run
    #[arg(long, default_value_t = 200, value_name = "N")]
    calls: u32,
}

/// Bytes of an answer.
const ANSWER: usize = 1 << 20;

fn seconds(s: f64, what: &str) -> Result<Duration, String> {
    if s.is_finite() && (0.01..=1e7).contains(&s) {
        Ok(Duration::from_secs_f64(s))
    } else {
        Err(format!("{what}: {s} is not a sensible number of seconds"))
    }
}

impl SolverArgs {
    fn solver(&self) -> Result<Solver, String> {
        let name = Path::new(&self.solver).file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        let base = if name.contains("cvc5") { Solver::cvc5(&self.solver) } else { Solver::z3(&self.solver) };
        let ms = seconds(self.solver_time, "--solver-time")?.as_millis() as u64;
        Ok(Solver { timeout_ms: ms, memory_mb: self.solver_memory.max(64), ..base })
    }
}

impl Check {
    fn settings(&self) -> Result<Settings, String> {
        Ok(Settings {
            solver: self.solver.solver()?,
            total_ms: seconds(self.time, "--time")?.as_millis() as u64,
            runs: self.runs,
            ..Settings::default()
        })
    }
}

impl RawArgs {
    fn raw(&self) -> Result<Option<Raw>, String> {
        let Some(a) = &self.raw else { return Ok(None) };
        let base = firefly::text::address(a).ok_or_else(|| format!("--raw: `{a}` is not an address"))?;
        let abi = match self.abi {
            AbiArg::Sysv => Abi::SysV,
            AbiArg::Windows => Abi::Windows,
        };
        Ok(Some(Raw { base, abi, hex: self.hex }))
    }
}

impl Input {
    fn load(&self) -> Result<Loaded, String> {
        sample::load(&self.file, self.raw.raw()?)
    }

    /// A function from a binary, or from a file in the intermediate form.
    fn function(&self, name: Option<&str>, holes: bool) -> Result<(Function, Vec<String>, Option<Loaded>), String> {
        if self.file.extension().is_some_and(|e| e == "ffir") {
            return Ok((read_function(&self.file)?, vec![], None));
        }
        let l = self.load()?;
        let name = name.ok_or("which function? `firefly functions FILE` lists them")?;
        let f = sample::find(&l.image, name)?;
        let lifted = work::lift(&l.image, f.addr, holes).map_err(|e| format!("{}: not lifted: {e}", f.name))?;
        Ok((lifted.function, lifted.assumptions, Some(l)))
    }
}

fn read_function(path: &Path) -> Result<Function, String> {
    let at = |e: String| format!("{}: {e}", path.display());
    let data = String::from_utf8(sample::read(path)?).map_err(|_| at("not text".into()))?;
    let f = text::parse(&data).map_err(|e| at(e.to_string()))?;
    f.check().map_err(|e| at(format!("not a well-formed function: {e}")))?;
    Ok(f)
}

/// Prints to standard output. A reader that went away, such as `head`, is no error.
fn print(s: &str) {
    let mut out = std::io::stdout().lock();
    let _ = out.write_all(s.as_bytes()).and_then(|()| if s.ends_with('\n') { Ok(()) } else { out.write_all(b"\n") });
}

/// What has numbers for addresses.
fn print_addresses(v: &impl serde::Serialize) -> Result<(), String> {
    print_json(&hex_addresses(serde_json::to_value(v).map_err(|e| e.to_string())?))
}

fn print_json(v: &impl serde::Serialize) -> Result<(), String> {
    print(&serde_json::to_string_pretty(v).map_err(|e| e.to_string())?);
    Ok(())
}

const NO: ExitCode = ExitCode::FAILURE;

fn main() -> ExitCode {
    let cli = Cli::parse();
    match act(cli.command) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("firefly: {e}");
            ExitCode::from(2)
        }
    }
}

fn act(command: Command) -> Result<ExitCode, String> {
    match command {
        Command::Run(r) => return analyse(&r),
        Command::Triage { input, rules, json } => {
            let rules = triage::rules(&rules)?;
            let t = triage::run(&input.load()?, rules);
            if json { print_addresses(&t)? } else { print(&triage::to_text(&t)) }
        }
        Command::Compare { input, function, tool, time, json } => {
            return compare(&input, function.as_deref(), tool, seconds(time, "--time")?, json);
        }
        Command::Functions { input, json } => list(&input, json)?,
        Command::Cfg { input, function, json } => listing(&input, &function, json)?,
        Command::Lift { input, function, strict } => {
            let (f, assumptions, _) = input.function(Some(&function), !strict)?;
            let mut o = String::new();
            assumptions.iter().for_each(|a| {
                let _ = writeln!(o, "# assumption: {}", short(a, 600));
            });
            print(&format!("{o}{f}"));
        }
        Command::Simplify { input, function, form, check } => {
            return simplify(&input, function.as_deref(), form, &check);
        }
        Command::Prove { original, candidate, certificate, json, check } => {
            return prove(&original, &candidate, certificate.as_deref(), json, &check);
        }
        Command::Emulate { input, function, set, memory, returns, steps } => {
            let (f, _, l) = input.function(function.as_deref(), true)?;
            let i = emulation(&set, &memory, &returns, steps)?;
            print_json(&emulate::emulate(&f, l.as_ref().map(|l| &*l.image), &i)?)?;
        }
        Command::Show { dir, function, form } => show(&dir, function.as_deref(), form)?,
        Command::Status { dir } => status(&dir)?,
        Command::Report { dir, print: None } => {
            let s = open(&dir, true)?;
            let (r, _) = report::write(&s)?;
            print(&summary(&r, &dir));
        }
        Command::Report { dir, print: Some(format) } => {
            let r = report::make(&open(&dir, false)?)?;
            match format {
                Format::Md => print(&report::to_markdown(&r)),
                Format::Html => print(&report::to_html(&r)),
                Format::Log => print(&report::log(&r)),
                Format::Dot => print(&report::dot(&r)),
                Format::Json => print_json(&r)?,
            }
        }
        Command::Verify { dir, sample, raw, solver } => {
            let raw = raw.raw()?;
            if raw.is_some() && sample.is_none() {
                return Err("--raw goes with --sample".into());
            }
            return verify(&dir, sample.map(|p| sample::load(&p, raw)).transpose()?, &solver.solver()?);
        }
        Command::Prompt { dir, function, role } => prompt(&dir, &function, role)?,
        Command::Mcp { allow, sessions, backends, check } => {
            mcp::serve(&allow, sessions.as_deref(), backends, check.settings()?)?
        }
        Command::Doctor { solver } => return doctor(&solver.solver()?),
        Command::Completions { shell } => {
            let mut out = Vec::new();
            clap_complete::generate(shell, &mut Cli::command(), "firefly", &mut out);
            print(&String::from_utf8_lossy(&out));
        }
    }
    Ok(ExitCode::SUCCESS)
}

fn open(dir: &Path, write: bool) -> Result<Store, String> {
    Store::existing(dir, write).map_err(|e| e.to_string())
}

// ----- run -----

fn default_dir(file: &Path) -> PathBuf {
    let name = file.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_else(|| "sample".into());
    PathBuf::from(format!("{name}.firefly"))
}

fn agents(a: &Agents) -> Result<BTreeMap<&'static str, Agent>, String> {
    let time = seconds(a.agent_time, "--agent-time")?;
    let mut out = BTreeMap::new();
    for (role, own) in
        [(Role::Simplifier, &a.simplifier), (Role::Annotator, &a.annotator), (Role::Reviewer, &a.reviewer)]
    {
        if let Some(c) = own.as_ref().or(a.agent.as_ref()) {
            out.insert(role.name(), Agent::new(c, time, ANSWER).map_err(|e| format!("--{}: {e}", role.name()))?);
        }
    }
    Ok(out)
}

fn analyse(r: &Run) -> Result<ExitCode, String> {
    let loaded = r.input.load()?;
    let dir = r.out.clone().unwrap_or_else(|| default_dir(&r.input.file));
    let cancel = Arc::new(AtomicBool::new(false));
    let flag = cancel.clone();
    ctrlc::set_handler(move || {
        if flag.swap(true, Ordering::Relaxed) {
            // The second time they mean it. Nothing is lost: every finished step is stored.
            std::process::exit(130);
        }
        eprintln!("stopping; what is done is kept (once more to stop at once)");
    })
    .map_err(|e| format!("no handler for Ctrl-C: {e}"))?;
    let cores = std::thread::available_parallelism().map_or(2, |n| n.get());
    let plan = Plan {
        dir: dir.clone(),
        functions: r.function.clone(),
        limit: r.limit,
        // Each may have a solver running, and the machine is not only ours.
        jobs: r.jobs.map_or((cores / 2).clamp(1, 4), usize::from),
        settings: r.check.settings()?,
        rules: triage::rules(&r.rules)?,
        take_bounded: r.accept_bounded,
        holes: !r.strict,
        again: r.again,
        agents: agents(&r.agents)?,
        attempts: r.agents.attempts,
        calls: r.agents.calls,
        total: r.total_time.map(|t| seconds(t, "--total-time")).transpose()?,
        cancel,
    };
    let say = |s: &str| eprintln!("{s}");
    let ended = work::run(&loaded, &plan, &say)?;
    let store = open(&dir, true)?;
    let (rep, _) = report::write(&store)?;
    print(&summary(&rep, &dir));
    loaded.unchanged()?;
    Ok(match ended {
        Ended::Done => ExitCode::SUCCESS,
        Ended::Open => {
            eprintln!("firefly: not everything is done. The same command goes on from here");
            ExitCode::from(3)
        }
    })
}

fn summary(r: &Report, dir: &Path) -> String {
    let c = &r.counts;
    let mut o = format!("{}  sha256 {}\n\n", short(&r.sample.name, 100), r.sample.sha256);
    let _ = writeln!(o, "  {:>5}  {}", c.functions, if c.functions == 1 { "function" } else { "functions" });
    let simple = c.proven + c.bounded + c.tested;
    for (n, what) in [
        (c.proven, "simplified, proven to be the same"),
        (c.bounded, "simplified, checked up to a bound only"),
        (c.tested, "with a simpler form that was only tested, not taken"),
        (c.lifted.saturating_sub(simple), "shown as lifted"),
        (c.refused, "not lifted"),
        (c.refuted, "rewrites refuted"),
        (c.guesses, "names and remarks, all guesses"),
    ] {
        if n > 0 {
            let _ = writeln!(o, "  {n:>5}  {what}");
        }
    }
    let _ = writeln!(o, "\nreport: {}", dir.join("report.html").display());
    o
}

// ----- single steps -----

fn list(input: &Input, json: bool) -> Result<(), String> {
    let l = input.load()?;
    let all = firefly_lift::functions(&l.image);
    if json {
        return print_addresses(&all);
    }
    let mut o = String::new();
    for f in &all {
        let size = f.size.map_or(String::new(), |s| s.to_string());
        let stub = if f.stub { "import".into() } else { f.how.to_string() };
        let _ = writeln!(o, "{:#14x} {size:>7}  {stub:<7} {}", f.addr, short(&f.name, 200));
    }
    if all.is_empty() {
        eprintln!("firefly: no function was found");
    }
    l.image.notes.iter().for_each(|n| eprintln!("note: {}", short(n, 300)));
    print(&o);
    Ok(())
}

fn listing(input: &Input, function: &str, json: bool) -> Result<(), String> {
    let l = input.load()?;
    let f = sample::find(&l.image, function)?;
    let limits = Limits { holes: true, ..Limits::default() };
    let c = firefly_lift::cfg(&l.image, f.addr, &limits).map_err(|e| e.to_string())?;
    if json {
        return print_addresses(&c);
    }
    let mut o = format!("{} at {:#x}\n", short(&c.name, 200), c.addr);
    for b in &c.blocks {
        let _ = writeln!(o, "\n{:#x}:", b.addr);
        for i in &b.lines {
            let _ = writeln!(o, "  {:#x}  {:<24}  {}", i.addr, i.bytes, i.text);
        }
        let next: Vec<String> = b.next.iter().map(ToString::to_string).collect();
        let _ = writeln!(o, "  -> {}", if next.is_empty() { "end".into() } else { next.join(", ") });
    }
    c.holes.iter().for_each(|h| {
        let _ = writeln!(o, "\nnot modelled: {h}");
    });
    print(&o);
    Ok(())
}

fn compare(
    input: &Input,
    function: Option<&str>,
    tool: Option<ToolArg>,
    timeout: Duration,
    json: bool,
) -> Result<ExitCode, String> {
    let l = input.load()?;
    let tool = match tool {
        Some(ToolArg::Rizin) => Tool::Rizin,
        Some(ToolArg::Radare2) => Tool::Radare2,
        Some(ToolArg::Ghidra) => Tool::Ghidra,
        None => {
            let all = firefly_backends::available();
            let first = all.iter().find(|b| b.path.is_some());
            first
                .map(|b| b.tool)
                .ok_or("neither Rizin nor radare2 nor Ghidra is installed. `firefly doctor` says more")?
        }
    };
    let options = firefly_backends::Options { timeout, ..firefly_backends::Options::default() };
    let mut o = String::new();
    let same = if let Some(what) = function {
        let f = sample::find(&l.image, what)?;
        let ours = firefly_lift::cfg(&l.image, f.addr, &Limits { holes: true, ..Limits::default() })
            .map_err(|e| e.to_string())?;
        let theirs = firefly_backends::cfg(tool, &l.image, f.addr, &options)?;
        let all = firefly_backends::differences(&ours, &theirs);
        if json {
            print_addresses(&json!({"tool": tool, "function": f.addr, "graph": theirs, "differences": all}))?;
        }
        let blocks = |n: usize| count(n, "block");
        let _ = writeln!(o, "firefly: {}, {tool}: {}", blocks(ours.blocks.len()), blocks(theirs.blocks.len()));
        for d in &all {
            use firefly_backends::Kind;
            let (a, b) = (short(&d.ours, 200), short(&d.theirs, 200));
            let _ = match d.kind {
                Kind::OnlyOurs => writeln!(o, "{:#x}  only firefly has  {a}", d.addr),
                Kind::OnlyTheirs => writeln!(o, "{:#x}  only {tool} has  {b}", d.addr),
                Kind::Bytes => writeln!(o, "{:#x}  firefly: {a}, {tool}: {b}", d.addr),
                Kind::Next => writeln!(o, "{:#x}  goes on, firefly: {a}, {tool}: {b}", d.addr),
            };
        }
        all.is_empty()
    } else {
        let ours = firefly_lift::functions(&l.image);
        let theirs = firefly_backends::functions(tool, &l.image, &options)?;
        let (a, b) = firefly_backends::missing(&ours, &theirs);
        if json {
            print_addresses(&json!({"tool": tool, "functions": theirs, "only_firefly": a, "only_tool": b}))?;
        }
        let _ = writeln!(o, "firefly: {}, {tool}: {}", count(ours.len(), "function"), count(theirs.len(), "function"));
        for x in ours.iter().filter(|f| a.contains(&f.addr)) {
            let _ = writeln!(o, "{:#x}  only firefly has  {}", x.addr, short(&x.name, 200));
        }
        for x in theirs.iter().filter(|f| b.contains(&f.addr)) {
            let _ = writeln!(o, "{:#x}  only {tool} has  {}", x.addr, short(&x.name, 200));
        }
        a.is_empty() && b.is_empty()
    };
    if !json {
        if same {
            o += "no difference\n";
        }
        print(&o);
    }
    Ok(if same { ExitCode::SUCCESS } else { NO })
}

fn number(s: &str) -> Option<u128> {
    match s.strip_prefix("0x") {
        Some(h) => u128::from_str_radix(h, 16).ok(),
        None => s.parse().ok(),
    }
}

fn emulation(set: &[String], memory: &[String], returns: &[String], steps: usize) -> Result<emulate::Input, String> {
    let mut i = emulate::Input { steps, ..emulate::Input::default() };
    for s in set {
        let e = || format!("--set {s}: a register, `=` and a number are expected");
        let (r, v) = s.split_once('=').ok_or_else(e)?;
        i.registers.insert(r.to_ascii_lowercase(), number(v).ok_or_else(e)?);
    }
    for m in memory {
        let e = || format!("--memory {m}: an address, `=` and hexadecimal digits are expected");
        let (a, b) = m.split_once('=').ok_or_else(e)?;
        i.memory.push((firefly::text::address(a).ok_or_else(e)?, firefly_lift::from_hex(b).map_err(|_| e())?));
    }
    for r in returns {
        let v = number(r).and_then(|v| u64::try_from(v).ok());
        i.returns.push(v.ok_or_else(|| format!("--return {r}: not a number"))?);
    }
    Ok(i)
}

fn simplify(input: &Input, function: Option<&str>, form: Form, check: &Check) -> Result<ExitCode, String> {
    let (f, assumptions, l) = input.function(function, true)?;
    let mut s = check.settings()?;
    s.image = l.map(|l| l.image);
    let formatted = |original: &Function, now: &Function| match form {
        Form::C | Form::Tested => pseudo::pseudo_c(now, &work::callees(s.image.as_deref(), original, now)),
        Form::Ir => now.to_string(),
        Form::Original => original.to_string(),
        Form::Diff => firefly_store::diff(&original.to_string(), &now.to_string()),
    };
    let built = builtin(&f, &s).map_err(|e| e.to_string())?;
    let Some(b) = built else {
        eprintln!("nothing to simplify");
        print(&formatted(&f, &f));
        return Ok(ExitCode::SUCCESS);
    };
    let j = &b.judged;
    let patterns: String = b.patterns.iter().map(|p| format!(", {p}")).collect();
    eprintln!("{}{patterns}", j.word());
    let good = j.level == Some(Level::Proven);
    if !j.why().is_empty() {
        eprintln!("{}: {}", if good { "note" } else { "why" }, short(&j.why(), 600));
    }
    assumptions.iter().chain(&j.assumptions).for_each(|a| eprintln!("assumption: {}", short(a, 600)));
    if !good {
        eprintln!("this is not proven to be the same:");
    }
    print(&formatted(&f, &j.function));
    Ok(if good { ExitCode::SUCCESS } else { NO })
}

fn prove(a: &Path, b: &Path, out: Option<&Path>, json: bool, check: &Check) -> Result<ExitCode, String> {
    let (f, g) = (read_function(a)?, read_function(b)?);
    let j = gate::judge(&f, None, &g, &check.settings()?).map_err(|e| e.to_string())?;
    let good = j.level == Some(Level::Proven);
    if json {
        print_json(&json!({
            "result": j.word(), "why": j.why(), "assumptions": j.assumptions, "runs": j.runs, "ms": j.ms,
            "counterexample": j.refuted.as_deref(),
        }))?;
    } else {
        let mut o = format!("{}\n", j.word());
        if !good {
            let _ = writeln!(o, "{}", work::explain(&j));
        }
        j.assumptions.iter().for_each(|a| {
            let _ = writeln!(o, "assumption: {a}");
        });
        print(&o);
    }
    if let Some(dir) = out {
        if !good {
            return Err("there is no proof, so there is no certificate to write".into());
        }
        let (text, questions) = gate::pack(&j.certificates)?;
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        for (name, body) in questions.iter().map(|(n, t)| (n.as_str(), t)).chain([("certificate.json", &text)]) {
            firefly_store::write_atomic(&dir.join(name), body.as_bytes()).map_err(|e| e.to_string())?;
        }
    }
    Ok(if good { ExitCode::SUCCESS } else { NO })
}

// ----- an analysis -----

fn pick<'a>(r: &'a Report, what: &str) -> Result<&'a report::Item, String> {
    let of = |i: &'a report::Item| (firefly::text::address(&i.addr).unwrap_or(0), &*i.name);
    let format = r.triage.as_ref().map_or("", |t| &t.file.format);
    sample::named(&r.functions, of, format, what)?
        .ok_or_else(|| format!("no function `{}` in this analysis", short(what, 80)))
}

fn show(dir: &Path, function: Option<&str>, form: Form) -> Result<(), String> {
    let store = open(dir, false)?;
    let r = report::make(&store)?;
    let Some(what) = function else {
        let mut o = String::new();
        for i in &r.functions {
            let _ = writeln!(
                o,
                "{:>14}  {:<12} {:<40} {}",
                i.addr,
                report::level_word(i),
                short(&i.name, 40),
                report::change(i)
            );
        }
        print(&o);
        return Ok(());
    };
    let i = pick(&r, what)?;
    if let Some(e) = &i.reason {
        return Err(format!("{} was not lifted: {e}", i.name));
    }
    let row = firefly::text::address(&i.addr).map(|a| store.function(a)).transpose().map_err(|e| e.to_string())?;
    let original = row.flatten().and_then(|f| f.original).ok_or("the function is not lifted yet")?;
    let ir = i.ir.clone().unwrap_or_default();
    if form == Form::Tested {
        let open = i.open.as_ref().ok_or_else(|| {
            format!("{} has no form that was only tested: it is shown as it is, {}", i.name, report::level_word(i))
        })?;
        eprintln!("{}: {}", report::unproven(open), open.why);
        print(&open.pseudo_c);
        return Ok(());
    }
    let hint =
        if i.open.is_some() { ". This is the lifted function; --form tested shows the simpler form" } else { "" };
    eprintln!("{}: {}{hint}", report::level_word(i), report::change(i));
    print(&match form {
        Form::C => i.pseudo_c.clone().unwrap_or_default(),
        Form::Ir => ir,
        Form::Diff => firefly_store::diff(&original, &ir),
        Form::Original | Form::Tested => original,
    });
    Ok(())
}

fn status(dir: &Path) -> Result<(), String> {
    let s = open(dir, false)?;
    let mut o = summary(&report::make(&s)?, dir);
    for (stage, (left, done)) in s.progress().map_err(|e| e.to_string())? {
        let _ = writeln!(o, "{stage}: {done} done, {left} left");
    }
    print(&o);
    Ok(())
}

fn verify(dir: &Path, sample: Option<Loaded>, solver: &Solver) -> Result<ExitCode, String> {
    let e = |e: firefly_store::Error| e.to_string();
    solver.version().map_err(|e| e.to_string())?;
    let store = open(dir, false)?;
    let mut bad = 0;
    let mut wrong = |s: String| {
        bad += 1;
        print(&format!("WRONG    {s}"));
    };
    if let Err(x) = store.intact() {
        wrong(x.to_string());
    }
    let (files, other) = report::compare(&store)?;
    if other.is_empty() {
        print(&format!("ok       {} as the analysis gives them", count(files, "file")));
    }
    for f in &other {
        wrong(format!("{} is missing or was changed", short(f, 200)));
    }
    if !other.is_empty() {
        // Another version of the program writes other reports.
        print(&format!("         `firefly report {}` writes the files again", dir.display()));
    }
    if let Some(l) = &sample {
        if store.sample().map_err(e)?.is_none_or(|s| s.sha256 != l.about.sha256) {
            return Err(format!("{} is not the sample of this analysis", l.path.display()));
        }
        let other = work::compare(&store, l)?;
        if other.is_empty() {
            print("ok       what the analysis says about the sample");
        }
        other.into_iter().for_each(&mut wrong);
    }
    let (mut proofs, mut open) = (0, 0);
    for f in store.functions().map_err(e)? {
        let (Some(original), who) = (&f.original, format!("{:#x} {}", f.addr, short(&f.name, 80))) else { continue };
        let Some(r) = store.current(f.addr).map_err(e)? else { continue };
        if r.level != Level::Proven {
            print(&format!("{:<8} {who}: nothing to verify", r.level.word()));
            continue;
        }
        let text = store.certificate(r.id).map_err(e)?.unwrap_or_default();
        let questions = store.questions(r.id).map_err(e)?;
        let result = serde_json::from_str::<Vec<Certificate>>(&text)
            .map_err(|x| Doubt::Wrong(format!("the certificate cannot be read: {x}")))
            .and_then(|c| {
                let files = || {
                    let mut asked = gate::pack(&c)?.1;
                    asked.sort_unstable();
                    if asked == questions {
                        Ok(())
                    } else {
                        Err("its files have other questions than the proof".into())
                    }
                };
                match gate::verify(original, &r.text, &c, solver) {
                    Ok(granted) => granted.check(&r.assumptions, sample.as_ref().map(|l| &*l.image))?,
                    Err(Doubt::Open(x)) => return files().and(Err(Doubt::Open(x))),
                    Err(wrong) => return Err(wrong),
                }
                files()
            });
        match result {
            Ok(()) => {
                proofs += 1;
                print(&format!("ok       {who}"));
            }
            Err(Doubt::Wrong(x)) => wrong(format!("{who}: {}", short(&x, 400))),
            Err(Doubt::Open(x)) => {
                open += 1;
                print(&format!("OPEN     {who}: {}", short(&x, 400)));
            }
        }
    }
    let mut end = format!("\n{} verified, {bad} wrong", count(proofs, "proof"));
    if open > 0 {
        let _ =
            write!(end, ", {open} open. --solver-time gives the solver more than {} s", solver.timeout_ms as f64 / 1e3);
    }
    print(&end);
    Ok(if bad + open == 0 { ExitCode::SUCCESS } else { NO })
}

fn prompt(dir: &Path, function: &str, role: RoleArg) -> Result<(), String> {
    let r = report::make(&open(dir, false)?)?;
    let i = pick(&r, function)?;
    let (Some(ir), Some(code)) = (&i.ir, &i.pseudo_c) else { return Err(format!("{} was not lifted", i.name)) };
    let f = text::parse(ir).map_err(|e| e.to_string())?;
    let facts: Vec<String> = i.calls.iter().map(|c| format!("it calls {}", c.name)).collect();
    print(&match role {
        RoleArg::Simplifier => contract::simplifier(&f, &facts, None),
        RoleArg::Annotator => contract::annotator(code, &facts),
        RoleArg::Reviewer => {
            let notes = i.notes.iter().enumerate();
            contract::reviewer(code, &notes.map(|(n, x)| (n + 1, x.kind.clone(), x.text.clone())).collect::<Vec<_>>())
        }
    });
    Ok(())
}

fn doctor(solver: &Solver) -> Result<ExitCode, String> {
    let mut good = true;
    let mut line = |ok: bool, what: &str, text: &str| {
        good &= ok;
        print(&format!("{:<8} {what}: {text}", if ok { "ok" } else { "MISSING" }));
    };
    line(true, "firefly", env!("CARGO_PKG_VERSION"));
    match solver.version() {
        Ok(v) => {
            line(true, "solver", &v);
            // That it starts does not mean that it can count.
            let yes = solver.check("(set-logic QF_BV)\n(assert (= #x1 #x1))\n(check-sat)\n");
            let no = solver.check("(set-logic QF_BV)\n(assert (= #x1 #x2))\n(check-sat)\n");
            use firefly_prove::solver::Sat;
            let sane = matches!((&yes, &no), (Ok(Sat::Yes), Ok(Sat::No)));
            line(sane, "solver answers", if sane { "two questions, both right" } else { "wrong answers or none" });
        }
        Err(e) => line(false, "solver", &e.to_string()),
    }
    for b in firefly_backends::available() {
        let text = match (&b.version, &b.help) {
            (Some(v), _) => short(v, 200),
            (None, h) => short(h.as_deref().unwrap_or("not found"), 400),
        };
        // Nothing depends on them.
        let word = if b.path.is_some() { "ok" } else { "optional" };
        print(&format!("{word:<8} {}: {text}", b.tool));
    }
    if !firefly_triage::HAS_YARA {
        print(&format!("optional yara: {}", firefly_triage::YARA_HELP));
    }
    if std::io::stdout().is_terminal() {
        print("\nTry `firefly run FILE`.");
    }
    Ok(if good { ExitCode::SUCCESS } else { NO })
}
