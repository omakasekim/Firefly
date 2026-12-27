//! Asks an SMT solver, one process for one question. The solver reads SMT-LIB 2 from its standard input.

use std::collections::HashMap;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf, is_separator};
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};

use crate::Error;

/// More output than this is cut off. A model of a large question has some hundred kilobytes.
const OUTPUT: u64 = 32 << 20;

/// How a solver is started. `{ms}`, `{s}` and `{mb}` in the arguments are replaced by the limits.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub struct Solver {
    /// See [`which`].
    pub program: String,
    pub args: Vec<String>,
    /// For one question.
    pub timeout_ms: u64,
    pub memory_mb: u64,
}

impl Default for Solver {
    fn default() -> Solver {
        Solver::z3("z3")
    }
}

impl Solver {
    pub fn z3(program: &str) -> Solver {
        let args = ["-in", "-smt2", "-t:{ms}", "-T:{s}", "-memory:{mb}"];
        Solver { program: program.into(), args: args.map(Into::into).into(), timeout_ms: 5000, memory_mb: 2000 }
    }

    pub fn cvc5(program: &str) -> Solver {
        let args = ["--lang=smt2", "--produce-models", "--tlimit={ms}"];
        Solver { args: args.map(Into::into).into(), ..Solver::z3(program) }
    }

    pub fn bitwuzla(program: &str) -> Solver {
        let args = ["--produce-models", "--time-limit", "{ms}", "--memory-limit", "{mb}"];
        Solver { args: args.map(Into::into).into(), ..Solver::z3(program) }
    }

    /// With the arguments that a program of this name takes: cvc5, Bitwuzla or else z3.
    pub fn named(program: &str) -> Solver {
        let name = std::path::Path::new(program).file_name().unwrap_or_default().to_string_lossy().to_lowercase();
        if name.contains("cvc5") {
            Solver::cvc5(program)
        } else if name.contains("bitwuzla") {
            Solver::bitwuzla(program)
        } else {
            Solver::z3(program)
        }
    }

    /// What the solver says about itself.
    pub fn version(&self) -> Result<String, Error> {
        let out = self.run(&["--version".into()], "", Duration::from_secs(10))?;
        match out.lines().next() {
            Some(l) if !l.trim().is_empty() => Ok(l.trim().chars().take(200).collect()),
            _ => Err(Error::Solver(format!("{} --version prints nothing", self.program))),
        }
    }

    fn run(&self, args: &[String], input: &str, limit: Duration) -> Result<String, Error> {
        let start = |program: PathBuf| {
            let mut c = Command::new(program);
            c.args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn()
        };
        // 2 is the number for a file that is not there, on Unix as on Windows.
        let missing = || io::Error::from_raw_os_error(2);
        let mut child = which(&self.program).ok_or_else(missing).and_then(start).map_err(|e| {
            Error::Solver(format!(
                "{} cannot be started: {e}. Firefly needs z3 (brew install z3, apt install z3, or \
                 https://github.com/Z3Prover/z3/releases)",
                self.program
            ))
        })?;
        let (stdin, stdout) = (child.stdin.take(), child.stdout.take());
        let text = input.to_owned();
        // A solver that stops reading must not block us, so it is fed from a thread of its own. The thread ends
        // when the solver does.
        std::thread::spawn(move || {
            if let Some(mut i) = stdin {
                // A solver that ended early closed the pipe. Its answer says why.
                let _ = i.write_all(text.as_bytes());
            }
        });
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            let read = stdout.map(|o| o.take(OUTPUT).read_to_end(&mut buf));
            // Nobody listens any more after a timeout.
            let _ = tx.send(read.map(|r| r.map(|_| buf)));
        });
        let got = rx.recv_timeout(limit);
        // It has closed its output, or it is out of time: in both cases nothing more is expected of it.
        let _ = child.kill();
        let _ = child.wait();
        match got {
            Ok(Some(Ok(buf))) => Ok(String::from_utf8_lossy(&buf).into_owned()),
            Ok(Some(Err(e))) => Err(Error::Solver(format!("the output of {} cannot be read: {e}", self.program))),
            Ok(None) | Err(_) => Ok("timeout".into()),
        }
    }

    /// Runs a whole SMT-LIB text and returns what the solver prints.
    pub fn ask(&self, text: &str) -> Result<String, Error> {
        let secs = self.timeout_ms.div_ceil(1000) + 1;
        let args: Vec<String> = self
            .args
            .iter()
            .map(|a| {
                a.replace("{ms}", &self.timeout_ms.to_string())
                    .replace("{s}", &secs.to_string())
                    .replace("{mb}", &self.memory_mb.to_string())
            })
            .collect();
        self.run(&args, text, Duration::from_millis(self.timeout_ms) + Duration::from_millis(1500))
    }

    /// Whether the assertions of the text can be true together. The text ends with `(check-sat)`.
    pub fn check(&self, text: &str) -> Result<Sat, Error> {
        answer(&self.ask(text)?).map(|a| a.0)
    }

    /// The answers to a text with more than one `(check-sat)`, as far as there are any. Good for guesses, not for proofs.
    pub fn hints(&self, text: &str) -> Result<Vec<Sat>, Error> {
        let word = |l: &str| match l.trim() {
            "sat" => Some(Sat::Yes),
            "unsat" => Some(Sat::No),
            "unknown" => Some(Sat::Unknown),
            _ => None,
        };
        Ok(self.ask(text)?.lines().map_while(word).collect())
    }

    /// Like [`Solver::check`], and if the answer is yes, the values of these terms.
    pub fn model(&self, text: &str, terms: &[String]) -> Result<(Sat, HashMap<String, u128>), Error> {
        let mut text = text.to_owned();
        // In pieces: some solvers are slow with a long list, and one term that fails takes only its piece along.
        for t in terms.chunks(64) {
            text.push_str(&format!("(get-value ({}))\n", t.join(" ")));
        }
        let out = self.ask(&text)?;
        let (sat, rest) = answer(&out)?;
        let values = if sat == Sat::Yes { values(rest, terms) } else { HashMap::new() };
        Ok((sat, values))
    }
}

/// Finds a program in the folders of `PATH`, but only in absolute ones. An empty or a relative entry, which a colon too many is
/// enough for, leads to the current folder. The samples are there, and one of them may be called `z3`. A name with a folder
/// in it is what the user said, and stays as it is.
pub fn which(program: &str) -> Option<PathBuf> {
    if program.contains(is_separator) {
        return Some(program.into());
    }
    let mut name = PathBuf::from(program);
    if name.extension().is_none() {
        name.set_extension(std::env::consts::EXE_EXTENSION);
    }
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path).map(|folder| folder.join(&name)).find(|p| p.is_absolute() && can_start(p))
}

fn can_start(p: &Path) -> bool {
    p.metadata().is_ok_and(|m| {
        #[cfg(unix)]
        let marked = std::os::unix::fs::PermissionsExt::mode(&m.permissions()) & 0o111 != 0;
        #[cfg(not(unix))]
        let marked = true;
        m.is_file() && marked
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sat {
    Yes,
    No,
    /// Out of time or memory, or the solver gave up.
    Unknown,
}

/// The first line decides, and only if it is exactly one of the three words. An error message is an error and
/// never an answer: a solver that did not understand an assertion must not be believed about the rest.
fn answer(out: &str) -> Result<(Sat, &str), Error> {
    let (first, rest) = out.split_once('\n').unwrap_or((out, ""));
    match first.trim() {
        "sat" => Ok((Sat::Yes, rest)),
        "unsat" => Ok((Sat::No, rest)),
        "unknown" | "timeout" | "" => Ok((Sat::Unknown, rest)),
        l if l.contains("out of memory") || l.contains("memout") || l.contains("interrupted") => {
            Ok((Sat::Unknown, rest))
        }
        l => Err(Error::Solver(format!("unexpected answer: {}", l.chars().take(300).collect::<String>()))),
    }
}

/// Reads `((term value) ...)`, any number of times, in the order in which the terms were asked for.
fn values(text: &str, terms: &[String]) -> HashMap<String, u128> {
    let mut out = HashMap::new();
    let mut toks = Vec::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if c == '(' || c == ')' {
            toks.push(&rest[..1]);
            rest = &rest[1..];
        } else if c.is_whitespace() {
            rest = &rest[c.len_utf8()..];
        } else {
            let end = if c == '|' {
                rest[1..].find('|').map_or(rest.len(), |i| i + 2)
            } else {
                rest.find(|c: char| c.is_whitespace() || c == '(' || c == ')').unwrap_or(rest.len())
            };
            toks.push(&rest[..end]);
            rest = &rest[end..];
        }
    }
    // One entry of depth 2 after the other. The value is what stands last in it.
    let (mut depth, mut start) = (0usize, 0);
    let mut entries: HashMap<String, u128> = HashMap::new();
    for (i, t) in toks.iter().enumerate() {
        match *t {
            "(" => {
                depth += 1;
                if depth == 2 {
                    start = i + 1;
                }
            }
            ")" => {
                if depth == 2
                    && let Some((key, v)) = entry(&toks[start..i])
                {
                    entries.insert(key, v);
                }
                depth = depth.saturating_sub(1);
            }
            _ => {}
        }
    }
    for t in terms {
        let key: String = t.split_whitespace().collect::<Vec<_>>().join(" ").replace("( ", "(").replace(" )", ")");
        if let Some(v) = entries.get(&key) {
            out.insert(t.clone(), *v);
        }
    }
    out
}

fn entry(toks: &[&str]) -> Option<(String, u128)> {
    let bits = |s: &str| match s.split_at_checked(2)? {
        ("#x", h) => u128::from_str_radix(h, 16).ok(),
        ("#b", b) => u128::from_str_radix(b, 2).ok(),
        _ => None,
    };
    let (key, v) = match toks {
        [key @ .., "(", "_", n, _, ")"] => (key, n.strip_prefix("bv")?.parse().ok()?),
        [key @ .., v] => (key, bits(v)?),
        [] => return None,
    };
    let mut k = String::new();
    for t in key {
        if !k.is_empty() && !k.ends_with('(') && *t != ")" {
            k.push(' ');
        }
        k.push_str(t);
    }
    Some((k, v))
}

/// A clock for the whole work on one pair of functions.
#[derive(Clone, Copy, Debug)]
pub struct Clock {
    end: Instant,
}

impl Clock {
    pub fn new(ms: u64) -> Clock {
        let now = Instant::now();
        // A number of milliseconds beyond what the clock can hold means a day.
        Clock { end: now.checked_add(Duration::from_millis(ms)).unwrap_or(now + Duration::from_secs(86400)) }
    }

    pub fn left(&self) -> Duration {
        self.end.saturating_duration_since(Instant::now())
    }

    pub fn over(&self) -> bool {
        self.left().is_zero()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arguments_by_name() {
        for (program, first) in [("z3", "-in"), ("/opt/cvc5-1.5/bin/z3", "-in"), ("/x/cvc5", "--lang=smt2")] {
            assert_eq!(Solver::named(program).args[0], first, "{program}");
            assert_eq!(Solver::named(program).program, program);
        }
        assert_eq!(Solver::named("Bitwuzla.exe"), Solver::bitwuzla("Bitwuzla.exe"));
    }

    #[test]
    fn values_are_read() {
        let text = "((n5 #x0a)\n (|a b!1| #b101))\n((n7 (_ bv12 64)) ((select |m!0| n3) #xff))";
        let terms = ["n5", "|a b!1|", "n7", "(select |m!0| n3)", "n9"].map(String::from);
        let v = values(text, &terms);
        assert_eq!(v["n5"], 10);
        assert_eq!(v["|a b!1|"], 5);
        assert_eq!(v["n7"], 12);
        assert_eq!(v["(select |m!0| n3)"], 255);
        assert!(!v.contains_key("n9"));
    }

    #[test]
    fn only_a_clear_answer_counts() {
        assert_eq!(answer("unsat\n").unwrap().0, Sat::No);
        assert_eq!(answer("timeout").unwrap().0, Sat::Unknown);
        assert_eq!(answer("").unwrap().0, Sat::Unknown);
        assert!(answer("(error \"line 1\")\nunsat\n").is_err());
        assert!(answer("unsatisfied\n").is_err());
    }

    #[test]
    fn a_solver_that_hangs_floods_or_is_missing() {
        let sh = |script: &str| Solver {
            program: "/bin/sh".into(),
            args: vec!["-c".into(), script.into()],
            timeout_ms: 200,
            memory_mb: 64,
        };
        let t = Instant::now();
        assert_eq!(sh("sleep 60; echo unsat").check("").unwrap(), Sat::Unknown);
        assert!(t.elapsed() < Duration::from_secs(10));
        assert!(sh("yes flood").check("").is_err() || t.elapsed() < Duration::from_secs(20));
        assert!(sh("echo '(error 1)'; echo unsat").check("").is_err());
        let e = Solver::z3("/no/such/z3").check("(check-sat)").unwrap_err().to_string();
        assert!(e.contains("needs z3"), "{e}");
    }
}
