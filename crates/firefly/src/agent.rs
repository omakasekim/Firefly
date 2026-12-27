//! Runs an agent: any command that reads a prompt and prints an answer.
//!
//! The prompt goes to its standard input, or into the place of `{prompt}` in its arguments, or into a file whose
//! path takes the place of `{file}`. No shell is involved. The agent works in an empty folder, has a limit on its
//! time and on its output, and is killed together with the processes it started.

use std::fmt;
use std::fs;
use std::io::{Read, Write};
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc;
use std::time::{Duration, Instant};

/// Linux takes no single argument above 128 KiB, whatever `ulimit` says.
const ARGUMENT: usize = 120 << 10;
/// What is kept of the messages of an agent that failed.
const MESSAGES: usize = 16 << 10;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Agent {
    /// As the user wrote it.
    pub command: String,
    program: String,
    args: Vec<String>,
    pub timeout: Duration,
    /// Bytes of an answer.
    pub output: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Trouble {
    /// It cannot be used at all: further calls are pointless.
    Unusable(String),
    /// This call failed.
    Failed(String),
    Cancelled,
}

impl fmt::Display for Trouble {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Trouble::Unusable(s) | Trouble::Failed(s) => f.write_str(s),
            Trouble::Cancelled => f.write_str("cancelled"),
        }
    }
}

/// Splits a command into words, with the quotes of a shell but without anything else of one.
fn words(text: &str) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut word: Option<String> = None;
    let mut quote = None;
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match (quote, c) {
            (Some(q), c) if c == q => quote = None,
            (Some('\''), c) => word.get_or_insert_default().push(c),
            (None, '\'' | '"') => {
                quote = Some(c);
                word.get_or_insert_default();
            }
            (_, '\\') => {
                let next = chars.next().ok_or("a `\\` at the end of the command")?;
                word.get_or_insert_default().push(next);
            }
            (None, c) if c.is_whitespace() => out.extend(word.take()),
            (_, c) => word.get_or_insert_default().push(c),
        }
    }
    if quote.is_some() {
        return Err("a quote in the command is not closed".into());
    }
    out.extend(word);
    Ok(out)
}

impl Agent {
    pub fn new(command: &str, timeout: Duration, output: usize) -> Result<Agent, String> {
        let mut w = words(command)?.into_iter();
        let program = w.next().filter(|p| !p.is_empty()).ok_or("the agent command is empty")?;
        Ok(Agent { command: command.into(), program, args: w.collect(), timeout, output })
    }

    /// Gives the prompt to the agent and waits for its answer.
    pub fn ask(&self, prompt: &str, cancel: &AtomicBool) -> Result<String, Trouble> {
        let failed = |e: std::io::Error| Trouble::Failed(format!("no folder for the agent: {e}"));
        let home = tempfile::Builder::new().prefix("firefly-agent-").tempdir().map_err(failed)?;
        let by_argument = self.args.iter().any(|a| a.contains("{prompt}"));
        let by_file = self.args.iter().any(|a| a.contains("{file}"));
        if by_argument && prompt.len() > ARGUMENT {
            return Err(Trouble::Failed(format!(
                "the prompt has {} bytes, and an argument can have {ARGUMENT}. Use `{{file}}` in the command, or \
                 neither to get the prompt on standard input",
                prompt.len()
            )));
        }
        let file = home.path().join("prompt.txt");
        if by_file {
            fs::write(&file, prompt).map_err(failed)?;
        }
        let args = self.args.iter().map(|a| {
            // The prompt is put in last, so that nothing in it is replaced.
            let a = a.replace("{file}", &file.to_string_lossy());
            a.replace("{prompt}", prompt)
        });
        let mut command = Command::new(&self.program);
        command.args(args).current_dir(home.path()).stdout(Stdio::piped()).stderr(Stdio::piped());
        command.stdin(if by_argument || by_file { Stdio::null() } else { Stdio::piped() });
        #[cfg(unix)]
        std::os::unix::process::CommandExt::process_group(&mut command, 0);
        let child = command
            .spawn()
            .map_err(|e| Trouble::Unusable(format!("the agent `{}` cannot be started: {e}", self.program)))?;
        let mut running = Running(child, false);
        if let Some(mut i) = running.0.stdin.take() {
            let text = prompt.to_owned();
            // An agent need not read all of it, or any. The thread ends when the pipe closes.
            std::thread::spawn(move || {
                let _ = i.write_all(text.as_bytes());
            });
        }
        let full = Arc::new(AtomicBool::new(false));
        let answer = collect(running.0.stdout.take(), self.output, Some(full.clone()));
        let messages = collect(running.0.stderr.take(), MESSAGES, None);
        let start = Instant::now();
        let status = loop {
            if cancel.load(Ordering::Relaxed) {
                return Err(Trouble::Cancelled);
            }
            if full.load(Ordering::Relaxed) {
                return Err(Trouble::Failed(format!("the answer has more than {} bytes", self.output)));
            }
            if start.elapsed() > self.timeout {
                return Err(Trouble::Failed(format!("no answer within {} s", self.timeout.as_secs_f32())));
            }
            if let Some(s) = running.ended() {
                break s;
            }
            std::thread::sleep(Duration::from_millis(15));
        };
        // What it left running holds the pipes open; it had its time.
        let patience = Duration::from_millis(300);
        let early = answer.recv_timeout(patience);
        running.stop();
        let text = early.or_else(|_| answer.recv_timeout(patience)).unwrap_or_default();
        if full.load(Ordering::Relaxed) {
            return Err(Trouble::Failed(format!("the answer has more than {} bytes", self.output)));
        }
        if let Some(why) = status {
            let said = messages.recv_timeout(patience).unwrap_or_default();
            let said = clean(&String::from_utf8_lossy(&said));
            let last: Vec<&str> = said.lines().filter(|l| !l.trim().is_empty()).collect();
            let last = last[last.len().saturating_sub(3)..].join(" / ");
            return Err(Trouble::Failed(format!("the agent {why}: {}", crate::text::short(&last, 400))));
        }
        let text = clean(&String::from_utf8_lossy(&text));
        if text.trim().is_empty() { Err(Trouble::Failed("the answer is empty".into())) } else { Ok(text) }
    }
}

/// Reads up to a limit. A reader with a flag raises it when there is more; one without reads on and forgets.
fn collect(
    from: Option<impl Read + Send + 'static>,
    limit: usize,
    full: Option<Arc<AtomicBool>>,
) -> mpsc::Receiver<Vec<u8>> {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let mut out = Vec::new();
        let mut buf = [0; 8192];
        if let Some(mut from) = from {
            while let Ok(n) = from.read(&mut buf) {
                if n == 0 {
                    break;
                }
                out.extend_from_slice(&buf[..n]);
                if out.len() > limit {
                    match &full {
                        Some(f) => {
                            f.store(true, Ordering::Relaxed);
                            return;
                        }
                        None => drop(out.drain(..out.len() - limit)),
                    }
                }
            }
        }
        // Nobody listens any more after a timeout.
        let _ = tx.send(out);
    });
    rx
}

/// Takes out the escape sequences with which programs colour their output, and other control characters.
fn clean(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\u{1b}' if chars.peek() == Some(&'[') => {
                chars.next();
                while chars.next().is_some_and(|c| !('@'..='~').contains(&c)) {}
            }
            '\n' | '\t' => out.push(c),
            c if c.is_control() => {}
            c => out.push(c),
        }
    }
    out
}

/// A process that is killed with its group when this goes away.
struct Running(Child, bool);

impl Running {
    /// `Some(None)`: it ended well. `Some(Some(why))`: it did not.
    #[cfg(unix)]
    fn ended(&mut self) -> Option<Option<String>> {
        use rustix::process::{Pid, WaitId, WaitIdOptions, waitid};
        let pid = Pid::from_raw(i32::try_from(self.0.id()).ok()?)?;
        // It is left as it is, so that its number, which is that of the group, is not given to somebody else.
        let options = WaitIdOptions::EXITED | WaitIdOptions::NOWAIT | WaitIdOptions::NOHANG;
        let status = waitid(WaitId::Pid(pid), options).ok()??;
        Some(match (status.exit_status(), status.terminating_signal()) {
            (Some(0), _) => None,
            (Some(n), _) => Some(format!("ended with code {n}")),
            (_, Some(s)) => Some(format!("was ended by signal {s}")),
            _ => Some("ended in an unknown way".into()),
        })
    }

    #[cfg(not(unix))]
    fn ended(&mut self) -> Option<Option<String>> {
        let s = self.0.try_wait().ok()??;
        Some(if s.success() { None } else { Some(format!("ended: {s}")) })
    }

    fn stop(&mut self) {
        if self.1 {
            return;
        }
        self.1 = true;
        #[cfg(unix)]
        if let Some(pid) = i32::try_from(self.0.id()).ok().and_then(rustix::process::Pid::from_raw) {
            // An error means that nobody is left.
            let _ = rustix::process::kill_process_group(pid, rustix::process::Signal::KILL);
        }
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        self.stop();
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    fn ask(command: &str, prompt: &str, ms: u64) -> Result<String, Trouble> {
        let a = Agent::new(command, Duration::from_millis(ms), 1000).unwrap();
        a.ask(prompt, &AtomicBool::new(false))
    }

    fn why(r: Result<String, Trouble>) -> String {
        r.unwrap_err().to_string()
    }

    #[test]
    fn words_of_a_command() {
        assert_eq!(words(r#"a 'b c' "d \" e" f\ g '' "#).unwrap(), ["a", "b c", "d \" e", "f g", ""]);
        assert!(words("a 'b").is_err() && words("a \\").is_err());
        assert!(Agent::new("  ", Duration::from_secs(1), 1).is_err());
    }

    #[test]
    fn three_ways_to_give_the_prompt() {
        assert_eq!(ask("cat", "hello {file}", 5000).unwrap(), "hello {file}");
        assert_eq!(ask("echo -n '{prompt}'", "$(id) {file} 'x'", 5000).unwrap(), "$(id) {file} 'x'");
        assert_eq!(ask("cat {file}", "hello", 5000).unwrap(), "hello");
        assert!(why(ask("echo {prompt}", &"x".repeat(200_000), 5000)).contains("Use `{file}`"));
        // Twice the size of a pipe, and it does not read it.
        assert_eq!(ask("echo ok", &"x".repeat(200_000), 5000).unwrap(), "ok\n");
    }

    #[test]
    fn what_goes_wrong() {
        assert!(matches!(ask("/nonexistent/agent", "", 5000), Err(Trouble::Unusable(_))));
        assert!(why(ask("sleep 30", "", 200)).contains("no answer within 0.2 s"));
        assert!(why(ask("yes", "", 5000)).contains("more than 1000 bytes"));
        assert_eq!(why(ask("true", "", 5000)), "the answer is empty");
        let e = why(ask("sh -c 'echo no credit >&2; exit 3'", "", 5000));
        assert_eq!(e, "the agent ended with code 3: no credit");
        let a = Agent::new("sleep 30", Duration::from_secs(30), 10).unwrap();
        assert_eq!(a.ask("", &AtomicBool::new(true)), Err(Trouble::Cancelled));
    }

    #[test]
    fn colours_are_taken_out() {
        assert_eq!(ask(r"printf '\033[31mred\033[0m\r\a.'", "", 5000).unwrap(), "red.");
    }

    /// An agent that ends but leaves a child behind that holds its output, and one that is killed with a child.
    #[test]
    fn children_go_with_it() {
        let dir = tempfile::tempdir().unwrap();
        let alive = |f: &str| {
            let pid = fs::read_to_string(dir.path().join(f)).unwrap();
            Command::new("kill").args(["-0", pid.trim()]).stderr(Stdio::null()).status().unwrap().success()
        };
        let d = dir.path().display();
        let start = Instant::now();
        assert_eq!(ask(&format!("sh -c 'sleep 60 & echo $! > {d}/a; echo done'"), "", 20_000).unwrap(), "done\n");
        assert!(start.elapsed() < Duration::from_secs(10));
        assert!(why(ask(&format!("sh -c 'sleep 60 & echo $! > {d}/b; wait'"), "", 500)).contains("no answer"));
        std::thread::sleep(Duration::from_millis(200));
        assert!(!alive("a") && !alive("b"));
    }
}
