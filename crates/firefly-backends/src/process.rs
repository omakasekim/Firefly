//! Starts a tool and holds it to its limits.

use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use crate::Options;

/// A new folder that only the user can read. It goes away with its value.
pub(crate) struct Folder(PathBuf);

impl Folder {
    pub fn new() -> Result<Folder, String> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let base = std::env::temp_dir();
        let start = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
        for _ in 0..100 {
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!("firefly-{}-{start:x}-{n}", std::process::id()));
            #[cfg(not(unix))]
            let b = fs::DirBuilder::new();
            #[cfg(unix)]
            let b = {
                let mut b = fs::DirBuilder::new();
                std::os::unix::fs::DirBuilderExt::mode(&mut b, 0o700);
                b
            };
            // Fails if the name is taken, also by a link of someone else.
            match b.create(&path) {
                Ok(()) => return Ok(Folder(path)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(format!("no temporary folder: {e}")),
            }
        }
        Err("no temporary folder: every name is taken".into())
    }

    pub fn path(&self) -> &Path {
        &self.0
    }

    pub fn write(&self, name: &str, data: &[u8]) -> Result<PathBuf, String> {
        let path = self.0.join(name);
        fs::write(&path, data).map_err(|e| format!("{name} could not be written: {e}"))?;
        Ok(path)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Finds a program in the folders of `PATH`. Relative ones are left out: the current folder may have a sample in it.
pub(crate) fn which(name: &str) -> Option<PathBuf> {
    let path = std::env::var_os("PATH")?;
    let file = |d: PathBuf| {
        let p = d.join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
        (d.is_absolute() && p.is_file()).then_some(p)
    };
    std::env::split_paths(&path).find_map(file)
}

pub(crate) struct Output {
    pub stdout: Vec<u8>,
    pub stderr: String,
    pub ok: bool,
}

/// Ends the tool and everything it started, however this function is left.
struct Guard {
    child: Child,
    /// Its number may belong to someone else by now.
    reaped: bool,
}

impl Guard {
    fn kill(&mut self) {
        if self.reaped {
            return;
        }
        #[cfg(unix)]
        if let Some(pid) = i32::try_from(self.child.id()).ok().and_then(rustix::process::Pid::from_raw) {
            let _ = rustix::process::kill_process_group(pid, rustix::process::Signal::KILL);
        }
        let _ = self.child.kill();
    }

    /// Whether it has ended by itself. It stays a zombie, so that its number belongs to nobody else until its group
    /// was ended.
    fn ended(&mut self) -> Result<bool, String> {
        #[cfg(unix)]
        {
            use rustix::process::{WaitId, WaitIdOptions, waitid};
            let pid = i32::try_from(self.child.id()).ok().and_then(rustix::process::Pid::from_raw);
            let pid = pid.ok_or("a process without a number")?;
            let how = WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT;
            match waitid(WaitId::Pid(pid), how) {
                Ok(s) => Ok(s.is_some()),
                Err(rustix::io::Errno::INTR) => Ok(false),
                Err(e) => Err(format!("it cannot be waited for: {e}")),
            }
        }
        #[cfg(not(unix))]
        self.child.try_wait().map(|s| s.is_some()).map_err(|e| format!("it cannot be waited for: {e}"))
    }

    fn reap(&mut self) -> std::io::Result<std::process::ExitStatus> {
        let s = self.child.wait();
        self.reaped = true;
        s
    }
}

impl Drop for Guard {
    fn drop(&mut self) {
        self.kill();
        let _ = self.child.wait();
    }
}

/// Reads until the end or until it is too much.
fn drain(mut r: impl Read + Send + 'static, max: usize, full: Arc<AtomicBool>) -> JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut out = Vec::new();
        let mut buf = vec![0; 1 << 16];
        loop {
            match r.read(&mut buf) {
                Ok(0) => break,
                Ok(n) if out.len() + n > max => {
                    full.store(true, Ordering::Relaxed);
                    break;
                }
                Ok(n) => out.extend_from_slice(&buf[..n]),
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                Err(_) => break,
            }
        }
        out
    })
}

pub(crate) fn run(mut c: Command, o: &Options) -> Result<Output, String> {
    let name = Path::new(c.get_program()).file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    c.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(&mut c, 0);
    let start = Instant::now();
    let child = c.spawn().map_err(|e| format!("{name} does not start: {e}"))?;
    let mut child = Guard { child, reaped: false };
    #[cfg(target_os = "linux")]
    if let Some(pid) = i32::try_from(child.child.id()).ok().and_then(rustix::process::Pid::from_raw) {
        let limit = rustix::process::Rlimit { current: Some(o.memory), maximum: Some(o.memory) };
        // Java reserves far more address space than it uses; its own limit is given to it.
        if !name.contains("analyzeHeadless") {
            let _ = rustix::process::prlimit(Some(pid), rustix::process::Resource::As, limit);
        }
    }
    let full = Arc::new(AtomicBool::new(false));
    let (Some(out), Some(err)) = (child.child.stdout.take(), child.child.stderr.take()) else {
        return Err(format!("{name} has no output"));
    };
    let out = drain(out, o.output, full.clone());
    let err = drain(err, 1 << 20, full.clone());
    let mut pause = Duration::from_millis(2);
    let stop = loop {
        if child.ended()? {
            break None;
        }
        if start.elapsed() >= o.timeout {
            break Some(format!("{name} was ended after {} seconds", o.timeout.as_secs_f32()));
        }
        if full.load(Ordering::Relaxed) {
            break Some(format!("{name} was ended: it wrote too much"));
        }
        if o.cancel.as_ref().is_some_and(|c| c.load(Ordering::Relaxed)) {
            break Some(format!("{name} was ended: cancelled"));
        }
        std::thread::sleep(pause);
        pause = (pause * 2).min(Duration::from_millis(50));
    };
    // Also what it left behind, which would keep the pipes open.
    child.kill();
    let status = child.reap().map_err(|e| format!("{name}: {e}"))?;
    if let Some(why) = stop {
        return Err(why);
    }
    let read = |h: JoinHandle<Vec<u8>>| h.join().map_err(|_| format!("{name}: its output could not be read"));
    let (stdout, stderr) = (read(out)?, read(err)?);
    if full.load(Ordering::Relaxed) {
        return Err(format!("{name} was ended: it wrote too much"));
    }
    Ok(Output { stdout, stderr: String::from_utf8_lossy(&stderr).into_owned(), ok: status.success() })
}

/// The last lines of what a tool said, for messages.
pub(crate) fn tail(s: &str) -> String {
    let lines: Vec<&str> = s.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
    lines[lines.len().saturating_sub(3)..].join("; ").chars().take(500).collect()
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    fn sh(script: &str, o: &Options) -> Result<Output, String> {
        let mut c = Command::new("/bin/sh");
        c.args(["-c", script]);
        run(c, o)
    }

    fn short() -> Options {
        Options { timeout: Duration::from_millis(700), output: 10_000, ..Options::default() }
    }

    fn alive(pid: &str) -> bool {
        Command::new("/bin/kill").args(["-0", pid]).stderr(Stdio::null()).status().unwrap().success()
    }

    #[test]
    fn output_and_status() {
        let o = sh("echo a; echo b >&2; cat; exit 3", &short()).unwrap();
        assert_eq!((o.stdout.as_slice(), o.stderr.as_str(), o.ok), (&b"a\n"[..], "b\n", false));
        assert!(run(Command::new("/nowhere/tool"), &short()).err().unwrap().contains("does not start"));
    }

    #[test]
    fn limits() {
        let start = Instant::now();
        assert!(sh("sleep 30", &short()).err().unwrap().contains("after 0.7 seconds"));
        assert!(sh("yes", &short()).err().unwrap().contains("too much"));
        let cancel = Options { cancel: Some(Arc::new(AtomicBool::new(true))), ..short() };
        assert!(sh("sleep 30", &cancel).err().unwrap().contains("cancelled"));
        assert!(start.elapsed() < Duration::from_secs(10));
    }

    /// What the tool started ends too, whether the tool ends in time or not.
    #[test]
    fn children_end() {
        for (script, ends) in [("sleep 31 & echo $! > pid; wait", false), ("sleep 32 & echo $! > pid", true)] {
            let dir = Folder::new().unwrap();
            let mut c = Command::new("/bin/sh");
            c.args(["-c", script]).current_dir(dir.path());
            assert_eq!(run(c, &short()).is_ok(), ends);
            let pid = fs::read_to_string(dir.path().join("pid")).unwrap();
            // It takes a moment until it is gone from the table.
            let gone = (0..100).any(|_| {
                std::thread::sleep(Duration::from_millis(20));
                !alive(pid.trim())
            });
            assert!(gone, "{script}");
        }
    }

    #[test]
    fn folders_go_away() {
        let d = Folder::new().unwrap();
        let p = d.path().to_path_buf();
        d.write("a", b"x").unwrap();
        let mode = std::os::unix::fs::PermissionsExt::mode(&fs::metadata(&p).unwrap().permissions());
        assert_eq!(mode & 0o777, 0o700);
        drop(d);
        assert!(!p.exists());
    }
}
