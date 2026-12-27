//! Which program is started as the solver. People run Firefly in the folder where their samples are, and a sample called
//! `z3` must not be started, whatever `PATH` looks like.
#![cfg(unix)]

use std::fs::{self, Permissions};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;

use firefly_prove::Solver;

const PROGRAM: &str = "FIREFLY_TEST_PROGRAM";

/// Alone this does nothing. [`answer`] starts it in another folder and with another `PATH`.
#[test]
fn child() {
    let Ok(program) = std::env::var(PROGRAM) else { return };
    match Solver::z3(&program).version() {
        Ok(v) => println!("it says {v}"),
        Err(e) => println!("it fails: {e}"),
    }
}

/// A folder with a harmless script in it, which leaves a mark when it is started.
fn folder(name: &str, script: &str, mode: u32) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("started").join(name);
    fs::create_dir_all(dir.join("below")).unwrap();
    let path = dir.join(script);
    fs::write(&path, format!("#!/bin/sh\n: > '{}'\necho a sample\n", dir.join("mark").display())).unwrap();
    fs::set_permissions(&path, Permissions::from_mode(mode)).unwrap();
    dir
}

/// What a solver of this name says in this folder, and whether the script there was started.
fn answer(dir: &Path, path: Option<&str>, program: &str) -> (String, bool) {
    let mark = dir.join("mark");
    let _ = fs::remove_file(&mark);
    let mut c = Command::new(std::env::current_exe().unwrap());
    c.args(["--exact", "child", "--nocapture"]).current_dir(dir).env_clear().env(PROGRAM, program);
    if let Some(p) = path {
        c.env("PATH", p);
    }
    let out = c.output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let said = text.contains("it says ") || text.contains("it fails: ");
    assert!(out.status.success() && said, "{text}\n{}", String::from_utf8_lossy(&out.stderr));
    (text, mark.exists())
}

#[test]
fn a_sample_with_the_name_of_the_solver() {
    let dir = folder("sample", "z3", 0o755);
    let empty = [":/usr/bin:/bin", "/usr/bin:/bin:", "/usr/bin::/bin", ":", ""];
    let relative = [".:/usr/bin:/bin", "./:/usr/bin:/bin", "below/..:/usr/bin:/bin", "/usr/bin:/bin:."];
    for path in empty.into_iter().chain(relative).map(Some).chain([None]) {
        let (text, started) = answer(&dir, path, "z3");
        assert!(!started && !text.contains("a sample"), "{path:?}: {text}");
        // There may be a real one in /usr/bin.
        assert!(text.contains("z3 cannot be started: No such file") || text.contains("it says Z3"), "{path:?}: {text}");
    }
}

#[test]
fn a_program_that_the_user_means() {
    let dir = folder("solver", "z3", 0o755);
    let here = dir.to_str().unwrap();
    let absolute = format!("{here}/z3");
    for (path, program) in [
        (Some(here.to_string()), "z3"),
        (Some(format!(":.:{here}:/usr/bin")), "z3"),
        (Some("/usr/bin".into()), "./z3"),
        (Some("/usr/bin".into()), "below/../z3"),
        (None, &absolute),
    ] {
        let (text, started) = answer(&dir, path.as_deref(), program);
        assert!(started && text.contains("it says a sample"), "{path:?} {program}: {text}");
    }
    // A folder and a file that cannot be started are no program of this name.
    let plain = folder("plain", "z3", 0o644);
    fs::create_dir_all(plain.join("below/z3")).unwrap();
    let path = format!("{0}:{0}/below:{here}", plain.display());
    let (text, started) = answer(&dir, Some(&path), "z3");
    assert!(started, "{text}");
}
