use super::*;

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("firefly-store-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        Dir(d)
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn sample(sha: &str) -> Sample {
    Sample { name: "sample.bin".into(), size: 3, sha256: sha.into() }
}

fn found(addr: u64, name: &str) -> FunctionRow {
    FunctionRow {
        addr,
        name: name.into(),
        size: None,
        how: "symbol".into(),
        status: Status::Found,
        reason: None,
        original: None,
        assumptions: vec![],
    }
}

fn lifted(addr: u64, name: &str, text: &str) -> FunctionRow {
    FunctionRow {
        status: Status::Lifted,
        original: Some(text.into()),
        assumptions: vec!["memory does not fault".into()],
        ..found(addr, name)
    }
}

fn rewrite(level: Level, text: &str) -> NewRewrite<'_> {
    NewRewrite {
        function: 0x1000,
        level,
        text,
        source: "builtin",
        patterns: &[],
        summary: "",
        assumptions: &[],
        limit: None,
        runs: 1500,
        certificate: None,
        take_bounded: false,
    }
}

fn filled(d: &Dir) -> Store {
    let mut s = Store::open(&d.0, &sample("aa")).unwrap();
    s.add_functions(&[found(u64::MAX - 1, "high"), found(0x1000, "ma/in"), found(0x2000, "no")]).unwrap();
    let flow = Flow { from: 0x1000, to: Some(0x1010), kind: "goto".into() };
    let call = Call { from: 0x1000, site: 0x1004, to: Some(u64::MAX - 1), name: None, tail: false };
    s.set_lifted(&lifted(0x1000, "ma/in", "a\nb\nc\n"), &[flow], &[call]).unwrap();
    let no = FunctionRow { status: Status::Refused, reason: Some("cpuid".into()), ..found(0x2000, "no") };
    s.set_lifted(&no, &[], &[]).unwrap();
    s
}

const PROOF: (&str, &[(String, String)]) = ("{}", &[]);

#[test]
fn what_is_stored_comes_back() {
    let d = Dir::new("roundtrip");
    let s = filled(&d);
    let all = s.functions().unwrap();
    assert_eq!(all.iter().map(|f| f.addr).collect::<Vec<_>>(), [0x1000, 0x2000, u64::MAX - 1]);
    assert_eq!(all[0], lifted(0x1000, "ma/in", "a\nb\nc\n"));
    assert_eq!(all[1].reason.as_deref(), Some("cpuid"));
    assert_eq!(s.calls().unwrap()[0].to, Some(u64::MAX - 1));
    assert_eq!(s.flows(0x1000).unwrap()[0].to, Some(0x1010));
    // Finding them again changes nothing.
    drop(s);
    let mut s = Store::open(&d.0, &sample("aa")).unwrap();
    s.add_functions(&[found(0x1000, "other")]).unwrap();
    assert_eq!(s.function(0x1000).unwrap().unwrap().status, Status::Lifted);
    s.intact().unwrap();
}

#[test]
fn only_what_passed_becomes_the_current_form() {
    let d = Dir::new("levels");
    let mut s = filled(&d);
    assert!(s.add_rewrite(&rewrite(Level::Guess, "x")).is_err());
    assert!(s.add_rewrite(&rewrite(Level::Proven, "x")).is_err(), "a proof without a certificate");
    assert!(s.add_rewrite(&NewRewrite { certificate: Some(PROOF), ..rewrite(Level::Tested, "x") }).is_err());
    s.add_rewrite(&rewrite(Level::Tested, "x")).unwrap();
    s.add_rewrite(&rewrite(Level::Bounded, "y")).unwrap();
    assert_eq!(s.current(0x1000).unwrap(), None);
    s.add_rewrite(&NewRewrite { take_bounded: true, ..rewrite(Level::Bounded, "z") }).unwrap();
    assert_eq!(s.current(0x1000).unwrap().unwrap().text, "z");
    let q = [("q1.smt2".to_string(), "(check-sat)".to_string())];
    // The same text proven later replaces the tested one.
    let id = s.add_rewrite(&NewRewrite { certificate: Some(("{}", &q)), ..rewrite(Level::Proven, "x") }).unwrap();
    let now = s.current(0x1000).unwrap().unwrap();
    assert_eq!((now.text.as_str(), now.level, now.id), ("x", Level::Proven, id));
    // And is not made worse again.
    assert_eq!(s.add_rewrite(&rewrite(Level::Tested, "x")).unwrap(), id);
    assert_eq!(s.current(0x1000).unwrap().unwrap().level, Level::Proven);
    assert_eq!(s.questions(id).unwrap(), q);
    assert_eq!(s.rewrites().unwrap().len(), 3);
}

#[test]
fn a_folder_has_one_sample_and_one_writer() {
    let d = Dir::new("lock");
    let s = filled(&d);
    let e = Store::open(&d.0, &sample("aa")).err().unwrap().to_string();
    assert!(e.contains("another Firefly"), "{e}");
    // Reading is allowed meanwhile.
    assert_eq!(Store::existing(&d.0, false).unwrap().functions().unwrap().len(), 3);
    drop(s);
    let e = Store::open(&d.0, &sample("bb")).err().unwrap().to_string();
    assert!(e.contains("another sample"), "{e}");
    let e = Store::existing(&d.0.join("nothing"), false).err().unwrap().to_string();
    assert!(e.contains("session.db is missing"), "{e}");
}

#[test]
fn a_database_of_somebody_else_or_of_the_future_is_refused() {
    let d = Dir::new("foreign");
    fs::create_dir_all(&d.0).unwrap();
    fs::write(
        d.0.join("session.db"),
        b"this is no database, and it is longer than a header of a hundred bytes. ".repeat(4),
    )
    .unwrap();
    assert!(Store::open(&d.0, &sample("aa")).is_err());
    fs::remove_file(d.0.join("session.db")).unwrap();
    Connection::open(d.0.join("session.db")).unwrap().execute_batch("create table x(y)").unwrap();
    let e = Store::open(&d.0, &sample("aa")).err().unwrap().to_string();
    assert!(e.contains("not a database of Firefly"), "{e}");
    fs::remove_file(d.0.join("session.db")).unwrap();
    drop(filled(&d));
    Connection::open(d.0.join("session.db")).unwrap().pragma_update(None, "user_version", 99).unwrap();
    let e = Store::open(&d.0, &sample("aa")).err().unwrap().to_string();
    assert!(e.contains("later Firefly"), "{e}");
}

#[test]
fn a_database_with_more_in_it_than_ours_is_refused() {
    for more in [
        "alter table notes rename to n; create view notes as with recursive r(x) as (select 1 union all select x from r) \
         select n.* from n, r",
        "create trigger t after update on tasks begin delete from notes; end",
        "create table more(x)",
        "drop index calls_of",
    ] {
        let d = Dir::new("more");
        drop(filled(&d));
        drop(Store::existing(&d.0, false).unwrap());
        Connection::open(d.0.join("session.db")).unwrap().execute_batch(more).unwrap();
        for write in [false, true] {
            let e = Store::existing(&d.0, write).err().unwrap().to_string();
            assert!(e.contains("something else is in it"), "{more}: {e}");
        }
    }
}

#[test]
fn work_that_was_under_way_is_open_again() {
    let d = Dir::new("tasks");
    let mut s = filled(&d);
    s.plan("simplify", &[0x1000, u64::MAX - 1]).unwrap();
    let a = s.take("simplify").unwrap().unwrap();
    assert_eq!((a.function, a.tries), (0x1000, 1));
    drop(s);
    let mut s = Store::open(&d.0, &sample("aa")).unwrap();
    // The one that was not tried yet comes first now.
    assert_eq!(s.take("simplify").unwrap().unwrap().function, u64::MAX - 1);
    let a = s.take("simplify").unwrap().unwrap();
    assert_eq!((a.function, a.tries), (0x1000, 2));
    assert_eq!(s.take("simplify").unwrap(), None);
    s.finish(&a, "").unwrap();
    s.plan("simplify", &[0x1000]).unwrap();
    assert_eq!(s.take("simplify").unwrap(), None);
    assert_eq!(s.progress().unwrap()["simplify"], (1, 1));
}

#[test]
fn files_and_manifest() {
    let d = Dir::new("files");
    let mut s = filled(&d);
    let q = [("../../../q1.smt2".to_string(), "(check-sat)".to_string())];
    s.add_rewrite(&NewRewrite { certificate: Some(("{}", &q)), ..rewrite(Level::Proven, "a\nX\nc\n") }).unwrap();
    let more = [("report.md", "good".to_string())];
    let m = s.export("firefly test", &more).unwrap();
    assert_eq!(fs::read(d.0.join("MANIFEST.json")).unwrap(), pretty(&m).unwrap());
    assert_eq!(m.levels["proven"], 1);
    let f = d.0.join("functions/1000_ma_in");
    assert_eq!(
        fs::read_to_string(f.join("change.diff")).unwrap(),
        "--- original\n+++ simplified\n@@ -1,3 +1,3 @@\n a\n-b\n+X\n c\n"
    );
    assert!(f.join("proof/q1.smt2").is_file(), "a name cannot lead out of the folder");
    let changed = |s: &Store| s.compare("firefly test", &more).unwrap();
    assert_eq!(changed(&s), (7, vec![]));
    // Nobody can hide a change by changing the manifest too.
    let good = fs::read_to_string(d.0.join("MANIFEST.json")).unwrap();
    fs::write(d.0.join("report.md"), "evil").unwrap();
    fs::write(d.0.join("MANIFEST.json"), good.replace(&sha256(b"good"), &sha256(b"evil"))).unwrap();
    fs::remove_file(f.join("original.ffir")).unwrap();
    assert_eq!(changed(&s).1, ["report.md", "functions/1000_ma_in/original.ffir", "MANIFEST.json"]);
    // A new form takes the proof of the old one along, and files of other people stay.
    fs::write(f.join("mine.txt"), "").unwrap();
    s.add_rewrite(&NewRewrite { certificate: Some(PROOF), ..rewrite(Level::Proven, "a\n") }).unwrap();
    s.export("firefly test", &more).unwrap();
    assert!(changed(&s).1.is_empty() && !f.join("proof/q1.smt2").exists() && f.join("mine.txt").exists());
}

/// What is no file, or has no end, is not read.
#[cfg(unix)]
#[test]
fn a_file_that_is_none_is_a_changed_one() {
    let d = Dir::new("special");
    let s = filled(&d);
    s.export("t", &[]).unwrap();
    let f = d.0.join("functions/1000_ma_in/original.ffir");
    for to in ["/dev/zero", "/dev/tty", "."] {
        fs::remove_file(&f).unwrap();
        std::os::unix::fs::symlink(to, &f).unwrap();
        assert_eq!(s.compare("t", &[]).unwrap().1.len(), 1, "{to}");
    }
    s.export("t", &[]).unwrap();
    assert!(s.compare("t", &[]).unwrap().1.is_empty());
}

#[test]
fn notes_and_what_was_refused() {
    let d = Dir::new("notes");
    let s = filled(&d);
    let n = s.add_note(0x1000, "name", "decode", "annotator", "xor loop").unwrap();
    assert_eq!(s.add_note(0x1000, "name", "decode", "other", "").unwrap(), n);
    assert!(s.add_note(0x1000, "verdict", "proven", "annotator", "").is_err());
    s.review(n, false, "it only copies").unwrap();
    let note = &s.notes().unwrap()[0];
    assert_eq!((note.agreed, note.review.as_str()), (Some(false), "it only copies"));
    let r = |outcome: &str, text: &str| Rejected {
        function: 0x1000,
        source: "simplifier".into(),
        text: text.into(),
        outcome: outcome.into(),
        why: "rax differs".into(),
        created: 0,
    };
    s.reject(&r("unknown", "a")).unwrap();
    s.reject(&r("refuted", "b")).unwrap();
    assert_eq!(s.refuted(0x1000, "a").unwrap(), None);
    assert_eq!(s.refuted(0x1000, "b").unwrap().as_deref(), Some("rax differs"));
    assert_eq!(s.rejected().unwrap().len(), 2);
}

/// A child process writes until it is killed; what it left has to be whole every time.
#[test]
fn killed_at_any_moment() {
    let d = Dir::new("killed");
    if let Ok(dir) = std::env::var("FIREFLY_STORE_WRITER") {
        let mut s = Store::open(Path::new(&dir), &sample("aa")).unwrap();
        for n in 0..1_000_000u64 {
            let a = 0x1_0000 + (n % 50);
            s.add_functions(&[found(a, "f")]).unwrap();
            s.set_lifted(&lifted(a, "f", &format!("{n}\n").repeat(3000)), &[], &[]).unwrap();
            let q: Vec<_> = (0..5).map(|i| (format!("q{i}.smt2"), format!("{n}").repeat(500))).collect();
            let text = format!("{n}");
            let new = NewRewrite { function: a, certificate: Some(("{}", &q)), ..rewrite(Level::Proven, &text) };
            s.add_rewrite(&new).unwrap();
            if n % 7 == 0 {
                s.export("t", &[]).unwrap();
            }
        }
    }
    let me = std::env::current_exe().unwrap();
    let mut seen = 0;
    for round in 0..12u64 {
        let mut child = std::process::Command::new(&me)
            .args(["killed_at_any_moment", "--exact", "tests::killed_at_any_moment"])
            .env("FIREFLY_STORE_WRITER", &d.0)
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn()
            .unwrap();
        std::thread::sleep(std::time::Duration::from_millis(60 + round * 37));
        child.kill().unwrap();
        child.wait().unwrap();
        let s = Store::open(&d.0, &sample("aa")).unwrap();
        s.intact().unwrap();
        for r in s.rewrites().unwrap() {
            assert_eq!(s.questions(r.id).unwrap().len(), 5, "a rewrite without its questions");
        }
        seen = seen.max(s.rewrites().unwrap().len());
        s.export("t", &[]).unwrap();
        assert!(s.compare("t", &[]).unwrap().1.is_empty());
    }
    assert!(seen > 0, "the writer never got to write");
}

/// Between fork and exec a child has a copy of everything that is open, the lock included.
#[cfg(unix)]
#[test]
fn children_do_not_keep_the_folder() {
    use std::os::unix::{fs::MetadataExt, process::CommandExt};
    use std::sync::atomic::{AtomicBool, Ordering};
    let d = Dir::new("children");
    drop(Store::open(&d.0, &sample("aa")).unwrap());
    let me = fs::metadata(&d.0).unwrap().uid();
    let done = AtomicBool::new(false);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while !done.load(Ordering::Relaxed) {
                    // To name a user makes the standard library fork and not use posix_spawn.
                    std::process::Command::new("true").uid(me).status().unwrap();
                }
            });
        }
        let all: Vec<_> = (0..300).map(|_| Store::existing(&d.0, true).map(drop)).collect();
        done.store(true, Ordering::Relaxed);
        let bad: Vec<_> = all.into_iter().filter_map(Result::err).collect();
        assert!(bad.is_empty(), "{} of 300: {}", bad.len(), bad[0]);
    });
}
