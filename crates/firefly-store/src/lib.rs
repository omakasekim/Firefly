//! The analysis database: a folder with `session.db` (SQLite), `MANIFEST.json` and one folder per function.
//!
//! Every step is one transaction, and the files are made from the database, each written beside its place and
//! then moved there. A process that is killed at any moment leaves a database that opens and files that are
//! whole; [`Store::export`] brings them up to date again.
//!
//! The store does not decide what is true. It keeps the [`Level`] of every statement, and it takes a rewritten
//! function as the function's current form only at [`Level::Proven`], or at [`Level::Bounded`] when it is told to.

use std::collections::BTreeMap;
use std::fmt;
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use std::time::{SystemTime, UNIX_EPOCH};

use rusqlite::{Connection, OpenFlags, OptionalExtension, Row, params};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

/// The layout of the database. A database of a later one is not opened, one of an earlier one is brought up.
pub const SCHEMA: i64 = 1;
/// Marks the file as ours: "FFly".
const APPLICATION: i64 = 0x4646_6c79;

#[derive(Debug)]
pub struct Error(pub String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

impl From<rusqlite::Error> for Error {
    fn from(e: rusqlite::Error) -> Error {
        Error(format!("the analysis database: {e}"))
    }
}

impl From<serde_json::Error> for Error {
    fn from(e: serde_json::Error) -> Error {
        Error(format!("the analysis database holds text that cannot be read: {e}"))
    }
}

pub type Result<T> = std::result::Result<T, Error>;

fn at(path: &Path, e: impl fmt::Display) -> Error {
    Error(format!("{}: {e}", path.display()))
}

/// How far a statement can be trusted, the surest first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Level {
    /// For all inputs, with a certificate that can be checked again.
    Proven,
    /// For all inputs up to a bound that is named, such as a number of rounds of a loop.
    Bounded,
    /// The same on every input that was tried.
    Tested,
    /// Somebody says so.
    Guess,
}

impl Level {
    pub const ALL: [Level; 4] = [Level::Proven, Level::Bounded, Level::Tested, Level::Guess];

    pub fn word(self) -> &'static str {
        match self {
            Level::Proven => "proven",
            Level::Bounded => "bounded",
            Level::Tested => "tested",
            Level::Guess => "guess",
        }
    }

    fn read(s: &str) -> Result<Level> {
        Level::ALL.into_iter().find(|l| l.word() == s).ok_or_else(|| Error(format!("unknown level `{s}`")))
    }
}

/// The file that is analysed. It is never copied into the folder.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Sample {
    pub name: String,
    pub size: u64,
    pub sha256: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Status {
    Found,
    Lifted,
    Refused,
}

impl Status {
    fn word(self) -> &'static str {
        match self {
            Status::Found => "found",
            Status::Lifted => "lifted",
            Status::Refused => "refused",
        }
    }

    fn read(s: &str) -> Result<Status> {
        [Status::Found, Status::Lifted, Status::Refused]
            .into_iter()
            .find(|x| x.word() == s)
            .ok_or_else(|| Error(format!("unknown status `{s}`")))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionRow {
    pub addr: u64,
    /// The name in the file, or one made from the address.
    pub name: String,
    pub size: Option<u64>,
    pub how: String,
    pub status: Status,
    /// Why it was refused.
    pub reason: Option<String>,
    /// The lifted function as text.
    pub original: Option<String>,
    /// What the lift takes for granted.
    pub assumptions: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Call {
    pub from: u64,
    pub site: u64,
    pub to: Option<u64>,
    pub name: Option<String>,
    pub tail: bool,
}

/// An edge of the control flow graph, by addresses of blocks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Flow {
    pub from: u64,
    pub to: Option<u64>,
    pub kind: String,
}

/// A function in another form, and what is known about its being the same.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Rewrite {
    pub id: i64,
    pub function: u64,
    pub level: Level,
    /// Whether this is the current form of the function.
    pub current: bool,
    pub text: String,
    /// Who proposed it.
    pub source: String,
    pub patterns: Vec<String>,
    pub summary: String,
    /// What the verdict takes for granted.
    pub assumptions: Vec<String>,
    /// The bound of a bounded check, or why there is no proof.
    pub limit: Option<String>,
    /// Inputs on which it was compared.
    pub runs: u32,
    pub created: u64,
}

/// A rewrite to be stored.
#[derive(Clone, Debug)]
pub struct NewRewrite<'a> {
    pub function: u64,
    pub level: Level,
    pub text: &'a str,
    pub source: &'a str,
    pub patterns: &'a [String],
    pub summary: &'a str,
    pub assumptions: &'a [String],
    pub limit: Option<&'a str>,
    pub runs: u32,
    /// The certificate as JSON, and the questions to the solver: file name and text. Only with a proof.
    pub certificate: Option<(&'a str, &'a [(String, String)])>,
    /// Make a bounded one the current form.
    pub take_bounded: bool,
}

/// A name, a signature or a remark. Never more than a guess, or one that a reviewer agreed with.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Note {
    pub id: i64,
    pub addr: u64,
    /// `name`, `signature`, `comment` or `pattern`.
    pub kind: String,
    pub text: String,
    pub source: String,
    pub reason: String,
    /// `None`: not reviewed. Else whether the reviewer agreed.
    pub agreed: Option<bool>,
    /// What the reviewer said.
    pub review: String,
}

/// An attempt that led to nothing, for the log and so that it is not made again.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Rejected {
    pub function: u64,
    pub source: String,
    pub text: String,
    /// `malformed`, `refuted`, `unknown` or `failed`.
    pub outcome: String,
    pub why: String,
    pub created: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Exchange {
    pub id: i64,
    pub created: u64,
    pub role: String,
    pub agent: String,
    pub function: Option<u64>,
    pub prompt: String,
    pub answer: String,
    pub outcome: String,
    pub ms: u64,
}

/// What is left to do: a stage of the work on a function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Task {
    pub function: u64,
    pub stage: String,
    pub tries: u32,
}

pub struct Store {
    db: Connection,
    dir: PathBuf,
    /// Held as long as the store is open for writing.
    _lock: Option<Lock>,
}

/// How long a folder may be in use before it is refused. A process that was killed may have a child that lives on for
/// a moment and has its files open.
const PATIENCE: Duration = Duration::from_secs(1);

/// The right to write in a folder.
struct Lock(File);

impl Lock {
    fn take(dir: &Path) -> Result<Lock> {
        let file = dir.join("session.lock");
        let f = File::options().create(true).write(true).truncate(false).open(&file).map_err(|e| at(&file, e))?;
        let begin = Instant::now();
        loop {
            match f.try_lock() {
                Ok(()) => return Ok(Lock(f)),
                Err(fs::TryLockError::WouldBlock) if begin.elapsed() < PATIENCE => {
                    std::thread::sleep(Duration::from_millis(20));
                }
                Err(fs::TryLockError::WouldBlock) => {
                    return Err(at(dir, "another Firefly is working in this folder"));
                }
                Err(fs::TryLockError::Error(e)) => return Err(at(&file, e)),
            }
        }
    }
}

impl Drop for Lock {
    /// Closing the file is not enough: a child that is just being started has a copy of the descriptor, and the lock
    /// would last until that is closed too.
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

pub fn sha256(data: &[u8]) -> String {
    Sha256::digest(data).iter().map(|b| format!("{b:02x}")).collect()
}

fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

/// Addresses are 64 bits without a sign, integers of SQLite have one. The bits are kept.
fn int(a: u64) -> i64 {
    a.cast_signed()
}

fn addr(i: i64) -> u64 {
    i.cast_unsigned()
}

/// Writes a file so that at every moment either the old or the whole new one is there.
pub fn write_atomic(path: &Path, data: &[u8]) -> Result<()> {
    let dir = path.parent().ok_or_else(|| at(path, "no folder"))?;
    let name = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let tmp = dir.join(format!(".{name}.new"));
    let write = || {
        let mut f = File::create(&tmp)?;
        f.write_all(data)?;
        f.sync_all()?;
        fs::rename(&tmp, path)
    };
    write().map_err(|e| at(path, e))
}

/// All that a database defines.
fn layout(db: &Connection) -> rusqlite::Result<Vec<(String, String, Option<String>)>> {
    let mut all = db.prepare("select type, name, sql from sqlite_master order by name")?;
    let rows = all.query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))?;
    rows.collect()
}

const TABLES: &str = "
create table meta(key text primary key, value text not null) without rowid;
create table functions(
  addr integer primary key, name text not null, size integer, how text not null, status text not null,
  reason text, original text, assumptions text not null default '[]');
create table flows(function integer not null references functions(addr), source integer not null, target integer,
  kind text not null);
create index flows_of on flows(function);
create table calls(function integer not null references functions(addr), site integer not null, target integer,
  name text, tail integer not null);
create index calls_of on calls(function);
create index calls_to on calls(target);
create table rewrites(
  id integer primary key, function integer not null references functions(addr), level text not null,
  current integer not null default 0, text text not null, sha256 text not null, source text not null,
  patterns text not null, summary text not null, assumptions text not null, bound text, runs integer not null,
  certificate text, created integer not null, unique(function, sha256));
create unique index one_current on rewrites(function) where current = 1;
create table questions(rewrite integer not null references rewrites(id), name text not null, text text not null,
  primary key(rewrite, name)) without rowid;
create table notes(
  id integer primary key, addr integer not null, kind text not null, text text not null, source text not null,
  reason text not null, agreed integer, review text not null default '', created integer not null,
  unique(addr, kind, text));
create table rejected(
  id integer primary key, function integer not null, source text not null, text text not null,
  sha256 text not null, outcome text not null, why text not null, created integer not null);
create index rejected_of on rejected(function, sha256);
create table exchanges(
  id integer primary key, created integer not null, role text not null, agent text not null, function integer,
  prompt text not null, answer text not null, outcome text not null, ms integer not null);
create table tasks(
  function integer not null, stage text not null, state text not null, tries integer not null default 0,
  note text not null default '', primary key(function, stage)) without rowid;
";

impl Store {
    /// Opens the folder for this sample, or makes it. A folder of another sample is refused.
    pub fn open(dir: &Path, sample: &Sample) -> Result<Store> {
        fs::create_dir_all(dir).map_err(|e| at(dir, e))?;
        let mut s = Store::connect(dir, true)?;
        match s.sample()? {
            Some(old) if old.sha256 != sample.sha256 => {
                return Err(Error(format!(
                    "{} belongs to another sample ({}, sha256 {}). Give another folder with --out",
                    dir.display(),
                    old.name,
                    old.sha256
                )));
            }
            Some(_) => {}
            None => {
                let t = s.db.transaction()?;
                for (k, v) in [("sample", serde_json::to_string(sample)?), ("created", now().to_string())] {
                    t.execute("insert into meta values(?1, ?2)", params![k, v])?;
                }
                t.commit()?;
            }
        }
        // What a killed process was working on is open again.
        s.db.execute("update tasks set state = 'open' where state = 'running'", [])?;
        Ok(s)
    }

    /// Opens a folder that exists. Without `write` it may be in use by another process.
    pub fn existing(dir: &Path, write: bool) -> Result<Store> {
        if !dir.join("session.db").is_file() {
            return Err(at(dir, "no analysis here (session.db is missing). Make one with `firefly run FILE`"));
        }
        // After a kill the first one to open it has to undo what was half done, which is writing.
        let s = Store::connect(dir, write).or_else(|e| if write { Err(e) } else { Store::connect(dir, true) })?;
        if s.sample()?.is_none() {
            return Err(at(dir, "the analysis was not begun. Run `firefly run FILE` again"));
        }
        Ok(s)
    }

    fn connect(dir: &Path, write: bool) -> Result<Store> {
        let path = dir.join("session.db");
        let lock = if write { Some(Lock::take(dir)?) } else { None };
        let flags = if write {
            OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_CREATE
        } else {
            OpenFlags::SQLITE_OPEN_READ_ONLY
        };
        let mut db =
            Connection::open_with_flags(&path, flags | OpenFlags::SQLITE_OPEN_NO_MUTEX).map_err(|e| at(&path, e))?;
        db.busy_timeout(Duration::from_secs(10))?;
        let version: i64 = db
            .query_row("pragma user_version", [], |r| r.get(0))
            .map_err(|e| at(&path, format!("not an analysis database: {e}")))?;
        let app: i64 = db.query_row("pragma application_id", [], |r| r.get(0))?;
        let tables: i64 = db.query_row("select count(*) from sqlite_master", [], |r| r.get(0))?;
        if tables > 0 && app != APPLICATION {
            return Err(at(&path, "not a database of Firefly"));
        }
        if version > SCHEMA {
            return Err(at(&path, format!("made by a later Firefly (layout {version}, this one knows {SCHEMA})")));
        }
        // It may come from somebody else, and to read a view or to change a table with a trigger is to run what they wrote.
        let ours = Connection::open_in_memory()?;
        ours.execute_batch(TABLES)?;
        if tables > 0 && layout(&db)? != layout(&ours)? {
            return Err(at(&path, "not a database of Firefly: something else is in it"));
        }
        if write {
            // Every commit is on the disk before the next step begins.
            db.pragma_update(None, "synchronous", "full")?;
            db.pragma_update(None, "foreign_keys", true)?;
            if tables == 0 {
                let t = db.transaction()?;
                t.execute_batch(TABLES)?;
                t.pragma_update(None, "application_id", APPLICATION)?;
                t.pragma_update(None, "user_version", SCHEMA)?;
                t.commit()?;
            }
        }
        Ok(Store { db, dir: dir.into(), _lock: lock })
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// Whether SQLite finds the file whole.
    pub fn intact(&self) -> Result<()> {
        let word: String = self.db.query_row("pragma integrity_check(1)", [], |r| r.get(0))?;
        if word == "ok" { Ok(()) } else { Err(at(&self.dir.join("session.db"), word)) }
    }

    // ----- the sample and settings -----

    pub fn meta(&self, key: &str) -> Result<Option<String>> {
        Ok(self.db.query_row("select value from meta where key = ?1", [key], |r| r.get(0)).optional()?)
    }

    pub fn set_meta(&self, key: &str, value: &str) -> Result<()> {
        self.db.execute("insert or replace into meta values(?1, ?2)", [key, value])?;
        Ok(())
    }

    pub fn sample(&self) -> Result<Option<Sample>> {
        self.meta("sample")?.map(|s| serde_json::from_str(&s).map_err(Error::from)).transpose()
    }

    // ----- functions -----

    /// Adds functions that were found. Those that are known stay as they are.
    pub fn add_functions(&mut self, all: &[FunctionRow]) -> Result<()> {
        let t = self.db.transaction()?;
        for f in all {
            t.execute(
                "insert or ignore into functions(addr, name, size, how, status) values(?1, ?2, ?3, ?4, 'found')",
                params![int(f.addr), f.name, f.size.map(int), f.how],
            )?;
        }
        t.commit()?;
        Ok(())
    }

    /// Stores what lifting a function gave, with its graph.
    pub fn set_lifted(&mut self, f: &FunctionRow, flows: &[Flow], calls: &[Call]) -> Result<()> {
        let t = self.db.transaction()?;
        t.execute(
            "update functions set status = ?2, reason = ?3, original = ?4, assumptions = ?5 where addr = ?1",
            params![int(f.addr), f.status.word(), f.reason, f.original, serde_json::to_string(&f.assumptions)?],
        )?;
        t.execute("delete from flows where function = ?1", [int(f.addr)])?;
        t.execute("delete from calls where function = ?1", [int(f.addr)])?;
        for x in flows {
            t.execute(
                "insert into flows values(?1, ?2, ?3, ?4)",
                params![int(f.addr), int(x.from), x.to.map(int), x.kind],
            )?;
        }
        for c in calls {
            t.execute(
                "insert into calls values(?1, ?2, ?3, ?4, ?5)",
                params![int(f.addr), int(c.site), c.to.map(int), c.name, c.tail],
            )?;
        }
        t.commit()?;
        Ok(())
    }

    fn function_row(r: &Row) -> rusqlite::Result<(FunctionRow, String, String)> {
        let f = FunctionRow {
            addr: addr(r.get(0)?),
            name: r.get(1)?,
            size: r.get::<_, Option<i64>>(2)?.map(addr),
            how: r.get(3)?,
            status: Status::Found,
            reason: r.get(5)?,
            original: r.get(6)?,
            assumptions: vec![],
        };
        Ok((f, r.get(4)?, r.get(7)?))
    }

    fn whole((mut f, status, assumptions): (FunctionRow, String, String)) -> Result<FunctionRow> {
        f.status = Status::read(&status)?;
        f.assumptions = serde_json::from_str(&assumptions)?;
        Ok(f)
    }

    pub fn functions(&self) -> Result<Vec<FunctionRow>> {
        // By address without a sign.
        let mut q = self.db.prepare("select * from functions order by addr < 0, addr")?;
        q.query_map([], Self::function_row)?.map(|r| Self::whole(r?)).collect()
    }

    pub fn function(&self, a: u64) -> Result<Option<FunctionRow>> {
        let r = self.db.query_row("select * from functions where addr = ?1", [int(a)], Self::function_row);
        r.optional()?.map(Self::whole).transpose()
    }

    pub fn flows(&self, function: u64) -> Result<Vec<Flow>> {
        let mut q = self.db.prepare("select source, target, kind from flows where function = ?1 order by rowid")?;
        let rows = q.query_map([int(function)], |r| {
            Ok(Flow { from: addr(r.get(0)?), to: r.get::<_, Option<i64>>(1)?.map(addr), kind: r.get(2)? })
        })?;
        Ok(rows.collect::<rusqlite::Result<_>>()?)
    }

    pub fn calls(&self) -> Result<Vec<Call>> {
        let mut q = self.db.prepare("select * from calls order by function < 0, function, site < 0, site")?;
        let rows = q.query_map([], |r| {
            Ok(Call {
                from: addr(r.get(0)?),
                site: addr(r.get(1)?),
                to: r.get::<_, Option<i64>>(2)?.map(addr),
                name: r.get(3)?,
                tail: r.get(4)?,
            })
        })?;
        Ok(rows.collect::<rusqlite::Result<_>>()?)
    }

    // ----- rewrites -----

    /// Stores a rewrite. It becomes the current form if its level allows it. Returns its number.
    pub fn add_rewrite(&mut self, r: &NewRewrite) -> Result<i64> {
        if r.level == Level::Guess {
            return Err(Error("a rewrite that nobody checked is not stored".into()));
        }
        if (r.level == Level::Proven) != r.certificate.is_some() {
            return Err(Error("a proven rewrite has a certificate, and no other has one".into()));
        }
        let current = r.level == Level::Proven || (r.level == Level::Bounded && r.take_bounded);
        let sha = sha256(r.text.as_bytes());
        let t = self.db.transaction()?;
        let old: Option<(i64, String)> = t
            .query_row(
                "select id, level from rewrites where function = ?1 and sha256 = ?2",
                params![int(r.function), sha],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )
            .optional()?;
        if let Some((id, level)) = &old {
            if Level::read(level)? <= r.level {
                // Known already, and no better now.
                if current {
                    t.execute("update rewrites set current = 0 where function = ?1", [int(r.function)])?;
                    t.execute("update rewrites set current = 1 where id = ?1", [id])?;
                    t.commit()?;
                }
                return Ok(*id);
            }
            t.execute("delete from questions where rewrite = ?1", [id])?;
            t.execute("delete from rewrites where id = ?1", [id])?;
        }
        if current {
            t.execute("update rewrites set current = 0 where function = ?1", [int(r.function)])?;
        }
        t.execute(
            "insert into rewrites(function, level, current, text, sha256, source, patterns, summary, assumptions, \
             bound, runs, certificate, created) values(?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13)",
            params![
                int(r.function),
                r.level.word(),
                current,
                r.text,
                sha,
                r.source,
                serde_json::to_string(r.patterns)?,
                r.summary,
                serde_json::to_string(r.assumptions)?,
                r.limit,
                r.runs,
                r.certificate.map(|c| c.0),
                now().cast_signed()
            ],
        )?;
        let id = t.last_insert_rowid();
        for (name, text) in r.certificate.iter().flat_map(|c| c.1) {
            t.execute("insert into questions values(?1, ?2, ?3)", params![id, name, text])?;
        }
        t.commit()?;
        Ok(id)
    }

    fn rewrite_rows(&self, sql: &str, args: impl rusqlite::Params) -> Result<Vec<Rewrite>> {
        let mut q = self.db.prepare(&format!(
            "select id, function, level, current, text, source, patterns, summary, assumptions, bound, runs, created \
             from rewrites {sql}"
        ))?;
        let mut rows = q.query(args)?;
        let mut out = Vec::new();
        while let Some(r) = rows.next()? {
            out.push(Rewrite {
                id: r.get(0)?,
                function: addr(r.get(1)?),
                level: Level::read(&r.get::<_, String>(2)?)?,
                current: r.get(3)?,
                text: r.get(4)?,
                source: r.get(5)?,
                patterns: serde_json::from_str(&r.get::<_, String>(6)?)?,
                summary: r.get(7)?,
                assumptions: serde_json::from_str(&r.get::<_, String>(8)?)?,
                limit: r.get(9)?,
                runs: r.get(10)?,
                created: r.get::<_, i64>(11)?.cast_unsigned(),
            });
        }
        Ok(out)
    }

    pub fn rewrites(&self) -> Result<Vec<Rewrite>> {
        self.rewrite_rows("order by function < 0, function, id", [])
    }

    /// The current form of a function, if it has one beside the lifted one.
    pub fn current(&self, function: u64) -> Result<Option<Rewrite>> {
        Ok(self.rewrite_rows("where function = ?1 and current = 1", [int(function)])?.pop())
    }

    /// The certificate of a rewrite, as JSON.
    pub fn certificate(&self, rewrite: i64) -> Result<Option<String>> {
        let q = self.db.query_row("select certificate from rewrites where id = ?1", [rewrite], |r| r.get(0));
        Ok(q.optional()?.flatten())
    }

    pub fn questions(&self, rewrite: i64) -> Result<Vec<(String, String)>> {
        let mut q = self.db.prepare("select name, text from questions where rewrite = ?1 order by name")?;
        let rows = q.query_map([rewrite], |r| Ok((r.get(0)?, r.get(1)?)))?;
        Ok(rows.collect::<rusqlite::Result<_>>()?)
    }

    // ----- what did not pass -----

    pub fn reject(&self, r: &Rejected) -> Result<()> {
        self.db.execute(
            "insert into rejected(function, source, text, sha256, outcome, why, created) \
             values(?1, ?2, ?3, ?4, ?5, ?6, ?7)",
            params![
                int(r.function),
                r.source,
                r.text,
                sha256(r.text.as_bytes()),
                r.outcome,
                r.why,
                now().cast_signed()
            ],
        )?;
        Ok(())
    }

    pub fn rejected(&self) -> Result<Vec<Rejected>> {
        let mut q = self.db.prepare(
            "select function, source, text, outcome, why, created from rejected order by function < 0, function, id",
        )?;
        let rows = q.query_map([], |r| {
            Ok(Rejected {
                function: addr(r.get(0)?),
                source: r.get(1)?,
                text: r.get(2)?,
                outcome: r.get(3)?,
                why: r.get(4)?,
                created: r.get::<_, i64>(5)?.cast_unsigned(),
            })
        })?;
        Ok(rows.collect::<rusqlite::Result<_>>()?)
    }

    /// What was said about exactly this text before, if it was refuted. That does not change.
    pub fn refuted(&self, function: u64, text: &str) -> Result<Option<String>> {
        let q = "select why from rejected where function = ?1 and sha256 = ?2 and outcome = 'refuted' limit 1";
        Ok(self.db.query_row(q, params![int(function), sha256(text.as_bytes())], |r| r.get(0)).optional()?)
    }

    // ----- notes -----

    /// Stores a name, a signature or a remark as a guess. Returns its number.
    pub fn add_note(&self, a: u64, kind: &str, text: &str, source: &str, reason: &str) -> Result<i64> {
        if !matches!(kind, "name" | "signature" | "comment" | "pattern") {
            return Err(Error(format!("there is no kind of note `{kind}`: name, signature, comment, pattern")));
        }
        self.db.execute(
            "insert into notes(addr, kind, text, source, reason, created) values(?1, ?2, ?3, ?4, ?5, ?6) \
             on conflict do nothing",
            params![int(a), kind, text, source, reason, now().cast_signed()],
        )?;
        let q = "select id from notes where addr = ?1 and kind = ?2 and text = ?3";
        Ok(self.db.query_row(q, params![int(a), kind, text], |r| r.get(0))?)
    }

    pub fn review(&self, note: i64, agreed: bool, why: &str) -> Result<()> {
        self.db.execute("update notes set agreed = ?2, review = ?3 where id = ?1", params![note, agreed, why])?;
        Ok(())
    }

    pub fn notes(&self) -> Result<Vec<Note>> {
        let mut q = self.db.prepare(
            "select id, addr, kind, text, source, reason, agreed, review from notes order by addr < 0, addr, id",
        )?;
        let rows = q.query_map([], |r| {
            Ok(Note {
                id: r.get(0)?,
                addr: addr(r.get(1)?),
                kind: r.get(2)?,
                text: r.get(3)?,
                source: r.get(4)?,
                reason: r.get(5)?,
                agreed: r.get(6)?,
                review: r.get(7)?,
            })
        })?;
        Ok(rows.collect::<rusqlite::Result<_>>()?)
    }

    // ----- the transcript -----

    pub fn add_exchange(&self, e: &Exchange) -> Result<i64> {
        self.db.execute(
            "insert into exchanges(created, role, agent, function, prompt, answer, outcome, ms) \
             values(?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)",
            params![
                now().cast_signed(),
                e.role,
                e.agent,
                e.function.map(int),
                e.prompt,
                e.answer,
                e.outcome,
                e.ms.cast_signed()
            ],
        )?;
        Ok(self.db.last_insert_rowid())
    }

    /// What became of an answer.
    pub fn set_outcome(&self, exchange: i64, outcome: &str) -> Result<()> {
        self.db.execute("update exchanges set outcome = ?2 where id = ?1", params![exchange, outcome])?;
        Ok(())
    }

    pub fn exchanges(&self) -> Result<Vec<Exchange>> {
        let mut q = self.db.prepare(
            "select id, created, role, agent, function, prompt, answer, outcome, ms from exchanges order by id",
        )?;
        let rows = q.query_map([], |r| {
            Ok(Exchange {
                id: r.get(0)?,
                created: r.get::<_, i64>(1)?.cast_unsigned(),
                role: r.get(2)?,
                agent: r.get(3)?,
                function: r.get::<_, Option<i64>>(4)?.map(addr),
                prompt: r.get(5)?,
                answer: r.get(6)?,
                outcome: r.get(7)?,
                ms: r.get::<_, i64>(8)?.cast_unsigned(),
            })
        })?;
        Ok(rows.collect::<rusqlite::Result<_>>()?)
    }

    // ----- the worklist -----

    /// Adds a stage of work on functions. What is there already stays as it is.
    pub fn plan(&mut self, stage: &str, functions: &[u64]) -> Result<()> {
        let t = self.db.transaction()?;
        for f in functions {
            let sql = "insert into tasks(function, stage, state) values(?1, ?2, 'open') on conflict do nothing";
            t.execute(sql, params![int(*f), stage])?;
        }
        t.commit()?;
        Ok(())
    }

    /// Takes the next open task of a stage.
    pub fn take(&mut self, stage: &str) -> Result<Option<Task>> {
        let t = self.db.transaction()?;
        let next: Option<(i64, u32)> = t
            .query_row(
                "select function, tries from tasks where stage = ?1 and state = 'open' \
                 order by tries, function < 0, function limit 1",
                [stage],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )
            .optional()?;
        let Some((f, tries)) = next else { return Ok(None) };
        t.execute(
            "update tasks set state = 'running', tries = tries + 1 where function = ?1 and stage = ?2",
            params![f, stage],
        )?;
        t.commit()?;
        Ok(Some(Task { function: addr(f), stage: stage.into(), tries: tries + 1 }))
    }

    pub fn finish(&self, task: &Task, note: &str) -> Result<()> {
        self.set_task(task, "done", note)
    }

    /// Puts a task back, to be tried again.
    pub fn reopen(&self, task: &Task, note: &str) -> Result<()> {
        self.set_task(task, "open", note)
    }

    fn set_task(&self, task: &Task, state: &str, note: &str) -> Result<()> {
        self.db.execute(
            "update tasks set state = ?3, note = ?4, tries = ?5 where function = ?1 and stage = ?2",
            params![int(task.function), task.stage, state, note, task.tries],
        )?;
        Ok(())
    }

    /// What was said about finished work: stage and note, by function.
    pub fn task_notes(&self, function: u64) -> Result<Vec<(String, String)>> {
        let mut q = self.db.prepare(
            "select stage, note from tasks where function = ?1 and state = 'done' and note != '' order by stage",
        )?;
        let rows = q.query_map([int(function)], |r| Ok((r.get(0)?, r.get(1)?)))?;
        Ok(rows.collect::<rusqlite::Result<_>>()?)
    }

    /// Opens finished tasks of a stage again.
    pub fn redo(&self, stage: &str) -> Result<()> {
        self.db.execute("update tasks set state = 'open', tries = 0 where stage = ?1", [stage])?;
        Ok(())
    }

    /// Stage -> (open, done).
    pub fn progress(&self) -> Result<BTreeMap<String, (u64, u64)>> {
        let mut q =
            self.db.prepare("select stage, sum(state != 'done'), sum(state = 'done') from tasks group by stage")?;
        let rows = q.query_map([], |r| {
            Ok((r.get(0)?, (r.get::<_, i64>(1)?.cast_unsigned(), r.get::<_, i64>(2)?.cast_unsigned())))
        })?;
        Ok(rows.collect::<rusqlite::Result<_>>()?)
    }

    // ----- files -----

    /// The folder of a function, relative to that of the store.
    pub fn folder(f: &FunctionRow) -> PathBuf {
        let name: String =
            f.name.chars().take(48).map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
        PathBuf::from("functions").join(format!("{:x}_{name}", f.addr))
    }

    /// Hands over all files that belong to the analysis, with `extra` ones, and gives back the manifest, which names them with
    /// their hashes. Everything comes from the database.
    fn files(
        &self,
        tool: &str,
        extra: &[(&str, String)],
        each: &mut dyn FnMut(&Path, &[u8]) -> Result<()>,
    ) -> Result<Manifest> {
        let sample = self.sample()?.ok_or_else(|| Error("no sample".into()))?;
        let mut m = Manifest {
            format: "firefly-manifest/1".into(),
            tool: tool.into(),
            sample,
            levels: BTreeMap::new(),
            functions: Vec::new(),
            files: BTreeMap::new(),
        };
        let mut put = |m: &mut Manifest, path: &Path, data: &[u8]| {
            m.files.insert(slashes(path), sha256(data));
            each(path, data)
        };
        for (name, body) in extra {
            put(&mut m, Path::new(name), body.as_bytes())?;
        }
        for f in self.functions()? {
            let mut entry = Entry {
                addr: format!("{:#x}", f.addr),
                name: f.name.clone(),
                status: f.status,
                reason: f.reason.clone(),
                level: None,
                source: None,
                folder: None,
            };
            if let Some(original) = &f.original {
                let folder = Self::folder(&f);
                entry.folder = Some(folder.to_string_lossy().into_owned());
                put(&mut m, &folder.join("original.ffir"), original.as_bytes())?;
                if let Some(r) = self.current(f.addr)? {
                    entry.level = Some(r.level);
                    entry.source = Some(r.source.clone());
                    *m.levels.entry(r.level.word().into()).or_default() += 1;
                    put(&mut m, &folder.join("simplified.ffir"), r.text.as_bytes())?;
                    put(&mut m, &folder.join("change.diff"), diff(original, &r.text).as_bytes())?;
                    if let Some(c) = self.certificate(r.id)? {
                        put(&mut m, &folder.join("proof/certificate.json"), c.as_bytes())?;
                        for (name, text) in self.questions(r.id)? {
                            let name = Path::new(&name).file_name().map(PathBuf::from).unwrap_or_default();
                            put(&mut m, &folder.join("proof").join(name), text.as_bytes())?;
                        }
                    }
                }
            }
            m.functions.push(entry);
        }
        Ok(m)
    }

    /// Writes all files, and at last `MANIFEST.json`.
    pub fn export(&self, tool: &str, extra: &[(&str, String)]) -> Result<Manifest> {
        let m = self.files(tool, extra, &mut |path, data| {
            let full = self.dir.join(path);
            // A file that is as it should be is left alone.
            if holds(&full, data) {
                return Ok(());
            }
            if let Some(p) = full.parent() {
                fs::create_dir_all(p).map_err(|e| at(p, e))?;
            }
            write_atomic(&full, data)
        })?;
        self.sweep(&m)?;
        write_atomic(&self.dir.join("MANIFEST.json"), &pretty(&m)?)?;
        Ok(m)
    }

    /// How many files belong to the analysis, and those that are missing or are not what the database gives.
    pub fn compare(&self, tool: &str, extra: &[(&str, String)]) -> Result<(usize, Vec<String>)> {
        let mut other = Vec::new();
        let m = self.files(tool, extra, &mut |path, data| {
            if !holds(&self.dir.join(path), data) {
                other.push(slashes(path));
            }
            Ok(())
        })?;
        if !holds(&self.dir.join("MANIFEST.json"), &pretty(&m)?) {
            other.push("MANIFEST.json".into());
        }
        Ok((m.files.len() + 1, other))
    }

    /// Removes files in the folders of functions that belong to an earlier state: proofs of a form that was
    /// replaced. Only files that Firefly writes there are touched.
    fn sweep(&self, m: &Manifest) -> Result<()> {
        let ours = |name: &str| {
            matches!(name, "original.ffir" | "simplified.ffir" | "change.diff" | "certificate.json")
                || name.ends_with(".smt2")
                || name.ends_with(".new")
        };
        for f in m.functions.iter().filter_map(|f| f.folder.as_ref()) {
            for dir in [PathBuf::from(f), Path::new(f).join("proof")] {
                let Ok(entries) = fs::read_dir(self.dir.join(&dir)) else { continue };
                for e in entries.flatten() {
                    let name = e.file_name().to_string_lossy().into_owned();
                    let known = m.files.contains_key(&slashes(&dir.join(&name)));
                    if !known && ours(&name) && e.file_type().is_ok_and(|t| t.is_file()) {
                        fs::remove_file(e.path()).map_err(|x| at(&e.path(), x))?;
                    }
                }
            }
        }
        Ok(())
    }
}

/// Whether a file has these bytes. Somebody else may have made it: a pipe or a file without an end is not read.
fn holds(path: &Path, data: &[u8]) -> bool {
    let whole = |m: &fs::Metadata| m.is_file() && m.len() == data.len() as u64;
    fs::symlink_metadata(path).is_ok_and(|m| whole(&m)) && fs::read(path).is_ok_and(|d| d == data)
}

fn slashes(p: &Path) -> String {
    p.components().map(|c| c.as_os_str().to_string_lossy()).collect::<Vec<_>>().join("/")
}

fn pretty<T: Serialize>(v: &T) -> Result<Vec<u8>> {
    let mut out = serde_json::to_vec_pretty(v)?;
    out.push(b'\n');
    Ok(out)
}

/// `MANIFEST.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Manifest {
    pub format: String,
    /// The program and version that wrote it.
    pub tool: String,
    pub sample: Sample,
    /// How many functions have a simplified form, by how sure it is.
    pub levels: BTreeMap<String, u32>,
    pub functions: Vec<Entry>,
    /// Path (with `/`) -> SHA-256.
    pub files: BTreeMap<String, String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Entry {
    pub addr: String,
    pub name: String,
    pub status: Status,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    /// Of the simplified form.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub level: Option<Level>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub folder: Option<String>,
}

/// The difference between two texts in the unified form.
pub fn diff(a: &str, b: &str) -> String {
    similar::TextDiff::from_lines(a, b).unified_diff().context_radius(3).header("original", "simplified").to_string()
}

#[cfg(test)]
mod tests;
