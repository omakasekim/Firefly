//! From a sample to a finished analysis: the list of what is left to do, several workers, the built-in simplifier,
//! and agents if there are any.
//!
//! Every piece of work ends in one transaction of the store. A run that was stopped, at whatever moment, goes on
//! with the pieces that are missing.

use std::collections::{BTreeMap, BTreeSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use firefly_ir::{Abi, Block, Expr, Function, Term, text};
use firefly_lift::{CallSite, Edge, Image, Limits, TRAP_HOLE};
use firefly_prove::{Certificate, Error as ProveError};
use firefly_store::{Call, Exchange, Flow, FunctionRow, Level, NewRewrite, Rejected, Rewrite, Status, Store, Task};
use firefly_triage::Triage;
use serde::{Deserialize, Serialize};

use crate::agent::{Agent, Trouble};
use crate::builtin::builtin;
use crate::cname::{self, CName, Whose};
use crate::contract::{self, Before, Proposal, Role};
use crate::gate::{self, Judged, Proven, Settings};
use crate::known::known;
use crate::pseudo::{self, Callee, Calls, Names};
use crate::sample::{self, Loaded};
use crate::text::{count, short};

/// A piece of work during which the whole program ended this many times is left out of one run, so that this run
/// can end with a report. The next one tries it again: it may have been somebody who killed the program.
const TRIES: u32 = 3;
/// An agent that failed this many times in a row is not asked again in this run.
const PATIENCE: u32 = 3;
/// Functions with fewer nodes than this are not shown to a simplifying agent.
const SMALL: usize = 12;

pub const BUILTIN: &str = "builtin";
/// How the assumption about places that are not modelled begins.
pub const HOLES: &str = "no run reaches the places that are not modelled";

pub struct Plan {
    pub dir: PathBuf,
    /// Names or addresses. Empty: all.
    pub functions: Vec<String>,
    /// No more functions than this.
    pub limit: Option<usize>,
    pub jobs: usize,
    pub settings: Settings,
    pub take_bounded: bool,
    /// Lift functions with instructions that are not modelled, and say so.
    pub holes: bool,
    /// Simplify again what was simplified in an earlier run.
    pub again: bool,
    pub agents: BTreeMap<&'static str, Agent>,
    /// Answers of a simplifying agent for one function.
    pub attempts: u32,
    /// Calls of agents in this run.
    pub calls: u32,
    pub total: Option<Duration>,
    /// YARA rules: a name for messages, and the text.
    pub rules: Vec<(String, String)>,
    pub cancel: Arc<AtomicBool>,
}

/// Why a run ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ended {
    Done,
    /// Something is left to do: it was stopped, or out of time or of calls.
    Open,
}

struct Shared<'a> {
    store: Mutex<Store>,
    plan: &'a Plan,
    settings: Settings,
    names: Names,
    triage: Triage,
    deadline: Option<Instant>,
    calls: Mutex<u32>,
    say: &'a (dyn Fn(&str) + Sync),
    /// An error that ends the whole run.
    fatal: Mutex<Option<String>>,
    /// Failures in a row of each role; `u32::MAX`: not asked any more.
    failures: Mutex<[u32; 3]>,
}

impl Shared<'_> {
    fn store(&self) -> MutexGuard<'_, Store> {
        // Every change is a transaction: a panic elsewhere leaves nothing half done.
        self.store.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn failures(&self) -> MutexGuard<'_, [u32; 3]> {
        self.failures.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn stopped(&self) -> bool {
        self.plan.cancel.load(Ordering::Relaxed)
            || self.deadline.is_some_and(|d| Instant::now() > d)
            || self.fatal.lock().unwrap_or_else(PoisonError::into_inner).is_some()
    }

    fn fail(&self, e: String) {
        self.fatal.lock().unwrap_or_else(PoisonError::into_inner).get_or_insert(e);
    }
}

fn row(f: &firefly_lift::Found) -> FunctionRow {
    FunctionRow {
        addr: f.addr,
        name: short(&f.name, 300),
        size: f.size,
        how: f.how.to_string(),
        status: Status::Found,
        reason: None,
        original: None,
        assumptions: vec![],
    }
}

/// Lifts a function. With `holes`, one that has places that are not modelled is lifted with these left out, and
/// an assumption says so.
pub fn lift(image: &Image, addr: u64, holes: bool) -> Result<firefly_lift::Lifted, firefly_lift::Refusal> {
    let whole = firefly_lift::lift(image, addr, &Limits::default());
    let Err(first) = whole else { return whole };
    if !holes {
        return Err(first);
    }
    let limits = Limits { holes: true, ..Limits::default() };
    let mut l = firefly_lift::lift(image, addr, &limits).map_err(|_| first)?;
    let list: Vec<String> = l.holes.iter().take(5).map(ToString::to_string).collect();
    let more = l.holes.len().saturating_sub(list.len());
    let more = if more > 0 { format!("; and {more} more") } else { String::new() };
    l.assumptions.push(format!("{HOLES}: {}{more}", list.join("; ")));
    Ok(l)
}

/// Whether some way leads to a place that is not modelled.
pub fn has_hole(f: &Function) -> bool {
    f.blocks.iter().any(|b| b.term == Some(firefly_ir::Term::Trap(TRAP_HOLE)))
}

/// What the lift assumed and what the comparison assumed. If the simplified function was proven to be the same and
/// has no place that is not modelled, the original does not reach one either.
pub fn assumptions(f: &FunctionRow, r: Option<&Rewrite>) -> Vec<String> {
    let clean = r.is_some_and(|r| r.level == Level::Proven && text::parse(&r.text).is_ok_and(|f| !has_hole(&f)));
    let mut out: Vec<String> = f.assumptions.iter().filter(|a| !(clean && a.starts_with(HOLES))).cloned().collect();
    // The lift and the proof both assume this, in other words.
    let memory = firefly_prove::Assumption::Memory.to_string();
    let said = out.iter().any(|a| a.starts_with("No access to memory faults"));
    for a in r.iter().flat_map(|r| &r.assumptions).filter(|a| !(said && **a == memory)) {
        if !out.contains(a) {
            out.push(a.clone());
        }
    }
    out
}

fn flows(image: &Image, addr: u64, holes: bool) -> Vec<Flow> {
    let Ok(c) = firefly_lift::cfg(image, addr, &Limits { holes, ..Limits::default() }) else { return vec![] };
    let edge = |from: u64, e: &Edge| match e {
        Edge::Block(a) => Flow { from, to: Some(*a), kind: "block".into() },
        Edge::Tail(a) => Flow { from, to: Some(*a), kind: "tail".into() },
        Edge::Computed => Flow { from, to: None, kind: "computed".into() },
        Edge::Unknown => Flow { from, to: None, kind: "unknown".into() },
    };
    c.blocks.iter().flat_map(|b| b.next.iter().map(|e| edge(b.addr, e))).collect()
}

/// What the C text has to know of a place in the file besides the functions that are analysed.
#[derive(Debug, Serialize, Deserialize)]
struct Place {
    /// What the function there, or the one whose address is kept there, is called in the C text.
    c: String,
    /// The name of a function from outside.
    import: Option<String>,
}

/// All functions from outside, with their stubs at these addresses, and those of the file that have another name in the C text.
fn places(image: &Image, stubs: &[u64]) -> BTreeMap<u64, Place> {
    let mut names = cname::Names::default();
    for i in &image.imports {
        names.add(&i.name, Whose::Outside(i.library.as_ref().map(|l| l.to_ascii_lowercase())));
    }
    let named = image.symbols.iter().map(|s| s.addr).chain(image.exports.iter().map(|e| e.addr));
    let named = named.filter(|a| image.import_at_stub(*a).is_none());
    let named: BTreeMap<u64, &str> = named.filter_map(|a| Some((a, image.name_at(a)?))).collect();
    for (a, name) in &named {
        names.add(name, Whose::At(*a));
    }
    let mut out = BTreeMap::new();
    for (a, name) in named {
        let c = names.name(name, a).to_string();
        if c != name {
            out.insert(a, Place { c, import: None });
        }
    }
    let slots = image.imports.iter().filter_map(|i| Some((i.slot?, &*i.name)));
    let stubs = stubs.iter().filter_map(|a| Some((*a, image.import_at_stub(*a)?)));
    for (a, name) in slots.chain(stubs) {
        out.insert(a, Place { c: names.name(name, a).to_string(), import: Some(name.into()) });
    }
    out
}

fn places_as_text(image: &Image, all: &[firefly_lift::Found]) -> Result<String, String> {
    let stubs: Vec<u64> = all.iter().filter(|f| f.stub).map(|f| f.addr).collect();
    serde_json::to_string(&places(image, &stubs)).map_err(|e| e.to_string())
}

/// Keeps what the C text has to know of the file.
pub fn remember(store: &Store, image: &Image) -> Result<(), String> {
    let text = places_as_text(image, &firefly_lift::functions(image))?;
    store.set_meta("places", &text).map_err(|e| e.to_string())
}

/// What an analysis says about its sample and is not so. All that comes neither from the simplifier nor from an agent is made
/// once more.
pub fn compare(store: &Store, sample: &Loaded) -> Result<Vec<String>, String> {
    let text = |e: firefly_store::Error| e.to_string();
    let image = &*sample.image;
    let all = firefly_lift::functions(image);
    let mut out = Vec::new();
    if store.meta("places").map_err(text)? != Some(places_as_text(image, &all)?) {
        out.push("the names in the C text are others than in the sample".into());
    }
    // Read from text like the other one: that can change the last digit of a number.
    let now = serde_json::to_string(&crate::triage::run(sample, vec![])).map_err(|e| e.to_string())?;
    let mut now: Triage = serde_json::from_str(&now).map_err(|e| e.to_string())?;
    let mut there = stored_triage(store)?.unwrap_or_default();
    if there.yara.take().is_some() {
        // The rules are not at hand, and they add to these.
        for t in [&mut now, &mut there] {
            t.findings.clear();
            t.notes.clear();
        }
    }
    if there != now {
        out.push("what the analysis says about the file as a whole is not so in the sample".into());
    }
    let found: BTreeMap<u64, _> = all.into_iter().map(|f| (f.addr, f)).collect();
    let sorted = |mut c: Vec<Call>| {
        c.sort_by(|a, b| (a.site, a.to, &a.name).cmp(&(b.site, b.to, &b.name)));
        c
    };
    let mut calls: BTreeMap<u64, Vec<Call>> = BTreeMap::new();
    store.calls().map_err(text)?.into_iter().for_each(|c| calls.entry(c.from).or_default().push(c));
    for f in store.functions().map_err(text)? {
        let mut wrong = |what: &str| out.push(format!("{:#x} {}: {what}", f.addr, short(&f.name, 80)));
        let there = calls.remove(&f.addr).unwrap_or_default();
        let Some(known) = found.get(&f.addr).cloned().or_else(|| sample::unlisted(image, f.addr)) else {
            wrong("the sample has no code there");
            continue;
        };
        let known = row(&known);
        // One that was refused was refused without holes too.
        let (now, flow, called) = match f.status {
            Status::Found => (known, vec![], vec![]),
            s => {
                let (now, flow, called, _) = lifted(image, known, s == Status::Lifted);
                (now, flow, called)
            }
        };
        if (now.status, &now.original) != (f.status, &f.original) {
            wrong("the sample lifts to something else");
        } else if now != f {
            wrong("its name, size, reason or assumptions are others in the sample");
        } else if flow != store.flows(f.addr).map_err(text)? || sorted(called) != sorted(there) {
            wrong("it has other calls or another graph in the sample");
        }
    }
    if !calls.is_empty() {
        out.push("there are calls of functions that the analysis does not have".into());
    }
    Ok(out)
}

/// The function at an address, as others call it.
fn called(places: &BTreeMap<u64, Place>, addr: u64, name: &str, abi: Abi) -> Callee {
    let place = places.get(&addr);
    Callee {
        name: place.and_then(|p| CName::stored(&p.c, addr)).unwrap_or_else(|| CName::new(name, addr)),
        shape: place.and_then(|p| known(p.import.as_ref()?, abi)),
    }
}

/// Those whose address is kept somewhere, by that place.
fn imports(places: &BTreeMap<u64, Place>, abi: Abi) -> BTreeMap<u64, Callee> {
    let import = |(a, p): (&u64, &Place)| Some((*a, called(places, *a, p.import.as_ref()?, abi)));
    places.iter().filter_map(import).collect()
}

/// The names of all functions that are known, what they take and what they give back.
pub fn names(store: &Store) -> firefly_store::Result<Names> {
    let mut names = Names::default();
    let functions = store.functions()?;
    // It is the same for all of them.
    let one = functions.iter().find_map(|f| text::parse(f.original.as_deref()?).ok());
    let abi = one.map_or(Abi::SysV, |f| f.abi);
    let places: BTreeMap<u64, Place> =
        store.meta("places")?.and_then(|t| serde_json::from_str(&t).ok()).unwrap_or_default();
    for c in store.calls()? {
        if let (Some(to), Some(name)) = (c.to, c.name) {
            names.functions.insert(to, called(&places, to, &name, abi));
        }
    }
    names.imports = imports(&places, abi);
    let simpler: BTreeMap<u64, String> =
        store.rewrites()?.into_iter().filter(|r| r.current).map(|r| (r.function, r.text)).collect();
    let mut read = Vec::new();
    let mut sizes = Vec::new();
    for f in functions {
        sizes.push((f.addr, f.size));
        let original = f.original.as_deref().and_then(|t| text::parse(t).ok());
        names.calls.extend(original.iter().map(|o| (f.addr, Calls::of(o))));
        let now = simpler.get(&f.addr).map_or(original, |t| text::parse(t).ok());
        read.extend(now.map(|x| (f.addr, x)));
        names.functions.insert(f.addr, Callee { shape: None, ..called(&places, f.addr, &f.name, abi) });
    }
    if let Ok(Some(t)) = stored_triage(store) {
        names.notes = crate::triage::notes(&t, &sizes);
    }
    // Twice, so that one that only hands on what it gets is known from what its callee takes.
    for _ in 0..2 {
        let shapes: Vec<_> = read.iter().map(|(a, f)| (*a, pseudo::shape(f, &names))).collect();
        for (a, shape) in shapes {
            if let Some(c) = names.functions.get_mut(&a) {
                c.shape = Some(shape);
            }
        }
    }
    Ok(names)
}

fn stack_arguments(store: &Store) -> firefly_store::Result<BTreeMap<u64, u32>> {
    let mut out = BTreeMap::new();
    for f in store.functions()? {
        // Where a part is not modelled it may take more.
        if let Some(l) = f.original.as_deref().and_then(|t| text::parse(t).ok()).filter(|l| !has_hole(l))
            && let Some(n) = firefly_simplify::stack_arguments(&l)
        {
            out.insert(f.addr, n);
        }
    }
    Ok(out)
}

/// What the triage found in an earlier run. One of another version that cannot be read is made anew.
pub fn stored_triage(store: &Store) -> Result<Option<Triage>, String> {
    let t = store.meta("triage").map_err(|e| e.to_string())?;
    Ok(t.and_then(|t| serde_json::from_str(&t).ok()))
}

/// Does all that is left to do.
pub fn run(sample: &Loaded, plan: &Plan, say: &(dyn Fn(&str) + Sync)) -> Result<Ended, String> {
    let text = |e: firefly_store::Error| e.to_string();
    let version = plan.settings.solver.version().map_err(|e| e.to_string())?;
    let rows = choose(sample, plan)?;
    let mut chosen: BTreeSet<u64> = rows.iter().map(|r| r.addr).collect();
    let mut store = Store::open(&plan.dir, &sample.about).map_err(text)?;
    if !store.functions().map_err(text)?.is_empty() {
        // It need not be ours: anybody can put one next to a sample.
        say(&format!("going on with the analysis in {}", plan.dir.display()));
    }
    store.set_meta("solver", &version).map_err(text)?;
    remember(&store, &sample.image)?;
    add(&mut store, &rows).map_err(text)?;
    if plan.again {
        for stage in ["simplify", "agent", "annotate", "review"] {
            store.redo(stage).map_err(text)?;
        }
    }
    let triage = match stored_triage(&store)?.filter(|_| !plan.again && plan.rules.is_empty()) {
        Some(t) => t,
        None => {
            say("looking at the file");
            let t = crate::triage::run(sample, plan.rules.clone());
            store.set_meta("triage", &serde_json::to_string(&t).map_err(|e| e.to_string())?).map_err(text)?;
            t
        }
    };
    let mut shared = Shared {
        store: Mutex::new(store),
        plan,
        settings: Settings {
            cancel: Some(plan.cancel.clone()),
            image: Some(sample.image.clone()),
            ..plan.settings.clone()
        },
        names: Names::default(),
        triage,
        deadline: plan.total.map(|t| Instant::now() + t),
        calls: Mutex::new(plan.calls),
        say,
        fatal: Mutex::new(None),
        failures: Mutex::new([0; 3]),
    };
    let image = &*sample.image;
    stage(&shared, "lift", &|s, t| lift_one(s, image, t));
    // Behind jumps that are hidden, only the lifted code shows what is called.
    while plan.functions.is_empty() && plan.limit.is_none() {
        let mut store = shared.store();
        let called: BTreeSet<u64> = store.calls().map_err(text)?.iter().filter_map(|c| c.to).collect();
        let more = called.difference(&chosen).filter(|a| image.import_at_stub(**a).is_none());
        let more: Vec<FunctionRow> = more.filter_map(|a| sample::unlisted(image, *a)).map(|f| row(&f)).collect();
        if more.is_empty() {
            break;
        }
        chosen.extend(more.iter().map(|f| f.addr));
        add(&mut store, &more).map_err(text)?;
        drop(store);
        stage(&shared, "lift", &|s, t| lift_one(s, image, t));
    }
    let lifted: Vec<u64> = {
        let store = shared.store();
        let all = store.functions().map_err(text)?;
        all.iter().filter(|f| f.status == Status::Lifted && chosen.contains(&f.addr)).map(|f| f.addr).collect()
    };
    // What there is to do is written down also when the time is over by now. Otherwise nothing would be left, and this
    // would look like the end.
    shared.store().plan("simplify", &lifted).map_err(text)?;
    if !shared.stopped() {
        let known = names(&shared.store()).map_err(text)?;
        shared.names = known;
        let known = stack_arguments(&shared.store()).map_err(text)?;
        shared.settings.callee_args = known;
        stage(&shared, "simplify", &simplify_one);
    }
    let mut stages = vec!["lift", "simplify"];
    for (role, name, work) in [
        (Role::Simplifier, "agent", &agent_one as &(dyn Fn(&Shared, &Task) -> Done + Sync)),
        (Role::Annotator, "annotate", &annotate_one),
        (Role::Reviewer, "review", &review_one),
    ] {
        if plan.agents.contains_key(role.name()) {
            shared.store().plan(name, &lifted).map_err(text)?;
            stage(&shared, name, work);
            stages.push(name);
        }
    }
    if let Some(e) = shared.fatal.lock().unwrap_or_else(PoisonError::into_inner).take() {
        return Err(e);
    }
    // What an earlier run left to an agent that this one does not have is not its work.
    let left = shared.store().progress().map_err(text)?;
    let open = stages.iter().any(|s| left.get(*s).is_some_and(|p| p.0 > 0));
    Ok(if open { Ended::Open } else { Ended::Done })
}

/// Adds functions to the list, and to the work.
fn add(store: &mut Store, rows: &[FunctionRow]) -> firefly_store::Result<()> {
    store.add_functions(rows)?;
    store.plan("lift", &rows.iter().map(|r| r.addr).collect::<Vec<_>>())
}

/// Which functions are looked at, by address.
fn choose(sample: &Loaded, plan: &Plan) -> Result<Vec<FunctionRow>, String> {
    let mut found: Vec<firefly_lift::Found> = if plan.functions.is_empty() {
        firefly_lift::functions(&sample.image).into_iter().filter(|f| !f.stub).collect()
    } else {
        plan.functions.iter().map(|f| sample::find(&sample.image, f)).collect::<Result<_, _>>()?
    };
    if found.is_empty() {
        let notes = sample.image.notes.iter().map(|n| short(n, 200)).collect::<Vec<_>>().join("; ");
        return Err(format!(
            "no function was found in {}{}{notes}. An address can be given with --function 0x...",
            sample.about.name,
            if notes.is_empty() { "" } else { ": " }
        ));
    }
    if let Some(n) = plan.limit {
        found.truncate(n);
    }
    Ok(found.iter().map(row).collect())
}

/// What became of a task.
enum Done {
    Finished(String),
    /// To be done in a later run.
    Later(String),
    /// Left out of this run, because the program keeps ending during this work.
    LeftOut,
}

type Work<'a> = &'a (dyn Fn(&Shared, &Task) -> Done + Sync);

fn stage(s: &Shared, name: &str, work: Work) {
    let total = match s.store().progress() {
        Ok(p) => p.get(name).map_or(0, |p| p.0) as usize,
        Err(e) => return s.fail(e.to_string()),
    };
    if total == 0 || s.stopped() {
        return;
    }
    let what = match name {
        "lift" => "lifting",
        "simplify" => "simplifying and checking",
        "agent" => "asking the simplifying agent about",
        "annotate" => "asking the annotating agent about",
        _ => "asking the reviewing agent about",
    };
    (s.say)(&format!("{what} {}", count(total, "function")));
    let later = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..s.plan.jobs.clamp(1, total) {
            scope.spawn(|| {
                while !s.stopped() {
                    let task = match s.store().take(name) {
                        Ok(Some(t)) => t,
                        Ok(None) => return,
                        Err(e) => return s.fail(e.to_string()),
                    };
                    let done = if task.tries > TRIES {
                        Done::LeftOut
                    } else {
                        // One function that brings out a mistake of ours must not take the others along.
                        catch_unwind(AssertUnwindSafe(|| work(s, &task))).unwrap_or_else(|_| {
                            Done::Finished("an internal error: please report it with the function".into())
                        })
                    };
                    match done {
                        Done::Finished(note) => {
                            if let Err(e) = s.store().finish(&task, &note) {
                                s.fail(e.to_string());
                            }
                        }
                        // Not before the end of the stage: it would be taken again at once.
                        Done::LeftOut => {
                            (s.say)(&format!(
                                "  {:#x}: left out, because the program ended {TRIES} times during this work; the \
                                 next run tries it again",
                                task.function
                            ));
                            let task = Task { tries: 0, ..task };
                            later.lock().unwrap_or_else(PoisonError::into_inner).push((task, String::new()));
                        }
                        Done::Later(note) => {
                            later.lock().unwrap_or_else(PoisonError::into_inner).push((task, note));
                        }
                    }
                }
            });
        }
    });
    for (task, note) in later.into_inner().unwrap_or_else(PoisonError::into_inner) {
        // It was not the fault of the function.
        let task = Task { tries: task.tries.saturating_sub(1), ..task };
        if let Err(e) = s.store().reopen(&task, &note) {
            s.fail(e.to_string());
        }
    }
}

/// Lifts a function and stores it with its graph, or why it was refused.
pub fn store_lifted(
    store: &mut Store,
    image: &Image,
    found: &firefly_lift::Found,
    holes: bool,
) -> Result<Option<String>, String> {
    let known = row(found);
    store.add_functions(std::slice::from_ref(&known)).map_err(|e| e.to_string())?;
    let (row, flow, calls, why) = lifted(image, known, holes);
    store.set_lifted(&row, &flow, &calls).map_err(|e| e.to_string())?;
    Ok(why)
}

/// What is stored of a function, and why it was refused.
fn lifted(image: &Image, known: FunctionRow, holes: bool) -> (FunctionRow, Vec<Flow>, Vec<Call>, Option<String>) {
    let l = match lift(image, known.addr, holes) {
        Ok(l) => l,
        Err(e) => {
            let why = short(&e.to_string(), 500);
            let row = FunctionRow { status: Status::Refused, reason: Some(why.clone()), ..known };
            return (row, vec![], vec![], Some(why));
        }
    };
    let call = |c: &CallSite| Call {
        from: known.addr,
        site: c.addr,
        to: c.target,
        name: c.name.as_ref().map(|n| short(n, 300)),
        tail: c.tail,
    };
    let calls = l.calls.iter().map(call).collect();
    let flow = flows(image, known.addr, !l.holes.is_empty());
    let row = FunctionRow {
        status: Status::Lifted,
        original: Some(l.function.to_string()),
        assumptions: l.assumptions,
        ..known
    };
    (row, flow, calls, None)
}

fn lift_one(s: &Shared, image: &Image, t: &Task) -> Done {
    let known = match s.store().function(t.function) {
        Ok(Some(f)) => f,
        Ok(None) => return Done::Finished("not a known function".into()),
        Err(e) => {
            s.fail(e.to_string());
            return Done::Later(String::new());
        }
    };
    // Without the lock: others can go on meanwhile.
    let (row, flow, calls, why) = lifted(image, known, s.plan.holes);
    if let Some(why) = why {
        (s.say)(&format!("  {}: not lifted: {why}", row.name));
    }
    if let Err(e) = s.store().set_lifted(&row, &flow, &calls) {
        s.fail(e.to_string());
        return Done::Later(String::new());
    }
    Done::Finished(String::new())
}

/// What the text of a single function needs besides itself: the names of those that it calls, if there is a file, and what
/// they got before it was simplified.
pub fn callees(image: Option<&Image>, original: &Function, f: &Function) -> Names {
    let calls = BTreeMap::from([(f.addr, Calls::of(original))]);
    let Some(image) = image else { return Names { calls, ..Names::default() } };
    let to = |b: &Block| match b.term {
        Some(Term::Call(Expr::Const(_, a), _)) => Some(a as u64),
        _ => None,
    };
    let all: Vec<u64> = f.blocks.iter().filter_map(to).chain([f.addr]).collect();
    let places = places(image, &all);
    let callee = |a: &u64| Some((*a, called(&places, *a, image.name_at(*a)?, image.abi)));
    Names {
        functions: all.iter().filter_map(callee).collect(),
        imports: imports(&places, image.abi),
        calls,
        ..Names::default()
    }
}

/// The proven form of a function, if there is one.
pub fn proven(store: &Store, addr: u64) -> Result<Option<Proven>, String> {
    let known = store.function(addr).map_err(|e| e.to_string())?;
    if known.is_none_or(|f| f.status != Status::Lifted) {
        return Ok(None);
    }
    current(store, addr).map(|c| c.proven)
}

/// A lifted function and its current form.
struct Current {
    row: FunctionRow,
    original: Function,
    rewrite: Option<Rewrite>,
    now: Function,
    proven: Option<Proven>,
}

fn current(store: &Store, addr: u64) -> Result<Current, String> {
    let row = store.function(addr).map_err(|e| e.to_string())?.ok_or("not a known function")?;
    let text = row.original.as_deref().ok_or("the function was not lifted")?;
    let original = text::parse(text).map_err(|e| format!("the stored function cannot be read: {e}"))?;
    let rewrite = store.current(addr).map_err(|e| e.to_string())?;
    let mut now = original.clone();
    let mut proven = None;
    if let Some(r) = &rewrite {
        now = text::parse(&r.text).map_err(|e| format!("the stored function cannot be read: {e}"))?;
        if r.level == Level::Proven
            && let Some(c) = store.certificate(r.id).map_err(|e| e.to_string())?
        {
            let certificates: Vec<Certificate> = serde_json::from_str(&c).map_err(|e| e.to_string())?;
            proven = Some(Proven { function: now.clone(), assumptions: r.assumptions.clone(), certificates });
        }
    }
    Ok(Current { row, original, rewrite, now, proven })
}

/// Stores a judged rewrite, or why it was refused.
pub fn keep(
    store: &mut Store,
    addr: u64,
    j: &Judged,
    source: &str,
    patterns: &[String],
    summary: &str,
    take_bounded: bool,
) -> Result<(), String> {
    let form = j.function.to_string();
    let e = |e: firefly_store::Error| e.to_string();
    if j.level != Some(Level::Proven) {
        // Also kept as refused: the log says what was tried.
        let outcome = if j.refuted.is_some() { "refuted" } else { "unknown" };
        let r = Rejected {
            function: addr,
            source: source.into(),
            text: form.clone(),
            outcome: outcome.into(),
            why: j.why(),
            created: 0,
        };
        if j.refuted.is_some() || !(j.level == Some(Level::Bounded) && take_bounded) {
            store.reject(&r).map_err(e)?;
        }
    }
    let Some(level) = j.level else { return Ok(()) };
    let packed = if level == Level::Proven { Some(gate::pack(&j.certificates)?) } else { None };
    let new = NewRewrite {
        function: addr,
        level,
        text: &form,
        source,
        patterns,
        summary,
        assumptions: &j.assumptions,
        limit: j.limit.as_deref(),
        runs: j.runs,
        certificate: packed.as_ref().map(|p| (p.0.as_str(), p.1.as_slice())),
        take_bounded,
    };
    store.add_rewrite(&new).map_err(e)?;
    Ok(())
}

fn sizes(a: &Function, b: &Function) -> String {
    let (a, b) = (firefly_simplify::size(a), firefly_simplify::size(b));
    format!("blocks {} -> {}, expression nodes {} -> {}", a.blocks, b.blocks, a.nodes, b.nodes)
}

fn simplify_one(s: &Shared, t: &Task) -> Done {
    let read = current(&s.store(), t.function);
    let c = match read {
        Ok(c) => c,
        Err(e) => return Done::Finished(e),
    };
    let built = match builtin(&c.original, &s.settings) {
        Ok(b) => b,
        Err(ProveError::Cancelled) => return Done::Later("stopped".into()),
        Err(ProveError::Input(e)) => return Done::Finished(e),
        Err(ProveError::Solver(e)) => {
            s.fail(e.clone());
            return Done::Later(e);
        }
    };
    let Some(b) = built else {
        (s.say)(&format!("  {}: nothing to simplify", c.row.name));
        return Done::Finished("nothing to simplify".into());
    };
    let j = &b.judged;
    let kept = {
        let mut store = s.store();
        let wrong = b.wrong.iter().filter(|w| j.refuted.is_none() || w.function != j.function);
        let mut all = wrong.map(|w| (w, false)).chain([(j, true)]);
        all.try_for_each(|(j, last)| {
            let patterns: &[String] = if last { &b.patterns } else { &[] };
            keep(&mut store, t.function, j, BUILTIN, patterns, "", last && s.plan.take_bounded)
        })
    };
    if let Err(e) = kept {
        s.fail(e.clone());
        return Done::Later(e);
    }
    if !b.wrong.is_empty() {
        (s.say)(&format!(
            "  {}: the check refuted a form that the built-in simplifier made. That is a mistake in Firefly: please \
             report it with the function",
            c.row.name
        ));
    }
    let word = j.word();
    (s.say)(&match j.level {
        Some(Level::Proven) => {
            // What was undone, and why it is not simpler still.
            let more = [b.patterns.join(", "), short(&j.why(), 200)];
            let more: String = more.iter().filter(|m| !m.is_empty()).map(|m| format!("; {m}")).collect();
            format!("  {}: proven; {}{more}", c.row.name, sizes(&c.original, &j.function))
        }
        _ => format!("  {}: {word}, not taken: {}", c.row.name, short(&j.why(), 200)),
    });
    Done::Finished(word.into())
}

/// One call of an agent, with its place in the transcript. `Err(None)`: not now, but later.
fn ask(s: &Shared, role: Role, function: u64, prompt: &str) -> Result<(i64, String), Option<String>> {
    let set = |n: u32| std::mem::replace(&mut s.failures()[role as usize], n);
    if s.stopped() || s.failures()[role as usize] == u32::MAX {
        return Err(None);
    }
    let agent = &s.plan.agents[role.name()];
    // Take one from the budget, if there is one.
    let left = {
        let mut calls = s.calls.lock().unwrap_or_else(PoisonError::into_inner);
        let left = *calls > 0;
        *calls = calls.saturating_sub(1);
        left
    };
    if !left {
        if set(u32::MAX) != u32::MAX {
            (s.say)("  the budget of agent calls is used up (--calls); the rest is left for the next run");
        }
        return Err(None);
    }
    let start = Instant::now();
    let answer = agent.ask(prompt, &s.plan.cancel);
    let mut x = Exchange {
        id: 0,
        created: 0,
        role: role.name().into(),
        agent: agent.command.clone(),
        function: Some(function),
        prompt: prompt.into(),
        answer: String::new(),
        outcome: "answered".into(),
        ms: start.elapsed().as_millis() as u64,
    };
    match &answer {
        Ok(a) => x.answer.clone_from(a),
        Err(e) => x.outcome = e.to_string(),
    }
    let id = match s.store().add_exchange(&x) {
        Ok(id) => id,
        Err(e) => {
            s.fail(e.to_string());
            return Err(None);
        }
    };
    match answer {
        Ok(a) => {
            set(0);
            Ok((id, a))
        }
        Err(Trouble::Cancelled) => Err(None),
        Err(Trouble::Unusable(e)) => {
            if set(u32::MAX) != u32::MAX {
                (s.say)(&format!("  {e}"));
            }
            Err(None)
        }
        Err(Trouble::Failed(e)) => {
            let last = s.failures()[role as usize];
            if last == u32::MAX {
                return Err(None);
            }
            set(if last + 1 >= PATIENCE { u32::MAX } else { last + 1 });
            if last + 1 >= PATIENCE {
                (s.say)(&format!("  the {} failed {PATIENCE} times in a row and is not asked again: {e}", role.name()));
                return Err(None);
            }
            Err(Some(e))
        }
    }
}

fn say_outcome(s: &Shared, exchange: i64, outcome: &str) {
    if let Err(e) = s.store().set_outcome(exchange, outcome) {
        s.fail(e.to_string());
    }
}

fn agent_one(s: &Shared, t: &Task) -> Done {
    let read = current(&s.store(), t.function);
    let mut c = match read {
        Ok(c) => c,
        Err(e) => return Done::Finished(e),
    };
    if firefly_simplify::size(&c.now).nodes < SMALL {
        return Done::Finished("small enough".into());
    }
    let mut before: Option<Before> = None;
    let mut note = "no attempt".to_string();
    for _ in 0..s.plan.attempts {
        let prompt = contract::simplifier(&c.now, &facts(s, &c), before.as_ref());
        let (id, answer) = match ask(s, Role::Simplifier, t.function, &prompt) {
            Ok(a) => a,
            Err(None) => return Done::Later("not finished".into()),
            Err(Some(e)) => {
                note = e;
                continue;
            }
        };
        let (function, patterns, summary) = match contract::read_simplifier(&answer) {
            Ok(Proposal::Nothing) => {
                say_outcome(s, id, "nothing to simplify");
                note = "nothing to simplify".into();
                break;
            }
            Ok(Proposal::Change { function, patterns, summary }) => (function, patterns, summary),
            Err(e) => {
                say_outcome(s, id, &format!("malformed: {e}"));
                note.clone_from(&e);
                before = Some(Before { proposal: None, problem: e });
                continue;
            }
        };
        let function = Function { name: c.original.name.clone(), addr: c.original.addr, ..function };
        let form = function.to_string();
        let size = |f: &Function| firefly_simplify::size(f).nodes;
        let refuted = match s.store().refuted(t.function, &form) {
            Ok(r) => r,
            Err(e) => {
                s.fail(e.to_string());
                return Done::Later(String::new());
            }
        };
        let problem = if let Some(why) = refuted {
            format!("this was refused before: {why}")
        } else if size(&function) >= size(&c.now) {
            format!("not simpler: it has {} expression nodes, and the function has {}", size(&function), size(&c.now))
        } else {
            let j = match gate::judge(&c.original, c.proven.as_ref(), &function, &s.settings) {
                Ok(j) => j,
                Err(ProveError::Cancelled) => return Done::Later("stopped".into()),
                Err(ProveError::Solver(e)) => {
                    s.fail(e.clone());
                    return Done::Later(e);
                }
                // Another calling convention, for example.
                Err(ProveError::Input(e)) => {
                    say_outcome(s, id, &format!("malformed: {e}"));
                    note.clone_from(&e);
                    before = Some(Before { proposal: Some(form), problem: e });
                    continue;
                }
            };
            let source = Role::Simplifier.name();
            if let Err(e) = keep(&mut s.store(), t.function, &j, source, &patterns, &summary, s.plan.take_bounded) {
                s.fail(e.clone());
                return Done::Later(e);
            }
            note = j.word().into();
            if j.level == Some(Level::Proven) {
                say_outcome(s, id, "proven");
                (s.say)(&format!("  {}: proven; {}; proposed by the agent", c.row.name, sizes(&c.now, &function)));
                break;
            }
            explain(&j)
        };
        say_outcome(s, id, &problem);
        (s.say)(&format!("  {}: the proposal of the agent was refused: {}", c.row.name, short(&problem, 160)));
        before = Some(Before { proposal: Some(form), problem });
        // Somebody else may have changed it meanwhile: a form taken over MCP.
        if let Ok(new) = current(&s.store(), t.function) {
            c = new;
        }
    }
    Done::Finished(note)
}

/// What an agent is told about a proposal that did not pass.
pub fn explain(j: &Judged) -> String {
    match &j.refuted {
        Some(x) => {
            let mut p = format!("the functions differ: {}\non this input:", x.difference);
            for v in x.input.regs.iter().filter(|v| v.value != 0) {
                p += &format!("\n  {} = {:#x}", v.loc, v.value);
            }
            for (a, b) in x.input.memory.iter().take(32) {
                p += &format!("\n  mem8[{a:#x}] = {b:#x}");
            }
            p + "\n(registers that are not listed are 0)"
        }
        None => format!(
            "there is no proof that it is the same, although {} runs showed no difference: {}. A form that is closer \
             to the function may be provable",
            j.runs,
            j.why()
        ),
    }
}

/// What is known about a function beside its code.
fn facts(s: &Shared, c: &Current) -> Vec<String> {
    let mut out = Vec::new();
    if let Some(r) = &c.rewrite {
        let patterns: String = r.patterns.iter().map(|p| format!(", {p}")).collect();
        out.push(format!("the function was simplified already ({}{patterns})", r.level.word()));
    }
    if let Ok(calls) = s.store().calls() {
        let mut seen = Vec::new();
        for x in calls.iter().filter(|x| x.from == c.row.addr) {
            let known = x.to.and_then(|t| s.names.functions.get(&t)).map(|n| n.name.to_string());
            if let Some(n) = x.name.clone().or(known)
                && !seen.contains(&n)
            {
                match x.to {
                    Some(t) => out.push(format!("{t:#x} is {n}")),
                    None => out.push(format!("a call goes to {n}")),
                }
                seen.push(n);
            }
        }
    }
    out.extend(crate::triage::facts(&s.triage, c.row.addr, c.row.size));
    out.truncate(40);
    out
}

fn annotate_one(s: &Shared, t: &Task) -> Done {
    let read = current(&s.store(), t.function);
    let c = match read {
        Ok(c) => c,
        Err(e) => return Done::Finished(e),
    };
    let prompt = contract::annotator(&pseudo::pseudo_c(&c.now, &s.names), &facts(s, &c));
    let mut note = String::new();
    for _ in 0..2 {
        let (id, answer) = match ask(s, Role::Annotator, t.function, &prompt) {
            Ok(a) => a,
            Err(None) => return Done::Later("not finished".into()),
            Err(Some(e)) => {
                note = e;
                continue;
            }
        };
        match contract::read_annotator(&answer) {
            Ok(r) => {
                let why = r.why.unwrap_or_default();
                let all = [("name", &r.name), ("signature", &r.signature), ("comment", &r.comment)];
                for (kind, text) in all.iter().filter_map(|(k, t)| t.as_ref().map(|t| (k, t))) {
                    let added = s.store().add_note(t.function, kind, text, Role::Annotator.name(), &why);
                    if let Err(e) = added {
                        s.fail(e.to_string());
                        return Done::Later(String::new());
                    }
                }
                say_outcome(s, id, "taken as a guess");
                return Done::Finished(String::new());
            }
            Err(e) => {
                say_outcome(s, id, &format!("malformed: {e}"));
                note = e;
            }
        }
    }
    Done::Finished(note)
}

fn review_one(s: &Shared, t: &Task) -> Done {
    let read = current(&s.store(), t.function);
    let c = match read {
        Ok(c) => c,
        Err(e) => return Done::Finished(e),
    };
    let notes = match s.store().notes() {
        Ok(n) => n,
        Err(e) => {
            s.fail(e.to_string());
            return Done::Later(String::new());
        }
    };
    let open: Vec<_> = notes.into_iter().filter(|n| n.addr == t.function && n.agreed.is_none()).collect();
    if open.is_empty() {
        return Done::Finished("nothing to review".into());
    }
    let list: Vec<_> = open.iter().enumerate().map(|(i, n)| (i + 1, n.kind.clone(), n.text.clone())).collect();
    let prompt = contract::reviewer(&pseudo::pseudo_c(&c.now, &s.names), &list);
    let mut note = String::new();
    for _ in 0..2 {
        let (id, answer) = match ask(s, Role::Reviewer, t.function, &prompt) {
            Ok(a) => a,
            Err(None) => return Done::Later("not finished".into()),
            Err(Some(e)) => {
                note = e;
                continue;
            }
        };
        match contract::read_reviewer(&answer, open.len()) {
            Ok(reviews) => {
                for r in &reviews {
                    if let Err(e) = s.store().review(open[r.note - 1].id, r.agree, &r.why) {
                        s.fail(e.to_string());
                        return Done::Later(String::new());
                    }
                }
                say_outcome(s, id, "taken");
                return Done::Finished(String::new());
            }
            Err(e) => {
                say_outcome(s, id, &format!("malformed: {e}"));
                note = e;
            }
        }
    }
    Done::Finished(note)
}
