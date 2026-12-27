//! Decides whether two functions do the same: with a proof, with an input on which they differ, or not at all.
//!
//! [`check`] is the gate that every rewrite has to pass. It runs both functions on many inputs first
//! ([`concrete`]); then it looks for a proof ([`search`]) in the form of [`proof`], which a small kernel ([`kernel`])
//! turns into questions for an SMT solver. What the search does need not be right. What the kernel does has to be,
//! and the argument for it is in `docs/proof.md`.
//!
//! [`Verdict::Proven`] is said only if the solver refuted every question. A question that runs out of time, or a
//! check of some iterations only, gives [`Verdict::Bounded`] or [`Verdict::Unknown`].

pub mod align;
pub mod bounded;
pub mod certificate;
pub mod concrete;
pub mod cover;
mod explain;
pub mod expr;
pub mod guess;
pub mod kernel;
pub mod mba;
pub mod proof;
pub mod range;
pub mod search;
pub mod solver;
pub mod term;

use std::collections::BTreeMap;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use firefly_ir::{Function, Loc};
use serde::{Deserialize, Serialize};

pub use certificate::Certificate;
pub use concrete::{Input, Stop, Val};
pub use proof::Constant;
pub use solver::Solver;

/// Why there is no verdict at all.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The solver is missing or does not answer as a solver does.
    Solver(String),
    /// A function that does not pass [`Function::check`], or two that cannot be compared.
    Input(String),
    Cancelled,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::Solver(s) | Error::Input(s) => f.write_str(s),
            Error::Cancelled => f.write_str("cancelled"),
        }
    }
}

impl std::error::Error for Error {}

/// The lifter puts a trap with this number where it could not model an instruction. Nobody knows what happens there.
pub const HOLE: u8 = 255;
/// The trap that stands behind a call to a function that does not come back. No run gets there, and whoever lifted the function
/// has said so.
pub const GONE: u8 = 254;

/// What to do about bytes that a function leaves on the stack at a call. A callee with many arguments takes them
/// from there, and nothing in the caller tells whether it does.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum StackArgs {
    /// Every byte that one of the functions wrote there has to be the same. If the original reads there after the call,
    /// it may be assumed that the callee has left its arguments as they were. The result names the calls.
    #[default]
    Compare,
    /// If they differ, assume that the callee takes none and writes there nothing. The result names this assumption and
    /// the calls.
    AssumeNone,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(default)]
pub struct Options {
    pub solver: Solver,
    /// For the whole check, in milliseconds.
    pub total_ms: u64,
    /// Runs of tier 1.
    pub runs: u32,
    /// Blocks that one run may take.
    pub steps: usize,
    /// The same seed gives the same runs.
    pub seed: u64,
    /// What is compared at a return, beside rax, the preserved registers, the return address and memory.
    pub outputs: Vec<Loc>,
    /// Whether it may be assumed that pointers from outside do not point into the function's own frame.
    pub private_frame: bool,
    /// Whether it may be assumed that the stack is aligned at the entry as the calling convention says.
    pub aligned_stack: bool,
    pub stack_args: StackArgs,
    /// Callees that are known: how many bytes from the first argument on the stack on they read or write.
    pub callee_args: BTreeMap<u64, u32>,
    /// Memory that never changes, with its bytes: jump tables and other read-only data. A proof that uses it says so.
    pub constants: Vec<Constant>,
    /// How often a function may go back in its loops in the bounded check that comes after a failed proof. With 0
    /// there is no such check.
    pub unroll: u32,
    /// Formulas with more nodes are given up.
    pub max_terms: usize,
    #[serde(skip)]
    pub cancel: Option<Arc<AtomicBool>>,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            solver: Solver::default(),
            total_ms: 60_000,
            runs: 1500,
            steps: 4096,
            seed: 1,
            outputs: vec![Loc::Reg(2), Loc::Xmm(0)],
            private_frame: true,
            aligned_stack: true,
            stack_args: StackArgs::Compare,
            callee_args: BTreeMap::new(),
            constants: vec![],
            unroll: 4,
            max_terms: 400_000,
            cancel: None,
        }
    }
}

impl Options {
    pub fn cancelled(&self) -> bool {
        self.cancel.as_ref().is_some_and(|c| c.load(Ordering::Relaxed))
    }
}

/// Something that a proof takes for granted.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Assumption {
    /// The original never reaches its own stack frame by an address that it did not compute from the stack pointer, and
    /// neither do its callees. The frame ends above the return address, on Windows above the 32 bytes behind it.
    PrivateFrame,
    /// The original finds so many bytes of arguments on the stack, and like its frame they are its own: no address from
    /// elsewhere leads there.
    OwnArgs(u32),
    /// The stack pointer is aligned at the entry as the calling convention says.
    AlignedStack,
    /// Callees follow the calling convention, and do the same when they get the same. No return address is among what
    /// they get, neither their own nor that of the original.
    Callees,
    /// The original does not look at what a callee has left in its own part of the stack (below the stack pointer of its
    /// call and, on Windows, in the 32 bytes from it on). No callee takes such bytes for its arguments, or bytes above
    /// the stack pointer of its call that neither function has written.
    DeadStack,
    /// These callees leave what they got as arguments on the stack as it was.
    KeptArgs(Vec<String>),
    /// The original does not piece together an address in its own frame from tests of the stack pointer.
    StackTests,
    /// These callees take no arguments (or no more than given) from the stack, and write to none.
    NoStackArgs(Vec<String>),
    /// The caller does not look at these registers after the return. The functions may differ in them.
    NotCompared(Vec<Loc>),
    /// The caller does not look at so many bytes of arguments that it has put on the stack after the return. The functions
    /// may leave something else there.
    SpentArgs(u32),
    /// In these blocks the candidate may read or write memory that the original does not use at that time, and this does
    /// not fault. It is what a simplification does that loads a value before the test whether there is one.
    MoreAccesses(Vec<usize>),
    /// Outside of the frame the candidate may leave out, add or move a store, as long as the memory is the same at the next
    /// call and at the end. Nobody looks at it in between.
    OtherStores,
    /// The original may stop with these traps. The registers and the frame are not compared then, and nobody looks at
    /// them.
    Traps(Vec<u8>),
    /// This memory (address and size) always holds the bytes that were given: the original does not write to it, it
    /// is not on the stack, and nobody else changes it.
    Constants(Vec<(u64, usize)>),
    /// Both functions have places that the lifter could not model (trap 255). Nothing is said of a run that reaches
    /// one. If only one of them has such places, it was shown that no run reaches them.
    NoHoles,
    /// No access of the original to memory faults, and nothing else changes memory meanwhile.
    Memory,
}

impl fmt::Display for Assumption {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let list = |l: &[Loc]| l.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ");
        match self {
            Assumption::PrivateFrame => f.write_str(
                "no fixed or thread-local address and no pointer from an argument, from memory or from a call leads \
                 into the original's own stack frame, to its return address or, on Windows, to the 32 bytes above that",
            ),
            Assumption::AlignedStack => {
                f.write_str("the stack pointer is aligned at the entry as the calling convention says")
            }
            Assumption::OwnArgs(n) => write!(
                f,
                "the original finds {n} bytes of arguments on the stack, and no address from elsewhere leads there"
            ),
            Assumption::Callees => f.write_str(
                "callees follow the calling convention and depend only on their arguments and on memory, but on no \
                 return address (neither their own nor the original's) and not on what lies below the stack pointer",
            ),
            Assumption::DeadStack => f.write_str(
                "the original does not look at what callees leave in their own part of the stack, and no callee has \
                 arguments where neither function has written any",
            ),
            Assumption::KeptArgs(c) => {
                write!(f, "arguments that {} may have got on the stack are the same after the call", c.join(", "))
            }
            Assumption::StackTests => f.write_str(
                "no address in the original's own stack frame is pieced together from tests of the stack pointer",
            ),
            Assumption::NoStackArgs(c) => {
                write!(f, "no arguments on the stack are taken, or changed, by {}", c.join(", "))
            }
            Assumption::NotCompared(l) => write!(f, "the caller does not use {} after the return", list(l)),
            Assumption::SpentArgs(n) => {
                write!(f, "the caller does not use the {n} bytes of arguments on the stack after the return")
            }
            Assumption::MoreAccesses(b) => {
                let b: Vec<String> = b.iter().map(|b| format!("bb{b}")).collect();
                write!(
                    f,
                    "the candidate may read or write memory in {} that the original does not use at that time, and this \
                     does not fault",
                    b.join(", ")
                )
            }
            Assumption::OtherStores => f.write_str(
                "nobody looks at memory while the function runs: outside of the frame the candidate may leave out, add \
                 or move a store",
            ),
            Assumption::Traps(c) => {
                let c: Vec<String> = c.iter().map(ToString::to_string).collect();
                write!(
                    f,
                    "nobody looks at the registers where the original stops with trap {}: they are not compared there",
                    c.join(" or ")
                )
            }
            Assumption::Constants(c) => {
                let c: Vec<String> = c.iter().map(|(a, n)| format!("{a:#x} ({n} bytes)")).collect();
                write!(f, "memory that is never written has the bytes of the file at {}", c.join(", "))
            }
            Assumption::NoHoles => f.write_str("no run reaches a place that the lifter could not model (trap 255)"),
            Assumption::Memory => {
                f.write_str("no access to memory by the original faults, and nothing else writes to memory meanwhile")
            }
        }
    }
}

/// An input on which the functions differ. The reference interpreter has run it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Counterexample {
    pub input: Input,
    /// How each side ended, the original first.
    pub ends: [Stop; 2],
    pub difference: String,
}

impl Counterexample {
    /// Runs both functions on the input again. Returns the first difference.
    pub fn replay(&self, original: &Function, candidate: &Function, options: &Options) -> Option<String> {
        match concrete::compare([original, candidate], &search::view(original, options), &self.input, options.steps) {
            concrete::Differ::Yes(d) => Some(d.3),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Verdict {
    /// For all inputs, under the assumptions.
    Proven {
        assumptions: Vec<Assumption>,
        certificate: Box<Certificate>,
    },
    Refuted(Box<Counterexample>),
    /// Shown only for a part of the inputs. This is no proof.
    Bounded {
        /// Which inputs were looked at.
        limit: String,
        /// Why there is no proof.
        why: String,
        /// What was assumed besides, as for a proof.
        assumptions: Vec<Assumption>,
    },
    /// Not known. This is not a yes.
    Unknown {
        why: String,
    },
}

impl Verdict {
    pub fn word(&self) -> &'static str {
        match self {
            Verdict::Proven { .. } => "proven",
            Verdict::Refuted(_) => "refuted",
            Verdict::Bounded { .. } => "bounded",
            Verdict::Unknown { .. } => "unknown",
        }
    }

    pub fn proven(&self) -> bool {
        matches!(self, Verdict::Proven { .. })
    }
}

/// What tier 1 did.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Tested {
    /// Inputs on which both sides ended and nobody could tell them apart.
    pub same: u32,
    /// Inputs on which at least one side took too many steps.
    pub unfinished: u32,
    /// Inputs that do not count, because the original would touch its own frame by a foreign pointer.
    pub skipped: u32,
    /// Inputs that say nothing: a run comes to a [`HOLE`], or the difference depends on undefined values.
    pub unclear: u32,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Report {
    pub verdict: Verdict,
    pub tested: Tested,
    /// Questions that the solver was asked.
    pub questions: u32,
    pub ms: u64,
}

/// Compares a candidate with the original.
pub fn check(original: &Function, candidate: &Function, options: &Options) -> Result<Report, Error> {
    let start = Instant::now();
    for (f, who) in [(original, "original"), (candidate, "candidate")] {
        f.check().map_err(|e| Error::Input(format!("the {who} is not a well-formed function: {e}")))?;
    }
    if original.abi != candidate.abi {
        return Err(Error::Input("the two functions have different calling conventions".into()));
    }
    let mut s = search::Search::new([original, candidate], options);
    let verdict = s.decide()?;
    Ok(Report {
        verdict,
        tested: s.tested,
        questions: s.questions,
        ms: start.elapsed().as_millis().try_into().unwrap_or(u64::MAX),
    })
}

/// Tier 1 alone: the counterexample, if one of the runs shows a difference.
pub fn test(
    original: &Function,
    candidate: &Function,
    options: &Options,
) -> Result<(Tested, Option<Counterexample>), Error> {
    for f in [original, candidate] {
        f.check().map_err(Error::Input)?;
    }
    if original.abi != candidate.abi {
        return Err(Error::Input("the two functions have different calling conventions".into()));
    }
    let mut s = search::Search::new([original, candidate], options);
    let c = s.test()?;
    Ok((s.tested, c))
}
