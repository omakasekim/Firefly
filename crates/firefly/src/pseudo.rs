//! A function as C-like text, for reading. It is not meant for a compiler: `u32` and `i32` are numbers of 32 bits
//! without and with a sign, and arithmetic wraps around.
//!
//! The text is made from the checked form of a function and shows all it does. Only the changes of the stack
//! pointer are left out where nothing is read or written by way of it. It has no part in any check.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt::Write;

use firefly_ir::{Abi, BinOp, Block, CmpOp, Expr, Function, Loc, REGS, RSP, Stmt, Term, UnOp, Width};
use firefly_simplify::{dominators, loops, order};

/// What is known of the functions that are called.
#[derive(Clone, Debug, Default)]
pub struct Names {
    pub functions: BTreeMap<u64, Callee>,
    /// A better name for the function itself, if somebody has one.
    pub own: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Callee {
    pub name: String,
    /// How many registers it takes arguments from. `None`: not known.
    pub arguments: Option<usize>,
}

/// The number of argument registers that a function reads before it writes them.
pub fn arguments(f: &Function) -> usize {
    let live = live_registers(f);
    let read = |r: &u8| live.contains(&Loc::Reg(*r));
    f.abi.args().iter().rposition(read).map_or(0, |i| i + 1)
}

/// Registers whose value at the entry matters for something else than being the same at the return.
fn live_registers(f: &Function) -> HashSet<Loc> {
    let mut live: Vec<HashSet<Loc>> = vec![HashSet::new(); f.blocks.len()];
    let add = |e: &Expr, now: &mut HashSet<Loc>| {
        e.visit(&mut |e| {
            if let Expr::Loc(l) = e {
                now.insert(*l);
            }
        });
    };
    let mut changed = true;
    while changed {
        changed = false;
        for (i, b) in f.blocks.iter().enumerate().rev() {
            let targets = b.term.iter().flat_map(Term::targets);
            let mut now: HashSet<Loc> = targets.flat_map(|t| live[t].iter().copied()).collect();
            match &b.term {
                Some(Term::If(e, ..) | Term::Switch(e, ..) | Term::Ret(e)) => add(e, &mut now),
                Some(Term::Call(e, _)) => {
                    now.retain(|l| !matches!(l, Loc::Reg(r) if !f.abi.preserved().contains(r)));
                    add(e, &mut now);
                }
                _ => {}
            }
            for s in b.stmts.iter().rev() {
                match s {
                    Stmt::Set(l, e) => {
                        now.remove(l);
                        add(e, &mut now);
                    }
                    Stmt::Havoc(l) => {
                        now.remove(l);
                    }
                    Stmt::Store { addr, value, .. } => {
                        add(addr, &mut now);
                        add(value, &mut now);
                    }
                }
            }
            if now != live[i] {
                live[i] = now;
                changed = true;
            }
        }
    }
    live.into_iter().next().unwrap_or_default()
}

struct Writer<'a> {
    f: &'a Function,
    names: &'a Names,
    out: String,
    indent: usize,
    rank: Vec<usize>,
    /// Blocks below each block in the dominator tree, in order.
    children: Vec<Vec<usize>>,
    /// Ways into a block that are not back edges.
    forward: Vec<usize>,
    loops: Vec<HashSet<usize>>,
    heads: HashSet<usize>,
    /// Loops around the present place: head, and what comes behind.
    around: Vec<(usize, Option<usize>)>,
    /// Blocks that are written behind a loop.
    behind: HashSet<usize>,
    done: HashSet<usize>,
    labels: BTreeSet<usize>,
    arguments: usize,
    /// Whether something is read or written by way of rsp, so that its changes matter.
    stack: bool,
}

/// How a line begins behind which control does not go on.
const LEAVES: [&str; 5] = ["return", "break;", "continue;", "goto ", "__builtin_trap"];
const MARK: &str = "\u{1}";

/// Puts a last block that only hands over the result behind each block that goes to it: `return x;` in every
/// branch reads better than a variable that is set there and returned below.
fn return_early(f: &Function) -> Option<Function> {
    let short = |b: &Block| {
        let rax = b.stmts.iter().filter(|s| matches!(s, Stmt::Set(Loc::Reg(0), _))).count();
        let rsp = b.stmts.iter().filter(|s| matches!(s, Stmt::Set(Loc::Reg(RSP), _))).count();
        matches!(b.term, Some(Term::Ret(_))) && rax == 1 && rax + rsp == b.stmts.len()
    };
    let mut new = f.clone();
    let mut any = false;
    for b in &mut new.blocks {
        let Some(Term::Goto(t)) = b.term else { continue };
        let last = &f.blocks[t];
        if !short(last) {
            continue;
        }
        any = true;
        b.term.clone_from(&last.term);
        for s in &last.stmts {
            let mut s = s.clone();
            // The value itself, if it was put into a temporary just before.
            if let (Stmt::Set(Loc::Reg(0), e), Some(Stmt::Set(t @ Loc::Tmp(..), v))) = (&s, b.stmts.last())
                && once(e, *t)
            {
                s = Stmt::Set(Loc::Reg(0), firefly_simplify::put(e, *t, v));
                b.stmts.pop();
            }
            b.stmts.push(s);
        }
    }
    any.then_some(new)
}

fn once(e: &Expr, l: Loc) -> bool {
    let mut n = 0;
    e.visit(&mut |e| n += usize::from(*e == Expr::Loc(l)));
    n == 1
}

/// The function as text.
pub fn pseudo_c(f: &Function, names: &Names) -> String {
    let early = return_early(f);
    let f = early.as_ref().unwrap_or(f);
    let n = f.blocks.len();
    let next = |b: usize| f.blocks[b].term.iter().flat_map(Term::targets).collect::<Vec<_>>();
    let order = order(n, next);
    let mut rank = vec![usize::MAX; n];
    order.iter().enumerate().for_each(|(i, b)| rank[*b] = i);
    let mut preds = vec![Vec::new(); n];
    for b in &order {
        for t in next(*b) {
            if !preds[t].contains(b) {
                preds[t].push(*b);
            }
        }
    }
    let dom = dominators(&order, &rank, &preds);
    let mut children = vec![Vec::new(); n];
    for b in order.iter().skip(1) {
        children[dom[*b]].push(*b);
    }
    let forward = (0..n).map(|b| preds[b].iter().filter(|p| rank[**p] < rank[b]).count()).collect();
    let heads = order.iter().copied().filter(|b| preds[*b].iter().any(|p| rank[*p] >= rank[*b])).collect();
    let mut w = Writer {
        f,
        names,
        out: String::new(),
        indent: 1,
        rank,
        children,
        forward,
        loops: loops(f),
        heads,
        around: Vec::new(),
        behind: HashSet::new(),
        done: HashSet::new(),
        labels: BTreeSet::new(),
        arguments: arguments(f),
        stack: uses_stack(f),
    };
    let mut head = w.head();
    w.tree(0, None);
    // What a jump goes to and no other way leads to: only in graphs that are not reducible.
    while let Some(b) = w.labels.iter().copied().find(|b| !w.done.contains(b)) {
        w.tree(b, None);
    }
    let labels = w.labels.clone();
    for line in w.out.lines() {
        // Labels that nobody jumps to are left out.
        if let Some(l) = line.trim_start().strip_prefix(MARK) {
            if l.parse().is_ok_and(|b: usize| labels.contains(&b)) {
                let _ = writeln!(head, "L{l}:");
            }
            continue;
        }
        head.push_str(line);
        head.push('\n');
    }
    head.push_str("}\n");
    head
}

fn unsigned(w: Width) -> String {
    if w == 1 { "bool".into() } else { format!("u{w}") }
}

/// Whether C has a type of this width (with one of 128 bits, as compilers do).
fn whole(w: Width) -> bool {
    matches!(w, 8 | 16 | 32 | 64 | 128)
}

/// Binding strength of the operators of C, the strongest highest.
mod prec {
    pub const TERNARY: u8 = 1;
    pub const OR: u8 = 4;
    pub const XOR: u8 = 5;
    pub const AND: u8 = 6;
    pub const EQUAL: u8 = 7;
    pub const LESS: u8 = 8;
    pub const SHIFT: u8 = 9;
    pub const ADD: u8 = 10;
    pub const MUL: u8 = 11;
    pub const UNARY: u8 = 12;
    pub const ATOM: u8 = 13;
}

impl Writer<'_> {
    fn head(&self) -> String {
        let name = self.names.own.as_deref().unwrap_or(&self.f.name);
        let args: Vec<String> =
            self.f.abi.args().iter().take(self.arguments).map(|r| format!("u64 {}", REGS[usize::from(*r)])).collect();
        let args = if args.is_empty() { "void".into() } else { args.join(", ") };
        let kind = if self.returns_value() { "u64" } else { "void" };
        let mut s = format!("{kind} {name}({args})\n{{\n");
        // Temporaries by width.
        let mut all: BTreeMap<Width, BTreeSet<u32>> = BTreeMap::new();
        for x in self.f.blocks.iter().flat_map(|b| &b.stmts) {
            if let Stmt::Set(Loc::Tmp(n, w), _) | Stmt::Havoc(Loc::Tmp(n, w)) = x {
                all.entry(*w).or_default().insert(*n);
            }
        }
        for (w, n) in &all {
            let names: Vec<String> = n.iter().map(|n| format!("v{n}")).collect();
            let _ = writeln!(s, "    {} {};", unsigned(*w), names.join(", "));
        }
        if !all.is_empty() {
            s.push('\n');
        }
        s
    }

    /// Whether something puts a value into rax: a statement or a call.
    fn returns_value(&self) -> bool {
        let sets = |b: &Block| b.stmts.iter().any(|s| matches!(s, Stmt::Set(Loc::Reg(0), _)));
        let calls = self.f.blocks.iter().any(|b| matches!(b.term, Some(Term::Call(..))));
        calls || self.f.blocks.iter().any(sets)
    }

    fn line(&mut self, text: &str) {
        let _ = writeln!(self.out, "{}{text}", "    ".repeat(self.indent));
    }

    // ----- control flow -----

    /// Writes a block and all that it dominates. Afterwards control is at `next`.
    fn tree(&mut self, b: usize, next: Option<usize>) {
        if !self.done.insert(b) {
            self.jump(b, next);
            return;
        }
        let _ = writeln!(self.out, "{MARK}{b}");
        if !self.heads.contains(&b) {
            self.with_joins(b, next, false);
            return;
        }
        // What the loop leaves to is written behind it: of several exits the one that comes last.
        let inside: Vec<usize> = (0..self.f.blocks.len()).filter(|x| self.loops[*x].contains(&b)).collect();
        let exits = inside.iter().flat_map(|x| self.f.blocks[*x].term.iter().flat_map(Term::targets));
        let behind = exits
            .filter(|t| !self.loops[*t].contains(&b) && !self.done.contains(t) && !self.behind.contains(t))
            .filter(|t| self.rank[*t] != usize::MAX && Some(*t) != next && self.below(b, *t))
            .max_by_key(|t| self.rank[*t]);
        let after = behind.or(next);
        if let Some(x) = behind {
            self.behind.insert(x);
        }
        self.around.push((b, after));
        // while (c) { ... } if the first block only tests.
        let first = &self.f.blocks[b];
        let test = match &first.term {
            Some(Term::If(c, x, y)) if first.stmts.is_empty() && Some(*x) == after => Some((c, *y, true)),
            Some(Term::If(c, x, y)) if first.stmts.is_empty() && Some(*y) == after => Some((c, *x, false)),
            _ => None,
        };
        // do { ... } while (c) for one block.
        let round = match &first.term {
            Some(Term::If(c, x, y)) if *x == b && Some(*y) == after => Some((c, false)),
            Some(Term::If(c, x, y)) if *y == b && Some(*x) == after => Some((c, true)),
            _ => None,
        };
        if let Some((c, body, not)) = test.filter(|t| self.loops[t.1].contains(&b) && t.1 != b) {
            let c = self.condition(c, not);
            self.line(&format!("while ({c}) {{"));
            self.indent += 1;
            let joins = self.joins(b, true);
            self.sequence(joins, Some(b), |w, next| w.way(b, body, next));
            self.indent -= 1;
            self.line("}");
        } else if let Some((c, not)) = round {
            self.line("do {");
            self.indent += 1;
            self.statements(b);
            self.indent -= 1;
            let c = self.condition(c, not);
            self.line(&format!("}} while ({c});"));
        } else {
            self.line("for (;;) {");
            self.indent += 1;
            self.with_joins(b, Some(b), true);
            self.indent -= 1;
            self.line("}");
        }
        self.around.pop();
        // Other blocks that the head dominates and that are not in the loop.
        let mut rest = self.joins(b, false);
        rest.retain(|x| Some(*x) != behind);
        if let Some(x) = behind {
            rest.insert(0, x);
        }
        for (i, x) in rest.iter().enumerate() {
            self.behind.remove(x);
            self.tree(*x, rest.get(i + 1).copied().or(next));
        }
    }

    fn below(&self, top: usize, b: usize) -> bool {
        let mut work = vec![top];
        while let Some(x) = work.pop() {
            if x == b {
                return true;
            }
            work.extend(&self.children[x]);
        }
        false
    }

    /// Blocks right below `b` that several ways lead to. For a loop those inside or outside of it.
    fn joins(&self, b: usize, inside: bool) -> Vec<usize> {
        let head = self.heads.contains(&b);
        let of = |x: &usize| !head || self.loops[*x].contains(&b) == inside;
        let open = |x: &usize| !self.done.contains(x) && !self.behind.contains(x);
        self.children[b].iter().copied().filter(|x| self.forward[*x] > 1 && of(x) && open(x)).collect()
    }

    fn with_joins(&mut self, b: usize, next: Option<usize>, inside: bool) {
        let joins = self.joins(b, inside);
        self.sequence(joins, next, |w, next| {
            w.statements(b);
            w.end(b, next);
        });
    }

    /// Writes `first`, which goes on to the first of the joins, and then each of them.
    fn sequence(&mut self, joins: Vec<usize>, next: Option<usize>, first: impl FnOnce(&mut Self, Option<usize>)) {
        self.behind.extend(&joins);
        first(self, joins.first().copied().or(next));
        for (i, x) in joins.iter().enumerate() {
            self.behind.remove(x);
            self.tree(*x, joins.get(i + 1).copied().or(next));
        }
    }

    /// Goes from `from` to `to`: the block itself, if this is the only way to it, or a jump.
    fn way(&mut self, from: usize, to: usize, next: Option<usize>) {
        let own = self.children[from].contains(&to) && self.forward[to] == 1 && !self.behind.contains(&to);
        if own && !self.done.contains(&to) && self.rank[to] > self.rank[from] {
            self.tree(to, next);
        } else {
            self.jump(to, next);
        }
    }

    fn jump(&mut self, to: usize, next: Option<usize>) {
        if Some(to) == next {
            return;
        }
        match self.around.last() {
            Some((head, _)) if *head == to => self.line("continue;"),
            Some((_, Some(after))) if *after == to => self.line("break;"),
            _ => {
                self.labels.insert(to);
                self.line(&format!("goto L{to};"));
            }
        }
    }

    /// What `f` writes, as text.
    fn aside(&mut self, f: impl FnOnce(&mut Self)) -> String {
        let before = std::mem::take(&mut self.out);
        f(self);
        std::mem::replace(&mut self.out, before)
    }

    fn end(&mut self, b: usize, next: Option<usize>) {
        let f = self.f;
        match f.blocks[b].term.as_ref() {
            Some(Term::Goto(t)) => self.way(b, *t, next),
            Some(Term::If(c, x, y)) => {
                self.indent += 1;
                let one = self.aside(|w| w.way(b, *x, next));
                let two = self.aside(|w| w.way(b, *y, next));
                self.indent -= 1;
                let empty = |t: &str| t.lines().all(|l| l.trim_start().starts_with(MARK));
                let leaves = |t: &str| {
                    let mut l = t.lines().filter(|l| !l.trim_start().starts_with(MARK));
                    let first = l.next().unwrap_or("").trim_start();
                    l.next().is_none() && LEAVES.iter().any(|x| first.starts_with(x))
                };
                // A way that only leaves comes first: the other one needs no indentation then.
                let turn = empty(&one) || (!empty(&two) && leaves(&two) && !leaves(&one));
                let (one, two, not) = if turn { (two, one, true) } else { (one, two, false) };
                if empty(&one) {
                    return;
                }
                let c = self.condition(c, not);
                self.line(&format!("if ({c}) {{"));
                self.out += &one;
                if empty(&two) {
                    self.line("}");
                    return;
                }
                let last = one.lines().last().unwrap_or("").trim();
                if LEAVES.iter().any(|l| last.starts_with(l)) {
                    self.line("}");
                    // One step to the left: it is no branch any more.
                    for l in two.lines() {
                        let _ = writeln!(self.out, "{}", l.strip_prefix("    ").unwrap_or(l));
                    }
                } else {
                    self.line("} else {");
                    self.out += &two;
                    self.line("}");
                }
            }
            Some(Term::Switch(e, cases, other)) => {
                let e = self.expr(e, 0);
                self.line(&format!("switch ({e}) {{"));
                let mut by: BTreeMap<usize, Vec<u64>> = BTreeMap::new();
                cases.iter().filter(|c| c.1 != *other).for_each(|c| by.entry(c.1).or_default().push(c.0));
                let mut ways: Vec<(usize, Vec<u64>)> = by.into_iter().collect();
                ways.sort_by_key(|w| w.1[0]);
                // `break` leaves the switch now, so a jump to the end of a loop has to be written out.
                self.around.push((usize::MAX, next));
                for (t, values) in ways {
                    for v in values {
                        self.line(&format!("case {}:", number(v.into())));
                    }
                    self.case(b, t, next);
                }
                self.line("default:");
                self.case(b, *other, next);
                self.around.pop();
                self.line("}");
            }
            Some(Term::Call(e, t)) => {
                let call = self.call(b, e);
                self.line(&call);
                self.way(b, *t, next);
            }
            Some(Term::Ret(e)) => {
                self.odd_return(b, e);
                let text = match self.at_end(b, 0) {
                    Some((_, e)) => format!("return {};", self.expr(e, 0)),
                    None if self.returns_value() => "return rax;".into(),
                    None => "return;".into(),
                };
                self.line(&text);
            }
            Some(Term::Trap(n)) => {
                let why = match n {
                    0 => "division fault",
                    1 => "debug trap",
                    3 => "breakpoint",
                    6 => "invalid instruction",
                    13 => "general protection",
                    0x29 => "__fastfail",
                    254 => "the call before does not return",
                    255 => "not modelled",
                    _ => "trap",
                };
                self.line(&format!("__builtin_trap(); /* {n}: {why} */"));
            }
            None => {}
        }
    }

    fn case(&mut self, b: usize, t: usize, next: Option<usize>) {
        self.indent += 1;
        let text = self.aside(|w| w.way(b, t, None));
        self.out += &text;
        let last = text.lines().last().unwrap_or("").trim().to_owned();
        if next.is_some() && !LEAVES.iter().any(|l| last.starts_with(l)) {
            self.line("break;");
        }
        self.indent -= 1;
    }

    // ----- statements -----

    fn statements(&mut self, b: usize) {
        let f = self.f;
        let block = &f.blocks[b];
        let ret = matches!(block.term, Some(Term::Ret(_)));
        let call = matches!(block.term, Some(Term::Call(..)));
        for (n, s) in block.stmts.iter().enumerate() {
            match s {
                Stmt::Set(Loc::Reg(RSP), e) if is_stack(e) && !self.stack => {}
                // Written at the return, or as arguments.
                Stmt::Set(Loc::Reg(0), _) if ret && self.at_end(b, 0).is_some_and(|x| x.0 == n) => {}
                Stmt::Set(l @ Loc::Reg(r), e) if ret && self.at_end(b, *r).is_some_and(|x| x.0 == n) => {
                    let e = self.expr(e, 0);
                    let what = if *r == 2 { "left in" } else { "changed for the caller:" };
                    self.line(&format!("/* {what} {l} = {e} */"));
                }
                Stmt::Set(Loc::Reg(r), _)
                    if call
                        && self.f.abi.args().iter().take(self.given(b)).any(|a| a == r)
                        && self.at_end(b, *r).is_some_and(|x| x.0 == n) => {}
                Stmt::Set(l, e) => {
                    let (l, e) = (self.loc(*l), self.expr(e, 0));
                    self.line(&format!("{l} = {e};"));
                }
                Stmt::Store { bytes, addr, value } => {
                    let (a, v) = (self.memory(*bytes, addr), self.expr(value, 0));
                    self.line(&format!("{a} = {v};"));
                }
                Stmt::Havoc(l) => {
                    let l = self.loc(*l);
                    self.line(&format!("{l} = undefined();"));
                }
            }
        }
    }

    /// The last value that a block gives a register, if it can as well be written where the block ends: nothing
    /// in between reads the register or changes what the value is made of.
    fn at_end(&self, b: usize, r: u8) -> Option<(usize, &Expr)> {
        let stmts = &self.f.blocks[b].stmts;
        let l = Loc::Reg(r);
        let n = stmts.iter().rposition(|s| matches!(s, Stmt::Set(m, _) | Stmt::Havoc(m) if *m == l))?;
        let Stmt::Set(_, e) = &stmts[n] else { return None };
        let reads = firefly_simplify::reads;
        let mut loads = false;
        e.visit(&mut |e| loads |= matches!(e, Expr::Load(..)));
        let free = |s: &Stmt| match s {
            Stmt::Set(m, x) => !reads(e, *m) && !reads(x, l),
            Stmt::Havoc(m) => !reads(e, *m),
            Stmt::Store { addr, value, .. } => !loads && !reads(addr, l) && !reads(value, l),
        };
        stmts[n + 1..].iter().all(free).then_some((n, e))
    }

    /// How many arguments the call at the end of a block is shown with.
    fn given(&self, b: usize) -> usize {
        let block = &self.f.blocks[b];
        let callee = match &block.term {
            Some(Term::Call(Expr::Const(_, a), _)) => self.names.functions.get(&(*a as u64)),
            _ => None,
        };
        let set = |r: &u8| block.stmts.iter().any(|s| matches!(s, Stmt::Set(Loc::Reg(x), _) if x == r));
        let args = self.f.abi.args();
        callee.and_then(|c| c.arguments).unwrap_or_else(|| args.iter().rposition(set).map_or(0, |i| i + 1))
    }

    /// A return that does not go to where the function was called from.
    fn odd_return(&mut self, b: usize, target: &Expr) {
        let up = self.f.blocks[b].stmts.iter().rev().find_map(|s| match s {
            Stmt::Set(Loc::Reg(RSP), e) => Some(e.to_string()),
            _ => None,
        });
        let usual = matches!(
            (up.as_deref(), target.to_string().as_str()),
            (Some(_), "mem64[rsp - 8]") | (None, "mem64[rsp]" | "mem64[rsp - 8]")
        ) || matches!(target, Expr::Loc(Loc::Tmp(..)));
        if !usual {
            let t = self.expr(target, 0);
            self.line(&format!("/* returns to {t} */"));
        }
    }

    fn call(&mut self, b: usize, target: &Expr) -> String {
        let f = self.f;
        let args = f.abi.args();
        let callee = if let Expr::Const(_, a) = target { self.names.functions.get(&(*a as u64)) } else { None };
        let given: Vec<String> = args
            .iter()
            .take(self.given(b))
            .map(|r| match self.at_end(b, *r) {
                Some((_, e)) => self.expr(e, 0),
                None => REGS[usize::from(*r)].into(),
            })
            .collect();
        let name = match (callee, target) {
            (Some(c), _) => c.name.clone(),
            (None, Expr::Const(_, a)) => format!("sub_{a:x}"),
            (None, e) => format!("(*{})", self.expr(e, prec::UNARY)),
        };
        format!("rax = {name}({});", given.join(", "))
    }

    // ----- expressions -----

    fn loc(&self, l: Loc) -> String {
        match l {
            Loc::Tmp(n, _) => format!("v{n}"),
            l => l.to_string(),
        }
    }

    fn memory(&self, bytes: u8, addr: &Expr) -> String {
        format!("*(u{} *)({})", u16::from(bytes) * 8, self.expr(addr, 0))
    }

    fn condition(&self, c: &Expr, not: bool) -> String {
        if !not {
            return self.expr(c, 0);
        }
        let turned = match c {
            Expr::Cmp(op, a, b) => Some(match op {
                CmpOp::Eq => Expr::Cmp(CmpOp::Ne, a.clone(), b.clone()),
                CmpOp::Ne => Expr::Cmp(CmpOp::Eq, a.clone(), b.clone()),
                CmpOp::Ult => Expr::Cmp(CmpOp::Ule, b.clone(), a.clone()),
                CmpOp::Ule => Expr::Cmp(CmpOp::Ult, b.clone(), a.clone()),
                CmpOp::Slt => Expr::Cmp(CmpOp::Sle, b.clone(), a.clone()),
                CmpOp::Sle => Expr::Cmp(CmpOp::Slt, b.clone(), a.clone()),
            }),
            Expr::Un(UnOp::Not, a) => Some((**a).clone()),
            Expr::Extract(k, l, a) if k == l => return self.bit(*k, a, false),
            _ => None,
        };
        match turned {
            Some(c) => self.expr(&c, 0),
            None => format!("!{}", self.expr(c, prec::UNARY)),
        }
    }

    fn signed(&self, e: &Expr) -> String {
        let w = e.width().unwrap_or(64);
        match e {
            Expr::Const(w, c) => firefly_ir::eval::signed(*w, *c).to_string(),
            Expr::Extract(_, 0, a) if whole(w) => format!("(i{w}){}", self.expr(a, prec::UNARY)),
            e => format!("(i{w}){}", self.expr(e, prec::UNARY)),
        }
    }

    /// Whether bit `k` is set, or not.
    fn bit(&self, k: u8, a: &Expr, set: bool) -> String {
        let (test, w) = (if set { "!=" } else { "==" }, k + 1);
        if whole(w) {
            // The sign.
            return format!("(i{w}){} {} 0", self.expr(a, prec::UNARY), if set { "<" } else { ">=" });
        }
        match k {
            0 => format!("({} & 1) {test} 0", self.expr(a, prec::AND)),
            _ => format!("({} >> {k} & 1) {test} 0", self.expr(a, prec::SHIFT)),
        }
    }

    /// Bits `hi` to `lo`, in the types that C has.
    fn bits(&self, hi: u8, lo: u8, a: &Expr) -> (String, u8) {
        use prec::*;
        let w = hi - lo + 1;
        if w == 1 {
            return (self.bit(hi, a, true), EQUAL);
        }
        if whole(w) {
            return match lo {
                0 => (format!("(u{w}){}", self.expr(a, UNARY)), UNARY),
                _ => (format!("(u{w})({} >> {lo})", self.expr(a, SHIFT)), UNARY),
            };
        }
        if whole(hi + 1) {
            let a = if a.width() == Ok(hi + 1) {
                self.expr(a, SHIFT)
            } else {
                format!("(u{}){}", hi + 1, self.expr(a, UNARY))
            };
            return (format!("{a} >> {lo}"), SHIFT);
        }
        let a = if lo == 0 { self.expr(a, AND) } else { format!("{} >> {lo}", self.expr(a, SHIFT)) };
        (format!("{a} & {}", number(firefly_ir::mask(w))), AND)
    }

    /// Parts of a value that were put together again in another order, or the same part several times.
    fn joined(&self, a: &Expr, b: &Expr, w: Width) -> (String, u8) {
        use prec::*;
        let low = b.width().unwrap_or(0);
        if let (Expr::Extract(h, 0, x), Expr::Extract(top, l, y)) = (a, b)
            && x == y
            && *l == h + 1
            && top + 1 == w
            && whole(w)
        {
            let x = if x.width() == Ok(w) { self.expr(x, 0) } else { format!("(u{w}){}", self.expr(x, UNARY)) };
            return (if low <= w / 2 { format!("rotl{w}({x}, {low})") } else { format!("rotr{w}({x}, {l})") }, ATOM);
        }
        let (mut parts, mut rest) = (vec![], b);
        parts.push(a);
        while let Expr::Concat(p, q) = rest {
            parts.push(p);
            rest = q;
        }
        parts.push(rest);
        if parts.len() > 2 && parts.iter().all(|p| *p == rest) {
            let each = rest.width().unwrap_or(1);
            let ones = (0..parts.len()).fold(0u128, |n, k| n | 1 << (k * usize::from(each)));
            return (format!("(u{w}){} * {}", self.expr(rest, UNARY), number(ones)), MUL);
        }
        (format!("(u{w}){} << {low} | {}", self.expr(a, UNARY), self.expr(b, OR + 1)), OR)
    }

    fn expr(&self, e: &Expr, around: u8) -> String {
        use prec::*;
        let two =
            |a: &Expr, op: &str, b: &Expr, p: u8| (format!("{} {op} {}", self.expr(a, p), self.expr(b, p + 1)), p);
        let signed = |a: &Expr, op: &str, b: &Expr, p: u8| (format!("{} {op} {}", self.signed(a), self.signed(b)), p);
        let w = e.width().unwrap_or(64);
        let (text, p) = match e {
            Expr::Const(1, c) => ((if *c == 1 { "true" } else { "false" }).to_string(), ATOM),
            Expr::Const(_, c) => (number(*c), ATOM),
            Expr::Loc(l) => (self.loc(*l), ATOM),
            Expr::Load(n, a) => (self.memory(*n, a), UNARY),
            Expr::Un(UnOp::Not, a) if w == 1 => (self.condition(a, true), if is_test(a) { TERNARY } else { UNARY }),
            Expr::Un(op, a) => (format!("{}{}", if *op == UnOp::Not { "~" } else { "-" }, self.expr(a, UNARY)), UNARY),
            Expr::Bin(op, a, b) => match op {
                BinOp::Add => two(a, "+", b, ADD),
                BinOp::Sub => two(a, "-", b, ADD),
                BinOp::Mul => two(a, "*", b, MUL),
                BinOp::UDiv => two(a, "/", b, MUL),
                BinOp::URem => two(a, "%", b, MUL),
                BinOp::SDiv => signed(a, "/", b, MUL),
                BinOp::SRem => signed(a, "%", b, MUL),
                BinOp::And => two(a, "&", b, AND),
                BinOp::Or => two(a, "|", b, OR),
                BinOp::Xor => two(a, "^", b, XOR),
                BinOp::Shl => two(a, "<<", b, SHIFT),
                BinOp::LShr => two(a, ">>", b, SHIFT),
                BinOp::AShr => (format!("{} >> {}", self.signed(a), self.expr(b, SHIFT + 1)), SHIFT),
            },
            Expr::Cmp(op, a, b) => match op {
                CmpOp::Eq => two(a, "==", b, EQUAL),
                CmpOp::Ne => two(a, "!=", b, EQUAL),
                CmpOp::Ult => two(a, "<", b, LESS),
                CmpOp::Ule => two(a, "<=", b, LESS),
                CmpOp::Slt => signed(a, "<", b, LESS),
                CmpOp::Sle => signed(a, "<=", b, LESS),
            },
            Expr::Ite(c, a, b) => {
                let c = self.expr(c, TERNARY + 1);
                (format!("{c} ? {} : {}", self.expr(a, TERNARY + 1), self.expr(b, TERNARY)), TERNARY)
            }
            Expr::Zext(_, a) => (format!("({}){}", unsigned(w), self.expr(a, UNARY)), UNARY),
            Expr::Sext(_, a) => (format!("(i{w}){}", self.signed_operand(a)), UNARY),
            Expr::Extract(hi, lo, a) => self.bits(*hi, *lo, a),
            Expr::Concat(a, b) => self.joined(a, b, w),
        };
        if p < around { format!("({text})") } else { text }
    }

    fn signed_operand(&self, a: &Expr) -> String {
        if matches!(a, Expr::Const(..)) { format!("({})", self.signed(a)) } else { self.signed(a) }
    }
}

fn is_test(e: &Expr) -> bool {
    matches!(e, Expr::Cmp(..) | Expr::Un(UnOp::Not, _))
}

fn number(c: u128) -> String {
    if c < 10 { c.to_string() } else { format!("{c:#x}") }
}

/// Whether rsp is used for more than to come back from the function.
fn uses_stack(f: &Function) -> bool {
    let rsp = |e: &Expr| firefly_simplify::reads(e, Loc::Reg(RSP));
    f.blocks.iter().flat_map(|b| &b.stmts).any(|s| match s {
        Stmt::Set(Loc::Reg(RSP), e) => !is_stack(e),
        Stmt::Set(_, e) => rsp(e),
        Stmt::Store { addr, value, .. } => rsp(addr) || rsp(value),
        Stmt::Havoc(_) => false,
    })
}

/// `rsp` and a constant.
fn is_stack(e: &Expr) -> bool {
    match e {
        Expr::Bin(BinOp::Add | BinOp::Sub, a, b) => **a == Expr::Loc(Loc::Reg(RSP)) && matches!(**b, Expr::Const(..)),
        _ => false,
    }
}

/// The calling convention as the text form names it.
pub fn abi_name(a: Abi) -> &'static str {
    match a {
        Abi::SysV => "sysv",
        Abi::Windows => "windows",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use firefly_ir::text::parse;

    fn c(body: &str) -> String {
        pseudo_c(&parse(&format!("fn f @ 0x1000 sysv {{\n{body}\n}}")).unwrap(), &Names::default())
    }

    const RET: &str = "rsp = rsp + 8 ret mem64[rsp - 8]";

    #[test]
    fn every_way_returns_its_value() {
        let text = c(&format!(
            "bb0: switch rdi {{ 0: bb1, 1: bb2, else: bb3 }}
             bb1: t0:32 = rsi[31:0] + 1 goto bb4 bb2: t0:32 = mem32[rsi] goto bb4 bb3: rax = 0 rsp = rsp + 8 ret mem64[rsp - 8]
             bb4: rax = zx64(t0:32) {RET}"
        ));
        for want in ["u64 f(", "return (u64)((u32)rsi + 1);", "return (u64)*(u32 *)(rsi);", "return 0;"] {
            assert!(text.contains(want), "{text}");
        }
        assert!(!text.contains("break") && !text.contains("rax"), "{text}");
        // A value that is set far from the return is returned too.
        let text = c(
            "bb0: rax = 7 if rdi == 0 goto bb1 else bb2 bb1: mem8[rsi] = 0 goto bb2 bb2: rsp = rsp + 8 ret mem64[rsp - 8]",
        );
        assert!(text.starts_with("u64 f(") && text.contains("return rax;"), "{text}");
    }

    #[test]
    fn parts_of_values() {
        for (e, want) in [
            ("zx64(rdi[31:3])", "(u64)((u32)rdi >> 3)"),
            ("zx64(rdi[17:2])", "(u64)(u16)(rdi >> 2)"),
            ("zx64(rdi[9:2])", "(u64)(u8)(rdi >> 2)"),
            ("zx64(rdi[8:2])", "(u64)(rdi >> 2 & 0x7f)"),
            ("zx64(rdi[4:0])", "(u64)(rdi & 0x1f)"),
            ("ite(rdi[0:0], rsi, rdx)", "(rdi & 1) != 0 ? rsi : rdx"),
            ("ite(~rdi[5:5], rsi, rdx)", "(rdi >> 5 & 1) == 0 ? rsi : rdx"),
            ("ite(rdi[31:31], rsi, rdx)", "(i32)rdi < 0 ? rsi : rdx"),
            ("zx64(cat(rdi[26:0], rdi[31:27]))", "(u64)rotl32((u32)rdi, 5)"),
            ("zx64(cat(rdi[12:0], rdi[31:13]))", "(u64)rotr32((u32)rdi, 13)"),
            ("cat(rdi[56:0], rdi[63:57])", "rotl64(rdi, 7)"),
            (
                "cat(rdi[7:0], cat(rdi[7:0], cat(rdi[7:0], cat(rdi[7:0], cat(rdi[7:0], cat(rdi[7:0], cat(rdi[7:0], rdi[7:0])))))))",
                "(u64)(u8)rdi * 0x101010101010101",
            ),
            ("cat(rdi[31:0], rsi[31:0])", "(u64)(u32)rdi << 32 | (u32)rsi"),
            ("ite(rdi[31:0] <s rsi[31:0], rdi, rsi)", "(i32)rdi < (i32)rsi ? rdi : rsi"),
        ] {
            let text = c(&format!("bb0: rax = {e} {RET}"));
            assert!(text.contains(&format!("return {want};")), "{e}: {text}");
        }
    }

    #[test]
    fn a_loop() {
        let text = c(&format!(
            "bb0: t0:32 = 0 t1:32 = 0 goto bb1
             bb1: if t0:32 <s rdi[31:0] goto bb2 else bb3
             bb2: t1:32 = t0:32 + t1:32 t0:32 = t0:32 + 1 goto bb1
             bb3: rax = zx64(t1:32) {RET}"
        ));
        assert_eq!(
            text,
            "u64 f(u64 rdi)
{
    u32 v0, v1;

    v0 = 0;
    v1 = 0;
    while ((i32)v0 < (i32)rdi) {
        v1 = v0 + v1;
        v0 = v0 + 1;
    }
    return (u64)v1;
}
"
        );
    }

    #[test]
    fn branches_and_a_call() {
        let text = c(&format!(
            "bb0: if rsi != 0 goto bb1 else bb2
             bb1: rdi = rdi + 1 call 0x2000 then bb3
             bb2: mem8[rdi] = 7 t0:64 = 1 goto bb4
             bb3: t0:64 = rax * 2 goto bb4
             bb4: rax = t0:64 {RET}"
        ));
        assert_eq!(
            text,
            "u64 f(u64 rdi, u64 rsi)
{
    if (rsi != 0) {
        rax = sub_2000(rdi + 1);
        return rax * 2;
    }
    *(u8 *)(rdi) = 7;
    return 1;
}
"
        );
    }

    /// What is written at the end of a block has to mean the same there.
    #[test]
    fn values_are_not_moved_past_what_changes_them() {
        let text = c("bb0: rax = rbx rbx = mem64[rsp] rsp = rsp + 8 ret mem64[rsp - 8]");
        assert!(text.contains("rax = rbx;") && text.contains("return rax;"), "{text}");
        let text = c(&format!("bb0: rdi = rbx rbx = 5 rsi = 1 call 0x2000 then bb1 bb1: {RET}"));
        assert!(text.contains("rdi = rbx;") && text.contains("sub_2000(rdi, 1)"), "{text}");
        let text = c(&format!("bb0: rax = 1 rcx = rax rax = 2 mem8[rcx] = 0 {RET}"));
        assert!(text.contains("rax = 1;") && text.contains("return 2;"), "{text}");
    }

    #[test]
    fn a_loop_with_two_ways_out() {
        let text = c(&format!(
            "bb0: t0:64 = 0 goto bb1
             bb1: t0:64 = t0:64 + 1 if mem8[rdi + t0:64] == 0 goto bb4 else bb2
             bb2: if t0:64 == 99 goto bb3 else bb1
             bb3: rax = 0 {RET}
             bb4: rax = t0:64 {RET}"
        ));
        assert!(text.contains("for (;;) {") && !text.contains("goto"), "{text}");
        assert_eq!(text.matches("return").count(), 2, "{text}");
    }

    /// Every statement of the function is in the text exactly once, whatever the graph looks like.
    #[test]
    fn nothing_is_lost() {
        use firefly_ir::interp::mix;
        for n in 0..3000u64 {
            let blocks = 1 + mix(n) % 9;
            let mut body = String::new();
            for b in 0..blocks {
                let r = |k: u64| mix(n << 16 | b << 8 | k) % blocks;
                body += &format!("bb{b}: mem32[rdi] = {}\n", 1000 + b);
                body += &match mix(n << 16 | b << 8 | 99) % 6 {
                    0 => format!("goto bb{}\n", r(1)),
                    1 => format!("switch rsi {{ 1: bb{}, 2: bb{}, else: bb{} }}\n", r(1), r(2), r(3)),
                    2 => format!("{RET}\n"),
                    _ => format!("if rsi == {b} goto bb{} else bb{}\n", r(1), r(2)),
                };
            }
            let f = parse(&format!("fn f @ 0 sysv {{\n{body}\n}}")).unwrap();
            let text = pseudo_c(&f, &Names::default());
            let reached = order(f.blocks.len(), |b| f.blocks[b].term.iter().flat_map(Term::targets).collect());
            for b in 0..f.blocks.len() {
                let count = text.matches(&format!("= {:#x};", 1000 + b)).count();
                assert_eq!(count, usize::from(reached.contains(&b)), "bb{b}\n{f}\n{text}");
            }
            for l in text.lines().filter_map(|l| l.trim().strip_prefix("goto L")) {
                assert!(text.contains(&format!("\nL{}:", l.trim_end_matches(';'))), "{text}");
            }
        }
    }
}
