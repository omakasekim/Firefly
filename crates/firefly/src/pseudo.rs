//! A function as C-like text, for reading. `u32` and `i32` are numbers of 32 bits without and with a sign. With the few
//! definitions in `docs/c-text.md` a C compiler takes it, and a test compares what comes out with the interpreter.
//!
//! The text is made from the checked form of a function and has no part in any check. It leaves out what no caller can
//! use, and the changes of the stack pointer where nothing is read or written by way of it.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt::Write;

use firefly_ir::{Abi, BinOp, Block, Expr, Function, Loc, RSP, Stmt, Term, Width};
use firefly_simplify::{dominators, loops, order};

use crate::cexpr::{Places, Printer, number, unsigned};
use crate::cname::CName;
pub use crate::shape::{Callee, Calls, Kind, Names, Shape, shape};
use crate::shape::{Role, Shown, at_end, callee, on_stack, shown};
use crate::stack::{FRAME, argument};

struct Writer<'a> {
    f: &'a Function,
    names: &'a Names,
    shown: &'a Shown,
    out: Text,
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
}

/// Control does not go on behind a line that begins like this.
fn leaves(line: &str) -> bool {
    ["return", "break;", "continue;", "goto ", "__builtin_trap"].iter().any(|x| line.starts_with(x))
}

/// What is written of a function. A part that was written apart is taken in as a whole, so that it costs the same
/// however much is in it: functions can be nested thousands of times.
#[derive(Default)]
struct Text {
    items: Vec<Item>,
    /// How many lines it has, those of its parts too.
    lines: usize,
}

enum Item {
    /// With its distance from the left.
    Line(usize, String),
    /// Here a block begins.
    Block(usize),
    /// So much further to the left than it was written.
    Part(Text, usize),
}

impl Text {
    fn line(&mut self, indent: usize, text: String) {
        self.items.push(Item::Line(indent, text));
        self.lines += 1;
    }

    fn part(&mut self, t: Text, left: usize) {
        self.lines += t.lines;
        if !t.items.is_empty() {
            self.items.push(Item::Part(t, left));
        }
    }

    /// The last line, if nothing begins behind it.
    fn last(&self) -> Option<&str> {
        match self.items.last()? {
            Item::Line(_, l) => Some(l),
            Item::Block(_) => None,
            Item::Part(t, _) => t.last(),
        }
    }

    /// Whether it is one line that leaves.
    fn only_leaves(&self) -> bool {
        self.lines == 1
            && self.items.iter().all(|i| match i {
                Item::Line(_, l) => leaves(l),
                Item::Block(_) => true,
                Item::Part(t, _) => t.lines == 0 || t.only_leaves(),
            })
    }

    /// Takes away `if (test) { break; }` at the end, if it is there at this distance from the left.
    fn without_break(&mut self, test: &str, indent: usize) -> bool {
        let there = match self.items.as_mut_slice() {
            [.., Item::Part(t, left)] => t.without_break(test, indent + *left),
            [.., Item::Line(at, open), Item::Part(inner, 0), Item::Line(_, close)] => {
                let leaves = matches!(inner.items.as_slice(), [Item::Line(_, l)] if l == "break;");
                let there = *at == indent && *open == format!("if ({test}) {{") && leaves && close == "}";
                if there {
                    self.items.truncate(self.items.len() - 3);
                }
                there
            }
            _ => false,
        };
        self.lines -= 3 * usize::from(there);
        there
    }

    /// All lines and beginnings of blocks in order.
    fn each<'a>(&'a self, left: usize, f: &mut dyn FnMut(Result<(usize, &'a str), usize>)) {
        for i in &self.items {
            match i {
                Item::Line(at, l) => f(Ok((at.saturating_sub(left), l))),
                Item::Block(b) => f(Err(*b)),
                Item::Part(t, more) => t.each(left + more, f),
            }
        }
    }
}

/// A function with more blocks than this is written as blocks and jumps: no reader would see its loops, and to find them takes
/// too long in one that was made for that.
const MANY: usize = 3000;

/// The function as text.
pub fn pseudo_c(f: &Function, names: &Names) -> String {
    if f.blocks.len() < 200 {
        return write(f, names);
    }
    // It goes as deep as blocks lie inside of each other.
    let made = std::thread::scope(|s| {
        let stack = std::thread::Builder::new().stack_size(1 << 28);
        stack.spawn_scoped(s, || write(f, names)).ok()?.join().ok()
    });
    made.unwrap_or_else(|| format!("/* {} cannot be written as C */\n", own_name(f, names)))
}

/// What the function itself is called: the same as where others call it.
fn own_name(f: &Function, names: &Names) -> CName {
    names.functions.get(&f.addr).map_or_else(|| CName::new(&f.name, f.addr), |c| c.name.clone())
}

fn write(f: &Function, names: &Names) -> String {
    let shown = shown(f, names);
    let f = &shown.f;
    let n = f.blocks.len();
    let next = |b: usize| f.blocks[b].term.iter().flat_map(Term::targets).collect::<Vec<_>>();
    let order = order(n, next);
    let many = n > MANY;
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
    let mut children = vec![Vec::new(); n];
    let mut heads = HashSet::new();
    if !many {
        let dom = dominators(&order, &rank, &preds);
        order.iter().skip(1).for_each(|b| children[dom[*b]].push(*b));
        heads.extend(order.iter().copied().filter(|b| preds[*b].iter().any(|p| rank[*p] >= rank[*b])));
    }
    let forward = (0..n).map(|b| preds[b].iter().filter(|p| rank[**p] < rank[b]).count()).collect();
    let mut w = Writer {
        f,
        names,
        shown: &shown,
        out: Text::default(),
        indent: 1,
        rank,
        children,
        forward,
        loops: if many { Vec::new() } else { loops(f) },
        heads,
        around: Vec::new(),
        behind: HashSet::new(),
        done: HashSet::new(),
        labels: BTreeSet::new(),
    };
    if many {
        for (i, b) in order.iter().enumerate() {
            w.done.insert(*b);
            w.out.items.push(Item::Block(*b));
            w.statements(*b);
            w.end(*b, order.get(i + 1).copied());
        }
    } else {
        w.tree(0, None);
    }
    // What a jump goes to and no other way leads to: only in graphs that are not reducible.
    while let Some(b) = w.labels.iter().copied().find(|b| !w.done.contains(b)) {
        w.tree(b, None);
    }
    let mut lines: Vec<(usize, Cow<str>)> = Vec::new();
    // Labels that wait for a statement. Those that nobody jumps to are left out.
    let mut labels = Vec::new();
    w.out.each(0, &mut |i| match i {
        Err(b) if w.labels.contains(&b) => labels.push(b),
        Err(_) => {}
        Ok((indent, l)) => {
            // C wants a statement behind a label.
            put_labels(&mut lines, &mut labels, l.starts_with('}'));
            lines.push((indent, l.into()));
        }
    });
    put_labels(&mut lines, &mut labels, true);
    // The end of the text is the end of the function.
    if let [rest @ .., (1, l)] = lines.as_slice()
        && l == "return;"
        && !rest.last().is_some_and(|l| l.1.ends_with(':'))
    {
        lines.pop();
    }
    chains(&mut lines);
    let words = lines.iter().flat_map(|l| l.1.split(|c: char| !c.is_ascii_alphanumeric() && c != '_'));
    let mut out = w.head(&words.collect());
    for (indent, l) in lines {
        // What is nested deeper than this does not go further to the right.
        let _ = writeln!(out, "{:1$}{l}", "", 4 * indent.min(24));
    }
    out.push_str("}\n");
    out
}

fn put_labels(lines: &mut Vec<(usize, Cow<str>)>, labels: &mut Vec<usize>, empty: bool) {
    let n = labels.len();
    let end = |i: usize| if empty && i + 1 == n { ";" } else { "" };
    lines.extend(labels.drain(..).enumerate().map(|(i, l)| (0, format!("L{l}:{}", end(i)).into())));
}

/// An `else` with nothing inside but an `if` becomes an `else if`.
fn chains(lines: &mut Vec<(usize, Cow<str>)>) {
    // For each line that opens something the one that closes it.
    let (mut open, mut close) = (Vec::new(), vec![usize::MAX; lines.len()]);
    for (n, (_, l)) in lines.iter().enumerate() {
        if l.starts_with('}')
            && let Some(o) = open.pop()
        {
            close[o] = n;
        }
        if l.ends_with('{') {
            open.push(n);
        }
    }
    let is_else = |n: usize| lines.get(n).is_some_and(|l| l.1 == "} else {");
    // How many steps to the left it goes from a line on, and the lines that are not needed any more.
    let (mut left, mut gone) = (vec![0i32; lines.len() + 1], vec![false; lines.len()]);
    let mut joined = Vec::new();
    for n in (0..lines.len()).filter(|n| is_else(*n)) {
        let inner = lines.get(n + 1).map_or("", |l| &l.1);
        if !inner.starts_with("if (") || !inner.ends_with('{') {
            continue;
        }
        let mut end = close[n + 1];
        while is_else(end) {
            end = close[end];
        }
        if end != usize::MAX && end + 1 == close[n] {
            (gone[n], gone[end]) = (true, true);
            joined.push(n + 1);
            left[n + 1] += 1;
            left[close[n]] -= 1;
        }
    }
    for n in joined {
        lines[n].1 = format!("}} else {}", lines[n].1).into();
    }
    let mut steps = 0;
    for (l, left) in lines.iter_mut().zip(left) {
        steps += left;
        l.0 = l.0.saturating_sub(steps.max(0) as usize);
    }
    let mut gone = gone.into_iter();
    lines.retain(|_| !gone.next().unwrap_or(false));
}

impl<'a> Writer<'a> {
    /// What stands before the first statement, for a text with these words in it.
    fn head(&self, words: &HashSet<&str>) -> String {
        let name = own_name(self.f, self.names);
        let shape = &self.shown.shape;
        let args: Vec<String> = shape
            .arguments
            .iter()
            .zip(self.f.abi.args())
            .map(|(k, r)| match k {
                Kind::Number(w) => format!("{} {}", unsigned(*w), self.shown.argument(*r)),
                Kind::Pointer(n) => format!("{} *{}", unsigned(n * 8), self.shown.argument(*r)),
                Kind::Address => format!("void *{}", self.shown.argument(*r)),
            })
            .collect();
        let args = if args.is_empty() { "void".into() } else { args.join(", ") };
        let kind = if shape.result == 0 { "void".into() } else { unsigned(shape.result) };
        let mut s = format!("{kind} {name}({args})\n{{\n");
        let mut all: BTreeMap<String, Vec<String>> = BTreeMap::new();
        // What a call returns needs no variable if it is returned at once.
        for l in self.shown.variables.iter().filter(|l| words.contains(&*self.shown.name(**l))) {
            let (kind, name) = match self.shown.points(*l) {
                Some(bytes) => (unsigned(bytes * 8) + " ", format!("*{}", self.shown.name(*l))),
                None => (unsigned(l.width()), self.shown.name(*l)),
            };
            all.entry(kind).or_default().push(name);
        }
        if let Some(size) = self.shown.frame {
            all.entry("u8 ".into()).or_default().push(format!("{}[{}]", self.shown.name(FRAME), number(size.into())));
        }
        // No function can have the name of a variable, so all kinds of them have to be known there.
        debug_assert!(self.shown.variables.iter().all(|l| crate::cname::ours(&self.shown.name(*l))));
        let mut all: Vec<_> = all.into_iter().collect();
        // Small ones first.
        all.sort_by_key(|(t, _)| (t.len(), t.clone()));
        all.sort_by_key(|(t, _)| t != "bool");
        for (t, names) in &all {
            let _ = writeln!(s, "    {} {};", t.trim_end(), names.join(", "));
        }
        if !all.is_empty() {
            s.push('\n');
        }
        s
    }

    fn c(&self) -> Printer<'_> {
        Printer { places: self, comment: false }
    }

    /// A value inside of a comment.
    fn remark(&self, e: &Expr) -> String {
        Printer { places: self, comment: true }.value(e)
    }

    fn line(&mut self, text: &str) {
        text.lines().for_each(|l| self.out.line(self.indent, l.into()));
    }

    // ----- control flow -----

    /// Writes a block and all that it dominates. Afterwards control is at `next`.
    fn tree(&mut self, b: usize, next: Option<usize>) {
        if !self.done.insert(b) {
            self.jump(b, next);
            return;
        }
        self.out.items.push(Item::Block(b));
        if !self.heads.contains(&b) {
            self.with_joins(b, next, false);
            return;
        }
        // What the loop leaves to is written behind it: best what a test at its start or its end leaves to, or else the
        // one of several exits that comes last.
        let inside: Vec<usize> = (0..self.f.blocks.len()).filter(|x| self.loops[*x].contains(&b)).collect();
        let last = self.last_test(b, &inside);
        let exits = inside.iter().flat_map(|x| self.f.blocks[*x].term.iter().flat_map(Term::targets));
        let exits: Vec<usize> = exits
            .filter(|t| !self.loops[*t].contains(&b) && !self.done.contains(t) && !self.behind.contains(t))
            .filter(|t| self.rank[*t] != usize::MAX && Some(*t) != next && self.below(b, *t))
            .collect();
        let start = match &self.f.blocks[b] {
            Block { stmts, term: Some(Term::If(_, x, y)), .. } if stmts.is_empty() => {
                [*x, *y].into_iter().find(|t| !self.loops[*t].contains(&b))
            }
            _ => None,
        };
        let behind = match start.or(last.map(|l| l.0)) {
            Some(t) if Some(t) == next => None,
            Some(t) if exits.contains(&t) => Some(t),
            _ => exits.into_iter().max_by_key(|t| self.rank[*t]),
        };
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
            let c = self.c().condition(c, not);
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
            let c = self.c().condition(c, not);
            self.line(&format!("}} while ({c});"));
        } else {
            self.indent += 1;
            let mut body = self.aside(|w| w.with_joins(b, Some(b), true));
            // do { ... } while (c) for several: nothing but the test at the end goes back to the head.
            let end = last.filter(|l| Some(l.0) == after).and_then(|(_, c, not)| {
                let leave = self.c().condition(c, !not);
                body.without_break(&leave, self.indent).then(|| self.c().condition(c, not))
            });
            self.indent -= 1;
            self.line(if end.is_some() { "do {" } else { "for (;;) {" });
            self.out.part(body, 0);
            self.line(&end.map_or("}".into(), |c| format!("}} while ({c});")));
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

    /// For a loop in which only one block goes back to the head, and only by a test that else leaves the loop: where that leaves
    /// to, the test, and whether another round comes if it is false.
    fn last_test(&self, head: usize, inside: &[usize]) -> Option<(usize, &'a Expr, bool)> {
        let f = self.f;
        let back = |x: &&usize| f.blocks[**x].term.iter().flat_map(Term::targets).any(|t| t == head);
        let mut back = inside.iter().filter(back);
        let (Some(b), None) = (back.next(), back.next()) else { return None };
        let Some(Term::If(c, x, y)) = &f.blocks[*b].term else { return None };
        let (out, not) = if *x == head { (*y, false) } else { (*x, true) };
        (!self.loops[out].contains(&head)).then_some((out, c, not))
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
        let own = self.forward[to] == 1 && !self.behind.contains(&to) && self.children[from].contains(&to);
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
            _ if self.only_returns(to) => self.line("return;"),
            _ => {
                self.labels.insert(to);
                self.line(&format!("goto L{to};"));
            }
        }
    }

    /// Whether a block is nothing but the way back to a caller that gets no result.
    fn only_returns(&self, b: usize) -> bool {
        self.shown.shape.result == 0 && self.empty_return(b)
    }

    /// Whether a block returns and does nothing else.
    fn empty_return(&self, b: usize) -> bool {
        let block = &self.f.blocks[b];
        let set = |l: Loc| block.stmts.iter().any(|s| matches!(s, Stmt::Set(m, _) if *m == l));
        let nothing = self.shown.roles[b].iter().all(|r| *r == Role::Elsewhere) && !set(Loc::Reg(0));
        nothing && matches!(&block.term, Some(Term::Ret(e)) if usual(block, e))
    }

    /// What `f` writes.
    fn aside(&mut self, f: impl FnOnce(&mut Self)) -> Text {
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
                // A way that only leaves comes first: the other one needs no indentation then.
                let turn = one.lines == 0 || (two.lines > 0 && two.only_leaves() && !one.only_leaves());
                let (one, two, not) = if turn { (two, one, true) } else { (one, two, false) };
                if one.lines == 0 {
                    // Somebody may want to jump there all the same.
                    self.out.part(one, 0);
                    self.out.part(two, 0);
                    return;
                }
                let c = self.c().condition(c, not);
                self.line(&format!("if ({c}) {{"));
                let ends = one.last().is_some_and(leaves);
                self.out.part(one, 0);
                if two.lines == 0 || ends {
                    self.line("}");
                    // One step to the left: it is no branch any more.
                    self.out.part(two, 1);
                } else {
                    self.line("} else {");
                    self.out.part(two, 0);
                    self.line("}");
                }
            }
            Some(Term::Switch(e, cases, other)) => {
                let e = self.c().value(e);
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
                let only = self.children[b].contains(t) && self.forward[*t] == 1 && !self.heads.contains(t);
                if only && self.shown.shape.result > 0 && self.empty_return(*t) {
                    // Hands on what the callee returns.
                    self.done.insert(*t);
                    self.line(&format!("return {call};"));
                    return;
                }
                let to = self.shown.name(self.shown.returned);
                let nothing =
                    callee(&f.blocks[b], self.names).and_then(|c| c.shape.as_ref()).is_some_and(|s| s.result == 0);
                match (self.shown.wanted[b], nothing) {
                    (true, false) => self.line(&format!("{to} = {call};")),
                    (true, true) => self.line(&format!("{call};\n{to} = undefined();")),
                    (false, _) => self.line(&format!("{call};")),
                }
                self.way(b, *t, next);
            }
            Some(Term::Ret(e)) => {
                if !usual(&f.blocks[b], e) {
                    let t = self.remark(e);
                    self.line(&format!("/* returns to {t} */"));
                }
                if self.shown.left[b] {
                    self.line("/* left in rdx: rdx */");
                }
                let result = self.shown.shape.result;
                let text = match at_end(&f.blocks[b], Loc::Reg(0)) {
                    _ if result == 0 => "return;".into(),
                    Some((_, e)) => format!("return {};", self.c().fit(e, result)),
                    None => format!("return {};", self.shown.name(self.shown.returned)),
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
        let ends = text.last().is_some_and(leaves);
        self.out.part(text, 0);
        if next.is_some() && !ends {
            self.line("break;");
        }
        self.indent -= 1;
    }

    // ----- statements -----

    fn statements(&mut self, b: usize) {
        for (s, role) in self.f.blocks[b].stmts.iter().zip(&self.shown.roles[b]) {
            let line = match (role, s) {
                (Role::Elsewhere, _) => continue,
                (Role::Remark, Stmt::Set(l, e)) => {
                    let what =
                        if matches!(l, Loc::Reg(2) | Loc::Xmm(_)) { "left in" } else { "changed for the caller:" };
                    format!("/* {what} {l}: {} */", self.remark(e))
                }
                (_, Stmt::Set(l, e)) => match self.shown.points(*l) {
                    Some(bytes) => self.go(*l, e, bytes),
                    None => self.assign(&self.shown.name(*l), &Expr::Loc(*l), e, l.width()),
                },
                (_, Stmt::Store { bytes, addr, value }) => {
                    self.assign(&self.c().memory(*bytes, addr), &Expr::load(*bytes, addr.clone()), value, bytes * 8)
                }
                (_, Stmt::Havoc(l)) => format!("{} = undefined();", self.shown.name(*l)),
            };
            self.line(&line);
        }
    }

    /// A pointer that goes on, or to somewhere else.
    fn go(&self, l: Loc, e: &Expr, bytes: u8) -> String {
        let name = self.shown.name(l);
        match self.shown.element(bytes, e) {
            Some((from, by)) if from == l && !matches!(by, Expr::Const(_, 0)) => {
                format!("{name}{};", self.c().step(&by))
            }
            _ => format!("{name} = {};", self.c().address(e, bytes)),
        }
    }

    fn assign(&self, to: &str, old: &Expr, e: &Expr, w: Width) -> String {
        if let Expr::Bin(op, a, b) = e
            && w > 1
        {
            let turned = matches!(op, BinOp::Add | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor);
            let by = if **a == *old { Some(b) } else { (turned && **b == *old).then_some(a) };
            if let Some(change) = by.and_then(|by| self.c().change(*op, by)) {
                // `*p++` is another place, and not another number there.
                let one = to.starts_with('*') && matches!(&*change, "++" | "--");
                return if one { format!("({to}){change};") } else { format!("{to}{change};") };
            }
        }
        format!("{to} = {};", self.c().fit(e, w))
    }

    fn call(&self, b: usize, target: &Expr) -> String {
        let block = &self.f.blocks[b];
        let known = callee(block, self.names);
        let kinds = known.and_then(|c| c.shape.as_ref()).map_or(&[][..], |s| &s.arguments);
        let passed = &self.shown.passed[b];
        let given = self.f.abi.args().iter().take(passed.count).enumerate().map(|(i, r)| {
            let set = at_end(block, Loc::Reg(*r)).map(|x| x.1);
            let own = Loc::Reg(*r);
            match (set, kinds.get(i)) {
                // Left there by another callee, or by nobody.
                (None, Some(Kind::Pointer(n))) if !passed.known(i) => format!("({} *)undefined()", unsigned(n * 8)),
                (None, _) if !passed.known(i) => "undefined()".into(),
                (Some(e), Some(Kind::Pointer(n))) => self.c().address(e, *n),
                // What the function was given is handed on.
                (None, Some(Kind::Pointer(n))) if self.shown.points(own) == Some(*n) => self.shown.name(own),
                (None, Some(Kind::Pointer(n))) => format!("({} *){}", unsigned(n * 8), self.shown.argument(*r)),
                (Some(e), Some(Kind::Number(w))) => self.c().fit(e, *w),
                (Some(e), Some(Kind::Address) | None) => self.c().anything(e),
                (None, Some(Kind::Address) | None) => self.c().anything(&Expr::Loc(own)),
                (None, _) if self.shown.points(own).is_some() => self.c().fit(&Expr::Loc(own), 64),
                (None, _) => self.shown.argument(*r),
            }
        });
        let more = on_stack(block, self.f.abi, self.names).filter_map(|k| {
            let set = at_end(block, argument(k)).map(|x| x.1.clone());
            let there = || {
                let at = Expr::int(64, *self.shown.handed.get(&(b, k))? as u128);
                Some(Expr::load(8, Expr::bin(BinOp::Add, Expr::Loc(FRAME), at)))
            };
            let own = || self.shown.variables.contains(&argument(k)).then_some(Expr::Loc(argument(k)));
            let e = set.or_else(there).or_else(own)?;
            Some(match kinds.get(k)? {
                Kind::Pointer(n) => self.c().address(&e, *n),
                Kind::Number(w) => self.c().fit(&narrow(&e, *w), *w),
                Kind::Address => self.c().anything(&e),
            })
        });
        let mut given = given.chain(more).collect::<Vec<String>>().join(", ");
        let rest: Vec<String> = passed.rest.iter().map(|r| self.shown.argument(*r)).collect();
        if !rest.is_empty() {
            let _ = write!(given, "{}{} */", if given.is_empty() { "/* " } else { " /*, " }, rest.join(", "));
        }
        let name = match (known, target) {
            (Some(c), _) => c.name.to_string(),
            (None, Expr::Const(_, a)) => format!("sub_{a:x}"),
            (None, e) => format!("((fn *){})", self.c().operand(e)),
        };
        format!("{name}({given})")
    }
}

impl Places for Writer<'_> {
    fn loc(&self, l: Loc) -> String {
        self.shown.name(l)
    }

    fn points(&self, l: Loc) -> bool {
        self.shown.points(l).is_some()
    }

    fn given(&self, l: Loc) -> bool {
        self.shown.given(l)
    }

    fn item(&self, bytes: u8, addr: &Expr) -> Option<(String, Expr)> {
        let (l, index) = self.shown.element(bytes, addr)?;
        Some((self.shown.name(l), index))
    }

    fn note(&self, c: u128) -> Option<&str> {
        self.names.notes.get(&(self.f.addr, c)).map(String::as_str)
    }
}

/// The lower bits of a value for a parameter that has no more.
fn narrow(e: &Expr, w: Width) -> Expr {
    match e {
        Expr::Zext(_, a) if a.width().is_ok_and(|x| x <= w) => e.clone(),
        Expr::Const(_, c) => Expr::int(64, c & firefly_ir::mask(w)),
        e if w < 64 => Expr::zext(64, Expr::extract(w - 1, 0, e.clone())),
        e => e.clone(),
    }
}

/// Whether a function goes back to where it was called from.
fn usual(b: &Block, target: &Expr) -> bool {
    let up = b.stmts.iter().rev().find_map(|s| match s {
        Stmt::Set(Loc::Reg(RSP), e) => Some(e.to_string()),
        _ => None,
    });
    matches!(target, Expr::Loc(Loc::Tmp(..)))
        || matches!(
            (up.as_deref(), target.to_string().as_str()),
            (Some(_), "mem64[rsp - 8]") | (None, "mem64[rsp]" | "mem64[rsp - 8]")
        )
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
        for want in ["u32 f(u64 rdi, u64 rsi)", "return (u32)rsi + 1;", "return *(u32 *)rsi;", "return 0;"] {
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
            ("zx64(rdi[31:3])", "edi >> 3"),
            ("zx64(rdi[17:2])", "(u16)(edi >> 2)"),
            ("zx64(rdi[9:2])", "(u8)(di >> 2)"),
            ("zx64(rdi[8:2])", "(di >> 2) & 0x7f"),
            ("zx64(rdi[4:0])", "dil & 0x1f"),
            ("ite(rdi[0:0], rsi, rdx)", "(dil & 1) ? rsi : rdx"),
            ("ite(~rdi[5:5], rsi, rdx)", "!(dil & 0x20) ? rsi : rdx"),
            ("ite(rdi[31:31], rsi, rdx)", "(i32)edi < 0 ? rsi : rdx"),
            ("zx64(rdi[5:5])", "(dil >> 5) & 1"),
            ("zx64(cat(rdi[26:0], rdi[31:27]))", "rotl32(edi, 5)"),
            ("zx64(cat(rdi[12:0], rdi[31:13]))", "rotr32(edi, 13)"),
            ("cat(rdi[56:0], rdi[63:57])", "rotl64(rdi, 7)"),
            (
                "cat(rdi[7:0], cat(rdi[7:0], cat(rdi[7:0], cat(rdi[7:0], cat(rdi[7:0], cat(rdi[7:0], cat(rdi[7:0], rdi[7:0])))))))",
                "dil * 0x101010101010101",
            ),
            ("cat(rdi[31:0], rsi[31:0])", "((u64)edi << 32) | esi"),
            ("ite(rdi[31:0] <s rsi[31:0], rdi, rsi)", "(i32)rdi < (i32)rsi ? rdi : rsi"),
            // C computes with int: what overflows there is cut off where it matters.
            ("zx64(rdi[7:0] + rsi[7:0])", "(u8)(dil + sil)"),
            ("zx64(zx32(rdi[7:0]) + zx32(rsi[7:0]))", "dil + sil"),
            ("zx64(rdi[31:0] + 1) * rsi", "(u64)(edi + 1) * rsi"),
            ("zx64(rdi[31:0]) + rsi", "edi + rsi"),
            ("sx64(rdi[31:0]) + rsi", "(i32)edi + rsi"),
            ("sx64(rdi[31:0])", "(i64)(i32)edi"),
            ("1 << zx64(rdi[5:0])", "(u64)1 << (dil & 0x3f)"),
            ("zx64(~(rdi[7:0]))", "(u8)~dil"),
            ("zx64(rdi[31:0] >>s 3)", "(u32)((i32)edi >> 3)"),
            ("ite(rdi <s 0x80000000, 1, 2)", "(i64)rdi < 2147483648 ? 1 : 2"),
            ("ite(5 <u rdi, 1, 2)", "rdi > 5 ? 1 : 2"),
            ("ite(5 <=s rdi[31:0], 1, 2)", "(i32)edi >= 5 ? 1 : 2"),
            ("ite(rsi == mem64[rdi], 1, 2)", "*rdi == rsi ? 1 : 2"),
            ("ite((rdi & 4) == 0, 1, 2)", "(rdi & 4) == 0 ? 1 : 2"),
            // One operand without a sign would take it from the other.
            ("rdi %s (sx64(rdi[2:2]) | 1)", "(i64)rdi % ((i64)-(i32)((rdi >> 2) & 1) | 1)"),
        ] {
            let text = c(&format!("bb0: rax = {e} {RET}"));
            assert!(text.contains(&format!("return {want};")), "{e}: {text}");
        }
    }

    /// However many tests follow on each other, each stands where it belongs.
    #[test]
    fn many_ways_out() {
        let mut body = String::new();
        for k in 0..60 {
            let _ = writeln!(body, "bb{k}: if mem8[rdi + {k}] == 7 goto bb{} else bb{}", 61 + k, k + 1);
        }
        let _ = writeln!(body, "bb60: rax = 99 {RET}");
        for k in 0..60 {
            let _ = writeln!(body, "bb{}: rax = {k} {RET}", 61 + k);
        }
        let text = c(&body);
        let lines: Vec<&str> = text.lines().skip(2).collect();
        let (tests, end) = lines.split_at(180);
        assert_eq!(end, ["    return 0x63;", "}"], "{text}");
        for (k, l) in tests.chunks(3).enumerate() {
            let k = if k < 10 { k.to_string() } else { format!("{k:#x}") };
            assert!(l[0].starts_with("    if (") && l[2] == "    }", "{text}");
            assert_eq!(l[1], format!("        return {k};"), "{text}");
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
            "u32 f(u32 edi)
{
    u32 v0, v1;

    v0 = 0;
    v1 = 0;
    while ((i32)v0 < (i32)edi) {
        v1 += v0;
        v0++;
    }
    return v1;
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
    u64 rax;

    if (rsi != 0) {
        rax = sub_2000(rdi + 1 /*, rsi */);
        return rax * 2;
    }
    *(u8 *)rdi = 7;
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
        assert!(text.contains("*(u8 *)1 = 0;") && text.contains("return 2;"), "{text}");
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
        assert!(text.contains("} while (v0 != 0x63);") && !text.contains("goto"), "{text}");
        assert_eq!(text.matches("return").count(), 2, "{text}");
    }

    #[test]
    fn an_argument_that_is_kept_over_a_call() {
        let text = c(&format!(
            "bb0: t0:32 = rsi[31:0] t1:64 = rdi rdi = 1 rsi = 2 call 0x2000 then bb1
             bb1: rax = zx64(rax[31:0] + t0:32) mem32[t1:64 + 4] = 7 {RET}"
        ));
        assert!(text.contains("u32 f(u32 *rdi, u32 esi)") && !text.contains("v0"), "{text}");
        assert!(text.contains("sub_2000(1, 2)") && text.contains("rdi[1] = 7;"), "{text}");
        assert!(text.contains("return eax + esi;"), "{text}");
        // In a register that the function saves for its caller.
        let text = c(&format!(
            "bb0: mem64[rsp - 8] = rbx rsp = rsp - 8 rbx = rdi rdi = 1 call 0x2000 then bb1
             bb1: mem32[rbx + 4] = 7 rbx = mem64[rsp] rsp = rsp + 8 {RET}"
        ));
        assert!(text.contains("rdi[1] = 7;") && !text.contains("rbx"), "{text}");
    }

    #[test]
    fn a_pointer_that_walks() {
        let text = c(&format!(
            "bb0: t0:64 = rdi t1:32 = 0 goto bb1
             bb1: t1:32 = t1:32 + mem32[t0:64] t0:64 = t0:64 + 4 if t0:64 != rdi + 40 goto bb1 else bb2
             bb2: rax = zx64(t1:32) {RET}"
        ));
        assert_eq!(
            text,
            "u32 f(u32 *rdi)
{
    u32 v1;
    u32 *v0;

    v0 = rdi;
    v1 = 0;
    do {
        v1 += *v0;
        v0++;
    } while (v0 != rdi + 10);
    return v1;
}
"
        );
        // As soon as one is used as a number, it is one.
        let text = c(&format!(
            "bb0: t0:64 = rdi goto bb1
             bb1: t0:64 = t0:64 + 4 if mem32[t0:64] != 0 goto bb1 else bb2
             bb2: rax = t0:64 * 3 {RET}"
        ));
        assert!(text.contains("*(u32 *)v0") && text.contains("return v0 * 3;"), "{text}");
    }

    #[test]
    fn a_loop_of_several_blocks() {
        let text = c(&format!(
            "bb0: t0:64 = 1 goto bb1
             bb1: if mem32[rdi + t0:64 * 4] <s 5 goto bb2 else bb3
             bb2: mem32[rdi + t0:64 * 4] = 5 goto bb3
             bb3: t0:64 = t0:64 + 1 if rsi == t0:64 goto bb4 else bb1
             bb4: {RET}"
        ));
        assert_eq!(
            text,
            "void f(u32 *rdi, u64 rsi)
{
    u64 v0;

    v0 = 1;
    do {
        if ((i32)rdi[v0] < 5) {
            rdi[v0] = 5;
        }
        v0++;
    } while (v0 != rsi);
}
"
        );
    }

    #[test]
    fn memory_on_the_stack_is_an_array() {
        // Kept registers, a frame, a table of numbers, a sign, and an argument of its own on the stack.
        let text = c("bb0: mem64[rsp - 8] = rbx rsp = rsp - 8 rsp = rsp - 0x20 rbx = zx64(rdi[31:0])
                 mem32[rsp + 4] = 5 mem8[rsp + (rsi & 7)] = 1 rdi = rsp + 4 rsi = 2 call 0x2000 then bb1
             bb1: rbx = rbx + mem64[0x4000 + rbx * 8] rax = rbx + sx64(mem8[rsp + 7]) + mem64[rsp + 0x30]
                 rsp = rsp + 0x20 rbx = mem64[rsp] rsp = rsp + 8 rsp = rsp + 8 ret mem64[rsp - 8]");
        assert_eq!(
            text,
            "u64 f(u32 edi, u64 rsi)
{
    u64 rbx;
    u8 frame[0x28];

    rbx = edi;
    *(u32 *)(frame + 4) = 5;
    frame[rsi & 7] = 1;
    sub_2000(frame + 4, 2);
    return rbx + ((u64 *)0x4000)[rbx] + (i8)frame[7] + *(u64 *)(rsp + 8);
}
"
        );
        // What is stored there and read by nobody is left out, and a value that was only for that as well.
        let text = c(&format!("bb0: t0:64 = rsi * 3 mem64[rsp - 0x10] = t0:64 rax = rdi {RET}"));
        assert_eq!(text, "u64 f(u64 rdi)\n{\n    return rdi;\n}\n");
        // The names of the array and of the others are never the same.
        let text = c(&format!(
            "bb0: t4294967295:64 = rdi + 1 goto bb1
             bb1: mem8[rsp - 8 + (t4294967295:64 & 7)] = 1 rax = zx64(mem8[rsp - 5]) {RET}"
        ));
        assert!(text.contains("frame[(rdi + 1) & 7] = 1;") || text.contains("frame[v0 & 7] = 1;"), "{text}");
    }

    #[test]
    fn numbers_with_a_remark() {
        let body = format!("bb0: rax = ite(rdi == 0x7c0dfcaa, 0x4000, zx64(mem8[0x4000 + zx64(rsi[7:0])])) {RET}");
        let f = parse(&format!("fn f @ 0x1000 sysv {{\n{body}\n}}")).unwrap();
        let mut names = Names::default();
        names.notes.insert((0x1000, 0x4000), "\"text\"".into());
        names.notes.insert((0x1000, 0x7c0dfcaa), "GetProcAddress by ror13".into());
        // Of another function.
        names.notes.insert((0x2000, 0), "no".into());
        let text = pseudo_c(&f, &names);
        let want = "rdi == 0x7c0dfcaa /* GetProcAddress by ror13 */ ? 0x4000 /* \"text\" */ : ((u8 *)0x4000 /* \"text\" */)[sil]";
        assert!(text.contains(want), "{text}");
    }

    /// Calls of functions that a file takes from outside have the arguments that these take.
    #[test]
    fn functions_from_outside() {
        let known = |n: &str, abi| Callee { name: CName::new(n, 0), shape: crate::known::known(n, abi) };
        let mut names = Names::default();
        names.notes.insert((0x1000, 0x4000), "\"a.txt\"".into());
        for (n, name) in ["CreateFileA", "CloseHandle", "WriteFile", "ExitProcess"].iter().enumerate() {
            names.imports.insert(0x5000 + 8 * n as u64, known(name, Abi::Windows));
        }
        for (n, name) in ["printf", "free", "mprotect"].iter().enumerate() {
            names.functions.insert(0x2000 + 0x10 * n as u64, known(name, Abi::SysV));
        }
        let text =
            |abi: &str, body: &str| pseudo_c(&parse(&format!("fn f @ 0x1000 {abi} {{\n{body}\n}}")).unwrap(), &names);
        // Three of them on the stack; the address is read first, as compilers do it.
        let a = text(
            "windows",
            "bb0: rsp = rsp - 0x48 t0:64 = mem64[0x5000] mem64[rsp + 0x30] = 0 mem32[rsp + 0x28] = 0x80 mem32[rsp + 0x20] = 3
                 r9 = 0 r8 = 1 rdx = 0x80000000 rcx = 0x4000 call t0:64 then bb1
             bb1: rcx = rax call mem64[0x5008] then bb2 bb2: rax = 0 rsp = rsp + 0x48 rsp = rsp + 8 ret mem64[rsp - 8]",
        );
        assert!(a.contains("CreateFileA((u8 *)0x4000 /* \"a.txt\" */, 0x80000000, 1, 0, 3, 0x80, 0);"), "{a}");
        assert!(a.contains("    CloseHandle(rax);\n    return 0;") && !a.contains("frame"), "{a}");
        // One that another block puts there, or that is an address in the array itself.
        let a = text(
            "windows",
            "bb0: rsp = rsp - 0x48 mem64[rsp + 0x20] = rdx if rdx == 0 goto bb1 else bb2 bb1: mem64[rsp + 0x20] = 5 goto bb2
             bb2: r9 = rsp + 0x38 r8 = 9 rdx = 0x4000 call mem64[0x5010] then bb3
             bb3: rax = zx64(mem32[rsp + 0x38]) rsp = rsp + 0x48 rsp = rsp + 8 ret mem64[rsp - 8]",
        );
        assert!(a.contains("WriteFile(rcx, 0x4000 /* \"a.txt\" */, 9, frame + 56, *(u64 *)(frame + 32));"), "{a}");
        // As many as are set, if the function itself decides that; and none that the function does not take.
        let a = text(
            "sysv",
            "bb0: t0:64 = rdi rdi = 0x4000 rsi = 7 rax = 0 rcx = 1 rdx = 2 call 0x2000 then bb1
             bb1: rdi = t0:64 call 0x2010 then bb2 bb2: rsp = rsp + 8 ret mem64[rsp - 8]",
        );
        assert!(
            a.contains("printf((u8 *)0x4000 /* \"a.txt\" */, 7, 2, 1);\n    free(rdi);") && !a.contains("rax"),
            "{a}"
        );
        let a = text("sysv", "bb0: call 0x2010 then bb1 bb1: rsp = rsp + 8 ret mem64[rsp - 8]");
        assert_eq!(a, "void f(void *rdi)\n{\n    free(rdi);\n}\n");
    }

    /// What nobody in the function reads any more is there for the caller. A callee may have changed it.
    #[test]
    fn what_is_left_in_rdx() {
        let of = |last: &str| {
            c(&format!(
                "bb0: rdx = rsi * 3 if rdi == 0 goto bb1 else bb2 bb1: mem64[rsi] = 1 goto bb3
                 bb2: mem64[rsi] = rdx goto bb3 bb3: {last}"
            ))
        };
        let text = of(&format!("rax = 1 {RET}"));
        assert!(
            text.contains("    rdx = rsi * 3;\n") && text.contains("    /* left in rdx: rdx */\n    return 1;"),
            "{text}"
        );
        let text = of(&format!("rdx = 0 rax = 1 {RET}"));
        assert!(text.contains("/* left in rdx: 0 */") && !text.contains("rdx: rdx"), "{text}");
        let text = of(&format!("rax = 1 call 0x2000 then bb4 bb4: {RET}"));
        assert!(!text.contains("left in"), "{text}");
    }

    /// Of a function that nobody knows, the arguments are what is set for it, and what may be handed on is said.
    #[test]
    fn arguments_for_an_unknown_function() {
        let has = |body: &str, call: &str| {
            let text = c(&format!("{body} {RET}"));
            assert!(text.contains(call), "{call}: {text}");
            text
        };
        // One after the other in blocks that only lead there, also in a loop.
        has(
            "bb0: rax = rsi goto bb1 bb1: rsi = zx64(rax[31:0]) goto bb2 bb2: rdi = sx64(rsi[7:0]) goto bb3
             bb3: call 0x2000 then bb4 bb4: if rax[0:0] goto bb1 else bb5 bb5:",
            "sub_2000((i64)(i8)rsi, rsi)",
        );
        // In two branches, or in one if the function was given it otherwise.
        let two = "bb0: if r8 == 0 goto bb1 else bb2 bb1: rdi = 1 rsi = 2 goto bb3 bb2: rdi = 2 rsi = 1 goto bb3";
        has(&format!("{two} bb3: call 0x2000 then bb4 bb4:"), "sub_2000(rdi, rsi /*, rdx, rcx, r8 */)");
        let one = "bb0: if rdi == 0 goto bb1 else bb2 bb1: rdi = 0x5000 goto bb2";
        has(&format!("{one} bb2: call 0x2000 then bb3 bb3:"), "sub_2000(rdi)");
        // But not what was needed for something else in one of the branches.
        let one = "bb0: rdi = 1 if rdx == 0 goto bb1 else bb2 bb1: rsi = rdx * 3 mem64[rdx] = rsi goto bb2";
        has(&format!("{one} bb2: call 0x2000 then bb3 bb3:"), "sub_2000(/* rdi, rsi, rdx */)");
        // Set earlier, and what the function got itself.
        let early = "bb0: rdi = 1 rsi = 5 if rdx == 0 goto bb1 else bb2 bb1: call 0x2000 then bb2";
        has(&format!("{early} bb2:"), "sub_2000(/* rdi, rsi, rdx */)");
        // Something that another callee has left, and nothing behind it.
        let two = "bb0: rdx = rdi call 0x2000 then bb1 bb1: rsi = 5 call 0x3000 then bb2 bb2:";
        let text = has(two, "sub_3000(undefined(), 5)");
        assert!(text.contains("sub_2000(rdi, rsi, rdi)"), "{text}");
    }

    /// A register that holds what the callee gets already is not set any more in a simplified form. In the code itself it is.
    #[test]
    fn what_the_code_sets_is_an_argument() {
        let f = |body: &str| parse(&format!("fn f @ 0x1000 sysv {{\n{body}\n}}")).unwrap();
        for (to, rest) in [("0x2000", "dl"), ("mem64[0x5000]", "dl"), ("mem64[rcx]", "dl, rcx")] {
            let original = f(&format!(
                "bb0: t0:64 = rsi t1:64 = {to} goto bb1 bb1: rsi = t0:64 rdi = zx64(rdx[7:0] & 0x7f) call t1:64 then bb2
                 bb2: {RET}"
            )
            .replace("t1:64 = 0x2000", "t1:64 = 0x2000:64"));
            let now = f(&format!("bb0: rdi = zx64(rdx[7:0] & 0x7f) call {to} then bb1 bb1: {RET}"));
            let mut names = Names::default();
            let text = pseudo_c(&now, &names);
            assert!(text.contains(&format!("(dl & 0x7f /*, rsi, {rest} */);")), "{text}");
            names.calls.insert(0x1000, Calls::of(&original));
            let text = pseudo_c(&now, &names);
            assert!(text.contains(&format!("(dl & 0x7f, rsi /*, {rest} */);")), "{text}");
        }
        // Of two calls that cannot be told apart only what both have is certain.
        let original = f(&format!("bb0: rdi = 1 rsi = 2 call rax then bb1 bb1: rdi = 1 call rax then bb2 bb2: {RET}"));
        let mut names = Names::default();
        names.calls.insert(0x1000, Calls::of(&original));
        let now = f(&format!(
            "bb0: rdi = 1 goto bb1 bb1: if rsi == 0 goto bb2 else bb3 bb2: call mem64[rdx] then bb3 bb3: {RET}"
        ));
        let text = pseudo_c(&now, &names);
        assert!(text.contains("(rdi /*, rsi, rdx */)"), "{text}");
    }

    #[test]
    fn one_question_after_the_other() {
        let text = c(&format!(
            "bb0: if rdi == 0 goto bb1 else bb2 bb1: mem8[rsi] = 1 goto bb9
             bb2: if rdi == 1 goto bb3 else bb4 bb3: mem8[rsi] = 2 goto bb9
             bb4: if rdi == 2 goto bb5 else bb6 bb5: mem8[rsi] = 3 goto bb9
             bb6: mem8[rsi] = 4 if rdi == 3 goto bb7 else bb8 bb7: mem8[rsi + 1] = 5 goto bb9
             bb8: goto bb9 bb9: mem8[rsi + 9] = 6 {RET}"
        ));
        assert_eq!(
            text,
            "void f(u64 rdi, u8 *rsi)
{
    if (rdi == 0) {
        *rsi = 1;
    } else if (rdi == 1) {
        *rsi = 2;
    } else if (rdi == 2) {
        *rsi = 3;
    } else {
        *rsi = 4;
        if (rdi == 3) {
            rsi[1] = 5;
        }
    }
    rsi[9] = 6;
}
"
        );
        // A question that leads to the same place either way is none.
        let text = c(&format!("bb0: if rdi == 0 goto bb1 else bb1 bb1: mem8[rsi] = 1 {RET}"));
        assert!(!text.contains("if") && !text.contains("goto"), "{text}");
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
