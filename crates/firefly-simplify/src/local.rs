//! A function in which every block says in fewer words what it does. No value moves over the end of a block, so both forms have
//! the same in registers and memory wherever a block ends, and there is little to prove. This is for functions whose simpler
//! forms are out of reach of a solver.

use std::cell::Cell;
use std::collections::HashMap;

use firefly_ir::{BinOp, Block, CmpOp, Expr, Function, Loc, RSP, Stmt, Term, mask};

use crate::graph::{Graph, Leaf, Node, V};
use crate::tidy::{arrange, join, nodes, number, reads, skip_empty, sweep, with};
use crate::{STATEMENTS, mba, on_deep_stack, size};

/// How often what became shorter is looked at again.
const ROUNDS: usize = 4;

/// Writes comparisons for what flags say together, and the parts of values that were put together, constants and copies for
/// the places that hold them, all inside of one block. Then it leaves out what nobody reads. `None`: there is nothing of
/// this, or the function is too large.
pub fn local(f: &Function) -> Option<Function> {
    if size(f).statements > STATEMENTS {
        return None;
    }
    let out = on_deep_stack(|| rounds(f))?;
    out.check().ok()?;
    (out.blocks != f.blocks).then_some(out)
}

fn rounds(f: &Function) -> Function {
    let mut now = f.clone();
    for _ in 0..ROUNDS {
        let before = now.clone();
        skip_empty(&mut now);
        join(&mut now);
        arrange(&mut now);
        now.blocks.iter_mut().for_each(block);
        now = sweep(&now).unwrap_or(now);
        number(&mut now, &[]);
        if now.blocks == before.blocks {
            break;
        }
    }
    now
}

fn block(b: &mut Block) {
    let mut g = Graph::default();
    let mem = g.mem_entry();
    let mut now = Now { g, mem, places: Places::default(), shorter: HashMap::new() };
    let old = std::mem::take(&mut b.stmts);
    b.stmts = old.into_iter().enumerate().filter_map(|(n, s)| now.statement(n, s)).collect();
    if let Some(Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e)) = &mut b.term {
        *e = now.value(e).1;
    }
    let to = match &b.term {
        Some(Term::If(Expr::Const(_, c), x, y)) => Some(if *c == 1 { *x } else { *y }),
        Some(Term::Switch(Expr::Const(_, c), cases, other)) => {
            Some(cases.iter().find(|x| u128::from(x.0) == *c).map_or(*other, |x| x.1))
        }
        _ => None,
    };
    if let Some(to) = to {
        b.term = Some(Term::Goto(to));
    }
}

/// One point of a block.
struct Now {
    g: Graph,
    mem: V,
    places: Places,
    /// What became of values that were looked at.
    shorter: HashMap<V, V>,
}

impl Now {
    /// The statement in its new form. `None`: it changes nothing.
    fn statement(&mut self, n: usize, s: Stmt) -> Option<Stmt> {
        Some(match s {
            Stmt::Set(l, e) => {
                let (v, new) = self.value(&e);
                if self.places.holds.get(&l) == Some(&v) {
                    return None;
                }
                if l.width() == 1 || self.g.as_const(v).is_some() {
                    let cost = self.places.cost(&new);
                    self.places.inside.insert(l, cost);
                } else {
                    self.places.inside.remove(&l);
                }
                self.places.put(&mut self.g, l, v);
                Stmt::Set(l, new)
            }
            Stmt::Store { bytes, addr, value } => {
                let ((a, addr), (v, value)) = (self.value(&addr), self.value(&value));
                let mem = self.g.store(bytes, self.mem, a, v);
                if mem == self.mem {
                    return None;
                }
                self.mem = mem;
                Stmt::Store { bytes, addr, value }
            }
            Stmt::Havoc(l) => {
                let v = self.g.leaf(Leaf::Havoc(0, n as u32), l.width());
                self.places.inside.remove(&l);
                self.places.put(&mut self.g, l, v);
                Stmt::Havoc(l)
            }
        })
    }

    /// What an expression gives here, and the expression in terms of what the places hold here, if that is no longer.
    fn value(&mut self, e: &Expr) -> (V, Expr) {
        let Now { g, mem, places, shorter } = self;
        let v = g.read(e, &mut |g, l| places.get(g, l), &mut |g, n, a| g.load(n, a, *mem));
        let v = compared(g, v, shorter);
        let new = places.write(g, v, *mem, e);
        (v, new.unwrap_or_else(|| places.constants(g, e)))
    }
}

/// The value with comparisons for what signs, overflows and other conditions say together.
fn compared(g: &mut Graph, v: V, done: &mut HashMap<V, V>) -> V {
    // Memory stays as it is: loads are recognised by it.
    if g.width(v) == 0 {
        return v;
    }
    if let Some(s) = done.get(&v) {
        return *s;
    }
    let children: Vec<V> = g.children(v).collect();
    let new: Vec<V> = children.iter().map(|c| compared(g, *c, done)).collect();
    let mut s = if children == new { v } else { g.rebuild(v, &new) };
    // To compare two numbers in a shorter way takes more than one look at them.
    let numbers = matches!(g.node(s), Node::Cmp(_, a, _) if g.width(a) > 1);
    if g.width(s) == 1 && !numbers {
        s = mba::shorten(g, s);
    }
    done.insert(v, s);
    done.insert(s, s);
    s
}

/// More places than this for one value are not kept.
const MANY: usize = 16;

/// What the places hold. In the lists some may not hold any more what they are there for.
#[derive(Default)]
struct Places {
    holds: HashMap<Loc, V>,
    /// Those that hold a value, the first one first.
    same: HashMap<V, Vec<Loc>>,
    /// Those that hold it with a constant added.
    sums: HashMap<V, Vec<Loc>>,
    /// Those that hold it in their lower bits, with all that they hold.
    parts: HashMap<V, Vec<(Loc, V)>>,
    /// How long the conditions and constants are that were computed in this block. They are written out where they are used.
    inside: HashMap<Loc, usize>,
}

fn add<T: PartialEq>(all: &mut HashMap<V, Vec<T>>, v: V, x: T) {
    let all = all.entry(v).or_default();
    if all.len() < MANY && !all.contains(&x) {
        all.push(x);
    }
}

impl Places {
    fn get(&mut self, g: &mut Graph, l: Loc) -> V {
        if let Some(v) = self.holds.get(&l) {
            return *v;
        }
        let v = g.leaf(Leaf::Entry(l), l.width());
        self.put(g, l, v);
        v
    }

    fn put(&mut self, g: &mut Graph, l: Loc, v: V) {
        self.holds.insert(l, v);
        if g.as_const(v).is_some() || self.inside.contains_key(&l) {
            return;
        }
        add(&mut self.same, v, l);
        let w = g.width(v);
        if let (Some(base), _) = g.offset(v)
            && w > 1
        {
            add(&mut self.sums, base, l);
        }
        for part in [8, 16, 32, 64].into_iter().filter(|p| *p < w) {
            let low = g.extract(part - 1, 0, v);
            if g.as_const(low).is_none() {
                add(&mut self.parts, low, (l, v));
            }
        }
    }

    /// How long an expression is with the conditions and constants that it reads.
    fn cost(&self, e: &Expr) -> usize {
        let mut n = 0usize;
        e.visit(&mut |e| {
            let more = if let Expr::Loc(l) = e { self.inside.get(l) } else { None };
            n = n.saturating_add(1 + more.unwrap_or(&0));
        });
        n
    }

    /// The expression with the constants that places hold.
    fn constants(&self, g: &Graph, e: &Expr) -> Expr {
        let mut by = Vec::new();
        e.visit(&mut |e| {
            if let Expr::Loc(l) = e
                && let Some(c) = self.holds.get(l).and_then(|v| g.as_const(*v))
            {
                by.push((*l, Expr::int(l.width(), c)));
            }
        });
        with(e, &by)
    }

    /// The value in terms of what the places hold now. `None`: that is longer than `old`, or a value is gone.
    fn write(&self, g: &Graph, v: V, mem: V, old: &Expr) -> Option<Expr> {
        let most = self.cost(old);
        let rsp = Some(Loc::Reg(RSP)).filter(|l| reads(old, *l));
        // What is written for a shift or a mask is one node less than what is looked at.
        let left = Cell::new(most.saturating_mul(2).saturating_add(8));
        let out = Out { places: self, mem, rsp, left };
        let e = out.expr(g, v).ok()?;
        (out.left.get() > 0 && nodes(&e) <= most).then_some(e)
    }
}

/// An expression that is written.
struct Out<'a> {
    places: &'a Places,
    mem: V,
    /// `rsp`, if that is what was read there. It is read again, though others may hold the same: `rbp` does, where a function
    /// ends.
    rsp: Option<Loc>,
    /// So many values may still be looked at.
    left: Cell<usize>,
}

impl<'a> Out<'a> {
    fn expr(&self, g: &Graph, v: V) -> Result<Expr, V> {
        g.write(v, &mut |g, v| {
            if self.left.get() == 0 {
                // Too long already: the rest does not matter.
                return Ok(Expr::int(g.width(v), 0));
            }
            self.left.set(self.left.get() - 1);
            match g.node(v) {
                _ if let Some(e) = self.held(g, v) => Ok(e),
                Node::Cmp(op @ (CmpOp::Eq | CmpOp::Ne), a, b) if let Some(e) = self.equal(g, op, a, b) => Ok(e),
                Node::Load(n, a, _) if g.loads_same(v, self.mem) => Ok(Expr::load(n, self.expr(g, a)?)),
                _ => Err(v),
            }
        })
    }

    /// A value that some place holds: all of it, or it in its lower bits, or it and a constant.
    fn held(&self, g: &Graph, v: V) -> Option<Expr> {
        let Places { holds, same, sums, parts, .. } = self.places;
        let first = |all: Option<&'a Vec<Loc>>| self.rsp.into_iter().chain(all.into_iter().flatten().copied());
        if let Some(l) = first(same.get(&v)).find(|l| holds.get(l) == Some(&v)) {
            return Some(Expr::Loc(l));
        }
        let w = g.width(v);
        if let Some((l, _)) = parts.get(&v).and_then(|all| all.iter().find(|(l, whole)| holds.get(l) == Some(whole))) {
            return Some(Expr::extract(w - 1, 0, Expr::Loc(*l)));
        }
        let (base, c) = g.offset(v);
        let more = |l: Loc| {
            let (b, d) = g.offset(*holds.get(&l)?);
            (b == base).then(|| (l, c.wrapping_sub(d) & mask(w)))
        };
        let (l, k) = first(sums.get(&base?)).find_map(more)?;
        Some(if k > mask(w) >> 1 {
            Expr::bin(BinOp::Sub, Expr::Loc(l), Expr::int(w, k.wrapping_neg()))
        } else {
            Expr::bin(BinOp::Add, Expr::Loc(l), Expr::int(w, k))
        })
    }

    /// The comparison of a number with a constant, where some place holds the number and a constant more.
    fn equal(&self, g: &Graph, op: CmpOp, a: V, b: V) -> Option<Expr> {
        let c = g.as_const(b)?;
        let (Expr::Bin(add @ (BinOp::Add | BinOp::Sub), l, k), w) = (self.held(g, a)?, g.width(a)) else { return None };
        let Expr::Const(_, k) = *k else { return None };
        let c = if add == BinOp::Add { c.wrapping_sub(k) } else { c.wrapping_add(k) };
        Some(Expr::cmp(op, (*l).clone(), Expr::int(w, c & mask(w))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use firefly_ir::text::parse;

    fn text(body: &str) -> String {
        let f = parse(&format!("fn f @ 0x1000 sysv {{\n{body}\n}}")).unwrap();
        let text = local(&f).unwrap_or(f).to_string();
        text.lines().skip(1).map(str::trim).filter(|l| *l != "}").collect::<Vec<_>>().join(" ")
    }

    const RET: &str = "rsp = rsp + 8 ret mem64[rsp - 8]";

    /// The compiler compares in one instruction and jumps in the next one, which can be a block of its own.
    #[test]
    fn flags_become_comparisons() {
        let of = |test: &str| {
            text(&format!(
                "bb0: t0:32 = rdi[31:0] - rsi[31:0] cf = rdi[31:0] <u rsi[31:0] zf = t0:32 == 0 sf = t0:32[31:31]
                      of = ((rdi[31:0] ^ rsi[31:0]) & (rdi[31:0] ^ t0:32))[31:31] goto bb1
                 bb1: if {test} goto bb2 else bb3 bb2: rax = 1 {RET} bb3: rax = 0 {RET}"
            ))
        };
        for (test, want) in [
            ("sf == of", "bb0: if rsi[31:0] <=s rdi[31:0] goto bb1"),
            ("sf != of", "bb0: if rdi[31:0] <s rsi[31:0] goto bb1"),
            ("zf | (sf != of)", "bb0: if rdi[31:0] <=s rsi[31:0] goto bb1"),
            ("~(cf | zf)", "bb0: if rsi[31:0] <u rdi[31:0] goto bb1"),
            ("cf", "bb0: if rdi[31:0] <u rsi[31:0] goto bb1"),
        ] {
            let text = of(test);
            assert!(text.starts_with(want), "{test}: {text}");
        }
    }

    /// A byte is put into a register, stored, and read again.
    #[test]
    fn parts_copies_and_constants() {
        let a = text(&format!(
            "bb0: rax = cat(rax[63:8], rsi[7:0]) mem8[rdi] = rax[7:0] rcx = zx64(zx32(mem8[rdi])) rdx = zx64(rcx[31:0])
                  rcx = 8 rax = rdx + rcx * 4 rcx = 0 rdx = 0 {RET}"
        ));
        assert_eq!(
            a,
            "bb0: mem8[rdi] = rsi[7:0] rcx = zx64(rsi[7:0]) rax = rcx + 0x20 rdx = 0 rsp = rsp + 8 ret mem64[rsp - 8]"
        );
    }

    /// Something is read once if nothing was stored in between, and what is stored where it came from is left out. A store
    /// through another pointer may have changed it.
    #[test]
    fn loads_and_stores() {
        let of = |between: &str| {
            text(&format!("bb0: rax = mem64[rdi] mem64[rdi] = rax {between} rcx = mem64[rdi] rax = rax + rcx {RET}"))
        };
        let one = of("");
        assert!(one.matches("mem64[rdi]").count() == 1 && !one.contains("rcx"), "{one}");
        let two = of("mem64[rsi] = 1");
        assert!(two.matches("= mem64[rdi]").count() == 2 && !two.contains("mem64[rdi] ="), "{two}");
        assert_eq!(of("mem64[rdi + 8] = 1").matches("= mem64[rdi]").count(), 1);
    }

    /// The way out of a function stays the one that it is, though `rbp` holds the same as `rsp`.
    #[test]
    fn the_stack_is_reached_as_before() {
        let a = text(&format!(
            "bb0: mem64[rsp - 8] = rbp rsp = rsp - 8 rbp = rsp mem64[rbp - 8] = rdi rsp = rsp - 0x20 call 0x2000 then bb1
             bb1: rax = mem64[rbp - 8] rdx = 0 rsp = rbp rbp = mem64[rsp] rsp = rsp + 8 {RET}"
        ));
        assert!(a.contains("rsp = rbp rbp = mem64[rsp] rsp = rsp + 8"), "{a}");
    }

    /// What one block knows is no business of the next one, and a loop stays as it is.
    #[test]
    fn nothing_moves_over_the_end_of_a_block() {
        let a = text(&format!(
            "bb0: mem32[rsp - 0x10] = 0 goto bb1
             bb1: rax = zx64(mem32[rsp - 0x10]) if rax[31:0] == rdi[31:0] goto bb3 else bb2
             bb2: rcx = zx64(mem32[rsp - 0x10]) t0:32 = rcx[31:0] + 1 mem32[rsp - 0x10] = t0:32 goto bb1
             bb3: rax = zx64(mem32[rsp - 0x10]) rdx = 0 {RET}"
        ));
        assert_eq!(a.matches("mem32[rsp - 0x10]").count(), 5, "{a}");
        assert!(a.contains("t0:32 = rcx[31:0] + 1 mem32[rsp - 0x10] = t0:32 goto bb1"), "{a}");
    }

    /// A processor divides twice as many bits as the program asked for, and traps if the result does not fit. With a constant it
    /// always does.
    #[test]
    fn a_division_by_a_constant() {
        let of = |cut: &str, op: &str, by: &str| {
            text(&format!(
                "bb0: rcx = {by} t0:128 = {cut}128(rdi) t1:128 = {cut}128(rcx) t2:128 = t0:128 /{op} t1:128
                      if (t1:128 != 0) & (t2:128 == {cut}128(t2:128[63:0])) goto bb1 else bb2
                 bb1: rax = t2:128[63:0] rdx = (t0:128 %{op} t1:128)[63:0] rcx = 0 {RET}
                 bb2: trap 0"
            ))
        };
        let unsigned = of("zx", "u", "0x64");
        assert!(unsigned.contains("rdi /u 0x64") && unsigned.contains("rdx = rdi %u 0x64"), "{unsigned}");
        let signed = of("sx", "s", "0x64");
        assert!(signed.contains("rdi /s 0x64") && signed.contains("rdx = rdi %s 0x64"), "{signed}");
        assert!(!unsigned.contains("trap") && !unsigned.contains("goto"), "{unsigned}");
        assert!(!signed.contains("trap") && !signed.contains("goto"), "{signed}");
        // By -1 the least number has no result.
        assert!(of("sx", "s", "0xffffffffffffffff").contains("trap 0"));
    }

    /// A branch that the block itself decides is none, and what is only reached by it is gone.
    #[test]
    fn a_decided_branch() {
        let a =
            text(&format!("bb0: rcx = 7 if rcx != 0 goto bb1 else bb2 bb1: rax = rdi + rcx rdx = 0 {RET} bb2: trap 0"));
        assert_eq!(a, "bb0: rax = rdi + 7 rdx = 0 rsp = rsp + 8 ret mem64[rsp - 8]");
        let a = text(&format!(
            "bb0: rcx = 2 switch rcx {{ 1: bb1, 2: bb2, else: bb3 }} bb1: rax = 1 {RET} bb2: rax = 2 rdx = 0 {RET} bb3: trap 3"
        ));
        assert_eq!(a, "bb0: rax = 2 rdx = 0 rsp = rsp + 8 ret mem64[rsp - 8]");
    }
}
