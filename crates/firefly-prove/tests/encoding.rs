//! What the kernel makes of a function has to be what the interpreter does with it, and what the solver reads has to
//! be what the terms mean.

mod common;

use std::collections::BTreeMap;

use common::random::Rng;
use firefly_ir::interp::State;
use firefly_ir::{Function, Loc, RSP, mask};
use firefly_prove::concrete::{self, Stop as End};
use firefly_prove::kernel::{Kernel, Stop};
use firefly_prove::proof::{Cover, Cut, Edge, Memory, Node, Proof, Relation, Side};
use firefly_prove::solver::Sat;
use firefly_prove::term::{Node as Term, T, Terms};
use firefly_prove::{Input, Solver, Val};

/// Every block once, for a function in which no block goes back to block 0.
fn plain(f: &Function) -> Cover {
    let node = |(block, b): (usize, &firefly_ir::Block)| Node {
        block,
        next: b.term.as_ref().unwrap().targets().into_iter().map(Edge::To).collect(),
    };
    Cover { nodes: f.blocks.iter().enumerate().map(node).collect() }
}

fn proof(f: &Function, memory: Memory) -> Proof {
    // Every byte that could be written.
    let written: Vec<(i64, u8)> = (-24..0).map(|o| (o, 1)).collect();
    Proof {
        memory,
        aligned: true,
        covers: [plain(f), plain(f)],
        cuts: vec![Cut { at: [0, 0], relation: Relation::default() }],
        calls: vec![],
        havoc: vec![],
        outputs: vec![],
        ways: vec![],
        constants: vec![],
        written: [written.clone(), written],
    }
}

fn input(r: &mut Rng, f: &Function) -> Input {
    let mut regs: BTreeMap<Loc, u128> = BTreeMap::new();
    for l in firefly_prove::kernel::locs(f) {
        if !matches!(l, Loc::Tmp(..)) {
            regs.insert(l, r.number(l.width()));
        }
    }
    let sp = 0x7fff_0000_0008 + u128::from(r.next() & 0xfff0);
    regs.insert(Loc::Reg(RSP), sp);
    // Pointers that are near each other and near what lies above the frame.
    let base = if r.below(2) == 0 { sp } else { 0x5000 };
    regs.insert(Loc::Reg(6), base + r.below(12) as u128);
    regs.insert(Loc::Reg(7), base + r.below(12) as u128);
    let regs = regs.into_iter().map(|(loc, value)| Val { loc, value }).collect();
    Input { regs, fill: r.next(), seed: r.next(), ..Input::default() }
}

/// The value of terms on an input.
fn eval(k: &Kernel, input: &Input, roots: &[T], undefined: &BTreeMap<T, u128>) -> Vec<u128> {
    let state = input.state();
    let by: BTreeMap<T, u128> = k.inputs.iter().map(|(l, t)| (*t, state.get(*l))).collect();
    let var = |t: T| by.get(&t).or(undefined.get(&t)).copied().unwrap_or(0);
    k.t.eval(roots, &var, &|_, a| state.byte(a))
}

fn agree(f: &Function, memory: Memory, r: &mut Rng, runs: usize) -> usize {
    let p = proof(f, memory);
    let mut k = Kernel::new([f, f], &p, 1_000_000);
    let [st, _] = k.entry();
    let yes = k.t.bool(true);
    let ends = k.run(Side::Original, 0, st, yes).unwrap();
    let mut seen = 0;
    for _ in 0..runs {
        let mut i = input(r, f);
        let run = concrete::run(f, 0, &mut i, None, 100, |_, _| true);
        let guards: Vec<T> = ends.iter().map(|e| e.guard).collect();
        let on: Vec<usize> =
            eval(&k, &i, &guards, &BTreeMap::new()).iter().enumerate().filter(|g| *g.1 == 1).map(|g| g.0).collect();
        assert_eq!(on.len(), 1, "one end is reached\n{f}");
        let end = &ends[on[0]];
        match (&end.stop, &run.stop) {
            (Stop::Ret(t), End::Returned(a)) => {
                assert_eq!(eval(&k, &i, &[*t], &BTreeMap::new()), [u128::from(*a)], "return address\n{f}");
            }
            (Stop::Trap(a), End::Trapped(b)) => assert_eq!(a, b),
            (a, b) => panic!("{a:?} and {b:?}\n{f}"),
        }
        let locs: Vec<(Loc, T)> = end.state.locs.iter().map(|(l, t)| (*l, *t)).collect();
        let terms: Vec<T> = locs.iter().map(|x| x.1).collect();
        for ((l, _), v) in locs.iter().zip(eval(&k, &i, &terms, &BTreeMap::new())) {
            assert_eq!(v, run.state.get(*l), "{l} with {memory:?}\n{f}\n{i:?}");
        }
        // Memory: all that was written, and what lies around the pointers.
        let sp = i.sp();
        let mut places: Vec<u64> = run.state.mem.keys().copied().collect();
        places.extend((0..40).map(|x| sp.wrapping_sub(24).wrapping_add(x)));
        for a in places {
            let off = a.wrapping_sub(sp) as i64;
            let t = if memory == Memory::Split && (-24..0).contains(&off) {
                k.item(Side::Original, &end.state, firefly_prove::proof::Item::Slot(off, 1))
            } else {
                let at = k.t.int(64, a.into());
                k.t.select(end.state.mem, at, false)
            };
            let v = eval(&k, &i, &[t], &BTreeMap::new())[0];
            assert_eq!(v, u128::from(run.state.byte(a)), "mem8[sp + {off}] with {memory:?}\n{f}\n{i:?}");
        }
        seen += 1;
    }
    seen
}

#[test]
fn the_kernel_does_what_the_interpreter_does() {
    let mut r = Rng(11);
    let mut seen = 0;
    for _ in 0..3000 {
        let f = r.function(false);
        // The pointers of these runs stay out of the frame, so that both models have to be right.
        seen += agree(&f, Memory::Flat, &mut r, 5);
        seen += agree(&f, Memory::Split, &mut r, 5);
    }
    assert_eq!(seen, 30_000);
}

/// A solver gets the same terms, with all variables fixed, and has to come to the same values.
#[test]
fn the_solver_reads_what_the_terms_mean() {
    let solver = Solver { timeout_ms: 60_000, ..Solver::default() };
    let mut r = Rng(5);
    for round in 0..40 {
        let mut t = Terms::new(false);
        let mut vars: BTreeMap<Loc, (T, u128)> = BTreeMap::new();
        let mut goals = vec![];
        let mem = t.mem("m");
        let state = State { fill: round, ..State::default() };
        for _ in 0..40 {
            let w = r.one(&[1, 7, 8, 32, 33, 64, 128]);
            let e = r.expr(w, 3, false);
            let v = term(&mut t, &mut r, &mut vars, &e);
            // And a byte of memory, after a store that may or may not hit it.
            let a = t.int(64, 0x100 + r.below(4) as u128);
            let b = t.var(64, "a", false);
            let byte = t.int(8, r.number(8));
            let m = t.store(mem, b, byte);
            let s = t.select(m, a, false);
            let at = 0x100 + r.below(4) as u128;
            vars.insert(Loc::Tmp(b, 64), (b, at));
            goals.push(v);
            goals.push(s);
        }
        let values = {
            let by: BTreeMap<T, u128> = vars.values().copied().collect();
            t.eval(&goals, &|x| by[&x], &|_, a| state.byte(a))
        };
        let mut roots = goals.clone();
        roots.extend(vars.values().map(|v| v.0));
        roots.push(mem);
        let mut text = String::from("(set-logic QF_ABV)\n");
        t.smt(&roots, &mut text);
        let bits = |w: u8, v: u128| format!("#b{v:0n$b}", n = usize::from(w));
        for (v, x) in vars.values() {
            text += &format!("(assert (= {} {}))\n", t.smt_ref(*v), bits(t.width(*v), *x));
        }
        for a in 0x100..0x104 {
            let b = bits(8, state.byte(a).into());
            text += &format!("(assert (= (select {} #x{a:016x}) {b}))\n", t.smt_ref(mem));
        }
        let differ = |values: &[u128]| {
            let each: Vec<String> = goals
                .iter()
                .zip(values)
                .map(|(g, v)| format!("(not (= {} {}))", t.smt_ref(*g), bits(t.width(*g), *v)))
                .collect();
            format!("{text}(assert (or {}))\n(check-sat)\n", each.join(" "))
        };
        assert_eq!(solver.check(&differ(&values)).unwrap(), Sat::No, "round {round}");
        let mut wrong = values.clone();
        let n = r.below(wrong.len());
        wrong[n] ^= 1;
        assert_eq!(solver.check(&differ(&wrong)).unwrap(), Sat::Yes, "round {round}");
    }
}

fn term(t: &mut Terms, r: &mut Rng, vars: &mut BTreeMap<Loc, (T, u128)>, e: &firefly_ir::Expr) -> T {
    use firefly_ir::Expr::*;
    let mut go = |e: &firefly_ir::Expr, t: &mut Terms| term(t, r, vars, e);
    match e {
        Const(w, v) => t.int(*w, *v),
        Loc(l) => {
            if let Some(v) = vars.get(l) {
                return v.0;
            }
            let v = t.var(l.width(), &l.to_string(), false);
            vars.insert(*l, (v, r.number(l.width())));
            v
        }
        Load(..) => unreachable!("no loads were asked for"),
        Un(op, a) => {
            let a = go(a, t);
            t.un(*op, a)
        }
        Bin(op, a, b) => {
            let (a, b) = (go(a, t), go(b, t));
            t.bin(*op, a, b)
        }
        Cmp(op, a, b) => {
            let (a, b) = (go(a, t), go(b, t));
            t.cmp(*op, a, b)
        }
        Ite(c, a, b) => {
            let (c, a, b) = (go(c, t), go(a, t), go(b, t));
            t.ite(c, a, b)
        }
        Zext(w, a) => {
            let a = go(a, t);
            t.zext(*w, a)
        }
        Sext(w, a) => {
            let a = go(a, t);
            t.sext(*w, a)
        }
        Extract(h, l, a) => {
            let a = go(a, t);
            t.extract(*h, *l, a)
        }
        Concat(a, b) => {
            let (a, b) = (go(a, t), go(b, t));
            t.concat(a, b)
        }
    }
}

/// A condition `x = t` gives `x` its value. The other terms without `x` have the values that they had with it.
#[test]
fn solved_variables() {
    let mut r = Rng(17);
    let mut solved = 0;
    for _ in 0..4000 {
        let mut t = Terms::new(false);
        let mut vars = BTreeMap::new();
        let w = r.one(&[8, 32, 64]);
        let by = r.expr(w, 2, false);
        let by = term(&mut t, &mut r, &mut vars, &by);
        let x = t.var(w, "x", false);
        let equation = t.eq(x, by);
        let mut roots = vec![equation];
        for _ in 0..3 {
            // Some other register stands for the new variable here.
            let e = r.expr(w, 3, false);
            let y = term(&mut t, &mut r, &mut vars, &e);
            let sum = t.bin(firefly_ir::BinOp::Mul, y, x);
            roots.push(t.bin(firefly_ir::BinOp::Xor, sum, y));
        }
        // Before the conditions end, a second one that cannot be solved.
        let circular = t.bin(firefly_ir::BinOp::Mul, x, x);
        let circular = t.eq(x, circular);
        roots.insert(1, circular);
        let old = roots.clone();
        solved += u32::from(t.solve(&mut roots, 2));
        // One of two variables that are equal may be the other's value, so it need not be `x` that is gone.
        assert!(t.vars(&roots).len() < t.vars(&old).len());
        for _ in 0..3 {
            let mut by_var: BTreeMap<T, u128> = vars.values().map(|v| (v.0, r.number(t.width(v.0)))).collect();
            let value = t.eval(&[by], &|v| by_var[&v], &|_, _| 0)[0];
            by_var.insert(x, value);
            let before = t.eval(&old, &|v| by_var[&v], &|_, _| 0);
            assert_eq!(before, t.eval(&roots, &|v| by_var[&v], &|_, _| 0));
        }
    }
    assert_eq!(solved, 4000);
}

/// The flags of a subtraction as an order, for all numbers of 4 bits, and the orders themselves.
#[test]
fn orders_have_one_shape() {
    use firefly_ir::{BinOp::*, CmpOp};
    let w = 4;
    // Two variables, or a variable and each number.
    for number in (0..16u128).map(Some).chain([None]) {
        let mut t = Terms::new(false);
        let a = t.var(w, "a", false);
        let b = match number {
            Some(n) => t.int(w, n),
            None => t.var(w, "b", false),
        };
        for (a, b) in [(a, b), (b, a)] {
            let d = t.bin(Sub, a, b);
            let zf = t.eq(a, b);
            let sf = t.extract(3, 3, d);
            let (x, y) = (t.bin(Xor, a, b), t.bin(Xor, a, d));
            let both = t.bin(And, x, y);
            let of = t.extract(3, 3, both);
            let same = t.eq(sf, of);
            let differ = t.bin(Xor, sf, of);
            let jle = t.bin(Or, zf, differ);
            let jg = t.not(jle);
            let not_zf = t.not(zf);
            let jg_too = t.bin(And, not_zf, same);
            let cf = t.cmp(CmpOp::Ult, a, b);
            let jbe = t.bin(Or, zf, cf);
            let not_cf = t.not(cf);
            let ja = t.bin(And, not_zf, not_cf);
            let orders = [CmpOp::Eq, CmpOp::Slt, CmpOp::Sle, CmpOp::Ult, CmpOp::Ule].map(|o| t.cmp(o, a, b));
            let wide = [CmpOp::Slt, CmpOp::Sle, CmpOp::Ult, CmpOp::Ule].map(|o| {
                let (x, y) = (t.zext(6, a), t.zext(6, b));
                let (u, v) = (t.sext(6, a), t.sext(6, b));
                [t.cmp(o, x, y), t.cmp(o, u, v), t.cmp(o, x, v)]
            });
            if number.is_none() {
                assert_eq!([differ, jle, cf, jbe], [orders[1], orders[2], orders[3], orders[4]]);
                assert_eq!((jg, ja), (jg_too, t.not(jbe)));
            }
            let mut roots = vec![same, differ, jle, jg, jg_too, jbe, ja];
            roots.extend(orders);
            roots.extend(wide.as_flattened());
            for (x, y) in (0..16u128).flat_map(|x| (0..16u128).map(move |y| (x, y))) {
                let of = |s: T| t.eval(&[s], &|v| if t.smt_ref(v).starts_with("|a") { x } else { y }, &|_, _| 0)[0];
                let (p, q) = (of(a), of(b));
                let signed = |v: u128| (v as i32) << 28 >> 28;
                let (sp, sq) = (signed(p), signed(q));
                let mut want = vec![sp >= sq, sp < sq, sp <= sq, sp > sq, sp > sq, p <= q, p > q];
                want.extend([p == q, sp < sq, sp <= sq, p < q, p <= q]);
                let six = |v: i32| (v & 63) as u128;
                want.extend([p < q, sp < sq, (p as i32) < sq, p <= q, sp <= sq, p as i32 <= sq]);
                want.extend([p < q, six(sp) < six(sq), p < six(sq), p <= q, six(sp) <= six(sq), p <= six(sq)]);
                let got = t.eval(&roots, &|v| if t.smt_ref(v).starts_with("|a") { x } else { y }, &|_, _| 0);
                assert_eq!(got.iter().map(|g| *g == 1).collect::<Vec<_>>(), want, "{p} and {q}");
            }
        }
    }
}

/// Conditions that compare `x + c` with a number, joined in pairs: the term has the right value for each `x`, and it is
/// the same term whenever the same numbers fulfil it and they are one range.
#[test]
fn conditions_on_one_term_have_one_shape() {
    use firefly_ir::{BinOp::*, CmpOp};
    let w = 3u8;
    for extended in [false, true] {
        let mut t = Terms::new(false);
        let x = t.var(w, "x", false);
        let wide = if extended { t.zext(5, x) } else { x };
        let n = 1u128 << t.width(wide);
        let mut tables: BTreeMap<T, u32> = BTreeMap::new();
        let mut table = |t: &Terms, c: T| {
            *tables.entry(c).or_insert_with(|| {
                (0..8).filter(|v| t.eval(&[c], &|_| *v, &|_, _| 0) == [1]).fold(0, |b, v| b | 1u32 << v)
            })
        };
        let signed = |v: u128| if v >= n / 2 { v as i64 - n as i64 } else { v as i64 };
        let all = |f: &dyn Fn(u128) -> bool| (0..8).filter(|v| f(*v)).fold(0u32, |b, v| b | 1 << v);
        let mut atoms: BTreeMap<T, u32> = BTreeMap::new();
        for c in 0..n {
            let sum = t.add_int(wide, c);
            let of = |v: u128| (v + c) % n;
            let sign = t.extract(t.width(wide) - 1, t.width(wide) - 1, sum);
            let mut made = vec![(sign, all(&|v| of(v) >= n / 2))];
            for k in 0..n {
                let number = t.int(t.width(wide), k);
                made.push((t.eq(sum, number), all(&|v| of(v) == k)));
                made.push((t.cmp(CmpOp::Ult, sum, number), all(&|v| of(v) < k)));
                made.push((t.cmp(CmpOp::Ult, number, sum), all(&|v| k < of(v))));
                made.push((t.cmp(CmpOp::Slt, sum, number), all(&|v| signed(of(v)) < signed(k))));
                made.push((t.cmp(CmpOp::Sle, number, sum), all(&|v| signed(k) <= signed(of(v)))));
            }
            for (c, want) in made {
                assert_eq!(table(&t, c), want);
                atoms.insert(c, want);
            }
        }
        // One term for each range on the circle, for nothing and for everything.
        assert_eq!(atoms.values().collect::<std::collections::BTreeSet<_>>().len(), atoms.len());
        let shape: BTreeMap<u32, T> = atoms.iter().map(|(c, v)| (*v, *c)).collect();
        assert_eq!(shape.len(), 8 * 7 + 2);
        let mut single = 0;
        for (p, a) in &atoms {
            for (q, b) in &atoms {
                for (op, want) in [(And, a & b), (Or, a | b), (Xor, a ^ b)] {
                    let c = t.bin(op, *p, *q);
                    assert_eq!(table(&t, c), want);
                    if let Some(s) = shape.get(&want) {
                        assert_eq!(c, *s);
                        single += 1;
                    }
                }
                let e = t.eq(*p, *q);
                assert_eq!(table(&t, e), !(a ^ b) & 255);
            }
        }
        assert!(single > 3000, "{single}");
    }
}

#[test]
fn simplifications_keep_the_value() {
    let mut r = Rng(99);
    for round in 0..60_000u32 {
        let mut t = Terms::new(false);
        let mut vars = BTreeMap::new();
        let w = r.one(&[1, 2, 8, 31, 32, 64, 128]);
        let e = r.expr(w, 1 + (round % 4) as u8, false);
        let v = term(&mut t, &mut r, &mut vars, &e);
        assert_eq!(t.width(v), w);
        for _ in 0..4 {
            for x in vars.values_mut() {
                x.1 = r.number(t.width(x.0));
            }
            let mut s = State::default();
            vars.iter().for_each(|(l, (_, x))| s.set(*l, *x));
            let by: BTreeMap<T, u128> = vars.values().copied().collect();
            let got = t.eval(&[v], &|x| by[&x], &|_, _| 0)[0];
            assert_eq!(got, s.eval(&e).1 & mask(w), "{e}");
            assert!(got.trailing_zeros() >= t.low_zeros(v).min(w.into()) || got == 0, "{e}");
        }
        // Whatever is left, constants are never hidden in an operator of two constants.
        if let Term::Bin(_, a, b) = t.node(v) {
            assert!(t.as_int(a).is_none() || t.as_int(b).is_none());
        }
    }
}
