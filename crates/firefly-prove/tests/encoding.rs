//! What the kernel makes of a function has to be what the interpreter does with it, and what the solver reads has to
//! be what the terms mean.

mod common;

use std::collections::BTreeMap;

use common::random::Rng;
use firefly_ir::interp::State;
use firefly_ir::{Function, Loc, RSP, mask};
use firefly_prove::concrete::{self, Stop as End};
use firefly_prove::kernel::{Kernel, Stop};
use firefly_prove::mba::Normal;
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

/// Every byte of the frame that could be written. The last ones are the return address.
const FRAME: std::ops::Range<i64> = -24..8;

fn proof(f: &Function, memory: Memory) -> Proof {
    let written: Vec<(i64, u8)> = FRAME.map(|o| (o, 1)).collect();
    Proof {
        memory,
        aligned: true,
        covers: [plain(f), plain(f)],
        cuts: vec![Cut { at: [0, 0], on: None, relation: Relation::default(), same: vec![] }],
        calls: vec![],
        havoc: vec![],
        outputs: vec![],
        ways: vec![],
        constants: vec![],
        written: [written.clone(), written],
        args: 0,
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
    let base = if r.below(2) == 0 { sp + FRAME.end as u128 } else { 0x5000 };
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
            let t = if memory == Memory::Split && FRAME.contains(&off) {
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

/// Functions of which nothing is known may stand for products and quotients. Different ones must not become the same.
#[test]
fn unknown_functions_are_kept_apart() {
    use firefly_ir::BinOp::{Mul, SDiv, SRem, UDiv, URem};
    let solver = Solver::default();
    let ask = |t: &Terms, a: T, b: T| {
        let mut s = String::from("(set-logic QF_AUFBV)\n");
        assert!(t.smt_apart(&[a, b], &mut s), "there is no product");
        s += &format!("(assert (not (= {} {})))\n(check-sat)\n", t.smt_ref(a), t.smt_ref(b));
        solver.check(&s).unwrap()
    };
    let ops = [Mul, UDiv, URem, SDiv, SRem];
    for w in [8, 32, 64] {
        let mut t = Terms::new(false);
        let (a, b, c) = (t.var(w, "a", false), t.var(w, "b", false), t.var(1, "c", false));
        for o in ops {
            let x = t.bin(o, a, b);
            for q in ops.into_iter().filter(|q| *q != o) {
                let y = t.bin(q, a, b);
                assert_eq!(ask(&t, x, y), Sat::Yes, "{o:?} is no {q:?}");
            }
            let other = t.bin(o, b, a);
            assert_eq!(ask(&t, x, other), if o == Mul { Sat::No } else { Sat::Yes }, "{o:?} the other way round");
            let next = t.add_int(b, 1);
            let y = t.bin(o, a, next);
            assert_eq!(ask(&t, x, y), Sat::Yes, "{o:?} by another number");
            // The same in twice as many bits is another function.
            let (za, zb, zx) = (t.zext(2 * w, a), t.zext(2 * w, b), t.zext(2 * w, x));
            let y = t.bin(o, za, zb);
            if y != zx {
                assert_eq!(ask(&t, zx, y), Sat::Yes, "{o:?} in {w} bits and in {}", 2 * w);
            }
            // What holds for every function is seen.
            let (k, one, two) = (t.int(w, 0x35), t.ite(c, a, b), t.ite(c, b, a));
            let (p, q) = (t.bin(o, a, k), t.bin(o, b, k));
            let (x, y) = (t.bin(o, one, k), t.ite(c, p, q));
            assert_eq!(ask(&t, x, y), Sat::No, "{o:?} of a choice");
            let y = t.bin(o, two, k);
            assert_eq!(ask(&t, x, y), Sat::Yes, "{o:?} of another choice");
        }
        // A shift stays one.
        let eight = t.int(w, 8);
        let x = t.bin(Mul, a, eight);
        assert!(!t.smt_apart(&[x], &mut String::new()));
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

/// A condition `x = t`, or one about some bits of `x`, gives `x` its value. The other terms without `x` have the values
/// that they had with it.
#[test]
fn solved_variables() {
    use firefly_ir::BinOp::{Mul, Xor};
    let mut r = Rng(17);
    for round in 0..6000 {
        let mut t = Terms::new(false);
        let mut vars = BTreeMap::new();
        let w = r.one(&[8, 32, 64]);
        let by = r.expr(w, 2, false);
        let by = term(&mut t, &mut r, &mut vars, &by);
        // The whole of `x`, its lower or its upper bits, or some in between.
        let wide = if w == 64 { 128 } else { 64 };
        let (width, lo) = [(w, 0), (wide, 0), (wide, wide - w), (wide, (wide - w) / 2)][round % 4];
        let x = t.var(width, "x", false);
        let part = t.extract(lo + w - 1, lo, x);
        let equation = t.eq(part, by);
        let mut rest = vec![];
        for _ in 0..3 {
            let e = r.expr(w, 3, false);
            let y = term(&mut t, &mut r, &mut vars, &e);
            let y = t.zext(width, y);
            let product = t.bin(Mul, y, x);
            rest.push(t.bin(Xor, product, y));
        }
        // One that cannot be used up, and a second name for `x`, both in one condition with a flag.
        let (z, flag) = (t.var(width, "z", false), t.var(1, "flag", false));
        let square = t.bin(Mul, z, z);
        let circular = t.eq(z, square);
        let again = t.var(width, "again", false);
        let same = t.eq(again, x);
        let both = t.and(circular, same);
        let both = t.and(both, flag);
        rest.push(t.bin(Mul, again, z));
        let old: Vec<T> = [equation, both].into_iter().chain(rest.iter().copied()).collect();
        let mut given = vec![equation, both];
        assert!(t.solve(&mut given, &mut rest));
        let new: Vec<T> = given.iter().chain(&rest).copied().collect();
        // The flag and two unknowns of the same width are gone; bits that nothing was said of have new names.
        let left = t.vars(&new);
        assert!(!left.contains(&flag) && [x, again].iter().filter(|v| left.contains(v)).count() <= 1);
        assert_eq!(given.len(), 1, "only the one that cannot be used up is left");
        for _ in 0..3 {
            let mut value: BTreeMap<T, u128> = vars.values().map(|v| (v.0, r.number(t.width(v.0)))).collect();
            let bits = t.eval(&[by], &|v| value[&v], &|_, _| 0)[0];
            let keep = !(firefly_ir::mask(w) << lo);
            let of_x = r.number(width) & keep & firefly_ir::mask(width) | bits << lo;
            value.extend([(x, of_x), (again, of_x), (z, r.number(width)), (flag, 1)]);
            // A new unknown is called after the bits that it stands for, as in `x[63:32]`.
            for v in &left {
                if !value.contains_key(v) {
                    let name = t.smt_ref(*v);
                    let (_, range) = name.split_once('[').unwrap();
                    let (h, l) = range.split_once(']').unwrap().0.split_once(':').unwrap();
                    let (h, l): (u8, u8) = (h.parse().unwrap(), l.parse().unwrap());
                    value.insert(*v, of_x >> l & firefly_ir::mask(h - l + 1));
                }
            }
            let of = |roots: &[T]| t.eval(roots, &|v| value[&v], &|_, _| 0);
            let (before, after) = (of(&old), of(&new));
            assert_eq!(before[0], 1);
            assert_eq!(before[1], after[0]);
            assert_eq!(before[2..], after[1..]);
        }
    }
}

/// What the conditions say is used in the others and in what else is asked. They hold for the same values as before,
/// and for those nothing else has another value. A goal that is split into cases holds for them exactly if all cases do.
#[test]
fn what_conditions_say_of_others() {
    use firefly_ir::BinOp::{Add, And, Mul, Or, Sub, UDiv, URem, Xor};
    use firefly_ir::CmpOp::{Eq, Ne, Sle, Slt, Ule, Ult};
    let mut r = Rng(31);
    let (mut held, mut shorter, mut split) = (0, 0, 0);
    for round in 0..1000 {
        let mut t = Terms::new(false);
        let vars = [t.var(4, "a", false), t.var(4, "b", false)];
        let (mut terms, mut conditions) = (vars.to_vec(), vec![t.eq(vars[0], vars[1])]);
        for _ in 0..12 {
            let x = r.one(&terms);
            let y = if r.below(2) == 0 { r.one(&terms) } else { t.int(4, r.number(4)) };
            let (c, d) = (r.one(&conditions), r.one(&conditions));
            match r.below(4) {
                0 => terms.push(t.bin(r.one(&[Add, Sub, Mul, And, Xor, UDiv, URem]), x, y)),
                1 => terms.push(t.ite(c, x, y)),
                2 => conditions.push(t.cmp(r.one(&[Eq, Ne, Ult, Ule, Slt, Sle]), x, y)),
                _ => conditions.push(t.bin(r.one(&[And, Or, Xor]), c, d)),
            }
        }
        let old: Vec<T> = (0..3).map(|_| r.one(&conditions)).collect();
        let asked: Vec<T> = terms.iter().chain(&conditions).rev().take(12).copied().collect();
        let (mut given, mut rest) = (old.clone(), asked.clone());
        t.use_known(&mut given, &mut rest);
        shorter += asked.iter().zip(&rest).filter(|(a, b)| a != b).count();
        let roots = [&old[..], &given, &asked, &rest].concat();
        let choices: Vec<T> = (0..2).map(|_| t.ite(r.one(&conditions), r.one(&terms), r.one(&terms))).collect();
        let goals = [t.eq(choices[0], choices[1]), t.cmp(Ule, choices[0], terms[3 % terms.len()]), r.one(&conditions)];
        let cases: Vec<Vec<T>> =
            goals.iter().map(|g| t.cases(&old, *g).into_iter().map(|(a, b)| t.or(a, b)).collect()).collect();
        split += cases.iter().filter(|c| c.len() > 1).count();
        for v in 0..256u128 {
            let got = t.eval(&roots, &|x| if x == vars[0] { v & 15 } else { v >> 4 }, &|_, _| 0);
            let (before, more) = got.split_at(old.len());
            let (after, more) = more.split_at(given.len());
            let holds = before.iter().all(|c| *c == 1);
            assert_eq!(holds, after.iter().all(|c| *c == 1), "round {round}, {v}");
            if holds {
                held += 1;
                assert_eq!(more[..asked.len()], more[asked.len()..], "round {round}, {v}");
                for (g, c) in goals.iter().zip(&cases) {
                    let of = |roots: &[T]| t.eval(roots, &|x| if x == vars[0] { v & 15 } else { v >> 4 }, &|_, _| 0);
                    assert_eq!(of(&[*g])[0] == 1, of(c).iter().all(|c| *c == 1), "round {round}, {v}");
                }
            }
        }
    }
    assert!(held > 5000 && shorter > 1000 && split > 300, "{held} {shorter} {split}");
}

/// Where one address takes the place of another, the new goal must not hold for values for which the old one does not,
/// also if the two are not the same.
#[test]
fn addresses_that_seem_to_be_the_same() {
    use firefly_ir::CmpOp::{Eq, Ne, Ule};
    let mut r = Rng(41);
    let (mut changed, mut held, mut apart) = (0, 0, 0);
    for round in 0..2000 {
        let mut t = Terms::new(false);
        let (p, i, v) = (t.var(64, "p", false), t.var(32, "i", false), t.var(8, "v", false));
        let memory = t.mem("m");
        // An index in 32 bits or in 64, with and without a sign.
        let mut addresses = vec![];
        for _ in 0..4 {
            let k = r.below(2) as u128;
            let x = if r.below(4) == 0 { t.add_int(i, k) } else { i };
            let wide = if r.below(2) == 0 { t.zext(64, x) } else { t.sext(64, x) };
            let wide = if x == i { t.add_int(wide, k) } else { wide };
            addresses.push(t.bin(firefly_ir::BinOp::Add, p, wide));
        }
        let (mut bytes, mut stores) = (vec![v, t.select(memory, addresses[0], false)], vec![memory]);
        for _ in 0..6 {
            let (m, a) = (r.one(&stores), r.one(&addresses));
            match r.below(3) {
                0 => stores.push(t.store(m, a, r.one(&bytes))),
                _ => bytes.push(t.select(m, a, false)),
            }
        }
        let mut goal = t.cmp(r.one(&[Eq, Eq, Ne, Ule]), r.one(&bytes[1..]), r.one(&bytes[1..]));
        if r.below(3) == 0 {
            let other = t.cmp(Eq, r.one(&bytes), r.one(&bytes));
            goal = t.or(goal, other);
        }
        let new = Normal::new().addresses(&mut t, goal);
        changed += usize::from(new != goal);
        for _ in 0..200 {
            let base = u128::from(r.next() & 0xffff_ffff);
            let index = r.one(&[0, 1, 5, 0x7fff_fffe, 0x7fff_ffff, 0x8000_0000, 0xffff_fffe, 0xffff_ffff]);
            let (byte, turn) = (r.below(4) as u128, r.below(60) as u32);
            // Few values, so that different places often hold the same.
            let at = |a: u64| (a.wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(turn) & 3) as u8;
            let var = |x: T| {
                if x == p {
                    base
                } else if x == i {
                    index
                } else {
                    byte
                }
            };
            let got = t.eval(&[goal, new], &var, &|_, a| at(a));
            assert!(got[0] == 1 || got[1] == 0, "round {round}, p = {base:#x}, i = {index:#x}");
            held += usize::from(got[1] == 1);
            apart += usize::from(got[0] != got[1]);
        }
    }
    assert!(changed > 300 && held > 50_000 && apart > 5000, "{changed} {held} {apart}");
}

/// An equation with a concatenation says the same after common pieces are left out.
#[test]
fn equations_of_concatenations() {
    let mut r = Rng(23);
    let mut shorter = 0;
    for _ in 0..20_000 {
        let mut t = Terms::new(false);
        let vars: Vec<T> = (0..3).map(|k| t.var(32, &format!("v{k}"), false)).collect();
        let side = |t: &mut Terms, r: &mut Rng| {
            if r.below(4) == 0 {
                let low = t.extract(4 * r.below(8) as u8 + 3, 0, vars[r.below(2)]);
                return t.zext(32, low);
            }
            let mut whole: Option<T> = None;
            let mut left = 32u8;
            while left > 0 {
                let w = (1 + r.below(4) as u8 * 4).min(left);
                let p = match r.below(4) {
                    0 => t.int(w, r.number(w)),
                    // The bits from the same place are what makes pieces common.
                    1 | 2 => t.extract(left - 1, left - w, vars[r.below(2)]),
                    _ => t.extract(w - 1, 0, vars[2]),
                };
                whole = Some(whole.map_or(p, |x| t.concat(x, p)));
                left -= w;
            }
            whole.unwrap()
        };
        let (a, b) = (side(&mut t, &mut r), if r.below(3) == 0 { vars[0] } else { side(&mut t, &mut r) });
        let same = t.eq(a, b);
        shorter += u32::from(!matches!(t.children_of(same)[..], [p, q] if [p, q] == [a, b] || [q, p] == [a, b]));
        for _ in 0..8 {
            // Few bits that are set, so that the sides are equal now and then.
            let values: Vec<u128> = (0..3).map(|_| r.number(32) & r.number(32) & 0x1111_1111).collect();
            let of = |v: T| values[vars.iter().position(|x| *x == v).unwrap()];
            let got = t.eval(&[a, b, same], &of, &|_, _| 0);
            assert_eq!(got[2] == 1, got[0] == got[1]);
        }
    }
    assert!(shorter > 5000, "{shorter}");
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
