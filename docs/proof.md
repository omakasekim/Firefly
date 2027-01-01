# Why a proof of Firefly means what it says

`firefly-prove` compares an original function with a candidate. This text says what "proven" claims, why the claim
follows from the answers of the solver, and what it rests on. It is about `kernel.rs`, `term.rs`, `mba.rs`, `proof.rs`,
`solver.rs` and `certificate.rs`. Everything else in the crate (`search.rs`, `guess.rs`, `cover.rs`, `concrete.rs`)
looks for proofs and counterexamples; an error there loses a proof but cannot make a false one.

## The claim

For every state at the entry for which the assumptions hold, the original and the candidate have the same behaviours. A
behaviour is

- the sequence of calls: the address that is called, the registers that can carry arguments (the integer and vector
  arguments of the calling convention, and all of `rax` and `r10`), the arguments on the stack, and all memory outside
  of the frame at that moment;
- how the run ends: with a return, with a trap of a certain number, or never;
- at a return, the address returned to, `rsp`, `rax`, the registers named as outputs (`rdx` and `xmm0` by default), the
  registers that the convention preserves, and all memory outside of the frame;
- at a trap, all memory outside of the frame. The registers at a trap are not compared.

Two functions that are the same in this sense can still differ in something that somebody might look at. What the result
names of that is in the section "What is beside the proof".

`Stmt::Havoc` is any value. A function that has it has a set of behaviours for one entry state, and the claim is that
the two sets are equal.

**The frame** is the memory from 1 MiB below the stack pointer at the entry (`sp`) up to the end of the return address,
which stands at `sp`. On Windows the 32 bytes above it belong to the frame too: a caller leaves them to the function,
and compilers save registers there. When the function ends, the frame is dead, and what is left there is not compared.

**The function's own arguments on the stack** come next. The calling convention gives them to the function, and
compilers use them like local variables. But this is not taken for granted without a word: see below.

## What a proof consists of

1. **Two covers.** The nodes of a cover are copies of the blocks of a function; node 0 is the entry. For every way out
   of a block, an edge says which copy comes next: always the same one, or one that depends on the value of a register
   or of a place in the frame, or "never". Copies are how a flattened dispatcher becomes a loop again.
2. **Cuts**: pairs of nodes, one of each side, each with a relation between the two states: definitions of places by
   others, comparisons, and addresses that are not in the frame. The first cut is the entry, whose relation says that
   both states are equal. A cut may name other copies of the same two blocks from which both sides go on (`Cut::on`).
3. **Pairs of calls** and **pairs of `Havoc` statements** that belong together.
4. **The memory model** (below), and which questions are asked in normal form.

`check_shape` refuses a proof unless every edge leads to a copy of the right block, node 0 is never a target, a cut goes
on in copies of its own blocks, every definition of a relation refers to earlier ones only, and no `Havoc` is paired
twice. A cycle that passes no cut is refused while the questions are made.

## Why it suffices

**Covers.** By induction over the steps of a run, a run of the function is a run through the cover: the edge that is
taken leads to a copy of the block that the function goes to. An edge "never", also as the rest of an edge with cases,
is a question of its own: it must be impossible from every cut.

**Another copy.** Which copy of a block a run is in, is a matter of names: the state does not have it, and what the
function does next does not depend on it. So a run through the cover may change to another copy of the block at any
time. A cut makes use of this where one loop goes with two loops of the other side: with the first one it does four
rounds for each round, and with the second one it goes one by one.

**Segments.** From each cut both sides are executed symbolically up to the next cut, call, return or trap. There is no
cycle without a cut, so a segment is a finite graph without cycles; where ways join, the states are merged with
if-then-else. A run comes on exactly one of the ways, so they may be merged in any order; the order depends on the
conditions alone, so that two sides with the same conditions get the same term. This gives for each side a list of ends,
each with a condition (the guard) and a state. The kernel then asks, for every pair of ends that fit together (two nodes
that are a cut, two calls that are a pair, two returns, two equal traps), whether both guards can hold while what has to
be the same differs; and for every end of the original whether any end of the candidate that does not fit can happen
with it. The answer to all has to be `unsat`.

**Induction.** Let the relation of a cut hold. The guards of the ends of one side cover all cases, so exactly one end of
each side happens. The questions show that they fit, that everything observable there is equal, and that the relation of
the next cut holds. So by induction over the cuts and calls that are passed, both runs make the same calls and end in
the same way. A relation may also be plainly false. The questions then show that no way leads to that cut.

**Termination.** Both sides go from cut to cut together. If one passes infinitely many, so does the other, and between
two cuts there is no cycle. So one ends exactly if the other does.

**Undefined values.** A pair of `Havoc` statements gives one unknown for both sides; a statement without a partner has
its own. A segment has no cycle, so each statement is executed at most once in it, and the pairing is one to one. For
each choice of values on one side there is therefore one on the other with the same behaviour, in both directions, and
so the sets are equal. It would be wrong to choose the value of a `Havoc` in the candidate depending on what the
original computes, and no question does.

**Calls.** The target, the possible arguments and the memory outside of the frame are shown to be equal. The callee may
then do whatever it wants with them, but it does the same on both sides. So afterwards `rax`, `rdx`, `xmm0`, `xmm1` and
memory are new unknowns common to both. Any other register that a callee may change is common only if it was equal
before: a callee could have left it as it was. What lies below the stack pointer, and on Windows in the 32 bytes from it
on, which the caller leaves to the callee, is an unknown of each side of its own. The registers that the convention
preserves (on Windows `xmm6` to `xmm15` are among them), and `rsp`, keep their values.

**What a callee leaves.** A callee saves registers on its part of the stack, and those need not be the same on both
sides. In `Split` every byte there is an unknown of each side of its own, as said above. In the other two models the
frame is part of one memory that both sides share, so there it needs more care. The proof names for each call an offset
that the callee's part does not reach beyond (`Call::dead`), and the kernel refuses a proof with a call for which that
is not so. Before a cut, the calls count from which the cut can be reached in both covers, also by way of cuts that go
on in another copy. A byte below the largest of their offsets that neither side writes at a constant distance is, when
it is read at a constant distance, a new unknown for each read.

What an address leads to that is not at a constant distance is not known, so it could be such a byte. Then the encoding
gives both sides the same byte, and the result names `DeadStack`: what the original does, does not depend on these
bytes. This is enough. Let `g` be what callees leave in a run of the original and `h` what they leave in the run of the
candidate. The questions show for every `h` that the original with `h` does the same as the candidate with `h`, and by
the assumption the original does the same with `g` as with `h`. The assumption is about the original only: a candidate
that looks at such bytes where the original does not is refused, as its result would be an unknown that the original
does not have.

The same assumption is named where a callee could take such a byte for an argument, where the parts of the stack that
two callees could look at are different bytes of it because the frames have different sizes, and where a callee's part
of the stack reaches beyond the frame of its caller.

**Arguments on the stack.** Everything at or above `rsp` that one of the sides has written could be an argument, and is
compared at the call. Only if the caller of the gate says how many bytes a callee takes, or allows the assumption with
`StackArgs::AssumeNone`, is less compared, and then the result names the callee.

The arguments of a callee end below the return address of the original: no callee takes a return address for an argument
(`Callees`), and arguments have no gaps. So what lies further away is neither compared nor changed. Before a jump to
another function the original has given up its frame, and the return address is off the stack. Then the arguments of the
callee are where those of the function were. If the caller of the gate says that a callee takes more than there is place
for in the frame of the original, `Split` and `Private` are refused.

The arguments belong to the callee, and compilers do make use of that: a callee may change them in place. So each of the
bytes that were compared is a new unknown after the call. It is the same on both sides, as what a callee puts there
depends on nothing but what it was given. Where both functions keep the same things at the same places, for example a
register that they restore in the end, that is enough. Otherwise a proof can say of a call that the callee leaves these
bytes as they were (`Call::kept`). This is an assumption (`KeptArgs`), and the result names the callee. The search does
this only if the original reads one of the bytes after the call too, and none that the candidate reads lies below it:
arguments begin at the stack pointer, and somebody who has given arguments away does not read there again. A candidate
that keeps a value where the arguments could be, while the original has it somewhere else, is not proven.

A byte at or above `rsp` that neither side has written may be an argument as well: then the callee gets what happened to
be there, and may write there. If the byte was the same on both sides before the call, it is one new unknown for both
afterwards, and otherwise one for each. So what a function has read there before the call is not known to be there after
it.

If the frames have different sizes, the byte at one distance from `rsp` can lie in the frame of the original, while in
the candidate it is the return address or something above it. A callee that changes its argument would change something
else there. So such a byte counts as different if one side has written it, whatever it holds.

## The arguments of the function itself

A function that has got arguments on the stack may read them again and again, and it may change them. A candidate that
reads an argument once, before a store through some pointer, is right only if the pointer does not lead to the argument.
And if the original has changed an argument in place, a candidate that has done without leaves other bytes there.

The first attempt makes no difference between these arguments and other memory of the caller. If it fails, there is a
second one in which so many bytes above the frame belong to it (`Proof::args`) as the original itself uses at a constant
distance. Two things are named in the result then, each only if it is needed:

- `OwnArgs`: the original has got these arguments, and no address from elsewhere leads there, nor does a callee look at
  them.
- `SpentArgs`: the caller does not look at them after the return. Whether the bytes are the same at the end of both
  sides is a question of its own, and only if it has no answer is this taken for granted.

What the original does not use itself is never taken for one of its arguments. A candidate that writes there is wrong.

## The three models of memory

| Model | The frame | What is needed |
|---|---|---|
| `Split` | One variable for each byte. The rest is one array. | Every access to the frame has a constant distance from `sp`. |
| `Private` | Part of one array for all memory. | An access whose address is computed from `sp`, but not at a constant distance, is allowed. |
| `Flat` | Part of one array, and nothing is said about it. | Nothing. At calls all of the frame at or above `rsp` counts as memory that the callee may see. |

`Split` and `Private` take for granted that a pointer from elsewhere does not point into the frame (`PrivateFrame`).
That is needed wherever the original uses such a pointer, and at every call, since the frames may differ there and the
callee must not find its way into them. Every value that was computed from `sp` is marked. If a marked value is stored
outside of the frame or given to a callee, the frame is no longer private, and these two models are refused.

The assumption is made for the accesses of the *original* only. That those of the candidate lie outside has to follow
from it, as a question of its own. If it were assumed of both, a candidate with one more access through an odd pointer
could make inputs disappear on which it is wrong.

An original may use an address once before a loop where the candidate uses it in every round. The access that says that
the address lies outside is then in another segment. For this a relation can list addresses that are not in the frame
(`Relation::far`). The assumption is about a whole run of the original, so in a segment it may be given for each access
that the original makes there, and each listed address has to follow, on every way to the cut, from these accesses or
from what is listed at the cut where the way begins. At the entry nothing is listed. So every such claim goes back to an
access of the original, and an address that only the candidate uses gets none.

A number that a register was compared with is not marked, even if it was computed from `sp`: the relation then says that
it is this number for every `sp`.

The mark follows arithmetic, not decisions. A function that tests one bit of `sp` after the other and puts a number
together from what it finds would have an address in the frame without a mark. Comparisons with `sp` are normal: a
function that looks whether enough of the stack is left has one, and so has a loop over an array in the frame. So where
something in the original depends on a marked condition, the result names `StackTests`: no address in the frame comes
about in this way. For the candidate nothing is assumed. Where it uses an address without a mark, it has to be shown
that it lies outside of the frame, and what it gives away has to be what the original gives away.

## Accesses that only the candidate makes

An access to memory that is not there ends a program, and the model of the functions does not have that. Of the original
it is taken for granted that this does not happen (`Memory`). For the candidate it has to follow: a simplification that
loads a value before the test whether the pointer is null is wrong for a null pointer, although it computes the same.

So in each segment every access of the candidate is compared with those of the original: whenever the candidate reads a
byte there, the original reads or writes it in the same segment, and what the candidate writes, the original writes.
Between the cuts there is no call, so nobody can see which of them comes first. The frame is there for every function,
and so are bytes that the caller of the gate has given as constants.

A proof does not fail if this cannot be shown, see the next section. Then the result names the blocks of the candidate
in `MoreAccesses`. That happens also if the original does make the access, but in another segment, for example once
before a loop. Where the frame is private, there is mostly no proof at all: a pointer that the original does not use
there is not known to lead outside of the frame.

## What is beside the proof

Some differences are allowed, but not everybody may want to allow them. When a proof is complete, the kernel asks
whether they are there, and what is not shown to be the same is named in the result. The answers cannot make a proof or
lose one. A question gets two seconds at most, and all of them together ten, as far as the check still has time. What
has no answer then is named as well. An answer may rest on what the proof assumes already, but the alignment of the
stack is not assumed for its sake. All are put in normal form (see below), with one budget of steps for all of a
segment.

- **Registers at the return** (`NotCompared`). The convention lets a function leave `rcx`, `rsi`, `rdi`, `r8` to `r11`
  and `xmm2` to `xmm15` as it likes (on Windows `rcx`, `r8` to `r11` and `xmm2` to `xmm5`). Each of these, each flag,
  and each of `rdx`, `xmm0` and `xmm1` that is no output, is a question of its own, and those that may differ are named.
- **Stores** (`OtherStores`). Only the memory at the next call and at the end counts for the proof. A candidate may
  leave out a store that is overwritten later, add one, split one, or change their order, and another thread, a debugger
  or a device could see that. The question is whether both sides store the same values with the same widths at the same
  addresses outside of the frame, in the same order. In a segment each side has a list of stores in an order that fits
  every way through it, each with its condition. The place of a store is the number of those before it that are done.
  The two sequences are the same exactly if they are of the same length, and any two stores that are done at the same
  place are the same. As both sides go from cut to cut together, this for each segment gives it for the whole run, also
  for one that never ends. If more than 64 stores of a side are left after what both sides begin and end with in common,
  nothing is asked, and the assumption is named.
- **Traps** (`Traps`). What is in the registers and in the frame at a trap is never compared. Whether a run of the
  original can come to a trap at all is asked, and only then the trap is named. Two numbers are no traps but marks of
  the lifter: 254 stands behind a call that does not come back, so no run gets there, and of 255 the assumption
  `NoHoles` speaks.
- **Accesses** that only the candidate makes (`MoreAccesses`) and what is left in the function's own arguments
  (`SpentArgs`), see above.

A relation has only what the proof needs. A register that nobody reads after a cut is not in it, not even one that
neither function touches, and at the return it would seem that it can differ. So a cut has a second list, of registers
that are the same on both sides (`Cut::same`), and this is shown by an induction of its own: each segment is executed
once more, now with one unknown for both sides in each register of the list, and at every cut where it leads the
registers listed there have to be the same. The questions of the proof come from the execution without the list, so the
proof does not rest on it. What is asked beside the proof does, and therefore the certificate has the questions about
the list like those of the proof. A register of which the relation speaks must not be in the list.

## Constant memory

Tables of jumps are read from memory that the program cannot write. If the caller gives its bytes, a load from there
gives them. The assumption (`Constants`) says that this memory always has these bytes, is not on the stack, and that the
original does not write there. That the candidate does not write there either is shown for each of its stores. Without
that, a candidate could write to the table, read the old value according to the proof, and write the old value back.

## The normal form for mixed arithmetic

Solvers fail on equations such as `(x ^ y) + 2 * (x & y) = x + y` as soon as products are mixed in. `mba.rs` writes a
term as a polynomial modulo 2^w whose variables are conjunctions of bits:

- A function of bits of `n` terms is a sum of the 2^n conjunctions with whole coefficients, because at each bit it is a
  function of `n` bits, and a sum over the bits with the weights 2^k keeps equations between them.
- Sums, products by constants and products of polynomials modulo 2^w are those of the ring.
- Shifts by constants, slices, extensions and concatenations are rewritten only where the identity holds for all values;
  the tests compare each of them with the interpreter on random values.
- Compilers divide by a constant `d` with a product and a shift. If `x < 2^n` and `0 <= m * d - 2^s <= 2^(s - n)`, then
  `x * m / 2^s = x / d + x * (m * d - 2^s) / (d * 2^s)`, and the second part is below `1 / d`. So the whole parts are
  the same, and both are written as one division of `n` bits. The condition is checked with exact numbers; the product
  must fit its width. The tests try every factor up to 256 and every shift for all numbers of 6 bits.
- A remainder is `a - (a / b) * b`, also for `b = 0`, where `a` is left and the quotient does not matter. This lies
  between 0 and `a`, so it is the same in more bits.
- The bits of a sum up to bit `h` depend only on the bits up to `h` of what is added, so a slice of a sum is first cut
  off above.
- `a = b` holds exactly if `a - b` is zero, so an equation is written as that difference, with what is subtracted on the
  other side. If the difference is a remainder, it is zero in more bits exactly if it is zero in as many as the division
  has.

Two terms with the same polynomial are equal. In a question that is asked in this form, equal terms are replaced by one.
This is a step that no solver has confirmed, so the certificate lists every equation used (`merges`), and
`recheck_merges` asks a solver for each of them. It names those for which there is no answer in time.

## Simplifications and the encoding

The terms are simplified while they are built. A wrong rule would be a wrong proof, so nothing here rests on having read
the code: 60,000 random expressions are compared with and without the rules on random values, random functions are run
by the interpreter of `firefly-ir` and evaluated as terms, and the SMT-LIB text is compared with the terms by a solver.

Comparisons of one term with numbers, and what `and`, `or`, exclusive or and `not` make of them, are sets of numbers.
Each set is written in one way only, so that two sides that ask the same in other words have the same condition. The
sets are tried for all numbers of 3 bits.

A division of extended operands is done in the narrower width. The cases in which that is not the same (by zero, and the
smallest number by -1) are kept apart.

## What the solver has to say

A question counts as answered only if the first line of the output is exactly `unsat`. Everything else (`sat`,
`unknown`, `timeout`, an error, nothing at all, a crash) is no proof. The search asks many questions that serve only to
find the relations. At the end the kernel makes all questions from the finished proof again, and each has to be
answered.

A hard question may be put in another way: each goal alone, in normal form, without some of the conditions, or with
functions of which nothing is known in the place of products, quotients and remainders. To leave a condition out is
always allowed, as what follows from less follows from more. And what holds whatever a function computes holds for the
product too, as long as each operation in each width has a function of its own. Such a question is easy where both sides
come to the same products on different ways, which is hard to see with the products themselves. Before the normal form
is made, a condition `x = t` with an unknown `x` that does not occur in `t` is used up: `t` takes the place of `x`
everywhere. Values that violate a goal before do so afterwards, and values that do so afterwards do so before if `x`
gets the value of `t`. If the condition speaks of some bits of `x` only, the others become new unknowns. What the
remaining conditions say of a term, that it is true or false or one of some numbers, is used in the goals and in the
conditions that come after it in a fixed order. Each condition then says the same as before wherever those before it
hold, so all together hold for the same values as before.

A goal may also be taken apart. Where ways have joined, a value is a choice between those that it had on each way, and
the two sides may tell their ways by different conditions. Then each way gets a goal of its own: it was another way, or
what is left of the goal holds. The ways come from a condition and its opposite, so there is none that is not asked for,
except those that contradict what is given. And where two addresses have the same lower half, one takes the place of the
other, and that they are the same becomes a part of the goal. This asks for more than the goal says, never for less: if
the two can differ, the question has another answer, and nothing is proven by it.

The proof says how each question is put, so the certificate has the questions that were really answered.

## The certificate

A certificate has both functions as text, the proof, all questions as SMT-LIB files, and what was asked beside the proof
and not shown (`open`), from which the assumptions follow. Its version is 2. Those of version 1 did not say all of that,
and they are refused.

- `recheck` asks a solver all questions. This needs no other part of Firefly: any solver that knows bit vectors, arrays
  and functions without a meaning (`QF_AUFBV`) can do it by hand, and it does not have to be the one that found the
  proof.
- `verify` also makes the questions anew from the functions and the proof, and compares them with the stored ones.
  Without this, one has to believe that the questions belong to the functions. What `open` does not name has to be among
  the questions, so a certificate cannot keep silent about something that may differ.

## How it is attacked

All of this runs with the tests. Where a variable is named, a larger number in it makes the run longer.

- **Mutants** (`tests/mutants.rs`, `FIREFLY_MUTANTS`). Functions that a compiler made with and without optimization, and
  others written by hand, have right candidates, among them loops that do two or three rounds at once. These are changed
  at random in one place. What the gate calls proven is run against the original by the reference interpreter, which the
  first stage uses too, but the kernel does not. The runs are compared by code of the tests alone, with callees that
  change everything they may and leave the registers they have saved where a caller could read them. It also looks
  whether one side goes on for longer than the proof allows after the other has ended, and it records which bytes each
  side uses, what each stores in which order, and what is in the registers at the end, and compares that with what the
  result says.
- **Forged proofs** (`tests/tampered.rs`, `FIREFLY_FORGERIES`). Proofs of right candidates are changed at random and
  presented for wrong ones. The kernel must neither accept one nor fail with a panic. Others are presented for a right
  candidate that differs in a register, a store and before a trap, and none may hide that.
- **Altered certificates.** A question that is missing, added or replaced, another function, something open that is not
  said: `verify` refuses each. A solver that says `unsat` to everything makes everything proven (`tests/holes.rs`), and
  `recheck` with another one finds it out.
- **What is named** (`tests/named.rs`): each thing that a result may name beside the proof is once there and once not.
- **Hard cases by hand** (the other files in `tests`): functions that differ for one input only, only in memory, only in
  whether they end, only in a flag, through two pointers to one place, through a frame whose address escapes, in the
  return address, in undefined values, in what a callee does with the stack, or in arguments that they have got there.
- **Without the runs.** The runs see most mistakes before the kernel is asked, and would hide an error in it. So a pair
  that must not be proven is mostly given to the kernel alone as well. To see whether this is enough, seventy checks were
  taken out one after the other, all but one from the files that have to be right: each time a test failed.
- **Loops that do not go in step** (`tests/unrolled.rs`): several rounds at once, a round before the loop or behind it,
  a loop in two parts, with the usual mistakes in the last rounds and in the limits.
- **Candidates of a language model** (`tests/written.rs`). A model was asked for candidates that are hard to decide: for
  each of six functions some that are right, and more that are wrong in a way that is easy to overlook. No wrong one may
  be proven, unless the result names what makes it right.
- **Time** (`tests/limits.rs`): a check ends when its time is over, whatever the functions look like.
- **Memory** (`tests/memory.rs`): a function in one long piece needs as much as it is long, not the square of that.
- **The encoding** (`tests/encoding.rs`) is compared with the interpreter, and the text for the solver with the terms.

## What is taken for granted

The result names each of these that it needs.

| Assumption | Meaning |
|---|---|
| `PrivateFrame` | No fixed or thread-local address and no pointer from an argument, from memory or from a call leads into the frame of the original. The return address belongs to it, and on Windows the 32 bytes above. |
| `OwnArgs` | The original has got so many bytes of arguments on the stack, and no address from elsewhere leads there. |
| `StackTests` | The original does not put an address in its frame together from tests of its stack pointer. |
| `AlignedStack` | `rsp` is aligned at the entry as the convention says. Used where a function aligns it with `and`. |
| `Callees` | Callees follow the calling convention, end or not depending only on what was compared, and do the same when they get the same. They do not look at the return address of the call, which differs if code moves, nor at that of the original, and not at what lies below the stack pointer. |
| `DeadStack` | The original does not look at what a callee has left in its own part of the stack. No callee takes such bytes for its arguments, or bytes at or above `rsp` that neither function has written. |
| `KeptArgs` | The callees that are named leave what they may have got as arguments on the stack as it was. |
| `NoStackArgs` | The callees that are named take no arguments, or no more than the given number of bytes, from the stack, and write to no others. |
| `NotCompared` | The caller does not use these registers and flags after the return. They may differ. Code by hand may use them, and so may a compiler that knows both the function and its caller. Name such a register as an output, and it is compared. |
| `SpentArgs` | The caller does not use so many bytes of arguments, which it has put on the stack, after the return. They may differ. |
| `Constants` | See above. |
| `NoHoles` | No run comes to a `trap 255`, the place of an instruction that could not be lifted. It is named only if both functions have such a trap; otherwise it was shown that the one that has it never comes there. |
| `Memory` | No access of the original to memory faults, and no other thread, signal handler or device changes memory. A candidate may leave out an access, or make it earlier. |
| `MoreAccesses` | In the blocks that are named the candidate may use memory that the original does not use between the same cuts, and this does not fault. |
| `OtherStores` | Nobody looks at memory while the function runs. Outside of the frame the candidate may leave out, add or move a store. |
| `Traps` | The original may stop with one of the traps that are named, and nobody looks at the registers or at the frame then. An exception handler or a debugger does. |

Always taken for granted, whatever the result says:

- The lifted functions mean what the machine code does. That is a matter of `firefly-lift`.
- The calling convention is the one that the function is marked with. `firefly-lift` takes it from the format of the
  file. A function with another one (`ms_abi` in an ELF file, or one that a compiler or a person made up) has other
  registers to preserve and other results. If they may differ, the result names them (`NotCompared`), and that is all.
- Nobody looks at the registers while the function runs, or at its frame, then or later. No device cares whether
  something is read less often or at another time.
- A callee returns once, or it never comes back. `setjmp` and `vfork` return twice, and a function that calls them is
  not covered. Neither are an exception that passes through the function, and somebody who walks the stack.
- The bases of `fs` and `gs` do not change.
- At most 1 MiB of stack is used by one frame.
- Time, and everything a processor does that is not in the state (caches, flags of the floating-point unit), do not
  count.
- The solver is right when it says `unsat`. A second one can be asked with `recheck`. A solver that is given by its name
  alone is looked for in the absolute folders of `PATH` and nowhere else: in the current folder may be a sample that is
  called `z3`.

## Refuted and bounded

**Refuted** is said only for an input that the reference interpreter has run on both functions with different behaviour,
and for functions with undefined values only if no choice of them makes the behaviour the same. An input on which the
original reaches its own frame through a foreign pointer does not count. Neither does one that leads to a place that
could not be lifted (`trap 255`), unless the two differ before that: nobody knows what the original does there. What the
functions leave in their own arguments on the stack is no reason to call a candidate refuted.

**Bounded** is no proof. After a failed proof, loops are unrolled a few times, and inputs for which one of the functions
goes on longer are left out; or, if there are no loops, only small values in the registers are looked at. The result
says which inputs were covered. There is no certificate for it, and a difference beyond the bound is possible.

**Unknown** means unknown. It is never treated as a yes. The reason that is given may help to find out more: if there is
an input for which the original returns and the candidate was still running after thousands of blocks, it is named. That
is no refutation, as the candidate may be only slow; but if it comes back to a state in which it was before, with
nothing from outside in between, it never ends, and then it is refuted.

## What the search does not find

What is proven is so, but not all that is so is proven. The search looks for places where both sides are at the same
time, and for simple relations between their values: equal ones, sums of a few of them with factors, comparisons with
each other and with numbers. It does not find

- loops whose rounds have nothing to do with each other: another algorithm, two loops that became one, an inner loop
  that became the outer one, a formula in the place of a loop that may have many rounds;
- facts about many places in memory at once, such as "the array is sorted so far", and an array in the frame that lies
  at another distance from the stack pointer in the candidate;
- a call that only one of the functions makes, because the other one has the code of the callee in itself;
- what the solver needs too long for, mostly products and quotients of unknown numbers that both sides compute in
  different ways.

Such candidates end as bounded or unknown.

Of the registers that are named, some may be the same after all. The list of a cut is a guess from the runs too, and a
register that one side still uses there and the other does not is not in it.
