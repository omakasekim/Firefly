# What a result means

Firefly never shows a simplified function without saying how much is known about it. This page says what the words mean, what a
proof covers and what it does not.

## The levels

| Level | What was done | Taken as the current form |
|---|---|---|
| **proven** | The prover showed for all inputs that both functions do the same, under the assumptions that are listed. A certificate is kept. | yes |
| **bounded** | The same up to a bound, such as four rounds of each loop. Beyond it nothing is known. | only with `--accept-bounded` |
| **tested** | No difference in the runs that were tried, and the prover came to no result. | no |
| **guess** | Somebody said so: names, signatures and remarks. | it is never more than a remark |

What the prover could not decide in time is not "probably right". It is tested at most, and what is shown instead is a plainer form
that is proven, or the function as it was lifted.

## What is compared

The original is the function as it was lifted from the machine code. A candidate is the same if for every input

- both return, or both stop with the same exception, or both go on for ever;
- at a return, `rax`, the registers that the calling convention preserves, `rsp` and the return address are the same, and `rdx`
  and `xmm0` too, unless the listed assumptions say that the caller does not use them;
- the calls are the same, in the same order: target, arguments and memory;
- memory is the same at every call and at the end, but for the function's own stack frame, which nobody can see any more.

What is not compared stands in the assumptions of the result if it may differ:

- the flags and the other registers that a call may change, such as `rcx` and `r8`: each is named;
- the registers where the original stops with an exception: only memory is compared there;
- stores between two calls: the simplified form may leave out one that is written over, or do them in another order.

Two traps that the lifter writes are no exceptions of the program and are not named there: `trap 254` stands behind a call that does
not come back, so no run gets there, and of `trap 255`, an instruction without a model, another assumption says that no run comes
to it.

## How it is proven

First both functions run on 1500 chosen inputs (`--runs`): corner cases, values that make the branches of both functions go each
way, random ones. A difference ends the matter, and the input is the counterexample; the interpreter runs it again before it is
reported. Runs that go on for too long are given up and do not count, so for a function with a loop over a length it can be less
than a hundred. The number in a result is that of the runs that came to an end, with the same outcome.

Then the prover looks for a relation between the states of both functions at the heads of loops and at calls, and shows with an
SMT solver (Z3, or cvc5) that every step keeps it. The relation is a guess from the runs, and the proof does not depend on where it
came from. Sums mixed with bit operations are brought to a normal form first, because solvers are bad at these.

The certificate holds both functions, the relation and every question to the solver. `firefly verify` builds the questions anew from
the functions and the relation, asks them again, and looks whether all that the proof takes for granted stands among the
assumptions of the result. You can do that with another solver:

```sh
firefly verify sample.bin.firefly --solver cvc5
firefly verify sample.bin.firefly --sample sample.bin    # makes all that comes from the sample again, and compares it
```

Another solver may have no answer to a question in time. Then that proof is called open: it is not confirmed, and nothing speaks
against it either.

## What you have to believe

A proof says something about the lifted function, not about the machine. The following would make it worthless:

- a mistake in the lifter. It could give an instruction another meaning than the processor does. This is tested instruction by
  instruction against an independent emulator, and against Rosetta, Apple's translation of Intel code; no chip of Intel or AMD was
  asked. Or it could conclude something wrong about the function as a whole, such as that a branch is never taken, where a jump
  leads, or that a call does not come back. This is tested on whole functions against an emulator that goes instruction by
  instruction, also with callees that change everything that they may. Neither is proven.
- a mistake in the encoding of the prover. It is tested against the interpreter with random expressions, and with thousands of
  slightly wrong candidates, each of which has to be refused.
- a mistake in the solver that says "impossible" where there is a solution. A second solver helps against that.

The assumptions of each result are printed with it. The usual ones are

- that no access of the original to memory faults, and that nothing else writes to memory meanwhile. Where the simplified form
  uses memory that the original does not use at that time, the result names the blocks;
- that the program does not change its own code, and is loaded where it was linked for;
- that no pointer from outside points into the function's own frame, to its return address, or to the arguments that it got on
  the stack;
- that callees follow the calling convention, do the same when they are given the same, and do not look at return addresses;
- that the function does not look at what a callee has left on its own part of the stack, and that a callee leaves the arguments
  that it got there as they were;
- that the caller does not look at the flags or at other registers that are named after the return, nor at the arguments that it
  had put on the stack;
- that nobody else looks at memory while the function runs, where the simplified form may leave out, add or move a store.

[proof.md](proof.md) lists all of them and says why each is needed.

Real malware breaks such assumptions on purpose, code that changes itself most of all. Then the simplified function describes
the code in the file, not what runs later. Read the assumptions.

## What is not covered

- Only x86-64, and only instructions the lifter has a model for: no floating point, no AVX, no x87, no `cpuid` and no system
  calls ([lifter.md](lifter.md) has the list). A function with others is lifted with a hole (`trap 255`), and an assumption
  says so, or refused with `--strict`. A proof about it holds only for runs that do not come to a hole.
- What lies behind a hole. The graph of such a function is only a part of the real one: what is reached only through the
  hole is missing, and so are ways elsewhere that are open only after it.
- Packed code. Firefly shows signs of a packer and does not unpack.
- Whether a function is found at all, and where it ends, is found out by rules. A wrong border gives a true statement about
  the wrong piece of code.
- The C-like text is made for reading. It is printed from the proven function by a printer that is tested, not proven. When it
  matters, look at `firefly show --form ir`.
- Time. Two functions that do the same may take a different time.
