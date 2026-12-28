# How it is built

```
binary -> firefly-lift -> Function -> firefly-simplify -> candidate --+
              |              |                                         |
              |              +--------> agent ---------> candidate --+-> firefly-prove -> firefly-store -> reports
              |                                                       |        |
              +-> firefly-triage                                      +--------+ counterexample goes back
```

| Crate | Task |
|---|---|
| `firefly-ir` | the language: types, evaluation, a reference interpreter, reading and printing |
| `firefly-lift` | ELF, Mach-O and PE; finding functions; control flow; x86-64 to the language |
| `firefly-triage` | hashes, entropy, imports, strings, crypto constants, API hashes, indicators, YARA rules |
| `firefly-backends` | Rizin, radare2 and Ghidra behind one schema, to compare with |
| `firefly-simplify` | the built-in simplifier |
| `firefly-prove` | the gate: runs, normal forms, simulation proofs, certificates |
| `firefly-store` | the analysis on disk |
| `firefly` | command line, MCP server, orchestrator, agents, C-like text, reports |

## Who is trusted

The gate trusts `firefly-ir` and `firefly-prove`, and the solver. It does not trust the simplifier and the agents: they
only propose. The store refuses to take a rewrite as proven without a certificate. The lifter has to be right for a result to mean
something about the binary; see [soundness.md](soundness.md).

## The simplifier

It brings the function into static single assignment form over a graph of values, where equal values are one node. On the way:
constants are folded; sums mixed with bit operations are brought to a normal form and written in the shortest way found; memory in
the function's own frame becomes values; branches that always go one way are found, with the solver if need be; a dispatcher
over a state variable is resolved by following each value of the state. Then it writes the graph back as blocks, keeps what
has an effect, and tidies up. It may be wrong: the gate decides.

Where sums mixed with bit operations hide what is computed, it goes in small steps: first the shape of the function and its
memory, then a few expressions at a time, each step with a proof of its own. A certificate may therefore have several links, each
from one form to the next. What cannot be proven alone is left as it was.

If the gate does not accept the whole result in time, weaker ones are tried: one that keeps more of what the caller might look at,
then one in which each block by itself says in fewer words what it does (comparisons in place of flags, constants, copies, and
no dead code), and at last one in which only dead code is gone. In those last two all that anybody reads later is where the
original has it whenever a block ends, so there is little to prove.

## The orchestrator

The store holds a list of tasks for each function: lift, simplify, ask the simplifying agent, annotate, review. Workers take them
one by one, and finishing one stores its result and its follow-ups in the same transaction. Nothing else is remembered, so
there is nothing to lose.

The list begins with the functions that the file names and those that a walk through its code finds. Behind hidden jumps only the
lifted code shows what is called, so whatever it calls is added until nothing new comes.

## Processes

Firefly starts the solver, the agents that you name, and, if you ask for them, Rizin, radare2 or Ghidra. Each gets no shell, a limit on
time and output, a limit on memory where the system has one, and is killed with its children. The sample is never started.
