# Changelog

All notable changes to Firefly. The middle number stands for new features, the last one for fixes.

## 0.1.1 (2027-01-02)

- **One function cannot end a whole run any more.** A value that hangs on thousands of others, as in a long row of loads or of vector
  instructions, exhausted the stack, and the analysis broke off. From some hundred loads on the proven form was stored but could not be
  read again. Such a value is now written in several statements.
- **An answer of an agent cannot do so either.** An expression with many thousand operators in a row made the program stop. More
  than 1,000 operators one inside of the other are refused now, with or without parentheses.
- **Much less memory for long functions.** The prover kept all that is known before each statement: more than 12 GB for a function of
  10,000 instructions in one piece, now 150 MB.

## 0.1.0 (2026-12-28)

The first release.

- **From a binary to a report with one command.** `firefly run sample.bin` finds the functions of an ELF, Mach-O or PE file for
  x86-64, lifts them, simplifies them, checks every result, and writes a report as HTML, Markdown and JSON.
- **A simplified function is only taken when it is proven to do the same**, for all inputs, with loops, memory and calls. The proof
  is kept as a certificate, and `firefly verify` checks it again, with another solver if you like. What is only checked up to a
  bound, only tested or only guessed is called that everywhere.
- **A simplifier that needs no model.** It undoes sums mixed with bit operations (MBA), opaque predicates, flattened control flow,
  junk code and dead stores, puts values that live on the stack back into variables, and shows the result as C with types.
- **Agents, if you want them.** Any command that reads a prompt and prints an answer can propose simpler functions, names and
  remarks. Its answers go through the same gate, and what is wrong comes back to it as a counterexample. `firefly mcp` offers the
  tools to agents over the Model Context Protocol.
- **Triage**: hashes, entropy, sections, imports, strings, network and host indicators, crypto constants, API hashes, stack strings, signs
  of packers, and rules for YARA.
- **Second opinions** from Rizin, radare2 and Ghidra about functions and their blocks.
- **Safe with hostile files**: the sample is opened for reading only and never run, and every process that Firefly starts has limits.
- **It can be stopped at any moment**, also by a loss of power, and goes on where it was.
