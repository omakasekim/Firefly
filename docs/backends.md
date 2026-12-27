# Second opinions: Rizin, radare2, Ghidra

`firefly-backends` asks other tools for the functions of a program and for the control flow graph of one, puts the answer
into the same form as Firefly's own graph, and lists the differences instruction by instruction: only here, only there,
other bytes, or another successor. No proof relies on it.

```sh
firefly compare sample.elf                     # which functions only one of the two finds
firefly compare sample.elf main --tool ghidra  # the graph of one function
```

The exit code is 0 if there is no difference and 1 if there is one. Without `--tool` the first tool that is installed is asked;
`firefly doctor` lists them. Over MCP the tool is `second_opinion`, if the server was started with `--backends`.

| Tool | How to get it | Tried with |
| --- | --- | --- |
| Rizin | https://rizin.re, `brew install rizin` | 0.9.1 |
| radare2 | https://radare.org, `brew install radare2` | 6.2.6 |
| Ghidra | https://ghidra-sre.org, `brew install ghidra`, or `GHIDRA_INSTALL_DIR` | 12.2 |

A tool gets a copy of the bytes in a new folder that only the user can read, a home folder of its own there, and no input.
It is started without a shell. After the time limit, at too much output or on cancelling it is ended with everything it
started, and the folder is removed. The tools analyse; their debuggers and emulators are not used, and the sample is not
run.

## Reading the differences

These are common and no error of either side: a tool ends a function at a call that does not return, or goes on behind it;
it adds the handlers of exceptions, which Firefly leaves out because it assumes that calls return normally; it splits one
function in two; it keeps both ways of a branch of which only one can be taken. If Firefly's own graph has holes (places
it does not model, or jumps whose targets it does not know), its graph is only a part, and what the tool has beyond it may
well be right.

## Limits

- They are large programs in C, C++ and Java that read a hostile file. Firefly holds them to limits, but does not lock them
  into a sandbox: for files that may attack the tools themselves, run all of it in a virtual machine.
- The memory limit works for Ghidra, and on Linux for the others. macOS has no way to limit another process.
- Ghidra starts anew for each question, which takes about ten seconds.
