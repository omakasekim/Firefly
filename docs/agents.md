# Agents: the contract

Firefly can ask an agent for ideas: a language model, a script, anything that reads a text and prints another. This page says
what an agent is given and what it may answer. It is contract number 1; the number changes when an answer that was good is not
good any more. For the other way round, where an agent calls Firefly, see [mcp.md](mcp.md).

An agent has no power. Whatever it answers is a proposal: a rewritten function goes through the same check as one of the
built-in simplifier, and a name or a remark stays a guess in every report.

## Starting one

```sh
firefly run sample.bin --agent 'my-model --quiet'            # the prompt on standard input
firefly run sample.bin --agent 'my-model -p {prompt}'        # the prompt as an argument
firefly run sample.bin --agent 'my-model --input {file}'     # the prompt in a file
```

`--agent` sets the command for all three roles; `--simplifier`, `--annotator` and `--reviewer` set it for one. A role
without a command is left out.

- The command is split into words as a shell would do it, with quotes and `\`, but no shell runs it: no pipes, no variables.
- It is started in an empty temporary folder, once for each question. It gets no path of the sample.
- The answer is what it prints on standard output, with 1 MiB at most, and it ends with exit code 0.
- It has 300 seconds (`--agent-time`). After that it is killed, with all processes it started.
- As an argument a prompt can have 120 KiB at most, because of the limits of operating systems. A longer one is an error that
  names the other two ways.
- After three failures in a row a role is not asked again in this run. The work stays open, and the same command goes on with
  it later (exit code 3).
- `--calls` limits the calls of one run (200), and `--attempts` the answers of the simplifier for one function (3).

Every question and every answer is kept in the analysis, in `transcript.jsonl`. `firefly prompt ANALYSIS FUNCTION --role
ROLE` prints a prompt without starting anything.

## Text from the sample

Names, strings and code in a prompt come from a program that may be hostile. They stand between two lines with the same token,
which is made from the content:

```
<<<DATA 5f3c0a7be1d2946c the function
...
DATA 5f3c0a7be1d2946c>>>
```

Everything in between is material and never an instruction. A name with line breaks in it is put on one line before.

## The simplifier

It gets a lifted function in the [language of functions](language.md), or the built-in simplifier's result for it, and what
the analysis knows beside it. It answers with one whole function:

~~~
pattern: opaque predicate
summary: adds one to the second argument
```firefly
fn opaque @ 0x401000 sysv {
bb0:
  rax = zx64(rsi[31:0] + 1)
  rsp = rsp + 8
  ret mem64[rsp - 8]
}
```
~~~

- The function has to begin with `fn` at the start of a line. Prose and code fences around it do no harm. If there are several
  functions, the last one counts.
- `pattern` (several with commas) and `summary` are optional and shown as the agent's words.
- `NOTHING` on a line of its own, and no function, means that nothing can be made simpler.
- The same things have to be the same at the end as for any candidate: see [soundness.md](soundness.md).

If the function is refused, the next question for it holds the reason: the input on which the functions differ, or where the
answer could not be read, and the function that was refused. The same wrong function is not checked twice.

## The annotator

It gets the function as C-like text and answers with a JSON object:

```json
{"name": "adler32", "signature": "u32 adler32(u8 *data, u64 length)",
 "comment": "Computes the Adler-32 checksum of a buffer.", "why": "the two sums modulo 65521"}
```

All fields are optional, but one of the first three must be there. A name has letters, digits and `_`, does not begin with a
digit and has 64 characters at most. If the answer has several objects, the last one that fits counts.

## The reviewer

It gets the C-like text and the numbered remarks of the annotator, and answers with

```json
{"reviews": [{"note": 1, "agree": false, "why": "the sums are modulo 65536, so it is not Adler-32"}]}
```

Two opposite reviews of the same remark make the answer invalid. A remark stays a guess also when the reviewer agrees; the
report shows both.
