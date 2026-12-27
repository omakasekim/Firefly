# The MCP server

`firefly mcp --allow DIR [--sessions DIR] [--backends]` serves the tools below over the Model Context Protocol, on standard input
and output. An agent that speaks MCP can then drive an analysis itself. For the other way round, where Firefly asks an
agent, see [agents.md](agents.md).

For example, in the configuration of a client:

```json
{
  "mcpServers": {
    "firefly": {
      "command": "firefly",
      "args": ["mcp", "--allow", "/srv/samples", "--sessions", "/srv/analyses"]
    }
  }
}
```

## What the server may do

- It reads files in the folders given with `--allow`, after all links are followed, and no others. A path outside gets
  the same answer as one that does not exist. A relative path is looked up in these folders.
- It writes into the folder given with `--sessions`, one folder for each sample, in the same form as `firefly run`. Without
  this option it writes nothing.
- It starts the solver, and no other program, unless `--backends` allows it to start Rizin, radare2 or Ghidra for the tool
  `second_opinion`. A sample is never run or changed.
- One call is worked on at a time; up to 64 wait. `notifications/cancelled` stops a call, also one that is running. The
  time for one check is that of `--time`.
- Names, strings and code in a result come from the sample. Results say so, and a client should treat them as data.

A result is a JSON object, both as text and as `structuredContent`. Addresses are hexadecimal text (`"0x401000"`), offsets in the
file are numbers. If a tool cannot do what is asked, `isError` is true and `error` says why. Long lists are cut; the number of all
entries stands beside them.

## The words for results

| Word | Meaning |
|---|---|
| `proven` | the same for all inputs, under the listed assumptions; there is a certificate |
| `bounded` | the same up to a bound that is named; no proof |
| `tested` | no difference on the inputs that were tried; no proof |
| `unknown` | nothing could be found out |
| `refuted` | not the same; `counterexample` has an input that shows it |

Only a `proven` form is stored as the current form of a function.

## Tools

### triage_binary

What the file is and what stands out in it: hashes, headers, sections, imports, exports, indicators such as addresses in the
net (`defanged` is the form that nothing makes a link of), constants of known algorithms, names behind API hashes, and
`findings` with weights. See [triage.md](triage.md). Arguments: `path`.

### list_functions

The functions with address, name and size, and the result for those that were analysed. Arguments: `path`; `query` (only
names that contain this), `offset` and `limit` (200 by default, 1000 at most).

### list_strings

The strings, with the functions that use them; also those that are UTF-16, built on the stack, or hidden behind Base64, ROT13
or a key of one byte. Arguments: `path`; `query` (only strings that contain this), `function` (only strings that it uses),
`offset` and `limit` (200 by default, 1000 at most).

### get_cfg_slice

Disassembled blocks with their successors, one line for an instruction: `0x401000 push rbp`. Places that the lifter does not
model are listed in `not_modelled`; the graph of such a function is only a part of the real one. Arguments: `path`, `function` (a
name, or an address such as `0x401000`); `from` (the address of the block to begin with), `depth` (steps along the edges, 8 by
default) and `bytes` (also the bytes of each instruction).

### lift_to_ir

The function in the intermediate form, which is also the language for candidates, with what the lift assumes and the places it
does not model. Arguments: `path`, `function`. The language is described in [language.md](language.md).

### get_pseudo_code

The function as C-like text ([c-text.md](c-text.md)): the proven simplified form if there is one, else the lifted one. `result`
says which. If there is a simpler form that was not taken, because it is only tested, `not_taken` has its `code`, its `result`
and `why` it was not proven. Arguments: `path`, `function`.

### propose_simplification

Checks a simpler form of a function against the original. Arguments: `path`, `function`; `candidate` (the whole simpler
function; without it the built-in simplifier makes one), `patterns` (what was recognised) and `summary` (one sentence). With
`--sessions` a proven form that is simpler than the one before is stored, and `stored` is true.

### verify_equivalence

Compares two functions in the intermediate form and stores nothing. Arguments: `original`, `candidate`.

### emulate_slice

Runs a lifted function in an interpreter for one input. Callees are not run. Arguments: `path` and `function`, or `ir` (a
function in the intermediate form); `registers` (such as `{"rdi": "0x1000"}`, others are 0), `memory` (address to hexadecimal
digits), `returns` (what the calls return, in order) and `steps` (blocks to run at most, 10000 by default).

### second_opinion

The control-flow graph of a function as another tool sees it, in the same form as from `get_cfg_slice`, and the differences to
Firefly's. Without `function`: the functions that only one of the two finds. Only if the server was started with
`--backends`; see [backends.md](backends.md). Arguments: `path`; `function`, `tool` (`rizin`, `radare2` or `ghidra`; by default
the first that is installed).

### annotate_symbol

Stores a name, a signature or a comment for a function, as a guess. Needs `--sessions`. Arguments: `path`, `function`,
`kind` (`name`, `signature` or `comment`), `text`; `reason` (what in the code shows it).

### get_report

What is stored about a binary. Arguments: `path`; `format` (`log`, `markdown` or `json`; `log` by default).
