# The folder of an analysis

`firefly run sample.bin` makes the folder `sample.bin.firefly`. It is all there is: no other place is written to.

| File | Content |
|---|---|
| `report.html` | the report in one file, without scripts and without anything from the network: what stands out in the file, then each function with its simplified form, how sure it is, and why |
| `report.md`, `report.json` | the same for other readers and for programs (`firefly-report/1`); addresses are hexadecimal text |
| `verification.log` | one line for each function and each claim: proven, bounded, tested, guess, refused |
| `callgraph.dot` | the call graph for Graphviz, coloured by result |
| `transcript.jsonl` | every question to an agent and its answer |
| `functions/ADDRESS_NAME/` | `original.ffir`, `simplified.ffir`, `change.diff`, and `proof/` with the certificate and its questions as SMT-LIB; if the proof was made in steps, one certificate for each |
| `MANIFEST.json` | the sample's hash and the SHA-256 of all files above (`firefly-manifest/1`) |
| `session.db` | the analysis itself, an SQLite database. All others are made from it by `firefly report` |

A simpler form that could not be proven is never shown as the function. The report has it apart, under what is known about it
(`open` in `report.json`), and `firefly show FOLDER FUNCTION --form tested` prints it.

## Stopping and going on

Every piece of work ends in one transaction. A run can be stopped with Ctrl-C, killed, or lose power at any moment: the same
command goes on with what is missing. A second run in the same folder at the same time is refused.

The exit code is 3 when work is left. `firefly status` says how much. If the program ended three times during the same piece of
work, one run leaves it out and writes the report without it; the next one tries it again.

`firefly run --again` simplifies again what is there, for example with more time or a newer version.

A folder `sample.bin.firefly` that came along with the sample is not yours, and `firefly run` would go on with it and believe what is
in it. Check it first, as below, or take another folder with `-o`.

## Checking somebody else's analysis

```sh
firefly verify FOLDER --sample FILE
```

believes nothing that can be found out again. Each line says `ok`, `WRONG`, or `OPEN` if the solver had no answer in time. That is
not wrong, but it is not confirmed either: `--solver-time` gives it more than 5 seconds for a question, and `--solver` takes
another one. The exit code is 1 if anything is wrong or open.

- **Every "proven"**: the questions are made again from the two functions, the solver has to answer each once more, and what the
  proof takes for granted has to stand in the list of assumptions.
- **What stands there about the sample** is made from the file again and compared: names, calls, graphs, findings, the lifted
  functions, and why others could not be lifted. Do give the sample: without it, an analysis only proves something about the
  functions that stand in it.
- **The files** have to be what the database gives, the report too. Those that another version of Firefly wrote are not, and
  `firefly report FOLDER` writes them again.

It cannot check what somebody said (names, remarks, summaries), the words "bounded" and "tested" and how many runs there were,
nor what was left out: a function that is not in the list, or that is "not done".

The folder holds pieces of the sample as text, but never the sample itself.
