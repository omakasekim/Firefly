# Working on Firefly

You need Rust 1.95 or newer and Z3 (`brew install z3`, `apt install z3`, or a release from its site).

```sh
cargo build --release          # target/release/firefly
cargo test --workspace         # starts Z3
scripts/gate.sh                # all that has to be right before a release
```

`scripts/gate.sh --help` lists its parts, and `--only` runs some of them. CI runs the same script, and looks at the licences and
known holes of all dependencies (`cargo deny --all-features check`).

## Rules

- **A wrong "proven" is the worst mistake there is.** For a change in the lifter, the prover or the store, add a test that tries to
  get a wrong statement past it. "Unknown" is never turned into "yes".
- A bug gets a test that fails without the fix.
- Input files are hostile. No panic, no loop without an end, no memory without a limit. `unsafe` is forbidden.
- Every process that is started has a time limit and an output limit, no shell, and is killed with its children.
- Text from a sample is data: escaped in reports, on one line in the log, between marks in prompts.
- Never add a real malware sample or the output of a commercial protector. The corpus is made from our own sources, by a script.
- `docs/agents.md`, `docs/mcp.md` and `docs/language.md` are contracts. A test compares the second with the program.
- New dependencies need a reason and a permissive licence. Run `scripts/gen-notices.py` after a change of `Cargo.lock`.
- Comments say why, not what. Documentation is short and says what does not work.

## Releases

1. Write the section in `CHANGELOG.md`, and set the version in `Cargo.toml`.
2. `scripts/gate.sh`
3. Tag `vX.Y.Z`. The release workflow builds the packages, tries each, and publishes them as a draft.

By contributing you agree that your work is under the [licence](LICENSE) of the project.
