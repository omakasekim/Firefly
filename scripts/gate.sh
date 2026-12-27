#!/usr/bin/env bash
# Everything that has to be right before a release, in one run.
#
#   scripts/gate.sh                     all parts
#   scripts/gate.sh --only fmt,stubs    only these
#   scripts/gate.sh --skip package      all but these; the summary names what was left out
#   scripts/gate.sh --keep-going        after a failed test the other test programs run too
#   scripts/gate.sh --since TAG         `stubs` looks at the changes since TAG (default: the last tag, or all)
#
# Parts, in the order they run:
#   fmt       rustfmt changes nothing
#   stubs     no unfinished code, no forbidden placeholder, and no test that was there is switched off
#   names     no home path, user or computer name in the sources, and no file among them that git ignores
#   notices   THIRD-PARTY-NOTICES.txt is up to date
#   docs      links and examples in the documents, and the text for the release
#   clippy    no warning, tests included
#   tests     every test. One that skips itself has failed, and so has a program that ends without a report
#   package   the program as it is shipped, without those names in it; it is installed in a new home and used
#
# Every part that was asked for runs, also after a failure, but for `tests` and `package` when clippy has
# failed. Exit 0: all is good. 1: a part has failed. 2: the gate could not run.
#
# It builds in target/gate and writes to .scratch/gate: one log for each part, and the package. No network, no push,
# nothing installed outside of a temporary folder. Env: GATE_JOBS (compilers at once, default 4).
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd -P) || exit 2
cd "$ROOT" || exit 2
LOGS=$ROOT/.scratch/gate
cannot() {
    echo "gate: $1" >&2
    exit 2
}

ALL="fmt stubs names notices docs clippy tests package"
only="" skip="" since="" keep_going=""
while [ $# -gt 0 ]; do
    case "$1" in
        --only | --skip | --since) [ -n "${2:-}" ] || cannot "$1 needs a value" ;;
    esac
    case "$1" in
        --keep-going) keep_going=--no-fail-fast; shift ;;
        --only) only=${2//,/ }; shift 2 ;;
        --skip) skip=${2//,/ }; shift 2 ;;
        --since) since=$2; shift 2 ;;
        -h | --help) awk 'NR > 1 { if (!/^#/) exit; sub(/^# ?/, ""); print }' "$0"; exit 0 ;;
        *) cannot "unknown argument: $1 (see --help)" ;;
    esac
done
has() { case " $1 " in *" $2 "*) return 0 ;; *) return 1 ;; esac; }
for p in $only $skip; do has "$ALL" "$p" || cannot "there is no part \"$p\" (parts: $ALL)"; done
parts="" left_out=""
for p in $ALL; do
    if { [ -z "$only" ] || has "$only" "$p"; } && ! has "$skip" "$p"; then parts="$parts $p"; else left_out="$left_out $p"; fi
done
[ -n "$parts" ] || cannot "nothing to do"

JOBS=${GATE_JOBS:-4}
case "$JOBS" in '' | *[!0-9]* | 0*) cannot "GATE_JOBS is \"$JOBS\", not a number of 1 or more" ;; esac
for tool in cargo git python3; do
    command -v "$tool" >/dev/null 2>&1 || cannot "$tool is not installed"
done
if { has "$parts" tests || has "$parts" package; } && ! command -v z3 >/dev/null 2>&1; then
    cannot "z3 is not installed, and tests and package need it"
fi
mkdir -p "$LOGS" || cannot "cannot write to $LOGS"

# One at a time: they would build in the same folder.
if ! mkdir "$LOGS/lock" 2>/dev/null; then
    other=$(cat "$LOGS/lock/pid" 2>/dev/null)
    if [ -n "$other" ] && kill -0 "$other" 2>/dev/null; then cannot "another gate is running (pid $other)"; fi
fi
echo $$ >"$LOGS/lock/pid" || cannot "cannot write to $LOGS"
WORK=$(mktemp -d "${TMPDIR:-/tmp}/firefly-gate.XXXXXX") || cannot "no temporary folder"
child=""
finish() {
    trap - EXIT INT TERM HUP
    # The part leads a process group of its own.
    [ -z "$child" ] || kill -TERM -- "-$child" 2>/dev/null
    rm -rf -- "$WORK"
    rm -f "$LOGS/lock/pid"
    rmdir "$LOGS/lock" 2>/dev/null
}
trap finish EXIT
trap 'echo; echo "gate: stopped"; finish; exit 130' INT TERM HUP

# Only what is set here decides what is built and tested.
for v in $(compgen -v | grep -E '^(FIREFLY_|CARGO_PROFILE_|RUST_TEST_)'); do unset "$v"; done
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS CARGO_BUILD_RUSTFLAGS CARGO_BUILD_TARGET
export CARGO_TARGET_DIR=$ROOT/target/gate CARGO_BUILD_JOBS=$JOBS CARGO_INCREMENTAL=0 CARGO_NET_OFFLINE=true
export CARGO_TERM_COLOR=never GIT_OPTIONAL_LOCKS=0 TMPDIR=$WORK
if ! cargo metadata --locked --format-version 1 >/dev/null 2>"$WORK/metadata"; then
    cannot "cargo metadata: $(grep -m1 '^error' "$WORK/metadata")"
fi

# A change in the middle of a run means that no single state was checked.
sources() {
    {
        git rev-parse HEAD
        git diff --no-ext-diff --binary HEAD
        git ls-files -z --others --exclude-standard | xargs -0 cksum
    } 2>&1 | cksum
}

# Each part has its own process. Its output is the log, and `say` keeps the one line for the summary.
say() { printf '%s\n' "$*" >"$WORK/said"; }
first() { LC_ALL=C grep -a -m1 -E -- "$1" "$LOGS/$PART.log"; }

part_fmt() {
    cargo fmt --all --check && { say "clean"; return 0; }
    say "not formatted: run cargo fmt"
    return 1
}
scan() {
    local n
    if python3 -I scripts/gate-scan.py "$@" >"$WORK/found"; then
        cat "$WORK/found"
        say "$(tail -1 "$WORK/found")"
        return 0
    fi
    cat "$WORK/found"
    n=$(grep -c '' "$WORK/found")
    say "$(head -1 "$WORK/found")$([ "$n" -le 1 ] || echo " (and $((n - 1)) more)")"
    return 1
}
part_stubs() { if [ -n "$since" ]; then scan stubs "$since"; else scan stubs; fi; }
part_names() { scan names; }
part_notices() {
    scripts/gen-notices.py --check && { say "up to date"; return 0; }
    say "$(tail -1 "$LOGS/notices.log")"
    return 1
}
part_docs() {
    scan docs || return 1
    scripts/release-text.py >/dev/null 2>"$WORK/text" || { say "$(tail -1 "$WORK/text")"; return 1; }
}
part_clippy() {
    nice cargo clippy --workspace --all-targets -- -D warnings && { say "no warnings"; return 0; }
    say "$(first '^error')"
    return 1
}
part_tests() {
    local code
    # Two at a time: many of them start solvers with a time limit.
    # shellcheck disable=SC2086 # nothing or one word
    nice cargo test --workspace $keep_going -- --test-threads=2 --show-output && code=0 || code=$?
    scan tests "$LOGS/tests.log" "$code"
}
part_package() {
    local file
    rm -rf -- "$LOGS/dist"
    nice scripts/package.sh --out "$LOGS/dist" || { say "$(first '^(error|package:)')"; return 1; }
    file=$(ls "$LOGS"/dist/*.tar.gz)
    scan names "$file" || return 1
    scripts/smoke.sh "$file" 2>&1 || { say "$(tail -1 "$LOGS/package.log")"; return 1; }
    say "$(basename "$file") is installed and works, $(($(wc -c <"$file") / 1024)) KiB"
}

before=$(sources)
failed="" summary=""
set -m
for PART in $parts; do
    if has "$failed" clippy && { [ "$PART" = tests ] || [ "$PART" = package ]; }; then
        summary+="$(printf '%-9s %-6s %s' "$PART" "-" "not run, because clippy has failed")"$'\n'
        left_out="$left_out $PART"
        continue
    fi
    printf '%-9s ...' "$PART"
    rm -f "$WORK/said"
    start=$SECONDS
    ( "part_$PART" ) >"$LOGS/$PART.log" 2>&1 </dev/null &
    child=$!
    wait "$child" && code=0 || code=$?
    child=""
    said=$(cat "$WORK/said" 2>/dev/null)
    if [ "$code" = 0 ] && [ -n "$said" ]; then word=ok; else word=FAILED failed="$failed $PART"; fi
    line=$(printf '%-9s %-6s %s (%d s)' "$PART" "$word" "${said:-ended with $code, see .scratch/gate/$PART.log}" $((SECONDS - start)))
    printf '\r%s\n' "$line"
    summary+="$line"$'\n'
done
if [ "$(sources)" != "$before" ]; then
    failed="$failed sources"
    echo "The sources changed while the gate was running: no single state was checked."
fi
{ date -u +%Y-%m-%dT%H:%M:%SZ; git rev-parse HEAD; printf '%s' "$summary"; } >"$LOGS/summary.txt"
[ -z "$left_out" ] || echo "Not checked:$left_out"
if [ -n "$failed" ]; then
    echo "FAILED:$failed. The logs are in .scratch/gate."
    exit 1
fi
echo "All good: $(git rev-parse --short HEAD)$([ -z "$(git status --porcelain)" ] || echo ' and what is not committed')"
