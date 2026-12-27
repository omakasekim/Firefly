#!/usr/bin/env bash
# Installs Firefly from this folder: an unpacked release, or the sources after `cargo build --release`.
#
#   ./install.sh                  into ~/.local
#   ./install.sh --prefix DIR     into DIR/bin and DIR/share
#   ./install.sh --uninstall      removes what it has put there
#   ./install.sh --dry-run        only says what it would do
#
# It downloads nothing, asks for no password, and touches no settings of the shell.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
prefix=${HOME:?}/.local dry=0 remove=0
while [ $# -gt 0 ]; do
    case "$1" in
        --prefix) prefix=${2:?--prefix needs a folder}; shift 2 ;;
        --uninstall) remove=1; shift ;;
        --dry-run) dry=1; shift ;;
        -h | --help) awk 'NR > 1 { if (!/^#/) exit; sub(/^# ?/, ""); print }' "$0"; exit 0 ;;
        *) echo "install: unknown argument: $1 (see --help)" >&2; exit 2 ;;
    esac
done
case "$prefix" in /*) ;; *) prefix=$PWD/$prefix ;; esac

run() {
    echo "  $*"
    [ "$dry" = 1 ] || "$@"
}
files=(
    "bin/firefly"
    "share/zsh/site-functions/_firefly"
    "share/bash-completion/completions/firefly"
    "share/fish/vendor_completions.d/firefly.fish"
    "share/doc/firefly/LICENSE"
    "share/doc/firefly/THIRD-PARTY-NOTICES.txt"
)

if [ "$remove" = 1 ]; then
    found=0
    for f in "${files[@]}"; do
        if [ -e "$prefix/$f" ]; then
            run rm -f -- "$prefix/$f"
            found=1
        fi
    done
    if [ -d "$prefix/share/doc/firefly" ] && [ "$dry" = 0 ]; then rmdir "$prefix/share/doc/firefly" 2>/dev/null || true; fi
    [ "$found" = 1 ] || echo "Nothing of Firefly is in $prefix."
    exit 0
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ -x "$here/firefly" ]; then
    program=$here/firefly root=$here
else
    root=$(cd "$here/.." && pwd -P)
    program=${CARGO_TARGET_DIR:-$root/target}/release/firefly
fi
if [ ! -x "$program" ]; then
    echo "install: there is no program at $program. Build it first: cargo build --release" >&2
    exit 1
fi
# One for another system must not replace one that works.
if ! version=$("$program" --version 2>&1); then
    echo "install: $program does not run here: $version" >&2
    exit 1
fi
"$program" completions zsh >"$work/_firefly"
"$program" completions bash >"$work/firefly"
"$program" completions fish >"$work/firefly.fish"
from=("$program" "$work/_firefly" "$work/firefly" "$work/firefly.fish" "$root/LICENSE" "$root/THIRD-PARTY-NOTICES.txt")
echo "$version, into $prefix:"
for i in "${!files[@]}"; do
    to=$prefix/${files[$i]} mode=644
    [ "$i" != 0 ] || mode=755
    run mkdir -p -- "$(dirname "$to")"
    # Beside it and then in its place: a program that runs now goes on undisturbed.
    echo "  install $to"
    if [ "$dry" = 0 ]; then
        install -m "$mode" "${from[$i]}" "$to.new.$$"
        mv -f -- "$to.new.$$" "$to"
    fi
done
case ":$PATH:" in
    *":$prefix/bin:"*) ;;
    *) echo "$prefix/bin is not in your PATH yet." ;;
esac
if ! command -v z3 >/dev/null 2>&1; then
    echo "Firefly needs the solver Z3: brew install z3, apt install z3, or https://github.com/Z3Prover/z3/releases"
fi
