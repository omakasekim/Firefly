#!/usr/bin/env bash
# Builds Firefly for this computer and packs it.
#
#   scripts/package.sh                 dist/firefly-VERSION-TARGET.tar.gz
#   scripts/package.sh --out DIR       there instead
#   scripts/package.sh --skip-build    pack target/release/firefly as it is
#
# On Linux the program needs the glibc of the computer it was built on, or a newer one; the release workflow
# builds in an image with glibc 2.28. The paths of this computer do not get into the program.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$ROOT"
out=$ROOT/dist build=1
while [ $# -gt 0 ]; do
    case "$1" in
        --out) out=${2:?--out needs a folder}; shift 2 ;;
        --skip-build) build=0; shift ;;
        -h | --help) awk 'NR > 1 { if (!/^#/) exit; sub(/^# ?/, ""); print }' "$0"; exit 0 ;;
        *) echo "package: unknown argument: $1" >&2; exit 2 ;;
    esac
done
version=$(sed -n 's/^version = "\(.*\)"/\1/p' Cargo.toml | head -1)
target=$(rustc -vV | sed -n 's/^host: //p')
program=${CARGO_TARGET_DIR:-$ROOT/target}/release/firefly
if [ "$build" = 1 ]; then
    if [ "$(uname -s)" = Darwin ]; then export MACOSX_DEPLOYMENT_TARGET=${MACOSX_DEPLOYMENT_TARGET:-13.0}; fi
    RUSTFLAGS="${RUSTFLAGS:-} --remap-path-prefix=$ROOT=. --remap-path-prefix=$HOME=~" \
        cargo build --release --locked -p firefly
fi
[ "$("$program" --version)" = "firefly $version" ] || { echo "package: $program is not version $version" >&2; exit 1; }

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
name=firefly-$version-$target
to=$work/$name
mkdir -p "$to/completions" "$to/docs" "$to/corpus/bin" "$to/corpus/src"
cp "$program" LICENSE THIRD-PARTY-NOTICES.txt README.md CHANGELOG.md CONTRIBUTING.md "$to/"
cp docs/*.md "$to/docs/"
cp scripts/install.sh "$to/"
# What the README shows and links to, with the sample of its first example.
cp -R assets "$to/"
[ ! -d docs/images ] || cp -R docs/images "$to/docs/"
cp corpus/README.md "$to/corpus/"
cp corpus/src/functions.c corpus/src/suspect.c "$to/corpus/src/"
cp corpus/bin/mba.elf "$to/corpus/bin/"
"$program" completions zsh >"$to/completions/_firefly"
"$program" completions bash >"$to/completions/firefly.bash"
"$program" completions fish >"$to/completions/firefly.fish"
chmod 755 "$to/firefly" "$to/install.sh"
mkdir -p "$out"
# Without the name of who packed it.
if [[ $(tar --version 2>/dev/null) == *GNU* ]]; then
    owner=(--owner=0 --group=0 --numeric-owner)
else
    owner=(--uid 0 --gid 0 --uname "" --gname "" --no-xattrs --no-mac-metadata)
fi
tar -C "$work" "${owner[@]}" -czf "$out/$name.tar.gz" "$name"
echo "$out/$name.tar.gz"
