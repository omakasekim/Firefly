#!/usr/bin/env bash
# Installs a package into a new home and uses it as a stranger would.
#
#   scripts/smoke.sh dist/firefly-VERSION-TARGET.tar.gz
#
# Needs Z3. Nothing outside of a temporary folder is written.
set -euo pipefail
trap 'echo "smoke: line $LINENO has failed" >&2' ERR
package=$(cd "$(dirname "${1:?a package is needed}")" && pwd -P)/$(basename "$1")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export HOME=$work/home
mkdir "$HOME"
cd "$work"
says() {
    if ! grep -qF -- "$2" <<<"$1"; then
        printf 'smoke: "%s" is missing in:\n%s\n' "$2" "$1" >&2
        exit 1
    fi
}
tar -xzf "$package"
folder=$(basename "$package" .tar.gz)
for f in LICENSE README.md CHANGELOG.md THIRD-PARTY-NOTICES.txt docs/soundness.md; do
    [ -s "$folder/$f" ] || { echo "smoke: $f is missing" >&2; exit 1; }
done
cd "$folder"
for doc in README.md CHANGELOG.md CONTRIBUTING.md corpus/README.md docs/*.md; do
    # Not every document has a link.
    { grep -oE '(\]\(|src=")[^)"#: ]+[)"#]' "$doc" || true; } | sed -E 's/^(\]\(|src=")//; s/.$//' | while read -r to; do
        [ -e "$(dirname "$doc")/$to" ] || echo "$doc leads to $to"
    done
done >"$work/dead"
cd "$work"
[ ! -s dead ] || { echo "smoke: not in the package: $(tr '\n' ';' <dead)" >&2; exit 1; }
"$folder/install.sh" >/dev/null
PATH="$HOME/.local/bin:$PATH"
version=$(sed -E 's/^firefly-([0-9.]+)-.*/\1/' <<<"$folder")
says "$(firefly --version)" "firefly $version"
firefly doctor
# (x ^ y) + 2 * (x & y), and an instruction that the lifter does not know.
printf '89f831f089f921f1d1e101c8c3' >sum.hex
firefly run sum.hex --raw 0x1000 --hex >run.txt 2>&1
says "$(cat run.txt)" "1  simplified, proven to be the same"
says "$(firefly show sum.hex.firefly 0x1000)" "return edi + esi;"
says "$(firefly verify sum.hex.firefly --sample sum.hex --raw 0x1000 --hex)" "1 proof verified, 0 wrong"
grep -q '</html>' sum.hex.firefly/report.html
# The sample that comes along, but only one of its functions.
says "$(firefly run "$folder/corpus/bin/mba.elf" --function clamp 2>&1)" "1  simplified, proven to be the same"
printf 'garbage' >bad.bin
if firefly run bad.bin >bad.txt 2>&1; then echo "smoke: garbage was accepted" >&2; exit 1; fi
says "$(cat bad.txt)" "--raw"
"$folder/install.sh" --uninstall >/dev/null
[ ! -e "$HOME/.local/bin/firefly" ] || { echo "smoke: the program is still there" >&2; exit 1; }
[ -z "$(find "$HOME" -type f)" ] || { echo "smoke: files are left: $(find "$HOME" -type f)" >&2; exit 1; }
echo "$folder works"
