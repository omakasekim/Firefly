#!/usr/bin/env python3
"""The text of a release: its section of CHANGELOG.md.

  scripts/release-text.py            for the version in Cargo.toml
  scripts/release-text.py v1.2.3     the same, and an error if Cargo.toml has another version

Exit 1: the versions differ, or the changelog has no dated section with something in it.
"""

import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
# What begins a line of its own: a heading, an item of a list, a table, a quotation.
BEGINS = re.compile(r"\s*([-*+]\s|\d+[.)]\s|#{1,6}\s|\||>|```)")


def section(changelog, version):
    """What stands between `## version (date)` and the next heading of that level, wrapped lines joined."""
    out, inside, code = [], False, False
    for line in changelog.split("\n"):
        if line.startswith("## "):
            inside = re.fullmatch(rf"## {re.escape(version)} \(\d{{4}}-\d\d-\d\d\)", line) is not None
        elif inside:
            goes_on = out and out[-1].strip() and line.strip() and not (code or BEGINS.match(line))
            if goes_on and not out[-1].lstrip().startswith(("#", "```")):
                out[-1] += " " + line.strip()
            else:
                out.append(line.rstrip())
            code ^= line.lstrip().startswith("```")
    return "\n".join(out).strip()


def main(args):
    if len(args) > 1 or args[:1] in (["-h"], ["--help"]):
        print(__doc__.strip())
        return 0 if len(args) == 1 else 2
    version = re.search(r'^version = "([^"]+)"$', (REPO / "Cargo.toml").read_text(encoding="utf-8"), re.M)[1]
    if args and args[0].removeprefix("v") != version:
        sys.exit(f"Cargo.toml has version {version}, not {args[0].removeprefix('v')}")
    text = section((REPO / "CHANGELOG.md").read_text(encoding="utf-8"), version)
    if len(text) < 40:
        sys.exit(f'CHANGELOG.md has no section "## {version} (year-month-day)", or nothing is in it')
    print(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
