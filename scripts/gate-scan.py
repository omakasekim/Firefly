#!/usr/bin/env python3
"""Checks of scripts/gate.sh. None changes anything.

  scripts/gate-scan.py stubs [TAG]     unfinished code in what was added since TAG (default: the last tag,
                                       or everything if there is none), and tests that were
                                       there and are switched off now (#[ignore])
  scripts/gate-scan.py names [PATH...] this computer's names in the sources, or in PATH: files and folders,
                                       archives (.tar.gz, .zip, .gz) included. Among the sources also files
                                       that git ignores: they would be missing from the release
  scripts/gate-scan.py docs            links to files and headings in the documents, and commands and options of
                                       `firefly` in them that do not exist
  scripts/gate-scan.py tests LOG CODE  the output of `cargo test -- --show-output` and its exit code: what
                                       failed, ended without a report, or skipped itself; the last line sums up,
                                       and names the other tools that a comparison could not ask

Exit 0: nothing found. 1: found, one line each. 2: the check could not be made.

Names are the home folder, the user, the computer, and the temporary folder. A name is printed as
<home>, <user> or <computer>, so a log of this check does not spread it.
"""

import gzip
import io
import os
import re
import socket
import subprocess
import sys
import tarfile
import zipfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SELF = "scripts/gate-scan.py"

ALLOWED = {"REPLACE_UUID", "REPLACE_SERVER_IP", "REPLACE_PUBLIC_KEY", "REPLACE_SHORT_ID"}
STUBS = [
    (re.compile(r"\b(TODO|FIXME|XXX|TBD)\b"), "unfinished"),
    (re.compile(r"\b(todo|unimplemented)!"), "unfinished"),
    (re.compile(r"\.\.\.\s*(existing|rest of|remaining|other|same as|unchanged)\b.*(\.\.\.|\*/|$)", re.I), "cut short"),
    (re.compile(r"(//|#|/\*|<!--)\s*(\.\.\.|…)\s*(\*/|-->)?\s*$"), "cut short"),
    (re.compile(r"\b(rest of (the )?(code|file|function)|code (stays|remains) the same|implement (this )?later|not implemented yet)\b", re.I), "cut short"),
    (re.compile(r"\b(CHANGE_?ME|YOUR[_-](API|TOKEN|KEY|SERVER|HOST|DOMAIN|UUID|IP)\w*|INSERT_\w+_HERE)\b"), "a placeholder"),
    (re.compile(r"\blorem ipsum\b", re.I), "a placeholder"),
]
REPLACE = re.compile(r"\bREPLACE_[A-Z][A-Z0-9_]*\b")
# A line of its own.
PYTHON_STUBS = re.compile(r"^\s*(pass|\.\.\.|raise NotImplementedError.*)\s*(#.*)?$")
IGNORE = re.compile(r"\s*#\[ignore\b")
FUNCTION = re.compile(r"\s*(?:pub(?:\(\w+\))? )?(?:async )?(?:unsafe )?fn (\w+)")


def stop(why):
    print(why)
    sys.exit(2)


def git(*args):
    r = subprocess.run(
        ["git", *args], cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"},
    )
    if r.returncode != 0:
        stop(f"git {' '.join(args)}: {r.stderr.decode(errors='replace').strip()}")
    return r.stdout


def untracked():
    names = git("ls-files", "-z", "--others", "--exclude-standard").split(b"\0")
    return [os.fsdecode(n) for n in names if n]


def added(tag):
    """(file, line number, line) for every line that is new since `tag`, committed or not."""
    # One call for each file: no name has to be read out of the diff.
    changed = git("diff", "--no-ext-diff", "--no-renames", "--name-only", "-z", "--diff-filter=d", tag).split(b"\0")
    for raw in changed:
        name = os.fsdecode(raw)
        if not name or name == SELF:  # it quotes the rules
            continue
        text = git("diff", "--no-ext-diff", "--no-renames", "--no-color", "-U0", tag, "--", f":(top,literal){name}")
        line, body = 0, False
        for l in text.decode(errors="replace").split("\n"):
            if m := re.match(r"^@@ -\S+ \+(\d+)", l):
                line, body = int(m[1]), True
            elif body and l.startswith("+"):
                yield name, line, l[1:]
                line += 1
    for name in untracked():
        path = REPO / name
        if name == SELF or path.is_symlink() or not path.is_file():
            continue
        data = path.read_bytes()
        if b"\0" not in data[:8000]:
            for i, l in enumerate(data.decode(errors="replace").split("\n"), 1):
                yield name, i, l


def test_below(name, at):
    """The line and the name of the first function below line `at`."""
    lines = (REPO / name).read_text(errors="replace").split("\n")
    return next(((i, m[1]) for i, l in enumerate(lines[at:], at + 1) if (m := FUNCTION.match(l))), None)


def stubs(tag):
    if not tag:
        tags = git("tag", "--merged", "HEAD", "--sort=-creatordate").decode().split()
        # The empty tree: before the first release everything is new.
        tag = tags[0] if tags else "4b825dc642cb6eb9a060e54bf8d69288fbee4904"
    found = lines = 0
    new, off = {}, []
    for name, at, l in added(tag):
        lines += 1
        new.setdefault(name, set()).add(at)
        if name.endswith(".rs") and IGNORE.match(l):
            off.append((name, at))
        why = next((why for pattern, why in STUBS if pattern.search(l)), None)
        if why is None and name.endswith(".py") and PYTHON_STUBS.match(l):
            why = "an empty body"
        if why is None and any(p not in ALLOWED for p in REPLACE.findall(l)):
            why = "a placeholder that is not one of the four"
        if why:
            found += 1
            print(f"{name}:{at}: {why}: {l.strip()[:160]}")
    for name, at in off:
        # A new test may be ignored from the start, as a measurement is.
        test = test_below(name, at)
        if test and test[0] not in new[name]:
            found += 1
            print(f"{name}:{at}: switches off a test that was there: {test[1]}")
    if not found:
        print(f"{lines} new lines since {tag}, no stubs, no forbidden placeholders, no test switched off")
    return 1 if found else 0


def names():
    """[(what to say, pattern)] for this computer."""
    found = {}

    def add(kind, name, whole):
        # A short or everyday name would be found in ordinary words. GitHub's computers have the user "runner".
        if name and len(name) >= 4 and name.lower() not in {"user", "root", "admin", "localhost", "demo", "runner"}:
            pattern = re.escape(name.encode())
            if whole:
                pattern = rb"(?<![A-Za-z0-9])" + pattern + rb"(?![A-Za-z0-9])"
            found[pattern] = kind

    home = os.path.expanduser("~")
    add("<home>", home, False)
    add("<home>", os.path.realpath(home), False)
    add("<user>", os.path.basename(home), True)
    host = socket.gethostname()
    add("<computer>", host, True)
    add("<computer>", host.split(".")[0], True)
    if sys.platform == "darwin":
        for key in ("ComputerName", "LocalHostName"):
            r = subprocess.run(["/usr/sbin/scutil", "--get", key], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            add("<computer>", r.stdout.decode(errors="replace").strip(), True)
        found[rb"/var/folders/[a-z0-9_+]{2}/[a-z0-9_+]{20,}"] = "<temporary folder>"
    return [(kind, re.compile(p, re.I)) for p, kind in found.items()]


def parts(name, data, depth=0):
    """The file itself and what is packed in it."""
    yield name, data
    if depth > 3:
        return
    if data[:2] == b"\x1f\x8b":
        inner = gzip.decompress(data)
        if name.endswith((".tar.gz", ".tgz")):
            with tarfile.open(fileobj=io.BytesIO(inner)) as t:
                for m in t:
                    # Who packed it is in every header.
                    yield f"{name}!{m.name} (owner)", f"{m.uname} {m.gname} {m.linkname}".encode()
                    if m.isfile():
                        yield from parts(f"{name}!{m.name}", t.extractfile(m).read(), depth + 1)
        else:
            yield from parts(f"{name}!", inner, depth + 1)
    elif data[:4] == b"PK\x03\x04":
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            for i in z.infolist():
                yield from parts(f"{name}!{i.filename}", z.read(i), depth + 1)


# What builds and runs leave among the sources. Git ignores it, and that is right.
OUTPUTS = ("target", ".scratch", "dist")
LEFTOVER = re.compile(r"(^|/)(\.DS_Store$|__pycache__/)|\.profraw$")


def ignored(tracked):
    """All other files that git ignores, in the folders with sources. What needs one works here only."""
    folders = sorted({n.split("/")[0] for n in tracked if "/" in n})
    listed = git("ls-files", "-z", "--others", "--ignored", "--exclude-standard", "--",
                 *folders, *(f":(exclude){o}" for o in OUTPUTS)).split(b"\0")
    return [n for n in map(os.fsdecode, listed) if n and not LEFTOVER.search(n)]


def scan_names(paths):
    patterns = names()
    if not any(kind == "<home>" for kind, _ in patterns):
        stop("the home folder is not known")
    if paths:
        files = []
        for p in map(Path, paths):
            if not p.exists():
                stop(f"{p}: not there")
            files += [p] if p.is_file() else sorted(f for f in p.rglob("*") if f.is_file() or f.is_symlink())
        if not files:
            stop(f"no files in {' '.join(paths)}")
    else:
        tracked = [os.fsdecode(n) for n in git("ls-files", "-z").split(b"\0") if n]
        files = [REPO / n for n in tracked + untracked()]
    found = seen = 0
    for name in [] if paths else ignored(tracked):
        found += 1
        print(f"{name}: git ignores it, so it would be missing from the release")
    for f in files:
        name = str(f.relative_to(REPO)) if f.is_relative_to(REPO) else str(f)
        if f.is_symlink():
            data = os.fsencode(os.readlink(f))
        elif f.is_file():
            data = f.read_bytes()
        else:
            continue  # deleted, not committed yet
        seen += 1
        for part, body in parts(name, data):
            for kind, pattern in patterns:
                if m := pattern.search(body):
                    found += 1
                    line = "" if b"\0" in body[:8000] else f":{body.count(b'\n', 0, m.start()) + 1}"
                    print(f"{part}{line}: {kind}")
    if not found:
        print(f"{seen} files, no home path, user or computer name")
    return 1 if found else 0


# What cargo and the test programs print. Each is a line of its own, but a program that a test has
# started can have written the beginning of a line right before it.
PROGRAM = re.compile(r"     Running (?:unittests )?(\S+) \((\S+)\)$|   Doc-tests (\S+)$")
RESULT = re.compile(r"test result: (?:ok|FAILED)\. (\d+) (?:passed; (\d+) failed; (\d+) ignored; )")
FAILED = re.compile(r"\b(?:test|case) (.+) \.\.\. (FAILED|UNEXPECTED PASS)")
CRASHED = re.compile(r"  process didn't exit successfully: .*(\(.*\))$")
OUTPUT_OF = re.compile(r"---- (.+) stdout ----$")
OUTPUT_ENDS = re.compile(r"^(successes|failures):$")
SKIPPED = re.compile(r"^\s*(\w+: )?(SKIP|SKIPPED|skipping)\b|; skipping$")
# A test that asks programs which not every computer has names those that are missing here.
MISSING = re.compile(r"^\s*not checked: (.*)$")


def anchor(heading):
    """What GitHub makes of a heading."""
    text = re.sub(r"[`*]|\[([^]]*)\]\([^)]*\)", lambda m: m[1] or "", heading).strip().lower()
    return re.sub(r"[^\w\- ]", "", text).replace(" ", "-")


def docs():
    files = [REPO / os.fsdecode(n) for n in git("ls-files", "-z", "--cached", "--others", "--exclude-standard", "*.md").split(b"\0") if n]
    # The options and commands, as the sources of the command line name them.
    source = (REPO / "crates/firefly/src/main.rs").read_text()
    options = {"--help", "--version"}
    for m in re.finditer(r"#\[arg\(([^\n]*)\)\]\s*(?:#\[[^\n]*\]\s*)*(?:pub )?(\w+):", source):
        if name := re.search(r'\blong(?: = "([^"]+)")?', m[1]):
            options.add("--" + (name[1] or m[2].replace("_", "-")))
    body = source[source.index("enum Command {"):]
    body = body[:body.index("\n}\n")]
    commands = {m[1].lower() for m in re.finditer(r"^    (\w+)(?:\(| \{|,)", body, re.M)}
    found = links = calls = 0
    for f in files:
        name, prose, code = f.relative_to(REPO), [], []
        inside = False
        for at, l in enumerate(f.read_text(encoding="utf-8").split("\n"), 1):
            if l.lstrip().startswith(("```", "~~~")):
                inside = not inside
            elif inside:
                code.append((at, l))
            else:
                prose.append((at, l))
                code += [(at, m[1]) for m in re.finditer(r"`([^`]+)`", l)]
        for at, l in prose:
            for target in re.findall(r"\]\(([^)\s]+)\)|<img[^>]* src=\"([^\"]+)\"", l):
                target = target[0] or target[1]
                if re.match(r"(https?|mailto):", target):
                    continue
                links += 1
                path, _, heading = target.partition("#")
                to = (f.parent / path).resolve() if path else f
                if not to.exists():
                    found += 1
                    print(f"{name}:{at}: a link to {target}, which is not there")
                elif heading and to.suffix == ".md":
                    text = to.read_text(encoding="utf-8")
                    if heading not in {anchor(h) for h in re.findall(r"^#+ (.*)$", text, re.M)}:
                        found += 1
                        print(f"{name}:{at}: a link to {target}, and there is no such heading")
        for at, l in code:
            if not (m := re.match(r"\s*(?:\$ )?firefly (.*)", l)):
                continue
            calls += 1
            words = m[1].split("#")[0].split(" -- ")[0]
            first = words.split()[0] if words.split() else ""
            if re.fullmatch(r"[a-z]+", first) and first not in commands:
                found += 1
                print(f"{name}:{at}: there is no command `firefly {first}`")
            for o in re.findall(r"(?<![\w'-])--[a-z][a-z-]*", re.sub(r"'[^']*'", "", words)):
                if o not in options:
                    found += 1
                    print(f"{name}:{at}: there is no option {o}")
    if not found:
        print(f"{len(files)} documents, {links} links and {calls} commands are right")
    return 1 if found else 0


def program(m):
    """`firefly tests/cli/main.rs`, from the line in which cargo says what it starts."""
    if m[3]:
        return f"{m[3]} doc-tests"
    path = m[2].split("/")
    package = path[path.index("build") + 1] if "build" in path[:-1] else path[-1].rsplit("-", 1)[0]
    return f"{package} {m[1]}"


def tests(log, code):
    text = Path(log).read_text(errors="replace").split("\n")
    programs, head = [], []
    for l in text:
        if m := PROGRAM.search(l):
            programs.append((program(m), []))
        else:
            (programs[-1][1] if programs else head).append(l)
    passed = ignored = 0
    wrong, skipped, missing = [], [], {}
    for name, lines in programs:
        named, result, test = 0, None, None
        for l in lines:
            if m := RESULT.search(l):
                result = m  # the program's own comes last, after everything its tests have printed
            elif m := OUTPUT_OF.search(l):
                test = m[1]
            elif OUTPUT_ENDS.match(l):
                test = None
            elif test is None:
                if m := FAILED.search(l):
                    wrong.append(f"{m[1]} {m[2]} in {name}")
                    named += 1
            elif SKIPPED.search(l):
                skipped.append(f"{test} skipped itself: {l.strip()[:160]}")
            elif m := MISSING.search(l):
                missing[m[1][:80]] = None
        if result is None:
            why = next((" " + m[1] for l in lines if (m := CRASHED.search(l))), "")
            wrong.append(f"{name} ended without a report{why}")
            continue
        passed += int(result[1])
        ignored += int(result[3] or 0)
        if int(result[2] or 0) > named:
            wrong.append(f"{result[2]} tests FAILED in {name}, {named} of them with a name")
    wrong += skipped
    if not wrong and code != "0":
        why = next((l for l in head + text if re.match(r"^error(\[|:)", l)), None)
        wrong.append(why or f"cargo test ended with {code}, for no reason that its output names")
    if not wrong and not passed:
        wrong.append(f"no test ran, in {len(programs)} programs")
    for l in wrong:
        print(l)
    if wrong:
        more = f" (and {len(wrong) - 1} more)" if wrong[1:] else ""
        print(f"{wrong[0]}{more}; {passed} tests passed")
        return 1
    less = f"; not checked: {', '.join(missing)}" if missing else ""
    print(f"{passed} passed, 0 failed, {ignored} ignored, in {len(programs)} programs{less}")
    return 0


def main(args):
    sys.stdout.reconfigure(errors="backslashreplace")
    if args[:1] == ["stubs"] and len(args) <= 2:
        return stubs(args[1] if len(args) == 2 else None)
    if args[:1] == ["names"]:
        return scan_names(args[1:])
    if args == ["docs"]:
        return docs()
    if args[:1] == ["tests"] and len(args) == 3:
        return tests(args[1], args[2])
    print(__doc__.strip())
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
