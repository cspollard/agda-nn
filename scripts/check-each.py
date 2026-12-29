#!/usr/bin/env python3
"""Type-check ROOTS and every module of src/, lib/agda-reals/src/, stats/
and lib/qbs they import, one Agda process per module, in dependency order (after
agda-reals' script of the same name).

A single process keeps memory from every module it has checked, and a
cold check of the whole tree can go over the 2 GB cap even though each
module stays under it.  With one process per module, a process only
loads the interfaces of its dependencies.

A module is skipped if it has an interface and its key is the one
recorded when it last checked (in its project's _build/check-each.json,
so removing a _build forgets its record with its interfaces).  The key
hashes its source, the keys of its imports, the projects' .agda-lib
files and the Agda command (without the path of the checkout) and version.
File times play no part, so _build directories restored into a fresh checkout
(CI) or copied with it still count.  The
roots are skipped like the rest.  Any other is checked from its source, even
if Agda has an interface for it from elsewhere (scripts/live.py).  To check a module again, remove its
interface; to check everything again, remove the _build directories.

Each module checked is printed with its time, and those that took over a
minute are listed at the end (a warning: a busy machine is slower).

The modules of stats/ and lib/qbs are checked from inside stats/, where
Agda finds the library that sees qbs.  The modules of src/ and agda-reals have the same key
either way, so `make check` and `make check-stats` share them.

Usage: check-each.py ROOT... -- AGDA [AGDA_ARGS...]
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

TOP = Path(__file__).resolve().parent.parent
STATS = TOP / "stats"
# Each project (a directory with an .agda-lib file) and where its sources
# are.  The first two are this library and agda-reals, which do not see qbs.
SOURCES = {TOP: TOP / "src",
           TOP / "lib" / "agda-reals": TOP / "lib" / "agda-reals" / "src",
           STATS: STATS,
           TOP / "lib" / "qbs": TOP / "lib" / "qbs" / "src",
           TOP / "lib" / "qbs" / "reals": TOP / "lib" / "qbs" / "reals"}
PROJECTS = list(SOURCES)
BASE = PROJECTS[:2]
IMPORT = re.compile(r"^\s*(?:open\s+)?import\s+([^\s;()]+)", re.M)
LIMIT = 60  # seconds; see docs/STYLE.md
SUFFIXES = (".agda", ".lagda.md")
# The code blocks of a literate Markdown module; the rest is prose.
BLOCK = re.compile(r"^[ \t]*```(?:agda)?[ \t]*\n(.*?)^[ \t]*```[ \t]*$|^[ \t]*```.*?^[ \t]*```[ \t]*$",
                   re.M | re.S)


def source_of(mod):
    stem = "/".join(mod.split("."))
    return next((d / (stem + x) for d in SOURCES.values() for x in SUFFIXES
                 if (d / (stem + x)).exists()), None)


def code_of(src):
    text = src.read_text()
    if src.name.endswith(".lagda.md"):
        return "\n".join(m.group(1) or "" for m in BLOCK.finditer(text))
    return text


def project_of(src):
    return next(p for p in PROJECTS if src.is_relative_to(SOURCES[p]))


def interfaces(src):
    project = project_of(src)
    # Agda names the interface of M.lagda.md M.agdai.
    name = str(src.relative_to(project))
    suffix = next(x for x in SUFFIXES if name.endswith(x))
    rel = name.removesuffix(suffix) + ".agdai"
    return list(project.glob(f"_build/*/agda/{rel}"))


def digest(*parts):
    return hashlib.sha256(b"\0".join(parts)).hexdigest()


order, deps = [], {}


def visit(src):
    if src in deps:
        return
    text = re.sub(r"--.*", "", code_of(src))
    deps[src] = [q for q in map(source_of, IMPORT.findall(text)) if q]
    for q in deps[src]:
        visit(q)
    order.append(src)


def keys(agda):
    """The key of each module of order, which lists imports first."""
    version = subprocess.run([agda[0], "--version"], capture_output=True,
                             check=True).stdout

    def common(projects):
        libs = [f.read_bytes() for p in projects
                for f in sorted(p.glob("*.agda-lib"))]
        # Without this checkout's own path, so that a copy keeps its records.
        command = " ".join(agda).replace(str(TOP), "")
        return digest(version, command.encode(), *libs).encode()

    base, everything = common(BASE), common(PROJECTS)
    key = {}
    for src in order:
        # An import cycle leaves a key missing; Agda reports the cycle.
        key[src] = digest(base if project_of(src) in BASE else everything,
                          src.read_bytes(),
                          *(key.get(q, "").encode() for q in deps[src]))
    return key


def record_file(project):
    return project / "_build" / "check-each.json"


def load(project):
    path = record_file(project)
    return json.loads(path.read_text()) if path.exists() else {}


def save(project, record):
    path = record_file(project)
    path.parent.mkdir(exist_ok=True)
    tmp = path.with_name(f"{path.name}.{os.getpid()}")
    tmp.write_text(json.dumps(record, indent=0, sort_keys=True) + "\n")
    tmp.replace(path)


def main():
    split = sys.argv.index("--")
    roots = [Path(r).resolve() for r in sys.argv[1:split]]
    agda = sys.argv[split + 1:]
    for root in roots:
        visit(root)
    key = keys(agda)
    records = {p: load(p) for p in PROJECTS}
    checked, slow = 0, []
    for src in order:
        rel = src.relative_to(TOP)
        project = project_of(src)
        name = str(src.relative_to(project))
        if records[project].get(name) == key[src] and interfaces(src):
            continue
        # Another process may have checked this source (scripts/live.py does).
        # Agda would load that interface, and the time and the heap measured
        # here would not be those of a check.  Put back after a failure, for
        # the source that it belongs to.
        aside = [(f, f.with_name(f.name + ".old")) for f in interfaces(src)]
        for f, old in aside:
            f.replace(old)
        start = time.time()
        code = subprocess.run(agda + [str(src)], capture_output=True, text=True,
                              cwd=TOP if project in BASE else STATS)
        for f, old in aside:
            old.unlink() if code.returncode == 0 else old.replace(f)
        if code.returncode != 0:
            sys.stdout.write(code.stdout + code.stderr)
            print(f"FAILED: {rel}")
            sys.exit(code.returncode)
        seconds = time.time() - start
        print(f"{seconds:6.1f}s  {rel}", flush=True)
        checked += 1
        if seconds > LIMIT:
            slow.append(f"{seconds:6.1f}s  {rel}")
        records[project][name] = key[src]
        save(project, records[project])
    print(f"{checked} checked, {len(order) - checked} unchanged and skipped")
    if slow:
        print(f"WARNING: over {LIMIT} s:", *slow, sep="\n")


main()
