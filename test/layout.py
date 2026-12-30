#!/usr/bin/env python3
"""Check what the modules of src may import, and that the library's list
of modules is complete (`make layout`; seconds, no Agda).

  1. Every module is `UAT.*`, `Upstream.*` or `AgdaNN.*`, and none is
     `UAT.Link` or below it: those relate the networks to the compiler and
     live in agda-mlir.
  2. `UAT.*` imports only the standard library, agda-reals' `Data.Real.*`,
     `Upstream.*` and `UAT.*`; `Upstream.*` the same, but not `UAT.*`.
     Whatever starts like a standard library module is taken for one,
     unless agda-reals has it: Agda reports the names that do not exist.
  3. `AgdaNN.Everything` imports every other module.
  4. The modules of stats are `Stats.*`, but for `Goals` (6); they may also import qbs's
     `QBS.*` and each other.  Nothing in src may import either.
  5. `Stats.Everything`, `Stats.EverythingLikelihood` or
     `Stats.EverythingTraining` imports every other module of stats, except the guide, whose page is written on its own:
     no process may have to load the whole library.
  6. Only `Goals` (stats/Goals.agda) contains postulates, and nothing imports it.

Usage: test/layout.py   (exit 1 on failure)
"""

import pathlib
import re
import sys

# First components of the standard library's modules.  Data.Real is not
# one of its modules but agda-reals'.
STDLIB = {"Algebra", "Axiom", "Codata", "Data", "Effect", "Function",
          "Induction", "Level", "Reflection", "Relation", "Size", "Strict",
          "Tactic"}
# What the modules under each prefix may import from this repository.
OWN = {"UAT": {"UAT", "Upstream"}, "Upstream": {"Upstream"}}
EVERYTHING = "AgdaNN.Everything"
STATS_LISTS = ("Stats.Everything", "Stats.EverythingLikelihood", "Stats.EverythingTraining")
STATS_GUIDE = "Stats.Guide"
STATS_OWN = {"Stats", "UAT", "Upstream"}
# The one module with postulates (docs/STYLE.md, "Goals").
GOALS = "Goals"

IMPORT = re.compile(r"(?<![^\s;(){}])import\s+([^\s;(){}]+)")
SUFFIXES = (".agda", ".lagda.md")
# The code blocks of a literate Markdown module; the rest is prose.
BLOCK = re.compile(r"^[ \t]*```(?:agda)?[ \t]*\n(.*?)^[ \t]*```[ \t]*$|^[ \t]*```.*?^[ \t]*```[ \t]*$",
                   re.M | re.S)


def strip_comments(text):
    """The text without line comments and (nested) block comments."""
    out, depth, i = [], 0, 0
    while i < len(text):
        pair = text[i:i + 2]
        if pair == "{-":
            depth, i = depth + 1, i + 2
        elif depth and pair == "-}":
            depth, i = depth - 1, i + 2
            out.append(" ")
        elif depth:
            i += 1
        elif pair == "--" and (i == 0 or text[i - 1] in " \t\n;(){}"):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def modules(src):
    """Module name to file."""
    return {".".join(str(p.relative_to(src)).removesuffix(x).split("/")): p
            for x in SUFFIXES for p in sorted(src.rglob("*" + x))}


def code_of(path):
    """The code of a file, without comments and prose."""
    text = path.read_text()
    if path.name.endswith(".lagda.md"):
        text = "\n".join(m.group(1) or "" for m in BLOCK.finditer(text))
    return strip_comments(text)


def imports_of(path):
    """The modules that the code of a file imports."""
    return IMPORT.findall(code_of(path))


def postulates(path):
    return re.search(r"(?<![^\s;(){}])postulate(?![^\s;(){}])", code_of(path)) is not None


def under(name, prefix):
    return name == prefix or name.startswith(prefix + ".")


def verdict(mod, target, own, reals):
    """Why mod may not import target, or None."""
    allowed = OWN[mod.split(".")[0]]
    first = target.split(".")[0]
    if target in own:
        return None if first in allowed else "not allowed there"
    if under(target, "Data.Real"):
        return None if target in reals else "not in lib/agda-reals"
    if target in reals:
        return "of agda-reals, only Data.Real.* is allowed"
    if first not in STDLIB:
        return "not in this library, the standard library or Data.Real.*"
    return None


def stats_verdict(target, stats, own, reals):
    """Why a module of stats may not import target, or None."""
    first = target.split(".")[0]
    if first == "QBS":
        return None  # Agda reports the names that do not exist
    if target in stats:
        return None
    if target in own:
        return None if first in STATS_OWN else "not allowed there"
    return verdict("UAT", target, {}, reals)


def unlisted(lists, imports, where, alone=()):
    """What is missing from, or wrong in, a library's lists of modules."""
    listed = {t for e in lists for t in imports.get(e, [])}
    return ([f"{' or '.join(lists)} does not import {m}"
             for m in imports if m not in listed and m not in lists and m not in alone]
            + [f"{e} imports {t}, which is not in {where}"
               for e in lists for t in sorted(set(imports.get(e, [])) - set(imports))])


def check(root):
    own = modules(root / "src")
    reals = modules(root / "lib/agda-reals/src")
    if not reals:
        return ["lib/agda-reals is empty: git submodule update --init"]
    errors = []
    imports = {m: imports_of(p) for m, p in own.items()}
    for mod, targets in imports.items():
        first = mod.split(".")[0]
        if under(mod, "UAT.Link"):
            errors.append(f"{mod}: UAT.Link.* belongs in agda-mlir")
        elif first in OWN:
            for t in targets:
                why = verdict(mod, t, own, reals)
                if why:
                    errors.append(f"{mod} imports {t}: {why}")
        elif first != "AgdaNN":
            errors.append(f"{mod}: not under UAT, Upstream or AgdaNN")
    stats = modules(root / "stats") if (root / "stats").is_dir() else {}
    for mod, p in stats.items():
        if not under(mod, "Stats") and mod != GOALS:
            errors.append(f"{mod}: in stats, but not under Stats")
        for t in imports_of(p):
            why = stats_verdict(t, stats, own, reals)
            if why:
                errors.append(f"{mod} imports {t}: {why}")
    if stats:
        stats_imports = {m: imports_of(p) for m, p in stats.items()}
        errors += unlisted(STATS_LISTS, stats_imports, "stats", (STATS_GUIDE, GOALS))
        errors += [f"{m} imports {GOALS}: nothing may" for m, ts in stats_imports.items() if GOALS in ts]
    errors += [f"{m}: only {GOALS} may contain postulates"
               for m, p in {**own, **stats}.items() if m != GOALS and postulates(p)]
    return errors + unlisted((EVERYTHING,), imports, "src")


def main():
    root = pathlib.Path(__file__).resolve().parent.parent
    errors = check(root)
    for e in errors:
        print("FAIL:", e)
    if errors:
        sys.exit(1)
    print(f"ok: the imports of {len(modules(root / 'src'))} modules, "
          f"all of them in {EVERYTHING}, "
          f"and of {len(modules(root / 'stats'))} in stats, all but {GOALS} in "
          f"{' or '.join(STATS_LISTS)}")


if __name__ == "__main__":
    main()
