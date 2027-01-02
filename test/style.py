#!/usr/bin/env python3
"""Check the rules of the code that a search can check (`make style`;
seconds, no Agda), in every module of src/ and stats/.

  1. No `with`, `rewrite`, `instance` or `postulate`, and no holes (`{!` or
     `?`), in code; comments and prose may say what they like.
  2. Every module has `--safe` among its OPTIONS, so that Agda refuses
     postulates and `--allow-unsolved-metas`.

`Goals` (stats/Goals.agda) may postulate and is not `--safe`.

Usage: test/style.py   (exit 1 on failure)
"""

import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.dont_write_bytecode = True
from layout import GOALS, code_of, modules  # noqa: E402

WORDS = ("with", "rewrite", "instance", "postulate", "?")
# A word of Agda: nothing but space, a bracket or `;` on either side.
WORD = re.compile(r"(?<![^\s;(){}])(%s)(?![^\s;(){}])" % "|".join(map(re.escape, WORDS)))
SAFE = re.compile(r"\{-#\s*OPTIONS\s(?:(?!#-\}).)*?(?<!\S)--safe(?!\S)", re.S)


def check(root):
    errors = []
    for top in ("src", "stats"):
        for mod, path in modules(root / top).items():
            code = code_of(path)
            found = set(WORD.findall(code)) | ({"{!"} if "{!" in code else set())
            if mod == GOALS:
                found -= {"postulate"}
            elif not SAFE.search(path.read_text()):
                errors.append(f"{mod}: no --safe in its OPTIONS")
            errors += [f"{mod}: `{w}` in its code" for w in sorted(found)]
    return errors


def main():
    errors = check(pathlib.Path(__file__).resolve().parent.parent)
    for e in errors:
        print("FAIL:", e)
    if errors:
        sys.exit(1)
    print("ok: no with, rewrite, instance, postulate or holes, and all --safe")


if __name__ == "__main__":
    main()
