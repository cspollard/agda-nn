#!/usr/bin/env python3
"""test/style.py must reject what it forbids, and accept the rest."""

import pathlib
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.dont_write_bytecode = True
from style import check  # noqa: E402

SAFE = "{-# OPTIONS --without-K --safe #-}\n"
# Words in comments, prose and names are not code.
OK = {
    "src/A.agda": SAFE + "-- with {!\n{- rewrite ? -}\nwith-x instance? : Set\n",
    "stats/Stats/G.lagda.md": "Prose with `?`.\n```agda\n" + SAFE + "x : Set\n```\n",
    "stats/Goals.agda": "postulate x : Set\n",
}
BAD = [
    ("f x with x", "`with`"),
    ("f x rewrite p = x", "`rewrite`"),
    ("instance\n  i : Set", "`instance`"),
    ("private postulate y : Set", "`postulate`"),
    ("x = {!!}", "`{!`"),
    ("x = ?", "`?`"),
    ("x = f (?)", "`?`"),
]


def errors(files):
    with tempfile.TemporaryDirectory() as d:
        for name, text in files.items():
            path = pathlib.Path(d) / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        return check(pathlib.Path(d))


assert errors(OK) == [], errors(OK)
for code, why in BAD:
    found = errors({"src/B.agda": SAFE + code + "\n"})
    assert found == [f"B: {why} in its code"], (code, found)
for header in ("", "{-# OPTIONS --without-K --allow-unsolved-metas #-}\n", "-- --safe\n"):
    found = errors({"src/B.agda": header})
    assert found == ["B: no --safe in its OPTIONS"], (header, found)
found = errors({"stats/Goals.agda": "x = {!!}\n"})
assert found == ["Goals: `{!` in its code"], found
print("ok: test/style.py rejects what it forbids")
