#!/usr/bin/env python3
"""test/docs_check.py rejects each kind of error it is there to find."""

import pathlib
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.dont_write_bytecode = True
from docs_check import check  # noqa: E402

GOOD = """# Title

## A heading: with `code`

[self](#a-heading-with-code) [file](other.md#other) `A.B` `B.C`
`A.B.Thing` `A.D` `Net.Tree` `src/A/B.agda` `make one` `make t*` [web](https://example.org/x)
`[not](a-link)`

```
make one VAR=1   # make nothing
[not](a-link)
```
"""

# (text appended to README.md, part of the message expected)
BAD = [
    ("[x](missing.md)", "broken link missing.md"),
    ("[x](#no-such)", "no heading for #no-such"),
    ("[x](other.md#no-such)", "no heading for other.md#no-such"),
    ("[a link\nover two lines](gone.md)", "broken link gone.md"),
    ("`A.Gone`", "no such module `A.Gone`"),
    ("`A.B.Gone`", "no such module `A.B.Gone`"),
    ("`src/A/Gone.agda`", "no such path"),
    ("`make gone`", "no such make target 'gone'"),
    ("```\nmake one gone\n```", "no such make target 'gone'"),
    ("`make z*`", "no such make target 'z*'"),
    # An html page is a file like any other, outside a literate module.
    ("[x](A.B.html)", "broken link A.B.html"),
]

# (text of guide.lagda.md, part of the message expected; "" for none)
LITERATE = [
    ("[x](A.B.html) [y](L.M.html#z) `A.B`\n", ""),
    ("[x](A.Gone.html)", "no module for A.Gone.html"),
    ("[x](B.html#Thing)", "no module for B.html#Thing"),
    ("[x](gone.md)", "broken link gone.md"),
]


def run(extra, makefile=".PHONY: one two\none:\ntwo:\n", literate=""):
    with tempfile.TemporaryDirectory() as d:
        root = pathlib.Path(d)
        (root / "src/A").mkdir(parents=True)
        (root / "src/A/B.agda").write_text("record Thing : Set\n-- Gone\n")
        (root / "src/A/D").mkdir()
        (root / "src/A/D/E.agda").write_text(
            "module Net where\n  module Tree where\n")
        (root / "src/B").mkdir()
        (root / "src/B/C.agda").write_text("")
        (root / "src/L").mkdir()
        (root / "src/L/M.lagda.md").write_text("```agda\n```\n")
        (root / "Makefile").write_text(makefile)
        (root / "other.md").write_text("# Other\n")
        (root / "README.md").write_text(GOOD + "`make two`\n" + extra + "\n")
        (root / "guide.lagda.md").write_text(literate)
        return check(root, ["README.md", "other.md", "guide.lagda.md"],
                     ["README.md"])


failures = []
if run(""):
    failures.append(f"the good tree is rejected: {run('')}")
for extra, expected in BAD:
    if not any(expected in e for e in run(extra)):
        failures.append(f"{extra!r} was not reported as {expected!r}")
unlisted = run("", ".PHONY: one two three\none:\ntwo:\nthree:\n")
if not any("'three' is not listed" in e for e in unlisted):
    failures.append("an unlisted .PHONY target was not reported")

for text, expected in LITERATE:
    errors = run("", literate=text)
    if (errors if not expected else not any(expected in e for e in errors)):
        failures.append(f"literate {text!r}: {errors}, wanted {expected!r}")

for f in failures:
    print("FAIL:", f)
if failures:
    sys.exit(1)
print(f"ok: {len(BAD) + len(LITERATE) + 2} document checks")
