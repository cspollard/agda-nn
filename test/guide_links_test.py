#!/usr/bin/env python3
"""scripts/guide-links.py resolves names and rejects broken links."""

import importlib.util
import pathlib
import sys
import tempfile

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location(
    "guide_links",
    pathlib.Path(__file__).resolve().parent.parent / "scripts/guide-links.py")
guide_links = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guide_links)

PAGE = ('<a id="top"></a><a id="7" href="A.B.html#7" class="Function">f</a>'
        '<a id="9" href="A.B.html#7" class="Function">g</a>')

# (link, the link afterwards or None, part of the message expected)
CASES = [
    ("A.B.html#top", "A.B.html#top", ""),
    ("A.B.html#f", "A.B.html#7", ""),
    ("A.B.html", "A.B.html", ""),
    ("https://example.org/x.html#y", "https://example.org/x.html#y", ""),
    ("A.B.html#g", None, "no definition A.B.html#g"),
    ("A.Gone.html", None, "no page A.Gone.html"),
]

failures = []
for link, after, expected in CASES:
    with tempfile.TemporaryDirectory() as d:
        root = pathlib.Path(d)
        (root / "A.B.html").write_text(PAGE)
        index = root / "index.html"
        index.write_text(f'<a href="{link}">x</a>')
        errors = guide_links.resolve(index)
        if expected and not any(expected in e for e in errors):
            failures.append(f"{link}: not reported: {errors}")
        if not expected and (errors or f'href="{after}"' not in index.read_text()):
            failures.append(f"{link}: {errors} {index.read_text()}")

for f in failures:
    print("FAIL:", f)
if failures:
    sys.exit(1)
print(f"ok: {len(CASES)} guide link checks")
