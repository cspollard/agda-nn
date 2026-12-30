#!/usr/bin/env python3
"""List the postulates of a module: the parts of the goals that are open.

Usage: scripts/open-goals.py FILE
"""

import re
import sys


def open_goals(text):
    """The names declared in the postulate blocks, by indentation."""
    names, block = [], None
    for line in text.split("\n"):
        code = line.split("--")[0].rstrip()
        if not code.strip():
            continue
        indent = len(code) - len(code.lstrip())
        if code.strip() == "postulate":
            block, first = indent, None
        elif block is not None and indent <= block:
            block = None
        elif block is not None:
            first = indent if first is None else first
            m = re.match(r"\s*(\S+)\s+:\s", code + " ")
            if m and indent == first:
                names.append(m.group(1))
    return names


if __name__ == "__main__":
    found = open_goals(open(sys.argv[1]).read())
    print(f"open: {len(found)}" + "".join(f"\n  {n}" for n in found))
