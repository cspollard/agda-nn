#!/usr/bin/env python3
"""Point the links of the guide's page, or the landing page's, at the
definitions (`make html`).

The guide links to `Some.Module.html#name`.  Agda writes the anchor `name`
for some definitions only (not for those of an inner module), and a
position in the file for every one, so this replaces such a name by the
position of its definition.  It fails if a linked page was not written
(a library's Everything must import the module) or does not define the name.

Usage: guide-links.py PAGE   (rewrites PAGE; the other pages are beside it)
"""
import html
import re
import sys
from pathlib import Path
from urllib.parse import unquote

HREF = re.compile(r'href="([^":#]*)(#[^"]*)?"')


def anchor(page, text, name):
    """The anchor of name in the text of page, or None."""
    escaped = html.escape(name, quote=False)
    if re.search(rf'id="{re.escape(escaped)}"', text):
        return name
    # A definition is the occurrence that links to itself.
    m = re.search(rf'<a id="(\d+)" href="{re.escape(page)}#\1"[^>]*>'
                  rf"{re.escape(escaped)}</a>", text)
    return m and m.group(1)


def resolve(path):
    """Rewrite the links of the page at path; the list of broken ones."""
    errors, texts = [], {}

    def link(m):
        page, frag = unquote(html.unescape(m.group(1))), m.group(2)
        if not page.endswith(".html"):
            return m.group(0)
        if not (path.parent / page).exists():
            errors.append(f"no page {page}")
            return m.group(0)
        if not frag:
            return m.group(0)
        name = unquote(html.unescape(frag[1:]))
        if page not in texts:
            texts[page] = (path.parent / page).read_text()
        found = anchor(page, texts[page], name)
        if found is None:
            errors.append(f"no definition {page}#{name}")
            return m.group(0)
        return f'href="{m.group(1)}#{html.escape(found)}"'

    path.write_text(HREF.sub(link, path.read_text()))
    return errors


def main():
    errors = resolve(Path(sys.argv[1]))
    for e in errors:
        print("FAIL:", e)
    if errors:
        sys.exit(1)


if __name__ == "__main__":
    main()
