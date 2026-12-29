#!/usr/bin/env python3
"""scripts/check-each.py checks what changed and what imports it, skips the
rest, and reports failures.  Agda is a stand-in that logs what it is given."""

import pathlib
import shutil
import subprocess
import sys
import tempfile

SCRIPT = pathlib.Path(__file__).resolve().parent.parent / "scripts" / "check-each.py"
AGDA = '''import pathlib, sys
if "--version" in sys.argv:
    print("Agda 0"); sys.exit()
top = pathlib.Path(__file__).resolve().parent
src = pathlib.Path(sys.argv[-1])
if "BAD" in src.read_text():
    sys.exit(1)
project = top / "stats" if src.is_relative_to(top / "stats") else top
out = project / "_build/0/agda" / src.relative_to(project).with_suffix(".agdai")
if out.exists():
    sys.exit("would load an interface instead of checking")
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text("")
with open(top / "log", "a") as log:
    log.write(src.stem + " ")
'''
FILES = {"src/A.agda": "", "src/B.agda": "import A\n", "src/C.agda": "",
         "stats/S.agda": "import B\n", "stats/T.agda": "import C\n",
         "nn.agda-lib": "", "stats/stats.agda-lib": ""}


def main():
    with tempfile.TemporaryDirectory() as tmp:
        top = pathlib.Path(tmp).resolve() / "one"
        for name, text in FILES.items():
            (top / name).parent.mkdir(parents=True, exist_ok=True)
            (top / name).write_text(text)
        (top / "scripts").mkdir()
        shutil.copy(SCRIPT, top / "scripts")
        (top / "agda.py").write_text(AGDA)

        def run(expected, code=0, flags=(), top=top):
            (top / "log").write_text("")
            done = subprocess.run(
                [sys.executable, "-I", str(top / "scripts/check-each.py"),
                 str(top / "stats/S.agda"), str(top / "stats/T.agda"), "--",
                 sys.executable, str(top / "agda.py"), *flags],
                capture_output=True, text=True)
            got = (top / "log").read_text().split()
            assert (got, done.returncode) == (expected.split(), code), \
                (expected, code, got, done)

        run("A B S C T")            # cold
        run("")                     # nothing changed, roots included
        copy = top.with_name("two")
        shutil.copytree(top, copy)
        run("", top=copy)           # nor in a copy
        (top / "src/A.agda").write_text("-- new\n")
        run("A B S")                # a change, and what imports it
        (top / "stats/T.agda").write_text("import C\n-- new\n")
        run("T")                    # a changed root
        (top / "stats/_build/0/agda/S.agdai").unlink()
        run("S")                    # a missing interface
        (top / "src/C.agda").write_text("BAD")
        run("", 1)                  # a failure is reported
        run("", 1)                  # and not recorded as checked
        assert not list(top.rglob("*.old"))
        (top / "src/C.agda").write_text("")
        run("")                     # back to what did check
        (top / "stats/stats.agda-lib").write_text("flags: --safe")
        run("S T")                  # a library file of stats/ alone
        run("A B S C T", flags=["--new"])
    print("check_each_test: ok")


main()
