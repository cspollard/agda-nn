#!/usr/bin/env python3
"""scripts/live.py keeps one Agda process, starts it again when it should,
and never calls a module checked that is not.  Agda is a stand-in that
does what the word in the file says and logs each start and load."""

import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time

SCRIPT = pathlib.Path(__file__).resolve().parent.parent / "scripts" / "live.py"
AGDA = '''import json, pathlib, re, sys, time
top = pathlib.Path(__file__).resolve().parent
def log(x):
    with open(top / "log", "a") as f: f.write(x + " ")
def say(**info): print("JSON> " + json.dumps({"kind": "DisplayInfo", "info": info}), flush=True)
log("start"); loads = 0
for line in sys.stdin:
    if "Cmd_show_version" in line: say(kind="Version"); continue
    word = pathlib.Path(re.search('Cmd_load "([^"]*)"', line)[1]).read_text(); loads += 1; log(word)
    spot = {"id": 0, "range": [{"start": {"line": 7, "col": 3}}]}
    none = dict(warnings=[], errors=[], visibleGoals=[], invisibleGoals=[])
    if word == "GOOD": say(kind="AllGoalsWarnings", **none)
    if word == "WARN": say(kind="AllGoalsWarnings", **{**none, "warnings": [{"message": "careful"}]})
    if word == "HOLE": say(kind="AllGoalsWarnings", **{**none, "visibleGoals": [{"constraintObj": spot, "type": "Nat"}]})
    if word == "META": say(kind="AllGoalsWarnings", **{**none, "invisibleGoals": [{"constraintObj": {**spot, "name": "_1"}, "type": "Nat"}]})
    if word == "REJECT": say(kind="AllGoalsWarnings", **{**none, "errors": [{"message": "unsafe"}]})
    if word == "BAD": say(kind="Error", error={"message": "not in scope"}, warnings=[]); say(kind="AllGoalsWarnings", **none)
    if word == "SLOW": time.sleep(60)
    if word == "HEAP" or word == "FULL" and loads > 1: print("Heap exhausted", flush=True); sys.exit(251)
    if word == "FULL": say(kind="AllGoalsWarnings", **none)
'''


def main():
    with tempfile.TemporaryDirectory() as tmp:
        top = pathlib.Path(tmp).resolve()
        (top / "scripts").mkdir()
        shutil.copy(SCRIPT, top / "scripts")
        (top / "agda.py").write_text(AGDA)
        (top / "log").write_text("")
        module = top / "M.agda"

        def call(*args, **env):
            return subprocess.run([sys.executable, "-I", str(top / "scripts/live.py"), *args],
                                  capture_output=True, text=True, timeout=30,
                                  env={**os.environ, **env})

        def run(word, code, says, log, timeout="20", flags=(), **env):
            module.write_text(word)
            (top / "log").write_text("")
            done = call("--timeout", timeout, str(module), "--", sys.executable,
                        str(top / "agda.py"), *flags, **env)
            got = (top / "log").read_text().split()
            assert done.returncode == code and says in done.stdout and got == log.split(), \
                (word, code, says, log, got, done)
            assert (done.stdout.startswith("ok") or word == "WARN") == (code == 0), done

        try:
            run("GOOD", 0, "ok", "start GOOD")          # the first call starts Agda
            run("GOOD", 0, "ok", "GOOD")                # the next one uses it
            run("BAD", 1, "not in scope", "BAD")
            run("WARN", 0, "careful", "WARN")
            run("HOLE", 1, "M.agda:7,3", "HOLE")
            run("META", 1, "_1 : Nat", "META")
            run("REJECT", 1, "unsafe", "REJECT")
            run("NOTHING", 1, "no verdict", "NOTHING")  # silence is no success
            run("FULL", 0, "ok", "FULL start FULL")     # full of earlier modules
            run("HEAP", 251, "exhausted", "HEAP start HEAP")
            run("HEAP", 251, "exhausted", "start HEAP")  # the module itself
            run("SLOW", 124, "timed out", "start SLOW", timeout="1")
            run("GOOD", 0, "ok", "start GOOD")
            run("GOOD", 0, "ok", "start GOOD", flags=["--new"])  # another command
            call("--stop")
            run("GOOD", 0, "to be restarted", "start GOOD", LIVE_RESTART="1")
            run("GOOD", 0, "ok", "start GOOD")          # too large: started again
            call("--stop")
            run("GOOD", 0, "ok", "start GOOD", LIVE_IDLE="1")
            time.sleep(2)
            assert not (top / "build/live.sock").exists(), "the server did not end when idle"
            # two calls at once: one server, one Agda, two answers
            (top / "log").write_text("")
            two = [subprocess.Popen([sys.executable, "-I", str(top / "scripts/live.py"), str(module),
                                     "--", sys.executable, str(top / "agda.py")],
                                    stdout=subprocess.PIPE, text=True) for _ in range(2)]
            assert all(p.communicate(timeout=30)[0].startswith("ok") for p in two)
            assert (top / "log").read_text().split() == ["start", "GOOD", "GOOD"], (top / "log").read_text()
            missing = call(str(top / "No.agda"), "--", "agda")
            assert missing.returncode == 2 and "no such file" in missing.stderr
        finally:
            call("--stop")
    print("live_test: ok")


main()
