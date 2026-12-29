#!/usr/bin/env python3
"""Type-check one module in an Agda process that stays alive between calls.

Most of a check in stats/ is loading the interfaces of the imports.  A
process that stays alive has them, so a second check of a module that was
edited takes a fraction of the first.  This is for the edits in between:
`make check` and `make check-stats` have the last word, as they start one
process per module and keep the record of what passed.

The first call starts a server, which owns one `agda --interaction-json`
and checks one file at a time, whoever asks; other calls wait their turn.
Agda is started again, by the next call, when
  - it ran out of heap.  If it had loaded something before, the file is
    tried once more in a new process, as the heap may have been full of that
  - a check timed out
  - it uses over RESTART MiB after a check, as it never forgets a module
The server ends after IDLE seconds without a call, or by --stop.

Prints `ok`, or what is wrong.  Exit codes: 0 checked; 1 an error, a hole
or an unsolved meta; 124 timed out; 251 out of heap; 2 the script failed.

Usage: live.py [--timeout SECONDS] FILE -- AGDA [AGDA_ARGS...]
       live.py --stop
"""
import argparse
import fcntl
import json
import os
import select
import socket
import subprocess
import sys
import time
from pathlib import Path

TOP = Path(__file__).resolve().parent.parent
BUILD = TOP / "build"
# Relative to BUILD, as the path of a socket has at most about 100 characters.
SOCKET, LOCK, LOG = "live.sock", "live.lock", "live.log"
RESTART = int(os.environ.get("LIVE_RESTART", 1200))  # MiB
IDLE = int(os.environ.get("LIVE_IDLE", 1200))  # seconds


class Died(Exception):
    pass


class TimedOut(Exception):
    pass


class Agda:
    def __init__(self, command):
        self.command, self.loads, self.buffer = command, 0, b""
        self.process = subprocess.Popen(
            command + ["--interaction-json"], cwd=TOP, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def alive(self):
        return self.process.poll() is None

    def stop(self):
        self.process.kill()
        self.process.wait()

    def memory(self):
        out = subprocess.run(["ps", "-o", "rss=", "-p", str(self.process.pid)],
                             capture_output=True, text=True).stdout
        return int(out or 0) // 1024

    def line(self, deadline):
        while b"\n" not in self.buffer:
            left = deadline - time.time()
            if left <= 0 or not select.select([self.process.stdout], [], [], left)[0]:
                raise TimedOut
            data = os.read(self.process.stdout.fileno(), 1 << 16)
            if not data:
                raise Died(self.buffer.decode(errors="replace"))
            self.buffer += data
        line, self.buffer = self.buffer.split(b"\n", 1)
        return line.decode(errors="replace").removeprefix("JSON> ")

    def load(self, path, deadline):
        """The last verdict on path (an info of Agda's), and stray output."""
        name = json.dumps(path, ensure_ascii=False)
        # Agda answers in order, so its version marks the end of the load.
        for command in f"(Cmd_load {name} [])", "Cmd_show_version":
            try:
                self.process.stdin.write(f"IOTCM {name} None Direct {command}\n".encode())
                self.process.stdin.flush()
            except BrokenPipeError:
                pass  # reading reports it, with what Agda said
        self.loads += 1
        verdict, stray = None, []
        while True:
            try:
                line = self.line(deadline)
            except Died as e:
                raise Died("\n".join(stray + [str(e)])) from None
            try:
                message = json.loads(line)
            except ValueError:
                stray.append(line)
                continue
            info = message.get("info") or {}
            if message.get("kind") != "DisplayInfo":
                continue
            if info.get("kind") == "Version":
                return verdict, stray
            if info.get("kind") == "Error" or (
                    info.get("kind") == "AllGoalsWarnings"
                    and (verdict or {}).get("kind") != "Error"):
                verdict = info


def text(x):
    return x.get("message", json.dumps(x, ensure_ascii=False)) if isinstance(x, dict) else str(x)


def goal(g, path):
    of = g.get("constraintObj")
    spot = of.get("range") if isinstance(of, dict) else None
    where = f"{path}:{spot[0]['start']['line']},{spot[0]['start']['col']}" if spot else path
    name = of.get("name", f"?{of.get('id')}") if isinstance(of, dict) else of
    return f"{where}\n  {name} : {g.get('type', g.get('kind'))}"


def report(verdict, stray, path):
    if verdict is None:
        return 1, "no verdict from Agda\n" + "\n".join(stray)
    warnings = [text(w) for w in verdict.get("warnings") or []]
    if verdict["kind"] == "Error":
        return 1, "\n".join([text(verdict.get("error") or verdict)] + warnings)
    out = []
    # `errors` are the warnings that make Agda reject the module.
    for title, found in (("error", [text(e) for e in verdict.get("errors") or []]),
                         ("hole", [goal(g, path) for g in verdict.get("visibleGoals") or []]),
                         ("unsolved", [goal(g, path) for g in verdict.get("invisibleGoals") or []])):
        out += [f"{title}: {x}" for x in found]
    return (1 if out else 0), "\n".join(out + warnings + ([] if out else ["ok"]))


class Server:
    agda = None

    def drop(self):
        if self.agda:
            self.agda.stop()
        self.agda = None

    def check(self, command, path, timeout):
        start = time.time()
        while True:
            if self.agda and (self.agda.command != command or not self.agda.alive()):
                self.drop()
            self.agda = self.agda or Agda(command)
            try:
                verdict, stray = self.agda.load(path, start + timeout)
            except TimedOut:
                self.drop()
                return 124, f"timed out after {timeout:g} s"
            except Died as e:
                again, code = self.agda.loads > 1, self.agda.process.wait()
                self.drop()
                if again:
                    continue
                return (251 if code == 251 else 1), f"Agda ended with code {code}\n{e}"
            code, out = report(verdict, stray, path)
            used, loads = self.agda.memory(), self.agda.loads
            if used > RESTART:
                self.drop()
            return code, (f"{out}\n[{time.time() - start:.1f} s, load {loads} of this process, "
                          f"{used} MiB{', to be restarted' if used > RESTART else ''}]")

    def serve(self):
        lock = open(LOCK, "w")
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return  # another call started a server first
        Path(SOCKET).unlink(missing_ok=True)
        with socket.socket(socket.AF_UNIX) as s:
            s.bind(SOCKET)
            s.listen(16)
            s.settimeout(IDLE)
            try:
                while True:
                    connection, _ = s.accept()
                    with connection, connection.makefile("rw") as f:
                        connection.settimeout(10)
                        try:
                            ask = json.loads(f.readline())
                            if ask.get("stop"):
                                return
                            code, out = self.check(ask["agda"], ask["file"], ask["timeout"])
                            f.write(json.dumps([code, out]) + "\n")
                            f.flush()
                        except (OSError, ValueError) as e:
                            print(f"call dropped: {e}", flush=True)  # the caller left
            except TimeoutError:
                pass  # idle
            finally:
                Path(SOCKET).unlink(missing_ok=True)
                self.drop()


def connect():
    s = socket.socket(socket.AF_UNIX)
    try:
        s.connect(SOCKET)
        return s
    except (FileNotFoundError, ConnectionRefusedError):
        s.close()
        return None


def ask(question, start):
    s = connect()
    if s is None and not start:
        return None
    if s is None:
        with open(LOG, "w") as log:
            subprocess.Popen([sys.executable, "-I", str(Path(__file__).resolve()), "--serve"],
                             stdin=subprocess.DEVNULL, stdout=log, stderr=log,
                             start_new_session=True)
        until = time.time() + 10
        while (s := connect()) is None:
            if time.time() > until:
                sys.exit(f"live.py: the server did not start; see {BUILD / LOG}")
            time.sleep(0.05)
    with s, s.makefile("rw") as f:
        f.write(json.dumps(question) + "\n")
        f.flush()
        answer = f.readline()
    return json.loads(answer) if answer else None


def main():
    argv, agda = sys.argv[1:], []
    if "--" in argv:
        split = argv.index("--")
        argv, agda = argv[:split], argv[split + 1:]
    parser = argparse.ArgumentParser(usage=__doc__.split("Usage: ")[1])
    parser.add_argument("--timeout", type=float, default=100)
    parser.add_argument("--stop", action="store_true")
    parser.add_argument("--serve", action="store_true")
    parser.add_argument("file", nargs="?")
    args = parser.parse_args(argv)
    path = Path(args.file).resolve() if args.file else None
    BUILD.mkdir(exist_ok=True)
    os.chdir(BUILD)
    if args.serve:
        return Server().serve()
    if args.stop:
        return ask({"stop": True}, start=False)
    if path is None or not agda:
        parser.error("needs a FILE and, after --, the Agda command")
    if not path.is_file():
        parser.error(f"no such file: {path}")
    answer = ask({"agda": agda, "file": str(path), "timeout": args.timeout}, start=True)
    if answer is None:
        print("live.py: the server ended without an answer; run it again", file=sys.stderr)
        sys.exit(2)
    print(answer[1])
    sys.exit(answer[0])


main()
