#!/usr/bin/env python3
"""test/layout.py rejects each kind of error it is there to find."""

import pathlib
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.dont_write_bytecode = True
from layout import check  # noqa: E402

GOOD = {
    "src/UAT/A.agda": "{-# OPTIONS --without-K --safe #-}\n"
                      "-- import NN.MLP\n{- {- x -} import NN.MLP -}\n"
                      "open import Data.Nat.Base using (ℕ)\n"
                      "open import Data.Real.Abstract.X F using (x)\n"
                      "module M where\n  open import Upstream.B F\n",
    "src/Upstream/B.agda": "import Level\nimport Data.Real.Abstract.X as X\n",
    "src/AgdaNN/Everything.agda": "import UAT.A\nimport Upstream.B\n",
    "stats/Stats/S.agda": "import QBS.Core\nimport UAT.A\n"
                          "import Data.Real.Abstract.X\nimport Stats.T\n",
    "stats/Stats/T.agda": "import Level\n",
    "stats/Stats/Everything.agda": "import Stats.G\nimport Stats.S\nimport Stats.T\n",
    # Only the code blocks of a literate module count.
    "stats/Stats/G.lagda.md": "Prose: import NN.MLP\n```text\nimport NN.MLP\n```\n"
                              "```agda\nimport Stats.T\n```\n",
    # The goals are in no list, and may postulate.
    "stats/Goals.agda": "import Stats.T\npostulate x : Set\n",
    "lib/agda-reals/src/Data/Real/Abstract/X.agda": "",
    "lib/agda-reals/src/Everything.agda": "",
    "lib/agda-reals/src/Data/Other.agda": "",
}

# (file, text appended to it, part of the message expected)
BAD = [
    ("src/UAT/A.agda", "import Categories.Category", "Categories.Category"),
    ("src/UAT/A.agda", "import QBS.Measure", "QBS.Measure"),
    ("src/UAT/A.agda", "import NN.MLP", "NN.MLP"),
    ("src/UAT/A.agda", "import Semantics.Lawful", "Semantics.Lawful"),
    ("src/UAT/A.agda", "import UAT.Link.MLP", "UAT.Link.MLP"),
    ("src/UAT/A.agda", "import Everything", "only Data.Real.*"),
    ("src/UAT/A.agda", "import Data.Other", "only Data.Real.*"),
    ("src/UAT/A.agda", "import Data.Real.Gone", "not in lib/agda-reals"),
    ("src/UAT/A.agda", "import AgdaNN.Everything", "not allowed there"),
    ("src/UAT/A.agda", "x = y ; open import NN.MLP", "NN.MLP"),
    ("src/UAT/A.agda", "open import\n  NN.MLP", "NN.MLP"),
    ("src/Upstream/B.agda", "import UAT.A", "not allowed there"),
    ("src/UAT/C.agda", "", "does not import UAT.C"),
    ("src/UAT/Link/MLP.agda", "", "belongs in agda-mlir"),
    ("src/NN/MLP.agda", "", "not under UAT, Upstream or AgdaNN"),
    ("src/AgdaNN/Everything.agda", "import UAT.Gone", "not in src"),
    ("src/UAT/A.agda", "import Stats.S", "Stats.S"),
    ("stats/Stats/S.agda", "import NN.MLP", "NN.MLP"),
    ("stats/Stats/S.agda", "import Stats.Gone", "Stats.Gone"),
    ("stats/Stats/S.agda", "import AgdaNN.Everything", "not allowed there"),
    ("stats/Other.agda", "", "not under Stats"),
    ("stats/Stats/U.agda", "", "Stats.EverythingTraining does not import Stats.U"),
    ("stats/Stats/Everything.agda", "import Stats.Gone", "which is not in stats"),
    ("stats/Stats/EverythingTraining.agda", "import Stats.Gone", "which is not in stats"),
    ("stats/Stats/EverythingLikelihood.agda", "import Stats.Gone", "which is not in stats"),
    ("stats/Stats/G.lagda.md", "```agda\nimport NN.MLP\n```\n", "NN.MLP"),
    ("stats/Stats/G.lagda.md", "```\nimport Stats.Gone\n```\n", "Stats.Gone"),
    ("stats/Other.lagda.md", "", "not under Stats"),
    ("stats/Stats/S.agda", "import Goals", "nothing may"),
    ("stats/Goals.agda", "import NN.MLP", "NN.MLP"),
    ("stats/Stats/S.agda", "postulate y : Set", "may contain postulates"),
    ("src/UAT/A.agda", "private postulate y : Set", "may contain postulates"),
    ("stats/Stats/G.lagda.md", "```agda\npostulate y : Set\n```\n", "may contain postulates"),
]


def run(name="src/UAT/A.agda", extra=""):
    with tempfile.TemporaryDirectory() as d:
        root = pathlib.Path(d)
        for f, text in {**GOOD, name: GOOD.get(name, "") + extra}.items():
            (root / f).parent.mkdir(parents=True, exist_ok=True)
            (root / f).write_text(text)
        return check(root)


failures = []
if run():
    failures.append(f"the good tree is rejected: {run()}")
for name, extra, expected in BAD:
    if not any(expected in e for e in run(name, extra)):
        failures.append(f"{extra!r} in {name} was not reported")

for f in failures:
    print("FAIL:", f)
if failures:
    sys.exit(1)
print(f"ok: {len(BAD) + 1} layout checks")
