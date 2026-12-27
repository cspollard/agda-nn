# Next step

Read this first, then only the files named here. Rewrite it when a task is complete.
Last written 2026-12-27.

## Where things stand

- `main` pins agda-reals 89ab261 and qbs 608d81f. Merged on 2026-12-27, from `dev/pairs-converse`:
  - Corollary 2 (⇒) is false with a nuisance integrated out (`Stats.Pairs.Converse*`, `counterexample`);
  - Theorem 1 from almost every pair, for a continuous head (`Stats.Pairs.Almost*`, `almost-pairs`);
  - stability of the pair condition (`UAT.Pairs.Stable*`): steps B2, B3, B4 of the plan
    "Approximation quality under PAIRS training" in UAT.md;
  - UAT.md, README.md and the guide record all three.
- Merged on 2026-12-27, from `dev/pairs-approximate`:
  - approximate PAIRS for posteriors (`Stats.Pairs.Trained*`, `trained-pairs`): steps B1 and B5 of that plan;
  - three helper lemmas in `UAT.Pairs.StableBox`; the goal and steps B12–B17 in UAT.md; the docs.
- Merged on 2026-12-27, from `dev/pairs-average`: B7 (`TrainedOptimal`), B11a and B11b
  (`Average*`), B18 (`PairsFail*`), 21 modules in `stats/Stats/Pairs/`. UAT.md ("What B7, B11 and B18 say in Agda"), the
  guide (with "Checking this on a simulator") and README.md record them; `test/layout.py` now requires
  `Stats.Everything` to list all of `stats/`.
- Merged on 2026-12-27, from `dev/pairs-ratios`: B19, the theorems for likelihood ratios
  (`UAT.Pairs.Ratio*`, `Active`, `Stats.Pairs.Ratios`), and B20a–d, the categorical view (`UAT.Exchange.Free`, `Factor`,
  `Syntactic`, `Generated`, `CategoricalStatements`), 13 modules. Also B9a, from the training loss on pairs to every size for
  linear heads (`Stats.Pairs.Loss*`, `loss-sizes`), 12 modules; `LossTheorem` peaks at 1.9 GB, so add nothing to it.
  And B20f, a nuisance with no minimal statistic (`UAT.Exchange.Settled`, `Stats.NuisanceSettled`), 2 modules. UAT.md,
  README.md and the guide record them.
- Merged on 2026-12-27, from `dev/categorical`: B20g, the main theorems restated categorically
  (`UAT.Exchange.Restated`, `RestatedProofs`, `UAT.Pairs.RatioRestated`). UAT.md compares them with the earlier proofs: the algebra is
  simpler for likelihood ratios, the box argument is unchanged. For exact theorems about ratios use
  `agree-at`; it does not apply to approximate ones (B6), as "within δ" is not a congruence.
- Merged on 2026-12-27, from `dev/tuples-approximate`: B6, the approximate theorems from sets of size
  M ≥ 2m (`UAT.Pairs.TuplesStable`, `TuplesRatio`, `TuplesSegments`, `Stats.Pairs.TuplesTrained*`, `TuplesExample`), 6 modules.
  UAT.md, README.md and the guide record them.
- Merged on 2026-12-27, from `dev/perfect-optimum`: B8, a training loss of 0 gives every size
  (`Stats.Pairs.PerfectGibbs`, `PerfectStatements`, `Perfect`, `PerfectLaw`, `PerfectExample`), 5 modules. `PerfectLaw` peaks at 1.8 GB.
  UAT.md, README.md and the guide record them. With it, a fix for GitHub: `TuplesExample` ran out of heap there, though it passed
  here, so its box is now `TuplesExampleBox` and the walk `joined-to-box` in `UAT.Pairs.TuplesSegments`.
- agda-mlir (not on this machine) must move its agda-reals pin to 89ab261.

Goal: the theorems of "It Just Takes Two" (`lit/2605.07972v2.pdf`, not tracked), also with a
nuisance ψ integrated or profiled out, and for pools in any commutative monoid.

| Paper | No nuisance | ψ marginalised | ψ profiled | Any commutative monoid |
|---|---|---|---|---|
| Theorem 1 | `pairs-theorem` | `marginal-sums`, `marginal-joint` | `profile-sums`, `profile-joint` | `linked-theorem`; with ψ `one-size-minimal`, `small-sizes-minimal` |
| Minimality (M) shown in an example | `gauss-parabola-example` | `gauss-minimal` | `gauss-profile-minimal` | maximum: `Stats.MaxExample` |
| Corollary 2 (⇐), η spanning | `corollary-2-if` | `family-minimal`, `family-every-size` | open | – |
| Theorem 1 from almost every pair, continuous head | `almost-pairs` | open | open | – |
| Corollary 2 (⇒) | open, i.i.d. data only | false: `counterexample` | – | – |
| Theorem 1 from a training loss of 0, continuous head | `perfect-pairs`, `law-pairs` | open | open | – |
| Approximate form, uniform error on pairs | `trained-pairs`, `approximate-pairs` | open | open | – |
| The same from sets of size M ≥ 2m | `trained-tuples`, `approximate-tuples` | open | open | – |
| Average form, mean square error on pairs | `average-bound`, `free-kl` (law not exhibited) | open | open | – |
| From the training loss, linear heads | `loss-sizes` (bounded likelihood ratios, head within a factor e) | open | open | – |
| Pairs fail for k > p | `not-sufficient` | – | – | – |
| Corollary 3 (any M ≥ 2) | `one-size` | any M ≥ 2m | any M ≥ 2m | `one-size-minimal` |

## Next step: from a small training loss to every size, for any head (B9)

`perfect-pairs` needs a loss of exactly 0, and `trained-pairs` a head within η on *every* pair. Join them: a loss κ on pairs gives
such an η, with η → 0 as κ → 0. The hand proof is in UAT.md ("B9, by hand"). For Θ finite, with |λ| ≤ 1, every true posterior giving
every θ mass at least c, errors L-Lipschitz in the data, and every ball of radius r around a pair of probability at least m(r):
  η² m(η / (2L)) ≤ 64 κ / c.

Done means: step 3 as a lemma on its own (a mean square and a Lipschitz bound give a uniform bound); the theorem from κ to `TrainedHead`,
and so to `trained-pairs`; an example with κ > 0 if possible; UAT.md, README.md and the guide updated.
Read: `Stats.Pairs.LossSquare` and `ExpSquare` in `LossStatements` (t² ≤ 4 (t + e^{−t} − 1)), `LossKL`, `PerfectStatements` (`KLOf`, `LossIsKL`),
`PerfectLaw` (`kl-measurable`), `TrainedStatements` (`TrainedHead`), `TrainedPairs`.
Pitfalls: state the conclusion as "if η² m(η/(2L)) > 64 κ/c then the head is within η", which avoids a supremum; a statement about posteriors as a
record can take over 2 GB, a nest of Σ does not (`KLOf`); import nothing from `LossTheorem` (1.9 GB), so prove its
`exp-square` again in a small module.

## After that

1. An instance of `Stats.NuisanceSettled` with a nuisance: the Gaussian of `gauss-minimal` (UAT.md, B20f). B11c: a Gaussian
   satisfies `Regular`, so that `free-kl` is not a conditional result only; B20e: when is the factor through the pool measurable?
2. B9 for infinitely many parameters. For B9a: an example with κ > 0, and that the log-ratio g of the evidences exists.
3. The goal, set by the user: a final theorem on how well PAIRS approximates the posterior or the profile
   likelihood ratio, (a) at the optimum and (b) after training (B12–B17; UAT.md, "The goal").
   On the way, B10: rates, with histograms and Barron–Sheu bases (items 96–98 of qbs's `plans/ExpFam.md`, item 87).
4. An example for `perfect-pairs` whose embedder is not the statistic itself, or with Gaussian data.
5. The first counterexample of UAT.md (k), ψ ~ N(0, τ²): η′ depends on N; needs a Gaussian integral.
6. Corollary 2 (⇒) for i.i.d. data without a nuisance (Koopman–Pitman–Darmois): large.
7. Possible, not planned (the user's question of 2026-12-27): why embedders with more outputs than data dimensions often
   generalise from pairs; B21 in UAT.md.
8. qbs: `make html` uses 2069 MiB in one process, at the cap; split it before the library grows.
   Here `make html` peaked at 1.8 GB before this branch: the guide imports most of `stats/`.

## Limits and lessons

- GitHub's Linux machine needs more heap than this one: a module that needs over 1.7 GB here can fail there. The peak resident size
  does not show it; check a heavy new module once with `-M1700M`, in place of `-M2G`, before a push.
- `agda --library-file=$PWD/build/libraries +RTS -M2G -c -RTS FILE`, for stats/ from inside `stats/`;
  one process at a time, two at most (8 GB machine).
  Look at GitHub's workflow results once, just before a commit, and fix failures in it; do not poll after a push. `make $PWD/build/libraries` writes the file.
- Heap exhausted: often a written term compared with one out of an instantiated parameterised module.
  State a lemma over a variable inside that module (qbs `KL-value`), or make proofs `abstract`.
- Look in the per-module logs (`_build/logs`) for failures of qbs's `make check`, not only its output.
- At the signed values of qbs, comparing terms with `1/[1+ m ]` in them can take minutes: prove such steps over
  an abstract field in `src/` first, as `tuple-transfer` in `UAT.Pairs.TuplesStable`.
- `touch` does not force a recheck, as Agda compares contents. Delete that module's own `.agdai`, named
  exactly: a wildcard on `Converse*` also matches `UAT/Graph/Converse`.
