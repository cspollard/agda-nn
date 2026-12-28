# Next step

Read this first, then only the files named here. Rewrite it when a task is complete.
Last written 2026-12-27.

## Where things stand

- `main` pins agda-reals 89ab261 and qbs c238297. Merged on 2026-12-27, from `dev/pairs-converse`:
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
- Merged on 2026-12-27, from `dev/small-loss`: B9 for finitely many parameters, from a
  small training loss to every size for any head (`UAT.Pairs.SmallStatements`, `SmallSquare`, `SmallArithmetic`,
  `Stats.Pairs.Small*`), 11 modules. UAT.md, README.md and the guide record them.
- Merged on 2026-12-27, from `dev/split`: B12 for finitely many parameters, the best head is the posterior given the pool
  (`UAT.Pairs.Split*`, `Stats.Pairs.Split*`: `split-law`, `best-head`, `head-split`, `loses`), 8 modules. UAT.md, README.md and the
  guide record them. The existence of that posterior is a hypothesis (`PoolPosterior`).
- On `main` since 2026-12-27: B10 but for networks (`Stats.Pairs.RatesStatements`, `Rates`: `grid-rates`, `histogram-rates`), 2 modules, with
  a new pin of qbs, whose `Inference/Grid*` and `reals/QBS/Reals/Grid` have the grid and the histogram (items 87 and 96 there).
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
| Approximate, from a small training loss, any head, finitely many θ | `small-loss-pairs` | open | open | – |
| Approximate form, uniform error on pairs | `trained-pairs`, `approximate-pairs` | open | open | – |
| The same from sets of size M ≥ 2m | `trained-tuples`, `approximate-tuples` | open | open | – |
| Average form, mean square error on pairs | `average-bound`, `free-kl` (law not exhibited) | open | open | – |
| From the training loss, linear heads | `loss-sizes` (bounded likelihood ratios, head within a factor e) | open | open | – |
| Error split into the embedder's and the head's, any N, finitely many θ | `split-law`, `best-head` | – | – | – |
| Rates: (1 + m)ᵈ outputs, error L/(1 + m) | `grid-rates`, `histogram-rates` | – | – | – |
| Pairs fail for k > p | `not-sufficient` | – | – | – |
| Corollary 3 (any M ≥ 2) | `one-size` | any M ≥ 2m | any M ≥ 2m | `one-size-minimal` |

## Next step: the final theorem, parametric (B13)

Proposed on 2026-12-27; the user has not chosen it yet. It joins what is done into one bound on the head that is used at size N, for
finitely many parameters. Let p be the true posterior given the data, r the posterior given the pool, q any head, P the law of data sets
of size N, with mass 1. Then
  E KL(p ‖ q) ≤ (N ε)² + E KL(r ‖ q).
The first term is what the embedder loses, after training on pairs; the second is the excess loss of the head at size N.

By hand: `split-law` (B12) gives E KL(p ‖ q) = E KL(p ‖ r) + E KL(r ‖ q). The head of `trained-pairs` (B5) is a function of the pool with
KL ≤ (N ε)² at every data set, so its mean is at most (N ε)² for mass 1, and `best-head` gives E KL(p ‖ r) ≤ (N ε)². For ε take
- `chainEps J (2 η)` if the head is within η on every pair (B5), with η from a mean loss κ on pairs by `small-loss` (B9): 64 κ < c η² m;
- `chainEps J (8 L h + η)` if tω is within η of the best embedder with (1 + m)ᵈ outputs (B10).
To let training enter, κ and E KL(r ‖ q) are hypotheses: at most given functions of the training effort n.

Work: first a type-checked skeleton of statements (`Stats.Pairs.FinalStatements`), then a Sonnet agent. The hard part is likely to join
two forms of the KL divergence: `Posteriors` bounds `KLBound` between measures on Θ, for any prior, and `SplitStatements` has `KLIs`, a finite sum over
log-weights at Fin n. `Stats.Pairs.SmallPosterior` (`kl-measurable`, `evidence`) does that for a prior with finitely many atoms.
Read: `Stats.Pairs.SplitStatements`, `SplitModel` (`head-split`), `TrainedStatements` (`Posteriors`), `SmallStatements`, `Small`, `RatesStatements`;
UAT.md, "The goal". Example wanted: one model that meets all the hypotheses at once, with neither term 0 if possible.
Done means: the theorem for B5, B9 and B10, an example, and UAT.md, README.md and the guide updated.

## After that

1. An instance of `Stats.NuisanceSettled` with a nuisance: the Gaussian of `gauss-minimal` (UAT.md, B20f). B11c: a Gaussian
   satisfies `Regular`, so that `free-kl` is not a conditional result only; B20e: when is the factor through the pool measurable?
2. An example for `small-loss` whose error varies with the data, so that `mean-to-uniform` is used in earnest: the model of `PerfectExample`
   with a head off by e · min(x₁ + x₂, 1). B9 for infinitely many parameters. For B9a: an example with κ > 0, and that the log-ratio g of the evidences exists.
3. The goal, set by the user: a final theorem on how well PAIRS approximates the posterior or the profile
   likelihood ratio, (a) at the optimum and (b) after training (B14–B17 after B13; UAT.md, "The goal"). Networks with a rate (item 88 of qbs's `plans/ExpFam.md`), and
   smaller items there: histograms on average (97), the comparison with Barron–Sheu bases (98).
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
- One process loads every interface that a module imports, so a list of the whole of `stats/` outgrows the heap: `Stats.Everything` no longer
  passed at 1700M with B9. It is now three roots, checked and written to HTML by separate processes: `Stats.Everything` (exact theorems),
  `Stats.EverythingTraining` (approximation and training) and `Stats.Guide`. If one of them needs over 1700M, split it again.
  `Stats.Guide` is at that limit: it passes at 1700M and fails at 1600M. It links to `Stats.Pairs.Rates` without importing it, as with that import it
  failed at 1700M. Do the same for new modules, or split the guide into two pages; links need only that a root imports the module.
- `agda --library-file=$PWD/build/libraries +RTS -M2G -c -RTS FILE`, for stats/ from inside `stats/`;
  one process at a time, two at most (8 GB machine).
  Look at GitHub's workflow results once, just before a commit, and fix failures in it; do not poll after a push. `make $PWD/build/libraries` writes the file.
- Heap exhausted: often a written term compared with one out of an instantiated parameterised module.
  State a lemma over a variable inside that module (qbs `KL-value`), or make proofs `abstract`.
- Look in the per-module logs (`_build/logs`) for failures of qbs's `make check`, not only its output.
- At the signed values of qbs, comparing terms with `1/[1+ m ]` in them can take minutes: prove such steps over
  an abstract field in `src/` first, as `tuple-transfer` in `UAT.Pairs.TuplesStable`.
- A conversion between a name and its expansion at signed values (`κ` against `e *S exp 3`) can exhaust the heap. Make such
  names `abstract` in a module over an abstract field (`UAT.Pairs.SmallArithmetic`), and prove conversions once for an abstract model
  (`Stats.Pairs.SmallExamplePair`).
- A hang can be a type error: between integrals of signed values, a `trans (sym e)` in the wrong direction made Agda unfold for minutes and
  reported nothing. Stub the body, then add the parts back under `timeout 100`.
- `touch` does not force a recheck, as Agda compares contents. Delete that module's own `.agdai`, named
  exactly: a wildcard on `Converse*` also matches `UAT/Graph/Converse`.
