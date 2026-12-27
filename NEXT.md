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
| Approximate form, uniform error on pairs | `trained-pairs`, `approximate-pairs` | open | open | – |
| Average form, mean square error on pairs | `average-bound`, `free-kl` (law not exhibited) | open | open | – |
| Pairs fail for k > p | `not-sufficient` | – | – | – |
| Corollary 3 (any M ≥ 2) | `one-size` | any M ≥ 2m | any M ≥ 2m | `one-size-minimal` |

## Next step, in progress on `dev/pairs-ratios`: the main theorems for likelihood ratios (B19)

Asked for by the user; B20a–d follow on the same branch. In `src/`, over the abstract field, with no excluded middle, measures or priors (UAT.md, "B19").
Data D, parameters Θ (any type), log-likelihood s : Θ → D → A, embedder tω : D → Aᵏ.
`SameRatios` xs ys: for all θ₀ θ₁, Σ s θ₀ xᵢ − Σ s θ₁ xᵢ ≈ Σ s θ₀ yᵢ − Σ s θ₁ yᵢ.
`Sufficient N`: data sets of size N with equal pools have `SameRatios`. Prove:
- `Sufficient 2` gives `Sufficient N` for all N, if the image fills a box, or contains one and the data are connected;
- the same from one size M ≥ 2m, if sums of m embeddings contain a box;
- the approximate form and B7, as bounds on the log-ratios;
- B18: (x, eˣ) is sufficient at 1 and 2 and at no N ≥ 3;
- in `stats/`: `SameRatios` is qbs's `SamePosterior` for the family there.

Done means: modules checked, UAT.md, README.md and the guide say what no longer needs excluded middle.
Read: `UAT.Pairs.Sizes`, `Tuples`, `StableDefect`, `StableBox`; `Stats.Pairs.Theorem` for how they are used;
`PairsFailArithmetic` (abstract already).
Pitfall: equality of reals is stable under double negation, but this must be a lemma, not a use of `LEM₁`.

## After that

1. B20a–d: the categorical view, sufficiency as a factorisation through the pool (UAT.md).
   Then B9 for linear heads: a small loss on pairs gives the surrogate that B11a needs. B6 is independent.
   B11c: a Gaussian satisfies `Regular`, so that `free-kl` is not a conditional result only.
2. B8, B9: from the training loss to the defect. New results needed in qbs: the equality case of Gibbs'
   inequality, and a lower bound of KL by squared log-odds.
3. The goal, set by the user: a final theorem on how well PAIRS approximates the posterior or the profile
   likelihood ratio, (a) at the optimum and (b) after training (B12–B17; UAT.md, "The goal").
   On the way, B10: rates, with histograms and Barron–Sheu bases (items 96–98 of qbs's `plans/ExpFam.md`, item 87).
4. An example of full support for `almost-pairs` (a named distribution such as a Gaussian).
5. The first counterexample of UAT.md (k), ψ ~ N(0, τ²): η′ depends on N; needs a Gaussian integral.
6. Corollary 2 (⇒) for i.i.d. data without a nuisance (Koopman–Pitman–Darmois): large.
7. qbs: `make html` uses 2069 MiB in one process, at the cap; split it before the library grows.
   Here `make html` peaked at 1.8 GB before this branch: the guide imports most of `stats/`.

## Limits and lessons

- `agda --library-file=$PWD/build/libraries +RTS -M2G -c -RTS FILE`, for stats/ from inside `stats/`;
  one process at a time, two at most (8 GB machine). `make $PWD/build/libraries` writes the file.
- Heap exhausted: often a written term compared with one out of an instantiated parameterised module.
  State a lemma over a variable inside that module (qbs `KL-value`), or make proofs `abstract`.
- Look in the per-module logs (`_build/logs`) for failures of qbs's `make check`, not only its output.
- `touch` does not force a recheck, as Agda compares contents. Delete that module's own `.agdai`, named
  exactly: a wildcard on `Converse*` also matches `UAT/Graph/Converse`.
