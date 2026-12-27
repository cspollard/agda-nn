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
| Corollary 3 (any M ≥ 2) | `one-size` | any M ≥ 2m | any M ≥ 2m | `one-size-minimal` |

## Proposed next step: PAIRS is nearly optimal (B7), then linear heads on average (B11a)

B11a has its statement and hand proof in UAT.md, "B11a, by hand". B7:

An embedder whose defect on pairs is nearly the least possible is nearly as good at every N as the best embedder
with k outputs. Short: it joins results that exist.

Statement, in the setting of `Stats.Pairs.TrainedStatements`. Let T* : D → Vec k be any embedder with
`Separated s fin w a fw fa T* b ε` for some a, w, b. Then:
- `PairsDefect` holds for T* with 8ε: each ratio θ is within 2ε of an affine function of T* x (b cancels),
  and `affine-defect` at N = 2 gives 2 (2ε + 2ε).
- If tω satisfies `PairsDefect` with δ + η whenever T* does with δ, then under the box and chain hypotheses for tω
  it has `Posteriors` and `NearlySufficientAt` with `chainEps J (8ε + η)`.
No least value over all embedders is needed: T* and ε are arbitrary, so the bound holds for the best one.

Done means: statement and proof in `stats/Stats/Pairs/` (one module), UAT.md's table, the guide and README.md updated.
Read: `TrainedStatements.agda`, `TrainedPairs.agda`, `affine-defect` in `src/UAT/Pairs/StableDefect.agda`.

Pitfalls (heap): a signed value is a record with eta, so give implicit arguments of `refl`, `FinT-constT`, `atSg-const`
explicitly; keep inverses `abstract`; do algebra over the abstract field or a variable f, not over `ratio`.
`TrainedPairs` is the heaviest module (about 33 s): add to it in a new module.

## After that

1. In progress on `dev/pairs-average`, in this order: B7, B11a, B11b (free heads on average), then B18, the
   counterexample tω x = (x, eˣ): sufficient at sizes 1 and 2, at no N ≥ 3. Hand proofs of all are in UAT.md.
   Then B9 for linear heads: a small loss on pairs gives the surrogate that B11a needs. B6 is independent.
   Also a section "Checking this on a simulator" in the guide.
   Then B19: the main theorems for likelihood ratios, in `src/`, without excluded middle or measures (UAT.md).
   Then B20a–d: the categorical view, sufficiency as a factorisation through the pool (UAT.md).
   Site: `docs/index.md` is now the landing page. When the new `Stats.Pairs.*` modules are reviewed, add them to
   `stats/Stats/Everything.agda`, and let `test/layout.py` check that it lists all of `stats/`.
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
