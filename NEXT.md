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
| Corollary 3 (any M ≥ 2) | `one-size` | any M ≥ 2m | any M ≥ 2m | `one-size-minimal` |

## Proposed next step: approximate PAIRS for posteriors (B1, then B5)

If an embedder is within δ on pairs, some head is good at every size N. The step for one function f is
done; this carries it to posteriors, in `stats/`.

Setting: s x θ the log-likelihood (`SgT Θ` for each datum x), tω : D → Vec k, and a reference θ₀ : Pt Θ.
For each θ let f_θ(x) = s x θ − s x θ₀. Hypotheses: `Defect k tω f_θ 2 δ` for every θ; the embeddings
contain a box (`Filled`), with every datum joined to it in at most J steps; each f_θ is bounded on the box
(the bound may depend on θ). Let ε = `chainBound J δ` = ((2k − 1) + J (4k − 1)) δ.

- B1, linear heads: if s x θ is within ε of a(θ) + b(x) + ⟨w(θ), T x⟩ (qbs's `Separated`), the head
  N a(θ) + ⟨w(θ), pool⟩ has KL ≤ (Nε)² both ways, for every N and prior. This is `separated-posterior-sq` of
  qbs, with a head from `HeadExists`; mostly a restatement for `stats/`.
- B5: the hypotheses above give `Separated s fin w a fw fa tω b ε` with a(θ) = `intercept` of f_θ,
  w(θ) = `slope` of f_θ and b(x) = s x θ₀. So by B1 some head has KL ≤ (Nε)² at every N.
  To do by hand first: show that a and w are measurable (elements of `SgT Θ`): they are finite sums of
  s (datum) θ times constants, the inverse widths of the box.

Done means: statements and proofs in `stats/Stats/Pairs/`, each module under 60 s and 2 GB; the plan's table
in UAT.md, the guide ("What is not proved") and README.md updated.

Read: `src/UAT/Pairs/StableStatements.agda` and the top of `StableChain.agda`;
`lib/qbs/src/QBS/Inference/EmbeddingSizeStatements.agda` (`Separated`, `IsHead`, `KLWithin`);
`lib/qbs/reals/QBS/Reals/EmbeddingSize.agda` (`separated-posterior-sq`);
`stats/Stats/Pairs/Approximate.agda` and `Coordinates.agda` (how `stats/` applies `UAT.*` to qbs's signed values).

Pitfalls: `slope` uses points ℕ → A, qbs uses `Fin k → Sg`; the box needs k ≥ 1; the Archimedean property of the
signed values is `isArchimedean` in `QBS.Reals.SignedInstance`.

## After that

1. B7 (PAIRS is nearly optimal among embedders with k outputs), then B6 (sets of size M ≥ 2m).
2. B8, B9: from the training loss to the defect. New results needed in qbs: the equality case of Gibbs'
   inequality, and a lower bound of KL by squared log-odds.
3. B10, B11: rates, with histograms and Barron–Sheu bases (items 96–98 of qbs's `plans/ExpFam.md`, item 87), and
   bounds on average.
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
