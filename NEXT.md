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
  And B20f, a nuisance with no minimal statistic (`UAT.Exchange.Settled`, `Stats.NuisanceSettled`), 2 modules. UAT.md, README.md and the guide record them.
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
| From the training loss, linear heads | `loss-sizes` (bounded likelihood ratios, head within a factor e) | open | open | – |
| Pairs fail for k > p | `not-sufficient` | – | – | – |
| Corollary 3 (any M ≥ 2) | `one-size` | any M ≥ 2m | any M ≥ 2m | `one-size-minimal` |

## Next step: the main theorems restated categorically (B20g)

Asked for by the user on 2026-12-27; statements 1 to 7 are in UAT.md, "B20g". The proofs we have stay. Each theorem is split into
generation (which data sets generate "same size and pool"; about the embedder only) and algebra (homomorphisms or congruences
that agree on generators agree). The first statement to prove: with ratios : F X → (Θ → Θ → A) a homomorphism, if pools of (1, t) are
stably linked in degree 2 and equal pools of pairs give equal ratios, there is exactly one homomorphism from the image of the
pool to Θ → Θ → A that commutes with the embedders.

Done means: a module of statements with short proofs in `src/UAT/Exchange/`, its use for likelihood ratios in `src/UAT/Pairs/`, the
lengths compared with the present proofs, and a section of the guide that starts from the two halves.
Read: `UAT.Exchange.CategoricalStatements`, `Syntactic` (`terminal`), `Generated`, `Settled`, `UAT.Pairs.RatioFactor` (`pairs-factor`),
`UAT.Exchange.Box`, `UAT.Pairs.Tuples`.
Pitfall: linking is only *stable* for a box, so the target must be cancellative; a group is. Annotate list types: `xs ++ zs` alone
leaves the type of the data unsolved.

## Then: the approximate form for sets of size M ≥ 2m (B6)

For embedders with more outputs than the data have dimensions, pairs can fail (B18) and sets of size M ≥ 2m are needed.
Let f = s(θ₀, ·) − s(θ₁, ·), and let sums of m embeddings contain a box on which the sums of f are bounded, with every
m-tuple joined to it in at most J steps. If data sets of size M with equal pools have Σ f within δ, then for some a and w
  |f(x) − a − ⟨w, tω x⟩| ≤ ((2k − 1) + J (4k − 1)) δ / m for every x,
so `linear-head` gives KL ≤ (N ε)² at every N, with ε this bound for a δ uniform in θ.
By hand: adding M − 2m equal data to both sets gives the defect δ at size 2m, which is the defect on pairs of the data
"m-tuples", with embedding the sum. B4 (`joined-stable` in `UAT.Pairs.StableChain`) then holds for m-tuples; take the constant tuple (x, …, x) and divide by m.

Done means: a ratio form in `src/UAT/Pairs/` (no excluded middle), the form for posteriors in `stats/Stats/Pairs/`, an
instance (the parabola embedder x ↦ (x, x²) with m = 2, `Stats.Pairs.Parabola`), and UAT.md, README.md and the guide updated.
Read: `UAT.Pairs.RatioStable` (`approximate-pairs`, `trained-pairs`), `UAT.Pairs.Tuples`, `UAT.Pairs.StableBox`,
`Stats.Pairs.Tuples`, `Stats.Pairs.TrainedPairs`.
Pitfall: B4 is stated for a type of data, so take `Vec D m` for D, with `tuple-sum` of `UAT.Pairs.Tuples`; the head must be named, not unfolded.

## After that

1. An instance of `Stats.NuisanceSettled` with a nuisance: the Gaussian of `gauss-minimal` (UAT.md, B20f). B11c: a Gaussian satisfies `Regular`, so that `free-kl` is not a
   conditional result only; B20e: when is the factor through the pool measurable?
2. B8, B9: from the training loss to the defect, for heads that are not linear. For B9a: an example with κ > 0, and
   that the log-ratio g of the evidences exists. New results needed in qbs: the equality case of Gibbs'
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
