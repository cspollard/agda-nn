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
  `TuplesExample` peaks at 1.8 GB. UAT.md, README.md and the guide record them.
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
| The same from sets of size M ≥ 2m | `trained-tuples`, `approximate-tuples` | open | open | – |
| Average form, mean square error on pairs | `average-bound`, `free-kl` (law not exhibited) | open | open | – |
| From the training loss, linear heads | `loss-sizes` (bounded likelihood ratios, head within a factor e) | open | open | – |
| Pairs fail for k > p | `not-sufficient` | – | – | – |
| Corollary 3 (any M ≥ 2) | `one-size` | any M ≥ 2m | any M ≥ 2m | `one-size-minimal` |

## Next step: a perfect optimum of the loss gives every size (B8)

The paper assumes that the head is exactly right on pairs (A2) and draws conclusions for all pairs (A4). Derive this from
the loss: let μ be the prior and suppose the mean over simulated pairs of KL(true posterior ‖ head's posterior) is 0.
Then the head's posterior is the true one at almost every pair, and if the head is continuous in the pool, with full
support and the box, the embedder is sufficient at every size N.
By hand:
1. *Equality in Gibbs.* p log p − p + 1 ≥ 0, with equality only at p = 1. For probability measures Q and P = p Q, KL(P ‖ Q) is the
   Q-mean of this, so KL = 0 gives p = 1 Q-almost everywhere, hence P = Q as measures. This is the one new lemma.
2. *Mean 0.* KL ≥ 0 at every pair (`KL-nonneg`) and mean 0 give KL = 0 off a null set.
3. So the head is right off a null set, under the one prior μ (`HeadRightOff`), and `AlmostOnePriorPairs` gives every size.

Done means: `stats/Stats/Pairs/Perfect*.agda` with the lemma of step 1 in a general form (it could move to qbs later; do not
edit `lib/qbs`), the theorem, an example that meets the hypotheses if possible, and UAT.md, README.md and the guide updated.
Read: `QBS.Continuous.KLDiv` (`KL-nonneg`) and `XLog` in `lib/qbs`; `Stats.Pairs.AlmostStatements`, `AlmostNull`;
`Stats.Pairs.LossStatements` and `LossKL` (`pair-kl`: the loss is a KL divergence at almost every pair).
Pitfalls: which of the two posteriors is the base measure; `OneProper` asks that μ sees every parameter; import
nothing from `LossTheorem` (1.9 GB).

## After that

1. An instance of `Stats.NuisanceSettled` with a nuisance: the Gaussian of `gauss-minimal` (UAT.md, B20f). B11c: a Gaussian
   satisfies `Regular`, so that `free-kl` is not a conditional result only; B20e: when is the factor through the pool measurable?
2. B9: from a small training loss to the defect, for heads that are not linear. For B9a: an example with κ > 0, and
   that the log-ratio g of the evidences exists. New result needed: a lower bound of KL by squared log-odds.
3. The goal, set by the user: a final theorem on how well PAIRS approximates the posterior or the profile
   likelihood ratio, (a) at the optimum and (b) after training (B12–B17; UAT.md, "The goal").
   On the way, B10: rates, with histograms and Barron–Sheu bases (items 96–98 of qbs's `plans/ExpFam.md`, item 87).
4. An example of full support for `almost-pairs` (a named distribution such as a Gaussian).
5. The first counterexample of UAT.md (k), ψ ~ N(0, τ²): η′ depends on N; needs a Gaussian integral.
6. Corollary 2 (⇒) for i.i.d. data without a nuisance (Koopman–Pitman–Darmois): large.
7. Possible, not planned (the user's question of 2026-12-27): why embedders with more outputs than data dimensions often
   generalise from pairs; B21 in UAT.md.
8. qbs: `make html` uses 2069 MiB in one process, at the cap; split it before the library grows.
   Here `make html` peaked at 1.8 GB before this branch: the guide imports most of `stats/`.

## Limits and lessons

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
