# Next step

Read this first, then only the files named here. Rewrite it when a task is complete.
Last written 2026-12-30.

## Where things stand

- Goals 1, 2 and 3 are proved in the safe library, committed and pushed on `main` (2026-12-30): `quality-kl`, `quality-runs`, `rivals`. No proof is in progress.
  *Not committed*: the plans B32k (a histogram of a nominal classifier against PAIRS) and B32l (fixed references beyond the linear-Gaussian model) in UAT.md, and this file; no Agda changed.
  All local checks passed. GitHub had not started the workflows of `c5ab75e` (goal 1) 90 minutes after that push, so look at CI first: neither it nor the commit after it was seen to pass there.
- `main` pins agda-reals 89ab261 and qbs c238297. `lit/` is the user's: leave it alone.
- Of the plan "Approximation quality under PAIRS training" (UAT.md), steps B1–B14, B18–B20, B22–B24, B25a, the `src/` part of B25b, B26 for M ≥ m + 1 and B28 are done but for B11c and B20e, some for finitely many θ only.
  UAT.md has the record of each, README.md and the guide the results. Of 2026-12-28, beside B24 (below):
  - B23, Theorem 1 from almost every pair with a nuisance (`Stats.Pairs.AlmostMarginal*`);
  - B22, one bound at size N with a nuisance that training does not observe (`Stats.Pairs.Hidden*`; counterexample `UAT.Pairs.HiddenFail`);
  - B14, both bounds at size N for random training (`Stats.Pairs.Random*`: `joined-high-probability`, `joined-mean`, `hidden-high-probability`, `hidden-mean`).
- `make check` and `make check-stats` skip every unchanged module, roots included, and list those over 60 s (`test/check_each_test.py` tests that).
  `make html` and `make profile` are not pre-commit checks (the user, 2026-12-28).
- The guide (`stats/Stats/Guide.lagda.md`): a short prelude, seven headlines in words, then one section for each with the assumptions, the proof idea and the Agda (2026-12-29). A new main result gets a line in its headline, text in that section and a row in "All results at a glance".
  Compared with the source on 2026-12-30 and completed (`head-loss` in headline 5; the steps `set-loss`, `head-near`, `near-final`; which training sizes are enough; rows for the results with a nuisance, random training and networks).
- agda-mlir (not on this machine) must move its agda-reals pin to 89ab261.

Goal: the theorems of "It Just Takes Two" (`lit/2605.07972v2.pdf`, not tracked), also with a
nuisance ψ integrated or profiled out, and for pools in any commutative monoid. PAIRS trains on θ only, so with a nuisance the columns with ψ are the ones
that apply; "No nuisance" is not PAIRS with (θ, ψ) in place of θ.

| Paper | No nuisance | ψ marginalised | ψ profiled | Any commutative monoid |
|---|---|---|---|---|
| Theorem 1 | `pairs-theorem` | `marginal-sums`, `marginal-joint` | `profile-sums`, `profile-joint` | `linked-theorem`; with ψ `one-size-minimal`, `small-sizes-minimal` |
| Minimality (M) shown in an example | `gauss-parabola-example` | `gauss-minimal` | `gauss-profile-minimal` | maximum: `Stats.MaxExample` |
| Corollary 2 (⇐), η spanning | `corollary-2-if` | `family-minimal`, `family-every-size` | open | – |
| Theorem 1 from almost every pair, continuous head | `almost-pairs` | `almost-marginal-pairs` | open | – |
| Corollary 2 (⇒) | open, i.i.d. data only | false: `counterexample` | – | – |
| Theorem 1 from a training loss of 0, continuous head | `perfect-pairs`, `law-pairs` | `theorem-1` (any likelihood; also s = A tω + b) | open | – |
| Approximate, from a small training loss, any head, finitely many θ | `small-loss-pairs` | `set-loss`, `head-near` (ψ shared by the set, M ≥ 2m) | open | – |
| Approximate form, uniform error on pairs | `trained-pairs`, `approximate-pairs` | open | open | – |
| The same from sets of size M ≥ 2m | `trained-tuples`, `approximate-tuples` | open | open | – |
| The same from sets of size M ≥ m + 1, for a steady box | `trained-any`, `approximate-any` | open | open | – |
| Average form, mean square error on pairs | `average-bound`, `free-kl` (law not exhibited) | open | open | – |
| From the training loss, linear heads | `loss-sizes` (bounded likelihood ratios, head within a factor e) | open | open | – |
| Error split into the embedder's and the head's, any N, finitely many θ | `split-law`, `best-head` | – | – | – |
| No fixed k functions serve every model | `noBasis` (heads linear in the pool; no instance in `stats/`) | – | – | – |
| Rates: (1 + m)ᵈ outputs, error L/(1 + m) | `grid-rates`, `histogram-rates`; networks `grid-net-rates`, `hat-net-rates` | – | – | – |
| Any real likelihood within ε per datum, mean KL ≤ N ε² | `uniform-loss`, `histogram-mean`, `grid-mean`, `trained-mean` | `hidden-uniform` and the same cases | open | – |
| The same with a head trained at N, mean KL ≤ N ε² + κ | as with ψ, for one point ψ | `head-loss` and the same cases | open | – |
| One bound at size N from the excess losses, finitely many θ | `joined-final`, `grid-final`, `grid-net-final` | `near-final`, `hidden-final` | open | – |
| The same for a likelihood within ε per datum of a family | – | `nearly-hidden-final`; at size N only, `distance-final` | open; the distance only, `sup-topical` | – |
| The same for random training | `joined-high-probability`, `joined-mean` | `hidden-high-probability`, `hidden-mean` | open | – |
| Pairs fail for k > p | `not-sufficient` | – | – | – |
| Theorem 1 from the loss for a Gaussian mean, conditions on the precision's law only | – | `theorem-1-gauss` | open | – |
| Theorem 1 fails for a head that is only measurable | `continuity-needed` | – | – | – |
| Corollary 3 (any M ≥ 2) | `one-size` | any M ≥ 2m | any M ≥ 2m | `one-size-minimal` |

## Making proofs cheaper (2026-12-29)

Measured on the first 31 agents: 437M tokens of context read again, against 9.8M new input and 3.3M output; the median context was 232k. So the cost is steps × context.
In B25a the example took 83 % of the tokens. Loading imports takes 16–21 s of each 19–40 s check in `stats/`.

1. *A checker that stays alive*, done: `make -s live F=stats/Stats/Pairs/X.agda` (`scripts/live.py`; README.md, docs/STYLE.md). 32 s for the first load in a trial, then 2 to 15 s; it lists
   holes with their types. A hang only says "timed out", with no place: cut the file down with holes. Pipe type errors through `cut` and `head`. `make check` and `make check-stats` keep the last word.
2. *Working rules*, in use for agents: theorem and example by separate agents, each with the signatures it needs in its brief; stop and hand over near 150k of context.
3. *Errors as a distance*, adopted: `Upstream.Field.Distance` (`Near`, `IsTopical`, `topical-near`), `UAT.Pairs.Metric`, `Stats.Pairs.Distance`, `Stats.Pairs.DistanceFinal`; record in UAT.md.
   Use it for new estimates of log-weights. It did not shorten B25a (260 lines against 204) and showed no clear saving of tokens. Leave the older proofs as they are.
4. Not agreed: a record for the model in place of `η A-stat finη finA ρ α t`; a kit for examples with two values of θ and of ψ; models as kernels, by qbs's monad (`QBS.CommMonad`), which `stats/` does not use.
   The length of `DistanceFinal` is in the measurability of the head's log-weight and the coordinates of the pool, so a better `log-marginal` would help more than more metric.

## Next step: fixed references against PAIRS, beyond the linear-Gaussian model (B32l)

Written down on 2026-12-30 and **not begun**, as the user asked. The user prefers proofs to numerical comparisons. Everything is by hand so far; the plan is UAT.md, "B32l".

- *Why*: PAIRS is for one or several θ with nuisances that matter. `rivals` and `Better` say when one method beats another, but nothing bounds a rival's loss from below for a real model. In a linear-Gaussian model a fixed reference loses nothing by a change of the score, so that model cannot show the difference.
- *First*: statements in Agda, with hand proofs, of `lost`, `marginal-lost`, `curved`, `chain` and `better-each`, for several θ and ψ and finitely many data values. Start with `lost`: at each truth t, a summary T of single events loses E_t Cov_t (s_t given T) of the information.
- *Done* when the statements type-check, each has a hand proof in UAT.md, and `lost` and `marginal-lost` are proved with an example whose curvature is not 0.
- *Read*: UAT.md, "B32l"; `UAT.Pairs.SandwichStatements` (`Better`, `Efficient`); `every-truth` in `UAT.Pairs.MisfitShare`; `floor-constant` in `UAT.Pairs.FloorVariance`.
- *Pitfalls*: for a pool, the conditional mean becomes the best linear fit in the outputs; only for counts of bins are they the same. `Better` averages the information over truths, a slack that stays at large N: use `better-each`. Order at M gives order at N only if one lost matrix is below the other.
- *Then*: `remainder` (from the matrices to the loss at finite N) as a hypothesis, later for one smooth class: the only large piece. `pairs-weak` and `order-fails`; then `ratio`, `nominal` and `append` of B32k.

### Put behind it, numerical: how large are mismatch, gap, S and Λ in realistic models?

The goal (the user): k fixed, an embedder trained at M with ψ hidden, frozen, and a new head trained at N. *All three goals are reached* (`stats/Goals.agda` has no postulate): the mean KL between the true and the estimated marginal posterior (`quality-kl`), its mean and variance over runs (`quality-runs`), and when end-to-end training is better (`rivals`). Profiled versions later. Little more work on the linear-Gaussian model.

- *Why*: the budget is E S + ½ (1 + w) E (√mismatch + √gap)² + (1 + 1/w) Λ (M ε² + E e_φ), and all three goals are only as good as it is small. Nothing proved bounds mismatch, gap, S or Λ outside the linear-Gaussian model, and in `FeatureExample` the bound is 0.86 against a loss of 0.064.
- *First, numbers, no Agda*: compute each term, for the best normal head and features T, U, in the models of `build/scratch/realistic.py` and `realistic_upper.py` (bins, one ψ, exact sums; scratch files, not in git), for M = 1 to 16 and N/M up to 8. Which term dominates, and how does each fall with M?
- *Then state* a bound for the dominant one as goal 4 in `Goals`. *Done* when the table is in UAT.md and the statement type-checks with a hand proof.
- *In the same run, the comparison with high energy physics* (B32k, asked for by the user): the loss of a histogram of a classifier trained at a nominal (θ₀, ψ₀) in the same models, beside that of PAIRS. See the next section.
- *Read*: UAT.md, "The parts of the goal" and "Goals 2 and 3"; `UAT.Pairs.FeatureStatements` (`Setting`); `mismatch-quarter` in `UAT.Pairs.SizeTransfer`, the bound in the linear-Gaussian model; "Checks" under B31h-2.
- *Pitfall*: a record with fields such as `C.Pre (XW (At n))` or `Head …` exhausts the heap, whatever its length: use a telescope, with the plain numbers in a record over the abstract field (`Terms` in `RunsStatements`). Pass the `k` of `Head` explicitly.

### PAIRS against a histogram of a classifier trained at a nominal point (B32k)

The current standard in high energy physics, C. The hand analysis, a table of who should win, and first numbers are in UAT.md, "B32k"; nothing is in Agda.

- *The guess*: C is as good as anything for one signal strength with known shapes. Once a nuisance ψ changes shapes in directions that the classifier does not see, and correlates with θ, C loses ½ log (J/J_C), which finer bins do not remove and which grows with N to a constant (0.39 in one toy model, 0.91 with the truth away from nominal). PAIRS wins if its own mismatch, e_φ and e_N cost less than that. PAIRS's loss there has **not** been computed.
- *Numbers, only if wanted* (the user prefers proofs): PAIRS with k = 1, 2, 3 outputs against C with K = 5 and 20 bins, exact posteriors, ψ hidden, truth at and away from nominal, N = 10 to 100. Start from `build/scratch/nominal_classifier.py` (not in git). *Done* when UAT.md has the table.
- *In Agda, after B32l*, easiest first: `append` (a head that sees C's counts and also PAIRS's outputs has a best loss at most C's: any model, any M), `ratio` (S/B is sufficient at every signal strength), `nominal` (finite data: the histogram keeps I_θθ and I_θψ, and loses only in I_ψψ).
- *Pitfall*: to say that PAIRS beats C needs a *lower* bound for C, so the two-sided bound of B31h-2 (`lower` in `UAT.Pairs.Sandwich`); `append` needs none.

### Other steps that could come next

None needs the numbers above. The user has not chosen among them.

1. *A lower bound for the per-datum rival L*, which sees ψ, beyond the linear-Gaussian model (`size-mean`, `growth`). Without it "PAIRS beats L" is conditional. Hard; the two-sided bound of B31h-2 is the way in (UAT.md, B32).
2. *A sharper constant*: Hoeffding's lemma in place of `tails` makes λ 4 times smaller. Self-contained; it helps the third term of the budget only.
3. *An example for `quality-kl` itself*, with qbs's measures, if cheap: `FeatureExample` is for the abstract form only.
4. *The spread over data sets in one run* (B31g): the goals speak of the mean over data sets.
5. *Profiled versions* of the three goals (B31p): settle first which loss a profile head is compared by.
6. *Measured training errors*: small networks, to see how e_φ, e_N and e_E fall with cost, and so which side of `crossing` they are on. No Agda.
7. *Higher-order differentiation and Taylor expansions*: separate the algebraic layer (differential algebras, truncated polynomial / jet rings $R[\varepsilon]/(\varepsilon^{n+1})$, and optionally Cartesian differential / tangent categories for the chain rule without explicit $n$-tensors or Faà di Bruno) from the analytic layer (uniform `o(‖h‖ⁿ)` remainder moduli, 1D `IsDerivative` → Taylor bridge via MVT/FTC, and convergence). Prototype first in a self-contained namespace with **no** `agda-reals` imports (so the interface can settle without repo overhead); once stable, extract the algebraic layer into a lightweight library depending only on `agda-logic` (plus stdlib, optionally `agda-categories`) for both `agda-reals` and `agda-nn` to consume, and keep the analytic remainder theorems in `agda-reals` (and `Deep` jet propagation / polarization in `agda-nn`).

### Later: largest entropy, in `stats/` (B31h-2b)

Needed for the one-coordinate theorem, and to bound S_N; not for the general one.

- *Why*: every bound of B31h-2 assumes it (`widest` in `Posterior`, or the loss of a normal head), and it is the hypothesis that qbs is nearest to giving.
- *Statement*: for a density p on ℝ with mean μ and finite variance v > 0, ∫ p log (1/p) ≤ ½ log (2πe v). Write it so that it gives exp (2h) ≤ spread after the constant 2πe is taken out, as `Posterior` has it.
- *By hand*: KL (p ‖ normal (μ, v)) ≥ 0 (qbs `KLDiv.KL-nonneg`), and −∫ p log normal = ½ log (2πv) + ½.
- *Done* when it is proved in `stats/`, with a normal law as the case of equality, or the lemmas missing in qbs are listed in UPSTREAM.md, "Requests" (one row is there already; the user makes the requests).
- *Read*: qbs `Continuous/KLDiv`, `Entropy`, `ExpFamilyGaussKL`; `UAT.Pairs.SandwichStatements`; "Limits and lessons" below, on signed values.
- *Pitfall*: qbs may lack the change of base measure between Lebesgue and a normal law in the form needed; look for that first.
- *Then*: h-2c (the marginal score, by parts), h-2e, h-2d (Stam). B32d, h and i are done (`rivals`, `UAT.Pairs.Rivals`).
- *Smaller, for 2g*: a mean-square curvature in place of the worst case K, which grows with M ("B31h-2g′" in UAT.md); a law of one datum that is not finite.

## Behind it: B30a in Agda, stability from sets of size M with no box (no nuisance)

The user's long-term goal (2026-12-30): any reasonably smooth log-likelihood, approximated by PAIRS to any precision. B30 in UAT.md ("Any smooth likelihood, to any precision, from one training size") has the statements and the hand proof; no Agda yet.
It gives an error 4 ε_k + η/M per datum at every N from training at one size M ≥ 16k² + 26k + 4: no box, no number of steps J, no factor k. The m + 1 version of `theorem-1` was considered and put behind this: its approximate form is worse by m² than that for 2m.

- *Statement first* (`UAT.Pairs.NoBoxStatements`, in `src/`): f, tω, data v₀ … v_k with all barycentric coordinates in [−1, 1] (the frame) and *Filling* for n = 2k + 4 as hypotheses. Then for M ≥ 4k² + 8k, f is within 2 (k + 2) δ/M of the affine function through the f vᵢ.
- *Done* when that is proved, with an example with k = 1 (data in [0, 1], tω x = x) where both hypotheses are discharged.
- *Read*: B30 in UAT.md; `UAT.Pairs.StableStatements` (`Defect`, `residual`, `NearlyAffine`), `UAT.Pairs.TuplesStable` (padding with copies, `HeadDefectAt`), `UAT.Pairs.AnySizeStatements`.
- *Pitfalls*: signs of the barycentric coordinates are not decided over the abstract field (split each as λ = (λ ⊔ 0) − ((− λ) ⊔ 0)); floors need `IsArchimedean` and are approximate; the bound on G = sup ∣g∣ needs some bound first, then iteration as in `box-stable`.
- *Then*: B30b with the certificate P, Q as a hypothesis; B30c from `uniform-loss`; *Filling* for k > 1 (Sperner); ε_k for smoother s; a hidden ψ, which B30 does not cover.

## Also ready, part of B31a: κ as an excess loss, without the posterior given the pool

Pushed on 2026-12-29: the bound N ε² + κ for a head trained at N, with ψ hidden and θ in any space. `Stats.Pairs.HeadAtN` (`head-loss` and the cases), `NewHead`, `HeadAtNMean*`, `NearCases` (`Near`: the hypothesis on the embedder, for each case).
Agreed with the user: finite bounds first, parametric in the errors of the embedder, of the head trained at M and of the head trained at N; then large-M and large-N limits where needed, with empirical laws for the neural errors if need be.

- *Why*: `head-loss` assumes that the posterior given the pool exists, and κ is the distance to it, which nobody can measure. What can be compared are the mean log-losses of heads.
- *Statement*: let the head's mean KL from the truth be at most κ above that of every other function of the pool (the same as for the mean log-loss: the entropy of the true posterior cancels). Then it is at most N ε² + κ, for any θ, with ψ hidden, with no assumption on the posterior given the pool.
- *By hand*: apply the hypothesis to the surrogate, which is a function of the pool (`HeadAtNMeanPool`: `U-head`) within N ε² of the truth (`HeadAtNMeanJoint`: `KL-U`). Short. With a class of heads in place of all functions of the pool: add what the class misses.
- *Then*: means over training runs. κ and ε random: E KL ≤ N E ε² + E κ, and the variance; ε from the loss at M through `trained-near` (compare `RandomJoined`).
- *Read*: `Stats.Pairs.HeadAtN`, `HeadAtNStatements`, `HeadAtNMean`, `HeadAtNMeanJoint`, `HeadAtNMeanPool`.
- *Pitfalls*: comparing two measures written differently hangs for minutes: state the lemma with the measures as variables and move it over with `subst₂` along `refl` (`At′` in `NearLinearHiddenMean`). Large case splits on concrete cuts exhaust the heap: put them in lemmas over variables (`NewHeadPoint`).
  `TrainedMean` needs `-c` or 2 GB.

Offered and put off (the user, 2026-12-29, "not now"): an index of all signatures, one generated file per module in `build/`, with a script to search it. Too large to read whole (0.8 MB for `src/` and `stats/`).

Small, from the linear-Gaussian model: log ∫ exp satisfies `Invariant` (in `stats/`, needs a translation-invariant measure on ℝⁿ), so that `eliminate` covers the marginal likelihood; how biased a head trained at M is at N when ψ has a prior of its own.
Then the constant ½ in B29c (Hoeffding's lemma), B29b (errors that are any function of θ) and f (the limit); the moments C, K₃, K₄ for an average over S independent sets, or a measured law; `TiltKL` (`SpreadStatements`), KL against its quadratic form for one posterior; then smooth models (Laplace, Bernstein–von Mises).

Left of B28: the limit itself (Bernstein–von Mises with an error bound; large), and several coordinates of θ at once.
Left of B26: `SmallSizesFail` (M ≤ m can fail; sums determine the data only up to ¬¬ over an abstract field, enough as ≤ is stable), and `Steady` for networks (from `UAT.Pairs.Newton`) and for
(x, x²), without which `trained-any` has no example with m > 1.
Then the rest of B25b, in `stats/`: T of `noBasis` as an instance of `connected-pairs-theorem`; needs that its image contains [−t, t] (intermediate values) and that the cube is chain-connected.

## After that

- B25c (ii), growth with N: an example with a loss bounded in N.
- B15, first part: a mean excess loss for a linear head trained by stochastic gradient descent on a frozen embedder: at most D²/(2γn) + γG²/2 above *the best linear head*, for the
  averaged weights. So K₂ in `joined-mean` and `hidden-mean` becomes that plus the best linear head's own excess over the posterior given the pool, which a nonlinear head need not
  have. The linear head bounds a nonlinear one only if that one's loss is no larger, which can be measured on held-out simulations. B17 (profiles) is the alternative.
- The bound at size N for a profiled nuisance, from `sup-topical`: settle first which posterior the head is compared with (B17).
- Small, from B24: one instance of all of `theorem-1-gauss`, with an embedder, a head and a prior that sees every θ; the paper's bivariate Gaussian.

0. An example for `joined-final` whose embedder loses something, so that both terms are positive (`SplitExample` has such an embedder, but its
   pool is one point). `FinalExample` has a sufficient embedder. The same for `grid-net-final`, which has no example at all.
1. An instance of `Stats.NuisanceSettled` with a nuisance: the Gaussian of `gauss-minimal` (UAT.md, B20f). B11c: a Gaussian
   satisfies `Regular`, so that `free-kl` is not a conditional result only; B20e: when is the factor through the pool measurable?
2. An example for `small-loss` whose error varies with the data, so that `mean-to-uniform` is used in earnest: the model of `PerfectExample`
   with a head off by e · min(x₁ + x₂, 1). B9 for infinitely many parameters. For B9a: an example with κ > 0, and that the log-ratio g of the evidences exists.
3. The goal, set by the user: a final theorem on how well PAIRS approximates the posterior or the profile
   likelihood ratio, (a) at the optimum and (b) after training (B14–B17; UAT.md, "The goal"). Smaller items of qbs's `plans/ExpFam.md`: histograms on average (97), the comparison with Barron–Sheu bases (98; B25b is its lower bound).
4. An example for `perfect-pairs` whose embedder is not the statistic itself, or with Gaussian data.
5. The first counterexample of UAT.md (k), ψ ~ N(0, τ²): η′ depends on N; needs a Gaussian integral.
   Also `Stats.Pairs.Processing` (data processing for KL), `ProcessingPoint`, `NewHead` and `NewHeadPoint`: general, could move to qbs.
6. Corollary 2 (⇒) for i.i.d. data without a nuisance (Koopman–Pitman–Darmois): large.
7. Possible, not planned (the user's question of 2026-12-27): why embedders with more outputs than data dimensions often
   generalise from pairs; B21 in UAT.md.
8. qbs: `make html` uses 2069 MiB in one process, at the cap; split it before the library grows.
   Here `make html` peaked at 1.8 GB before this branch: the guide imports most of `stats/`.

## Limits and lessons

- GitHub's Linux machine needs more heap than this one: a module that needs over 1.7 GB here can fail there. The peak resident size
  does not show it; check a heavy new module once with `-M1700M`, in place of `-M2G`, before a push.
- One process loads every interface that a module imports, so a list of the whole of `stats/` outgrows the heap: `Stats.Everything` no longer
  passed at 1700M with B9. It is now four roots, checked and written to HTML by separate processes: `Stats.Everything` (exact theorems),
  `Stats.EverythingTraining` (approximation and training), `Stats.EverythingLikelihood` (B29c and after; split off 2026-12-29, as the second needed over 1700M) and `Stats.Guide`. If one of them needs over 1700M, split it again.
  `Stats.Guide` links to the modules on training and `Almost*` without importing them, as it failed at 1700M with them (B23).
  Do the same for new modules; links need only that a root imports the module.
- `make -s live F=FILE` for the edits in between; for time and heap `agda --library-file=$PWD/build/libraries +RTS -M2G -c -RTS FILE`, for stats/ from inside `stats/`;
  one process at a time, two at most (8 GB machine).
  Look at GitHub's workflow results once, just before a commit, and fix failures in it; do not poll after a push. `make $PWD/build/libraries` writes the file.
- Heap exhausted: often a written term compared with one out of an instantiated parameterised module.
  State a lemma over a variable inside that module (qbs `KL-value`), or make proofs `abstract`.
- Look in the per-module logs (`_build/logs`) for failures of qbs's `make check`, not only its output.
- An integral of logarithms that a parameterised module defines (`logm` in `HiddenMarginal`) should be `abstract` there: unfolding it
  in `HiddenHead` exhausted the heap.
- `LossTheorem` peaks at 1.9 GB and `PerfectLaw` at 1.8 GB; `RandomJoined` and `RandomHidden` use 1720 MiB at 1700M. Add no imports to them.
- `make layout` wants every module of `stats/` in a root. To check one piece of work without another, use `cp -Rc` of the repository (keep every `_build`), delete the other's
  files, delete `build/libraries` and run `make $PWD/build/libraries`.
- For exact theorems about likelihood ratios use `agree-at`; it does not apply to approximate ones, as "within δ" is not a congruence.
- At the signed values of qbs, comparing terms with `1/[1+ m ]` in them can take minutes: prove such steps over
  an abstract field in `src/` first, as `tuple-transfer` in `UAT.Pairs.TuplesStable`.
- A conversion between a name and its expansion at signed values (`κ` against `e *S exp 3`) can exhaust the heap. Make such
  names `abstract` in a module over an abstract field (`UAT.Pairs.SmallArithmetic`), and prove conversions once for an abstract model
  (`Stats.Pairs.SmallExamplePair`).
- An inequality in terms of a concrete model's values (`τ x`, `l x`) ran past 100 s; as an abstract lemma over variables it is quick (`bound-var` in `GaussTheoremExample`).
- Two inequalities at signed values that are not written the same take minutes to compare. Wrap the bound in a record over the abstract field (`Closeness` in `UAT.Pairs.AnySize`): then only its arguments are compared.
- A hang can be a type error: between integrals of signed values, a `trans (sym e)` in the wrong direction made Agda unfold for minutes and
  reported nothing. Stub the body, then add the parts back under `timeout 100`.
- `where` definitions without a type signature inside an `abstract` block can exhaust the heap; Agda only warns
  (`MissingTypeSignatureForOpaque`). Write the signatures.
- `check-each.py` skips unchanged modules in a copy of the repository too, since its keys leave out the checkout's path (2026-12-28; until then a
  copy went through all of qbs, 20 min), and roots like any other module. So keep every `_build` when copying, `stats/_build` included, and delete only the interfaces to be rechecked.
- A `record` with `sixtyfour` in the type of a field exhausts the heap: use a product. `Val` is a function: write its arguments exactly as the target type does (90 s
  became 0.2 s). A proof that meets another module's private terms can take minutes: define the term again.
- The semiring solver on a false identity ran past 300 s with no error (a variable on one side only, instantiated to `0#`: write `con 0`).
- Exact numbers in a finite example (`UAT.Pairs.FeatureFractions`): decide them in ℕ, not with the ring solver. The heap ran out when Agda compared two mentions of one statement, not in the evaluation. What helped: `no-eta-equality` on the record of an element with its fraction,
  finite sums defined by copatterns, and comparisons as records over the two elements, not `T (boolean)`, in the types of lemmas.
- `touch` does not force a recheck, as Agda compares contents. Delete that module's own `.agdai`, named
  exactly: a wildcard on `Converse*` also matches `UAT/Graph/Converse`.
