# Next step

Read this first, then only the files named here. Rewrite it when a task is complete.
Last written 2026-12-28.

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
- Merged on 2026-12-28, from `dev/final`, 21 new modules:
  - B13, one bound at size N for finitely many parameters (`UAT.Pairs.Final*`, `Stats.Pairs.Final*`: `joined-final`, `grid-final`,
    `histogram-final`; example `FinalExample`);
  - item 88, networks with a given number of outputs (`UAT.Pairs.HatNet`, `NetworkAlgebra`, `Stats.Pairs.Inputs`, `NetworkRatesStatements`,
    `NetworkGrid`, `NetworkHats`, `NetworkRates`, `NetworkFinal*`, `NetworkRatesExample`);
  - `PairsDefectOf` moved from `TrainedOptimal` to `TrainedStatements`, so that statements need not import proofs.
  UAT.md, README.md and the guide record them. The guide now opens with the four main theorems in plain words.
  `make profile` (145 modules, slowest 20 s), `make check-stats` (36 min) and `make docs-check` pass.
- agda-mlir (not on this machine) must move its agda-reals pin to 89ab261.

Goal: the theorems of "It Just Takes Two" (`lit/2605.07972v2.pdf`, not tracked), also with a
nuisance ψ integrated or profiled out, and for pools in any commutative monoid. PAIRS trains on θ only, so with a nuisance the columns with ψ are the ones
that apply; "No nuisance" is not PAIRS with (θ, ψ) in place of θ.

| Paper | No nuisance | ψ marginalised | ψ profiled | Any commutative monoid |
|---|---|---|---|---|
| Theorem 1 | `pairs-theorem` | `marginal-sums`, `marginal-joint` | `profile-sums`, `profile-joint` | `linked-theorem`; with ψ `one-size-minimal`, `small-sizes-minimal` |
| Minimality (M) shown in an example | `gauss-parabola-example` | `gauss-minimal` | `gauss-profile-minimal` | maximum: `Stats.MaxExample` |
| Corollary 2 (⇐), η spanning | `corollary-2-if` | `family-minimal`, `family-every-size` | open | – |
| Theorem 1 from almost every pair, continuous head | `almost-pairs` | next: B23 | open | – |
| Corollary 2 (⇒) | open, i.i.d. data only | false: `counterexample` | – | – |
| Theorem 1 from a training loss of 0, continuous head | `perfect-pairs`, `law-pairs` | open | open | – |
| Approximate, from a small training loss, any head, finitely many θ | `small-loss-pairs` | next: B22 | open | – |
| Approximate form, uniform error on pairs | `trained-pairs`, `approximate-pairs` | open | open | – |
| The same from sets of size M ≥ 2m | `trained-tuples`, `approximate-tuples` | open | open | – |
| Average form, mean square error on pairs | `average-bound`, `free-kl` (law not exhibited) | open | open | – |
| From the training loss, linear heads | `loss-sizes` (bounded likelihood ratios, head within a factor e) | open | open | – |
| Error split into the embedder's and the head's, any N, finitely many θ | `split-law`, `best-head` | – | – | – |
| Rates: (1 + m)ᵈ outputs, error L/(1 + m) | `grid-rates`, `histogram-rates`; networks `grid-net-rates`, `hat-net-rates` | – | – | – |
| One bound at size N from the excess losses, finitely many θ | `joined-final`, `grid-final`, `grid-net-final` | next: B22 | open | – |
| The same for random training | planned: B14 | planned: B14, after B22 | open | – |
| Pairs fail for k > p | `not-sufficient` | – | – | – |
| Corollary 3 (any M ≥ 2) | `one-size` | any M ≥ 2m | any M ≥ 2m | `one-size-minimal` |

## Next step: almost every pair, with a nuisance (B23)

Agreed with the user on 2026-12-28: this, then B22, then B14. The paper's (A4) says only that the head is right for almost every data set.
`almost-pairs` covers that without a nuisance. To prove with ψ integrated out: a head on θ alone, continuous in the pool, whose posterior is the marginal one
p(θ | xs) for almost every data set of size M ≥ 2m, is right for every one, so tω is marginally sufficient at M, and `marginal-sums` gives every size.
New ingredient: the marginal likelihood is continuous in the sum of t. It is if |ηⱼ(θ, ψ)| ≤ H(θ), as weights within a factor e^{±a} have integrals within it.
B22 needs the same lemma. Read `Stats.Pairs.Almost*`, `Marginal`, `MarginalStatements`, and qbs's `NuisanceStatements`.
Done means: the theorem, the lemma for bounded η, and UAT.md, README.md and the guide updated.

## Then: a nuisance that training does not observe (B22)

Chosen by the user on 2026-12-28: this before random training (B14), which must cover it too.
ψ is *global*, one value for a whole data set. **PAIRS never reveals ψ to a head: not when the embedder is pretrained on small sets, and not when the
head is trained at the final size N** (Algorithm 1 of the paper, stages 1 and 3). So the target of both is the marginal posterior p(θ | xs),
and it is not obvious that training on small sets works: the marginal likelihood does not split into a term for each datum, and a small set may say
too little about ψ. Taking (θ, ψ) as the parameter in `joined-final` does not answer this, as it needs heads trained on ψ. Do not propose it.
κ is the excess loss on θ at size M and κ_N that of q, also on θ alone, at size N.

To prove, for a family exp(⟨η(θ, ψ), t(x)⟩ − A(θ, ψ)) with Σⱼ |ηⱼ| ≤ H, finitely many θ and ψ, and training sets of size M ≥ 2m:
- *Hypothesis, strong minimality at M*: marginal log-ratios within δ at every θ give sums of t within λ δ, for data sets of size M.
- *Conclusion*: if the mean KL on θ at size M is at most κ, with 64 κ < c η² b (b the mass of the balls), then
  E KL(p(θ | xs) ‖ q) ≤ (N H ζ)² + κ_N, with ζ = 2 C_J λ η / m.
The five steps by hand are in UAT.md, "A nuisance that training does not observe", with an easier first case (`MarginalFamilyAt`, η′ spanning). Not yet checked in Agda: above all that the proof
of `small-loss` carries over to a marginal likelihood of M data (step 2).
Work: statements first (`Stats.Pairs.HiddenStatements`; the algebra, "integrating ψ out keeps the bound", in `src/UAT/Pairs/`), then a Sonnet agent.
Read `Stats.Pairs.MarginalStatements`, `TuplesTrainedStatements`, `SmallStatements`, `SplitStatements`, `FinalStatements`, and
`UAT.Pairs.TuplesStable`, `FinalStatements` (`kl-square`).
Done means: the theorem, an example with a real nuisance that meets strong minimality, and UAT.md, README.md and the guide updated.
Wanted with it: a counterexample, an embedder right for θ at size M and wrong at a larger N.

## Then: random training (B14), without and with a nuisance

State it once for any bound that holds run by run, then apply it to `joined-final` *and* to B22, where both stages of training see θ only.
H and λ of B22 belong to the model, so they are not random. In `joined-final` the excess losses κ (on pairs) and κ_N (at size N) are fixed numbers. After
training they are random: they depend on the initial weights, the simulations and the order of the batches. Let ω ~ R be all of that,
with R a law of mass 1. The trained tω, h and q, and so the divergence, depend on ω. To prove:
- *High probability.* If E_R κ_N(ω) ≤ K_N, and κ(ω) ≤ κ off a set of R-mass v, then for every t > 0, off a set of mass at most
  v + K_N/t: E KL(p ‖ q_ω) ≤ (N C_J 2η)² + t. This is `joined-final` at each ω and Markov's inequality.
  If only E_R κ(ω) ≤ K is known, v ≤ K/κ, by Markov again.
- *Mean.* If the hypotheses on pairs hold for almost every ω: E_R E KL(p ‖ q_ω) ≤ (N C_J 2η)² + K_N. On the bad set `joined-final` says
  nothing, so a mean over all ω needs a bound there, as a hypothesis.
C_J depends on ω through the box and the chains of tω: take one bound on it for all ω, as a hypothesis.
Pitfall: ω ↦ E KL(p ‖ q_ω) must be measurable; assume it (a morphism to WQ), as `KLIs` does for the divergence.
Work: statements first (`Stats.Pairs.RandomStatements`), then a Sonnet agent. Read `Stats.Pairs.FinalStatements`, `FinalRates`,
`NetworkFinalStatements`, `SmallUniform`, and qbs's `QBS.Inference.WeakLaw` (`markov-ge`, `chebyshev`); UAT.md, "The goal".
Done means: both theorems, each without a nuisance and with one that training does not observe, an example, and UAT.md, README.md and the guide updated.

## After that

0. An example for `joined-final` whose embedder loses something, so that both terms are positive (`SplitExample` has such an embedder, but its
   pool is one point). `FinalExample` has a sufficient embedder. The same for `grid-net-final`, which has no example at all.
1. An instance of `Stats.NuisanceSettled` with a nuisance: the Gaussian of `gauss-minimal` (UAT.md, B20f). B11c: a Gaussian
   satisfies `Regular`, so that `free-kl` is not a conditional result only; B20e: when is the factor through the pool measurable?
2. An example for `small-loss` whose error varies with the data, so that `mean-to-uniform` is used in earnest: the model of `PerfectExample`
   with a head off by e · min(x₁ + x₂, 1). B9 for infinitely many parameters. For B9a: an example with κ > 0, and that the log-ratio g of the evidences exists.
3. The goal, set by the user: a final theorem on how well PAIRS approximates the posterior or the profile
   likelihood ratio, (a) at the optimum and (b) after training (B14–B17; UAT.md, "The goal"). Smaller items of qbs's `plans/ExpFam.md`: histograms on average (97), the comparison with Barron–Sheu bases (98).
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
