# Next step

Read this first, then only the files named here. Rewrite it when a task is complete.
Last written 2026-12-28.

## Where things stand

- `main` pins agda-reals 89ab261 and qbs c238297. `lit/` is the user's: leave it alone.
- Of the plan "Approximation quality under PAIRS training" (UAT.md), steps B1–B14, B18–B20, B22 and B23 are done but for B11c and B20e, some for finitely many θ only.
  UAT.md has the record of each, README.md and the guide the results. The last three, of 2026-12-28:
  - B23, Theorem 1 from almost every pair with a nuisance (`Stats.Pairs.AlmostMarginal*`);
  - B22, one bound at size N with a nuisance that training does not observe (`Stats.Pairs.Hidden*`; counterexample `UAT.Pairs.HiddenFail`);
  - B14, both bounds at size N for random training (`Stats.Pairs.Random*`: `joined-high-probability`, `joined-mean`, `hidden-high-probability`, `hidden-mean`).
- `make check` and `make check-stats` skip every unchanged module, roots included, and list those over 60 s (`test/check_each_test.py` tests that).
  `make html` and `make profile` are not pre-commit checks (the user, 2026-12-28).
- The guide (`stats/Stats/Guide.lagda.md`) has a section "The paper's Theorem 1": every symbol, every assumption, the differences from the paper.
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
| Average form, mean square error on pairs | `average-bound`, `free-kl` (law not exhibited) | open | open | – |
| From the training loss, linear heads | `loss-sizes` (bounded likelihood ratios, head within a factor e) | open | open | – |
| Error split into the embedder's and the head's, any N, finitely many θ | `split-law`, `best-head` | – | – | – |
| Rates: (1 + m)ᵈ outputs, error L/(1 + m) | `grid-rates`, `histogram-rates`; networks `grid-net-rates`, `hat-net-rates` | – | – | – |
| One bound at size N from the excess losses, finitely many θ | `joined-final`, `grid-final`, `grid-net-final` | `near-final`, `hidden-final` | open | – |
| The same for random training | `joined-high-probability`, `joined-mean` | `hidden-high-probability`, `hidden-mean` | open | – |
| Pairs fail for k > p | `not-sufficient` | – | – | – |
| Theorem 1 fails for a head that is only measurable | `continuity-needed` | – | – | – |
| Corollary 3 (any M ≥ 2) | `one-size` | any M ≥ 2m | any M ≥ 2m | `one-size-minimal` |

## Next step (agreed with the user, 2026-12-28): B24, Theorem 1 in the paper's form

The plan, the hypotheses against the paper's and the routes: UAT.md, "Theorem 1 in the paper's form".
- Done: B24a to B24c, one theorem `theorem-1` (`Stats.Pairs.TheoremOneStatements`, `TheoremOne`): any likelihood p(x given θ, ψ), ψ integrated out and never shown to the head; mean excess loss 0 at one size M ≥ 2m, a head
  continuous in the pool, s minimal at M and sufficient at every N. Then tω is sufficient for θ at every N, the head is right on every set of size M, and s = A tω + b.
- Done: B24d, `continuity-needed` (`Stats.Pairs.MeasurableFail*`): without a continuous head the theorem is false, for a jointly measurable head that is right almost everywhere at sizes 1 and 2.
- Next, B24e: a nuisance with unbounded natural parameters. Statement: for a family in (θ, ψ), if ∫ e^{⟨η, T⟩ − M A} dρ is finite at the corners of a box around T, for each θ, its logarithm
  is continuous at T. So `ContinuousMarginal` holds for such a family. `bounded-continuous` is the special case of bounded η. Done when Agda has this, and a corollary that feeds `theorem-1`.
  Route, with no Hölder inequality: e^{r⟨η, h⟩} ≤ 1 − r + r e^{⟨η, h⟩} for 0 ≤ r ≤ 1, and e^{⟨η, h⟩} is at most the sum of its values at the corners; the same from T + rh back to T.
- Then B24f, an instance: a Gaussian mean whose precision is the nuisance, with a law of the precision that decays exponentially (the paper's Figure 1), in dimension 1.
- Read: UAT.md as above; `Stats.Pairs.TheoremOneStatements` (`ContinuousMarginal`), `Stats.Pairs.AlmostMarginalBounded` (the bounded case), `Stats.Pairs.GaussNuisance` (for B24f).

## After that

- B25 (agreed with the user, 2026-12-28), models that are only nearly exponential families; statements and hand proofs in UAT.md, "Models that are only nearly exponential families":
  - B25a, `hidden-final` for a likelihood within ε per datum of a family: E KL ≤ (N (H ζ + ε))² + κ_N. The shortest; read `Stats.Pairs.HiddenStatements` and `Hidden`;
  - B25b, for any k functions fixed in advance a model with one statistic that they miss by k^{−1/d}, while one trained output is exact;
  - B25c, growth with N: histograms on average, and an example with a loss bounded in N.
- B15, first part: a mean excess loss for a linear head trained by stochastic gradient descent on a frozen embedder: at most D²/(2γn) + γG²/2 above *the best linear head*, for the
  averaged weights. So K₂ in `joined-mean` and `hidden-mean` becomes that plus the best linear head's own excess over the posterior given the pool, which a nonlinear head need not
  have. The linear head bounds a nonlinear one only if that one's loss is no larger, which can be measured on held-out simulations. B17 (profiles) is the alternative.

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
  `Stats.Guide` links to the modules on training and `Almost*` without importing them, as it failed at 1700M with them (B23).
  Do the same for new modules; links need only that a root imports the module.
- `agda --library-file=$PWD/build/libraries +RTS -M2G -c -RTS FILE`, for stats/ from inside `stats/`;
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
- A hang can be a type error: between integrals of signed values, a `trans (sym e)` in the wrong direction made Agda unfold for minutes and
  reported nothing. Stub the body, then add the parts back under `timeout 100`.
- `where` definitions without a type signature inside an `abstract` block can exhaust the heap; Agda only warns
  (`MissingTypeSignatureForOpaque`). Write the signatures.
- `check-each.py` skips unchanged modules in a copy of the repository too, since its keys leave out the checkout's path (2026-12-28; until then a
  copy went through all of qbs, 20 min), and roots like any other module. So keep every `_build` when copying, `stats/_build` included, and delete only the interfaces to be rechecked.
- `touch` does not force a recheck, as Agda compares contents. Delete that module's own `.agdai`, named
  exactly: a wildcard on `Converse*` also matches `UAT/Graph/Converse`.
