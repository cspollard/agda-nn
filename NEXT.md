# Next step

Read this first, then only the files named here. Rewrite it when a task is complete.
Last written 2026-12-27.

## Where things stand

- `main` pins agda-reals 89ab261 and qbs 608d81f. Merged on 2026-12-27, from `dev/pairs-examples`:
  - the Gaussian mean with its variance profiled out (`Stats.Pairs.GaussProfile*`);
  - the guide `stats/Stats/Guide.lagda.md`, and `make html` for its clickable pages (`build/html/index.html`);
  - Corollary 2 (⇐) (`Stats.Pairs.MinimalStatements`, `Minimal`, `MarginalFamily`, `MinimalExample`, `KnownVariance`).
- qbs (`~/Math/qbs`, `main`): plans only, items 93 and 94 marked done, items 96–98 (histograms) added. No new pin is needed.
- agda-mlir (not on this machine) must move its agda-reals pin to 89ab261.

Goal: the theorems of "It Just Takes Two" (`lit/2605.07972v2.pdf`, not tracked), also with a
nuisance ψ integrated or profiled out, and for pools in any commutative monoid.

| Paper | No nuisance | ψ marginalised | ψ profiled | Any commutative monoid |
|---|---|---|---|---|
| Theorem 1 | `pairs-theorem` | `marginal-sums`, `marginal-joint` | `profile-sums`, `profile-joint` | `linked-theorem`; with ψ `one-size-minimal`, `small-sizes-minimal` |
| Minimality (M) shown in an example | `gauss-parabola-example` | `gauss-minimal` | `gauss-profile-minimal` | maximum: `Stats.MaxExample` |
| Corollary 2 (⇐), η spanning | `corollary-2-if` | `family-minimal`, `family-every-size` | open | – |
| Corollary 2 (⇒) | open, i.i.d. data only | false as stated, UAT.md (k) | – | – |
| Corollary 3 (any M ≥ 2) | `one-size` | any M ≥ 2m | any M ≥ 2m | `one-size-minimal` |

## Proposed next step: a counterexample to Corollary 2 (⇒) with a nuisance

The paper says that minimality (M) holds only if the marginal likelihood is an exponential family.
With a nuisance integrated out this is false (UAT.md (k), by hand). Prove the second counterexample
there, whose integral is a sum of two terms: x | θ, ψ ~ N(θψ, 1), ψ ∈ {1, 2} with weight ½ each, θ > 0.

Statement, for every size N ≥ 1, with s(x) = x and ρ the prior of ψ:
- `MarginalMinimalAt … (times ρ) s N`, and `MarginalSufficientAt … (times ρ) s N`;
- there are no η′ and A′ with `MarginalFamilyAt … ρ η′ s A′ N`, for any η′ : Pt Θ → Vec 1.

By hand: with S = Σx the marginal likelihood is h(x) G(θ, S), where
G = e^{θS − Nθ²/2} + e^{2θS − 2Nθ²}.
- Minimal: it is enough that Θ has two values with θ₁ ≥ 2θ₀ > 0. Then G(θ₁, S)/G(θ₀, S) increases strictly
  in S: in G(θ₁, S′) G(θ₀, S) − G(θ₁, S) G(θ₀, S′), S < S′, each of the four pairs of terms has an exponent
  a ∈ {θ₁, 2θ₁} from θ₁ and b ∈ {θ₀, 2θ₀} from θ₀ with a ≥ b, and one with a > b. For θ₁ close to θ₀ and
  Nθ² large it is not monotone, so do not try to prove it for all pairs.
- No exponential family: log G(θ₁, S) − log G(θ₀, S) would be affine in S. Its slopes as S → ±∞ are
  2(θ₁ − θ₀) and θ₁ − θ₀. The data must allow enough values of S, e.g. all numbers.

Done means: statement and proof in `stats/Stats/Pairs/`, each module under 60 s and 2 GB; UAT.md (k),
the guide ("What is not proved") and the table above updated.

Read: `stats/Stats/Pairs/MinimalStatements.agda`, `MarginalFamily.agda`, `KnownVariance.agda`,
`GaussExample.agda` (a prior on two points and its integral), `GaussNuisance.agda`.

## After that

1. The first counterexample of UAT.md (k), ψ ~ N(0, τ²): η′ depends on N. It would also be the first
   example of `MarginalFamilyAt` with a random nuisance; needs a Gaussian integral.
2. Corollary 2 (⇒) for i.i.d. data without a nuisance (Koopman–Pitman–Darmois): large.
3. Which monoids can occur (UAT.md (j)); the approximate form of Theorem 1 (UAT.md (b)).
4. Histograms as an approximating exponential family, against Barron–Sheu bases and learned embeddings:
   items 96–98 of qbs's `plans/ExpFam.md`; in qbs, with the grid of item 87.
5. qbs: `make html` uses 2069 MiB in one process, at the cap; split it before the library grows.
   Here `make html` peaks at 1.8 GB: the guide imports most of `stats/`.

## Limits and lessons

- `agda --library-file=$PWD/build/libraries +RTS -M2G -c -RTS FILE`, for stats/ from inside `stats/`;
  one process at a time, two at most (8 GB machine). `make $PWD/build/libraries` writes the file.
- Heap exhausted: often a written term compared with one out of an instantiated parameterised module.
  State a lemma over a variable inside that module (qbs `KL-value`), or make proofs `abstract`.
- Look in the per-module logs (`_build/logs`) for failures of qbs's `make check`, not only its output.
