# Next step

Read this first, then only the files named here. Rewrite it when a task is complete.
Last written 2026-12-27.

## Where things stand

- `main`, pushed: the 2 GB heap cap, pins agda-reals 89ab261 and qbs 608d81f, and now the heads for
  θ alone (`UAT.Exchange.Minimal`, `Stats.NuisanceHead`, `Stats.MaxExample`, `Stats.Pairs.Profile`).
- Under way, in this order: the Gaussian example below; a literate Agda guide to the PAIRS results
  with clickable HTML; Corollary 2 (⇐) with the spanning condition.
- agda-mlir (not on this machine) must move its agda-reals pin to 89ab261.

Goal: the theorems of "It Just Takes Two" (`lit/2605.07972v2.pdf`, not tracked), also with a
nuisance ψ integrated or profiled out, and for pools in any commutative monoid.

| Paper | No nuisance | ψ marginalised | ψ profiled | Any commutative monoid |
|---|---|---|---|---|
| Theorem 1 | `pairs-theorem` | `marginal-sums`, `marginal-joint` | `profile-sums`, `profile-joint` | `linked-theorem`; with ψ `one-size-minimal`, `small-sizes-minimal` |
| Minimality (M) shown in an example | yes | `gauss-minimal` | **open** | maximum: `Stats.MaxExample` |
| Corollary 2 (⇐) | contrasts only | open | open | – |
| Corollary 2 (⇒) | open, i.i.d. data only | false as stated, UAT.md (k) | – | – |
| Corollary 3 (any M ≥ 2) | `one-size` | any M ≥ 2m | any M ≥ 2m | `one-size-minimal` |

## Proposed next step: the Gaussian mean with its variance profiled out

`Stats.Pairs.Profile` assumes that s is minimal for the profile of θ (`ProfileMinimalAt`), and no
example shows yet that this can hold. Prove it for x ~ N(θ, σ²), σ² the nuisance, s = (x, x²), at
every size M, and then meet every hypothesis of `profile-joint` with the embedder (x, x²) on
[−2, 2], m = 2, M = 4, as `Stats.Pairs.GaussParabola` does for the marginal posterior.

By hand: let b = −½ log τ range over all reals, so τ = e^{−2b}, and Q(θ) = Σ(xᵢ − θ)². The likelihood
is e^{−Q(θ) τ − M b}. If Q(θ) = e^{2c(θ)} > 0, the shift b = c(θ) + u gives P(θ) = C e^{−M c(θ)}, with
C = sup_u e^{−e^{−2u} − M u}, 0 < C < ∞; so P(θ₀)/P(θ₁) = e^{−M (c(θ₀) − c(θ₁))}, at every M ≥ 1, even or
odd. Equal profile ratios give Q(θ₀) Q′(θ₁) = Q(θ₁) Q′(θ₀); both have leading coefficient M in θ, so
Q = Q′, hence equal Σx and Σx².

Pitfalls:
- Ψ must be closed under the shift: b takes every real value. With only two variances (as in
  `Stats.Pairs.GaussExample`) minimality may fail.
- If Q(θ) = 0 (all data equal to θ) then P(θ) = ∞. As θ is unbounded, use only θ with Q, Q′ > 0.

Done means: the statement and proof in `stats/Stats/Pairs/GaussProfile*.agda`, each module under
60 s and 2 GB; UAT.md (h) updated.

Read: `stats/Stats/Pairs/ProfileStatements.agda`, `GaussNuisanceStatements.agda`,
`GaussNuisance.agda`, `GaussArithmetic.agda` and `GaussParabola.agda` there, and
`lib/qbs/src/QBS/Inference/NuisanceStatements.agda` (`IsProfile`, `SameProfile`).

## After that

1. Corollary 2 (⇐), if the differences η(θ) − η(θ′) span ℝᵏ; the counterexamples of UAT.md (k) in Agda.
2. Corollary 2 (⇒) for i.i.d. data without a nuisance (Koopman–Pitman–Darmois): large.
3. Which monoids can occur (UAT.md (j)); the approximate form of Theorem 1 (UAT.md (b)).
4. qbs: `make html` uses 2069 MiB in one process, at the cap; split it before the library grows.

## Limits and lessons

- `agda --library-file=$PWD/build/libraries +RTS -M2G -c -RTS FILE`, for stats/ from inside `stats/`;
  one process at a time, two at most (8 GB machine). `make $PWD/build/libraries` writes the file.
- Heap exhausted: often a written term compared with one out of an instantiated parameterised module.
  State a lemma over a variable inside that module (qbs `KL-value`), or make proofs `abstract`.
- Look in the per-module logs (`_build/logs`) for failures of qbs's `make check`, not only its output.
