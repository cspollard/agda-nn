# UPSTREAM: lemmas for agda-reals

The ledger of what this repository could contribute to agda-reals (the
pinned submodule `lib/agda-reals`), and of what it has dropped because
agda-reals already had it. `make upstream` checks the ledger against
the code. The staging folder came here from
[agda-mlir](https://github.com/cspollard/agda-mlir) with the split
(2026-12-24, [UAT.md](UAT.md) §6), and serves both repositories: some of
the names under "Used by" and "Proposals" are modules of agda-mlir
(`AD.*`, `Linear.*`, `NN.*`, `Semantics.*`), which are not here.

## How it works

- **Staging.** A lemma that is only about agda-reals' structures (ordered
  Heyting fields, pseudo-orders, pseudo-ordered lattices, `∣_∣`, `Σ[<]`)
  goes in `src/Upstream/`, not in the module that first needs it. The
  staging modules mirror agda-reals': `Upstream.Derivative.MeanValue F L`
  is staged for `Data.Real.Abstract.Derivative.Theorems F L`, with the same
  parameters. Each module's header names its target.
- **Dependency rule.** `Upstream.*` imports only the standard library,
  agda-reals and `Upstream.*`, so a module can be pasted into its target
  as it is.
- **Names** follow agda-reals' conventions (`0<+0≤` beside its `0<+0<`,
  `x≤y⇒x⊔y≈y`), so that nothing is renamed on the way up.
- **The ledger.** Every staged lemma is one row of "Staged" below:
  name, staging module, target module, users, notes. Code that is a
  candidate but not yet separable goes under "Proposals" instead.
- **Requests** to agda-reals and qbs that are not staged proofs are listed under "Requests".
- **The check** (`make upstream`, `test/upstream.py`; on the
  [STYLE.md](docs/STYLE.md) checklist): the dependency rule; every
  staged name is in the ledger and every ledger row is in the code; every
  target module exists; and no staged name is already defined in its target. The last catches
  agda-reals gaining a lemma, for example after a submodule bump: then
  use agda-reals' lemma, delete ours, and move the row to "Already in
  agda-reals".
- **Upstreaming.** Never edit `lib/agda-reals` from this repository
  ([CLAUDE.md](CLAUDE.md)). Ask the user first; agda-reals is a separate
  project with its own maintainer. Offer a batch per target module, then bump
  the submodule, delete the staged copies, switch the imports to the
  target module (in agda-mlir too), and move the rows to "Upstreamed".

## Staged

| Name | Staged in | Target in agda-reals | Used by | Notes |
|---|---|---|---|---|
| `*1/[1+]-⊗≤` | `Upstream.Field.Modulus` | `Data.Real.Abstract.Field.Modulus` | `UAT.Act.Transfer`, `UAT.Act.Sigmoidal`, `UAT.Act.ReLULike`, `Upstream.Continuity.IntermediateValue` | c ≤ k ⇒ c · 1/[1+ n ⊗ k ] ≤ 1/[1+ n ]: a quantity bounded by a natural number is made small by the modulus n ⊗ k |
| `mvi-ε` | `Upstream.Derivative.MeanValue` | `Data.Real.Abstract.Derivative.Theorems` | `mvi` | IsDerivative l u g g′, ∣ g′ ∣ ≤ M on [ l , u ], x ≤ y there ⇒ ∣ g y − g x ∣ ≤ (M + 1/[1+ n ]) · (y − x), for every n; by induction on a grid, as in `Derivative.Increasing` |
| `mvi` | `Upstream.Derivative.MeanValue` | `Data.Real.Abstract.Derivative.Theorems` | `UAT.Act.DiffEst` (through `mvi-abs`) | the mean-value inequality ∣ g y − g x ∣ ≤ M · (y − x): the ε is dropped by the Archimedean property; agda-reals has only the local `derivative⇒lip` |
| `mvi-abs` | `Upstream.Derivative.MeanValue` | `Data.Real.Abstract.Derivative.Theorems` | `UAT.Act.DiffEst` | ∣ g y − g x ∣ ≤ M · ∣ y − x ∣ for any x, y ∈ [ l , u ] (¬¬ split on the order) |
| `antiderivative` | `Upstream.Derivative.Primitive` | `Data.Real.Abstract.Derivative.Theorems` | `UAT.Act.Smoothing` | Archimedean, Cauchy-complete: l < u and `IsUniformlyContinuous l u f` give G, respecting ≈, with `IsDerivative l u G f`; the limit of piecewise-linear primitives of step approximations (ramps `(z ⊔ 0) ⊓ h`), Cauchy by the local estimate and `Local.global` (a local Lipschitz bound is global; the grid induction of `mvi-ε`, refactored out of it) |
| `≤-lim` | `Upstream.Derivative.Primitive` | `Data.Real.Abstract.Archimedean` | `antiderivative` | x ≤ y + (1/[1+ j ] + 1/[1+ j ]) for every j ≥ J ⇒ x ≤ y |
| `riemann-est` | `Upstream.Derivative.Riemann` | `Data.Real.Abstract.Derivative.Theorems` | `UAT.Act.Smoothing` | `IsDerivative p q Q Q′`, n points x + c τ in [ p , q ] with ∣ τ ∣ ≤ 1/[1+ ω m ] ⇒ ∣ (Q (x + n τ) − Q x) − τ Σ_{c<n} Q′ (x + c τ) ∣ ≤ n · (1/[1+ m ] · ∣ τ ∣): a Riemann sum of the derivative approximates the increment (telescoping the cell estimates) |
| `Within-all⇒≈` | `Upstream.Complete` | `Data.Real.Abstract.Complete` | `UAT.Graph.WL` (`mp-wl`), `Upstream.Continuity.IntermediateValue` | in an Archimedean field, x within every 1/(n+1) of y ⇒ x ≈ y |
| `ucᴮ-resp` | `Upstream.Continuity.Box` | `Data.Real.Abstract.Continuity.Box` | `UAT.Pairs.Affine` | Archimedean: a function uniformly continuous on a box takes ≈ values at points of the box that are ≈ on the first d coordinates |
| `common-ℕ` | `Upstream.Continuity.Box` | `Data.Real.Abstract.Continuity.Box` | `UAT.Pairs.Connected`, `ucᴮ-common`, `gridᴮ-fine` | for finitely many i < d, a natural number serving each i gives one serving all, if a larger one serves too |
| `ucᴮ-common` | `Upstream.Continuity.Box` | `Data.Real.Abstract.Continuity.Box` | `UAT.Pairs.Connected` | finitely many functions uniformly continuous on a box have a common modulus |
| `gridᴮ` | `Upstream.Continuity.Box` | `Data.Real.Abstract.Continuity.Box` | `UAT.Pairs.Connected`, `UAT.Pairs.Onto` | the points x + j/(1+K) · (y − x) of the segment from x to y |
| `gridᴮ-start` | `Upstream.Continuity.Box` | `Data.Real.Abstract.Continuity.Box` | `UAT.Pairs.Connected`, `UAT.Pairs.Onto` | the point j = 0 is ≈ x |
| `gridᴮ-end` | `Upstream.Continuity.Box` | `Data.Real.Abstract.Continuity.Box` | `UAT.Pairs.Connected`, `UAT.Pairs.Onto` | the point j = 1+K is ≈ y |
| `gridᴮ-∈` | `Upstream.Continuity.Box` | `Data.Real.Abstract.Continuity.Box` | `UAT.Pairs.Connected`, `UAT.Pairs.Onto` | the points with j ≤ 1+K lie in any box containing x and y |
| `gridᴮ-fine` | `Upstream.Continuity.Box` | `Data.Real.Abstract.Continuity.Box` | `UAT.Pairs.Connected`, `UAT.Pairs.Onto` | Archimedean: for every m one K makes consecutive points of all such segments in a box 1/[1+ m ]-close |
| `Σ-weighted≤` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Act.Transfer`, `UAT.Pairs.Strict`, `UAT.Pairs.Newton`, `UAT.Pairs.Onto` | Σ ∣ w i ∣ ≤ C and ∣ v i ∣ ≤ t ⇒ ∣ Σ w i · v i ∣ ≤ C · t |
| `rows-bounded` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Pairs.Strict`, `UAT.Pairs.Newton`, `UAT.Pairs.Onto` | Archimedean: one natural number bounds the ℓ¹ norms of the first d rows of a matrix; uses `common-ℕ` |
| `choose<` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Pairs.Newton`, `UAT.Pairs.Layers`, `UAT.Pairs.Onto` | a value with a property for every i < p gives a sequence of them |
| `halves` | `Upstream.Series.Geometric` | `Data.Real.Abstract.Series.Convergence` | `UAT.Pairs.Newton`, `Upstream.Continuity.IntermediateValue` | 2⁻ⁿ, as 1/[1+ idx n ] with `idx` of `Inverse.Approx` |
| `halves≤` | `Upstream.Series.Geometric` | `Data.Real.Abstract.Series.Convergence` | `UAT.Pairs.Newton`, `Upstream.Continuity.IntermediateValue` | 2⁻ⁿ ≤ 1/[1+ n ] |
| `geometric-limit` | `Upstream.Series.Geometric` | `Data.Real.Abstract.Series.Convergence` | `UAT.Pairs.Newton`, `Upstream.Continuity.IntermediateValue` | Archimedean, Cauchy complete: ∣ s (n+1) − s n ∣ ≤ C · 2⁻ⁿ gives a limit l with ∣ s n − l ∣ ≤ 2C · 2⁻ⁿ |
| `derivative-cong` | `Upstream.Derivative.Slope` | `Data.Real.Abstract.Derivative.Theorems` | `nonzero-slope` | a function with a derivative on an interval respects ≈ there |
| `nonzero-slope` | `Upstream.Derivative.Slope` | `Data.Real.Abstract.Derivative.Theorems` | `UAT.Pairs.Bias` | Archimedean: a derivative on [ l , u ] and f x # f y there give a point s with f′ s # 0 (cotransitivity on the increments of a grid); uses `gridᴮ` |
| `uc-cong` | `Upstream.Continuity.IntermediateValue` | `Data.Real.Abstract.Continuity` | `UAT.Pairs.Onto` | Archimedean: a function uniformly continuous on [ l , u ] takes ≈ values at points of it that are ≈ (the interval form of `ucᴮ-resp`) |
| `uc-restrict` | `Upstream.Continuity.IntermediateValue` | `Data.Real.Abstract.Continuity` | `UAT.Pairs.Onto` | uniform continuity on an interval gives it on every interval inside |
| `uc-negate` | `Upstream.Continuity.IntermediateValue` | `Data.Real.Abstract.Continuity` | `total-ivt⁻` | the negation of a uniformly continuous function is uniformly continuous |
| `TotalOrder` | `Upstream.Continuity.IntermediateValue` | `Data.Real.Abstract.Inverse.Approx` | `total-ivt`, `UAT.Pairs.Onto` | the statement ∀ x y → (x ≤ y) ⊎ (y ≤ x), always taken as an argument |
| `total-ivt` | `Upstream.Continuity.IntermediateValue` | `Data.Real.Abstract.Inverse.Approx` | `UAT.Pairs.Onto` | Archimedean, Cauchy-complete, total order: f uniformly continuous on [ l , u ] and f l ≤ c ≤ f u give x there with f x ≈ c, by bisection and `geometric-limit` |
| `total-ivt⁻` | `Upstream.Continuity.IntermediateValue` | `Data.Real.Abstract.Inverse.Approx` | `UAT.Pairs.Onto` | the same for f u ≤ c ≤ f l |
| `HasSuprema` | `Upstream.Complete.Suprema` | `Data.Real.Abstract.Complete` | `shift-suprema` | the statement: every increasing sequence with an upper bound has a least one |
| `HasSuprema⁺` | `Upstream.Complete.Suprema` | `Data.Real.Abstract.Complete` | `Stats.Complete` | the same for sequences of non-negative numbers |
| `shift-suprema` | `Upstream.Complete.Suprema` | `Data.Real.Abstract.Complete` | `sup⇒complete` | the second gives the first |
| `sup⇒complete` | `Upstream.Complete.Suprema` | `Data.Real.Abstract.Complete` | `Stats.Complete` | `HasSuprema⁺` gives `IsCauchyComplete`; needs the lattice (running maxima), which the target module does not have as a parameter |
| `NonExpansive` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | `near-reindex` | W d x y ⇒ V d (f x) (f y), for relations W : A → Rel X w, "x is within d of y"; with it the record `IsDistance W`: reflexive, symmetric, transitive with d + e, monotone in d |
| `id-nonexpansive` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | – | the identity is non-expansive |
| `∘-nonexpansive` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | – | and for composites |
| `composite` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | – | errors add under composition: g non-expansive, f within ε of f′ and g within δ of g′ ⇒ g ∘ f within ε + δ of g′ ∘ f′ |
| `Near` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | `UAT.Pairs.Metric`, `Stats.Pairs.Distance`, `Stats.Pairs.DistanceFinal` | functions up to a constant: ∃ s, ∀ i, ∣ f i − (g i + s) ∣ ≤ d. A relation, as the supremum need not exist |
| `near-resp` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | `UAT.Pairs.Metric`, `Stats.Pairs.DistanceFinal` | respects ≈ |
| `near-pointwise` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | `Stats.Pairs.DistanceFinal` | with no constant |
| `near-refl` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | `UAT.Pairs.Metric`, `Stats.Pairs.Distance` | 0 ≤ d ⇒ Near d f f |
| `near-sym` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | `Stats.Pairs.DistanceFinal` | symmetric |
| `near-trans` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | `UAT.Pairs.Metric`, `Stats.Pairs.DistanceFinal` | transitive with d + e |
| `near-+` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | `UAT.Pairs.Metric`, `Stats.Pairs.Distance` | errors add over sums |
| `near-add` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | `UAT.Pairs.Metric`, `Stats.Pairs.DistanceFinal` | the same term added to both |
| `near-mono` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | `near-distance` | monotone in d |
| `near-distance` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | – | `IsDistance Near` |
| `near-zero` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | – | Near 0 f g ⇔ f and g differ by a constant |
| `near-reindex` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | – | f ↦ f ∘ t is non-expansive |
| `topical-near` | `Upstream.Field.Distance` | `Data.Real.Abstract.Field.Abs` | `UAT.Pairs.Metric`, `Stats.Pairs.Distance` | a map of functions, on a domain, that is monotone and commutes with adding a constant (the record `IsTopical`) does not expand `Near` |
| `DecidesOrder` | `Upstream.Field.Kernel` | `Data.Real.Abstract.Field.Properties` | `UAT.Pairs.BasisStatements` | ∀ x y → x ≤ y ⊎ y < x, a hypothesis |
| `search` | `Upstream.Field.Kernel` | `Data.Real.Abstract.Field.Properties` | `UAT.Pairs.BasisHat`, `UAT.Pairs.Basis` | below m, some index has P or every index has Q; only about ℕ |
| `Solution` | `Upstream.Field.Kernel` | `Data.Real.Abstract.Field.Properties` | `UAT.Pairs.Basis` | m equations in m + 1 unknowns: a solution with a coordinate 1 |
| `kernel` | `Upstream.Field.Kernel` | `Data.Real.Abstract.Field.Properties` | `UAT.Pairs.Basis` | DecidesOrder ⇒ every such system has a Solution, by elimination |

## Proposals

Not staged: each needs a decision, or more than moving code.

- **The rest of the approximation theory** (`UAT.PL.{Interval,Histogram,Product}`,
  `UAT.Poly.Ryser`): possibly more of
  `Data.Real.Abstract.Approximation` (UAT.md §6).
- **Derivative rules** (`AD.Body.Deriv.Prim`): add, mul, quotient, sqrt,
  sin, cos and max away from ties as `IsDerivative` facts. Separate the
  calculus from the AD path conditions (`Apart`, `Pos`, `NoTie`) first.
- **Lattice hypotheses** behind `LawfulDeriv` / `LawfulTies`
  (pseudo-ordered `_∨_`/`_∧_`; agda-reals states `∣x∣` with different
  hypotheses): an issue rather than code.
- **Higher-order differentiation / Taylor jets** (planned, two-stage):
  prototype the algebraic layer (differential algebras, truncated
  polynomial / jet rings, optionally Cartesian differential / tangent
  categories) in a self-contained namespace with no `agda-reals` imports;
  once settled, extract it to a lightweight library depending only on
  `agda-logic` (plus stdlib, optionally `agda-categories`), while the
  analytic layer (uniform `o(‖h‖ⁿ)` remainders, 1D `IsDerivative` → Taylor
  via MVT/FTC, convergence) belongs in `agda-reals`.
- *Not for agda-reals:* `UAT.Family` (`pick`, `drop`: ℕ-indexed
  families side by side) is about families, not reals; `¬¬-bind` and
  `¬¬-return` (`UAT.PL.Interval`) are covered by stdlib's `¬¬-Monad`.

## Requests

What this repository would like from the two libraries it builds on, but has not written or cannot write here: the list to
make requests from (the user, 2026-12-30). None has been sent. Checked by a search of the pinned
sources (agda-reals 89ab261, qbs c238297) on 2026-12-30; search again before sending. When one is sent, note the date
and the link; when it arrives with a new pin, move it to "Arrived" at the end of this section.
`make upstream` does not check this section.

### For qbs

| Request | Statement wanted | Needed for | What is there now |
|---|---|---|---|
| Largest entropy | for a density p on ℝ with finite variance v: ∫ p log (1/p) ≤ ½ log (2πe v) | B31h-2b: input 1 of `between`, `ceiling`, `pooled`, `reused` | `KLDiv.KL-nonneg`, `Entropy` and Gaussian densities, from which it should follow: p against the normal law with the same mean and variance |
| Integration by parts on ℝ | ∫ f′ g = − ∫ f g′ when f g vanishes at both ends and both integrals are finite | B31h-2c (the marginal score), B11c, the next two rows | on the half-line, from a certificate (`DerivBridge.OnHalfLine.glue-D`, used in `GaussMoment`) |
| Stam's inequality, one dimension | with J = ∫ (p′)²/p: ∫ p log (1/p) ≥ ½ log (2πe / J) | B31h-2d: input 2 of the same theorems, now a hypothesis (`sharpest`) | nothing. The largest of these |
| Poincaré's inequality for a Gaussian | Var g ≤ v ∫ (g′)² | B11c, an example that meets the hypotheses of `free-kl` | nothing |
| The posterior given a statistic | for a law with a density and a measurable statistic, a version of the law given the statistic, at least for data in ℝⁿ | `PoolPosterior`, a hypothesis of `split-law`, `best-head` | nothing; qbs's `plans/ExpFam.md` says that disintegration is not available for all quasi-Borel spaces, so only for a restricted class |
| Histograms as an exponential family | items 96 to 98 of qbs's `plans/ExpFam.md` | the comparison with Barron–Sheu bases (B25, B32) | planned there |

*Proofs to move there*, which are about qbs only:

| Module | What it has |
|---|---|
| `Stats.Complete` | `signed-complete`: the signed values are Cauchy complete |
| `Stats.Pairs.GibbsWithin`, `WithinGibbs`, `GibbsPoint` | the Gibbs variational inequality: KL (P ‖ Q) ≤ k if and only if exp (E_P f − k) ≤ E_Q (exp f) for every f with a finite mean under P and exp f under Q. Stated with this library's `Expectation`; the integrals are qbs's. Also `limit`, `cap-union`, `negExp-hp` and the bounds of `_⊓_` on cuts |
| `Stats.Pairs.LawExpectation` | `Ex-≤`, `Ex-ext`: `Ex` is monotone in the order of signed values. Private there: `FinT-*T`, `atSg-*T`, and `norm`, a test with the same values and one part 0 at each point |
| `Stats.Pairs.QualityIid` | `takeH`, `dropH`, `blockH`, `∫take`, `∫drop`, `∫block`: a block of n independent data from a law of mass 1 has the product law of its size. Also `recC-greatest` and `recC-scale` (1/(t a) = t⁻¹ (1/a), at 0 and ∞ too), private in `Stats.Pairs.QualityFloor` |
| `Stats.Pairs.Processing`, `ProcessingPoint` | data processing: KL (g P ‖ g Q) ≤ KL (P ‖ Q). qbs lists it as needing disintegration; this proof does not |
| `Stats.Pairs.AverageFreeBase` | expectations of signed tests, with (E g)² ≤ E g² |
| `Stats.Pairs.AverageLemmas` | facts about [0, ∞]: 2 a b ≤ a² + b², log⁻ m ≤ 1/m, ∫ f = 0 ⇒ ∫ f h = 0 |

*Not a lemma:* `make html` of qbs uses 2069 MiB in one process, over the cap; it should be split.

### For agda-reals

The staged lemmas above are the first request. Beyond them:

| Request | Statement wanted | Needed for | What is there now |
|---|---|---|---|
| Cancel a positive factor in ≤ | 0 < c → x c ≤ y c → x ≤ y | written three times: `*-cancel` in `UAT.Pairs.LinearHead`, `Smooth`, `SizeTransferLoss` | `*-cancelʳ`, for ≈ only |
| Add a non-negative term | 0 ≤ d → x ≤ x + d | `≤-addʳ` in `UAT.Pairs.ScalingSizes`, `UAT.Act.Smoothing` | the same, private in `Continuity.Bounded` |
| Weighted square of a sum | r s = 1, 0 ≤ r, 0 ≤ s → (x + y)² ≤ (1 + r) x² + (1 + s) y² | `young` in `UAT.Pairs.LinearHead`, with variants in `ScalingMeans` and `SizeTransferForms` | nothing |
| Sums over `Fin (m * n)` | Σ over pairs = double sum | `total-combine` in `UAT.Pairs.PowerLaw` | `Σ-swap`, for sums over ℕ. Only if agda-reals wants sums over `Fin` |
| Comparing numerals by computation | for fractions (p − m)/(1 + d) in the field: ≤ and ≈ decided by a comparison in ℕ | the numbers of finite examples; `UAT.Pairs.FeatureFractions`, which needs the ordered Heyting field only and could move as it is | the ring solver, which does not decide ≤ |
| Strict order of ℕ in the field | m < n → fromℕ m < fromℕ n | `lt` in `UAT.Pairs.RivalsExample` | `fromℕ-mono-≤` |
| Equal differences | y − x ≈ w − z → (x < y ⇔ z < w) | `exactly` in `UAT.Pairs.Rivals` | `x<y⇔0<y-x`, which gives it in two steps |
| Bounds for `erf` | −1 ≤ erf x ≤ 1, erf odd, and a bound for u (1 − erf u), u ≥ 0 | GELU as an instance of `gelu-uat` (`UAT.Act.Gated`), where Φ is a parameter | `Abstract.Erf` has the power series, with no bounds |
| Existence for ordinary differential equations | Picard–Lindelöf for a Lipschitz field | flows (UAT.md) | nothing |

*Already there, still copied here:* `0≤+` is `0≤+0≤`, `0≤*` is `0≤*0≤` and `*-monoˡ` is `*-mono-≤ˡ`. Use agda-reals' in new modules.

### Arrived

None yet.

## Already in agda-reals

Local copies dropped in favour of agda-reals' own, all in agda-mlir before
the split.

| Ours (deleted) | agda-reals | Dropped |
|---|---|---|
| `Algebra.Ordered.Lemmas.pos⇒#0` | `Data.Real.Abstract.Field.Properties.0<⇒#0` | 2026-12-19 |
| `Algebra.Ordered.Lemmas.nonneg+pos` | `Data.Real.Abstract.Field.Properties.0≤+0<` | 2026-12-19 |
| `Algebra.Ordered.Lemmas.nonneg+nonneg` | `Data.Real.Abstract.Field.Properties.0≤+0≤` | 2026-12-19 |

(`Algebra.Ordered.Lemmas` itself was deleted on 2026-12-19; its other
two lemmas are staged as `0<+0≤` and `*-cancelʳ`.)

## Upstreamed

Into agda-reals 712c155 (its M29), pinned here on 2026-12-25; the staged
copies and their modules are deleted. 63 lemmas, under the same
names. `Data.Real.Abstract.Order.Properties` has no module parameter, so
`≤⊎>-¬¬` and `¬¬-≤` now take the `IsPseudoOrder` as their first argument.
"Used by" is as it was, and names the modules of agda-mlir that must follow
when it moves its pin.

| Name | Was staged in | Now in | Used by |
|---|---|---|---|
| `0<+0≤` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `Linear.Sum.Ordered`, `NN.Loss.Def` |
| `*-cancelʳ` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `AD.Body.Lin.Adjoint`, `AD.Body.Deriv.Prim`, `NN.Softmax.Stable` |
| `≤⇒-≤0` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.PL.Interval` |
| `x[1-x]≤1` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.Poly.Bernstein` (`Var≤`) |
| `0<+⇒0<⊎0<` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `Upstream.Series.Base` (`0<Σ⇒0<`) |
| `0<*0<` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.Act.Leshno` |
| `⁻¹-anti-≤` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.Act.Logistic` |
| `convex` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.PL.Interval` |
| `0≤⇒∣x∣≈x` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Poly.Bernstein` |
| `≈0⇒∣∣≤` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Poly.Bernstein` (`bounded`) |
| `[y-x]²≈∣x-y∣²` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Poly.Bernstein` (`term-bound`) |
| `∣x-t⊓u∣≤` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.PL.Lattice` (`bound`) |
| `∣x⊓u-y⊓u∣≤` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Poly.Bernstein` (`stretch-close`) |
| `∣x⊔u-y⊔u∣≤` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.PL.Histogram` (`clamp-lip`) |
| `∣x-clamp∣≤` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Graph.MPNN` (`round`) |
| `∣-∣-tri` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Graph.MPNN` |
| `#0⇒0<∣x∣` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Act.Smooth` |
| `x⊔0-[-x]⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `UAT.Net.Deep` (`id-layer`, `max-layer`, `min-layer`) |
| `[-x]⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `UAT.Act.ReLULike` |
| `[c*x]⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `UAT.Act.ReLULike` |
| `x+[y-x]⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `UAT.Net.Deep` (`max-layer`) |
| `x-[x-y]⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `UAT.Net.Deep` (`min-layer`) |
| `x-x⊓y` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `cut-⊔0` |
| `[x⊔0-c]⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `cut-⊔0` |
| `cut-⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `Σ-cut-length` |
| `Σ-swap` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Net.Deep` (`aff-∘`) |
| `Σ-cut-length` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.PL.Lattice` (`Σᵛ-cut`) |
| `Σ-0*` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Net.Deep` (`constᵈ`), `Σ-δ` |
| `δ` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Net.Deep` (`coordᵈ`) |
| `Σ-δ` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Net.Deep` (`coordᵈ`) |
| `δ-refl` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Series` (`δ-perm`), `UAT.Poly.Ryser` |
| `δ-≢` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Series` (`δ-perm`), `UAT.Poly.Ryser` |
| `Σ-single≤` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Series` (`single-Σ`) |
| `Σ-const` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Act.Sigmoidal`, `Σ-bound-const` |
| `0<Σ⇒0<` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Act.Leshno` |
| `Σ-bound-const` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Act.Sigmoidal` |
| `Π[<_]_` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser`, `UAT.PL.Product`, `UAT.SetD` |
| `Π-cong<` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser`, `UAT.PL.Product` |
| `Π-cong` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser` |
| `Π-1` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser`, `UAT.PL.Product` |
| `Π-*` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser`, `Π-swap` |
| `Π-swap` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `Π-fiber` |
| `Π-nonneg` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.PL.Product` (`W-nonneg`), `Π-lip` |
| `Π-zero` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser`, `UAT.PL.Product` |
| `Π-δ` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.PL.Product`, `Π-fiber` |
| `Π-fiber` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser` (`sum-s`), `UAT.PL.Product` (`Σᵗ-W`) |
| `Π-∣∣≤` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `Π-lip` |
| `Π-lip` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.SetD` (`prod-uc`) |
| `x≤y⇒x⊔y≈y` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | `UAT.PL.Interval` (`relu-neg`) |
| `y≤x⇒x⊔y≈x` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | `UAT.PL.Interval` (`relu-pos`) |
| `x≤y⇒x⊓y≈x` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | `UAT.PL.Interval` |
| `y≤x⇒x⊓y≈y` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | — |
| `⊔-unique` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | `Semantics.Lawful.⊔≈∨` |
| `≤⊎>-¬¬` | `Upstream.Order.Properties` | `Data.Real.Abstract.Order.Properties` | `UAT.PL.Interval` |
| `¬¬-≤` | `Upstream.Order.Properties` | `Data.Real.Abstract.Order.Properties` | `UAT.PL.Interval` |
| `≤-shift` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Graph.Ref`, `UAT.Graph.ConverseNet` |
| `≤-shift⁻¹` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Graph.Ref` (`∣x-y∣≤⇐`) |
| `∣x-y∣≤⇐` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Graph.RefMP`, `UAT.Graph.ConverseNet` |
| `x≤x+y` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.Graph.Match`, `UAT.Graph.ConverseNet` |
| `x-y≤x` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.Graph.ConverseNet` |
| `x-y≤x-z+c` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.Graph.ConverseNet` |
| `⊔-mono-≤` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | `UAT.Graph.Match` |
| `⊓-mono-≤` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | `UAT.Graph.Match` |

Whole definitions moved too. Here the old modules re-export agda-reals', so
their names are unchanged:

| Module here | Now defined in agda-reals |
|---|---|
| `UAT.Base` (`Point`, `_∈ᴮ[_,_]`, `Close`, `IsUniformlyContinuousᴮ`, `Within`) | `Data.Real.Abstract.Continuity.Box` |
| `UAT.Family` (`_∷ᶠ_`) | `Data.Real.Abstract.Approximation.Family` |
| `UAT.PL.Lattice` | `Data.Real.Abstract.Approximation.Grid` |
| `UAT.Poly.Bernstein` | `Data.Real.Abstract.Approximation.Bernstein` |
