# UAT plan: universal approximation theorems

Proposed 2026-12-19. This is the plan for proving universal
approximation theorems (UATs) for MLPs, deep sets, graph networks and
transformers, the architectures that
[agda-mlir](https://github.com/cspollard/agda-mlir) compiles, and the record
of how it was carried out. The proofs are in `src/UAT/`.

**What is not here.** This work was done inside agda-mlir and split off
on 2026-12-24 (§6). `UAT.Link.*`, which relates the networks to the
compiled ones, stays in agda-mlir. This document still describes it, so:
- "the compiler" is agda-mlir, and the modules `UAT.Link.*`, `NN.*`,
  `Semantics.*`, `Surface.*`, `Syntax.*` and `Linear.*` are there
  ([source](https://github.com/cspollard/agda-mlir/tree/main/src));
- "agda-mlir's PLAN.md" is [this file](https://github.com/cspollard/agda-mlir/blob/main/PLAN.md);
- the dated entries in §4 record what was run then, in that repository.
  Their `make test-*` and MNIST targets do not exist here, and their
  `make profile` totals cover all of agda-mlir.

Before any change read [CLAUDE.md](CLAUDE.md) and
[docs/STYLE.md](docs/STYLE.md). They are binding:
- no `with`, no `rewrite`, no instance arguments, no postulates;
- every module is `--without-K --safe`;
- type-checking stays within 2 GB of heap, and every module checks in
  under 60 s.

## 0. Where we are (2026-12-21)

Every phase, 0–8, is done, with links to the compiled networks for
phases 2–7 (`UAT.Link.*`, in agda-mlir). What remains open is listed
under "Next steps" below.

**Phase 0 is done.** It provides the setting, the network model and
the first statement, all type-checked:
- `UAT.Base`: points, boxes, ℓ∞ closeness, uniform continuity on a
  box with a modulus (`IsUniformlyContinuousᴮ`), approximation to
  1/[1+ n ] (`Within`), and `Universal`, the shape of every theorem.
- `UAT.Net.Shallow`: one-hidden-layer networks, their semantics for
  an activation σ, `relu x = x ⊔ 0`, and the statement
  `ReLU-UAT d l u : Set`.

**Phase 1 is done.** The one-dimensional theorem is proved:
- `UAT.PL.Interval` interpolates piecewise-linearly on a grid of step
  h = 1/[1+ M ], written with ramps relu (x − tₖ) − relu (x − tₖ₊₁) and
  so with no division. Its `bound` turns closeness to the grid values
  into an error bound.
- `UAT.ReLU.Interval` gives `relu-uat : IsArchimedean → ∀ l u →
  ReLU-UAT 1 l u`. Every uniformly continuous f on [l, u] is within
  1/[1+ n ] of a one-hidden-layer ReLU network of width
  2 + 2K·(1 + ω n), where u − l ≤ K and ω is f's modulus. No hypothesis
  l < u is needed.

**Phase 2 is done.** The theorem is about the networks agda-mlir compiles:
- `UAT.Link.MLP.mlp-link`: a `Shallow` network N gives parameters for
  `NN.MLP`'s `mlp₂` (batch 1, one output), whose reference semantics
  at the point p equals `⟦ N ⟧ˢ d relu p`, in any model with
  `LawfulDeriv` and `LawfulTies`.
- `mlp-universal` transfers any `ReLU-UAT d l u` to `mlp₂`, and
  `relu-uat-mlp` is phase 1's theorem for `NN.MLP`.
- The program's `relu` is its `max` with 0. Two new tie laws
  (`LawfulTies.⊔-ubˡ`, `⊔-ubʳ`: `max` is an upper bound) make it the
  lattice join (`Semantics.Lawful.⊔≈∨`). IEEE `maximumf` satisfies
  them away from NaN.

**Phase 3 is done, on the lattice route** (§4). `UAT.Net.Deep`
is done: deep networks (`Deep m D n`, D hidden layers), the embedding
of `Shallow`, networks side by side (`diag`, `∥`), composition of
affine maps and an appended layer (`∘ᵃ`, `snoc`), and the max, min and
identity of networks one layer deeper (`maxᵈ`, `minᵈ`, `padᵈ`), each
with its semantics. `UAT.PL.Lattice` is done: the Freudenthal hat
functions, their partition of unity and the interpolation error.
`UAT.ReLU.Box` is done: `relu-uat-box : IsArchimedean → ∀ d l u →
DeepReLU-UAT d (suc d) l u`, ReLU networks with d + 1 hidden layers are
universal on every box in Aᵈ. `UAT.Link.Deep` carries it to the
compiler: every `Deep` network is a stack of `NN.Layer` dense layers
with ReLU between them (`deep-link`), so `relu-uat-deep` holds for
those stacks with d + 1 hidden layers. Balanced trees of `maxᵈ` and
`minᵈ` give depth ⌈log₂(d+1)⌉ + 1 as well (`relu-uat-box-log`,
`relu-uat-deep-log`).

**Phase 4 is done** (including the link to the compiler, `UAT.Link.Set`, 2026-12-20). `UAT.Poly.Bernstein` proves Bernstein's
theorem on the unit box [0, 1]ᵈ with an explicit degree: `bernstein`
gives, for every uniformly continuous f and n, a degree m + 1, computed
from the modulus, a bound on f and d, at which the Bernstein polynomial
is within 1/[1+ n ] of f. `bernstein-box` extends it to every box
Πᵢ [lᵢ, uᵢ], with no division by uᵢ − lᵢ and no assumption lᵢ ≤ uᵢ.
`UAT.PL.Histogram` (`histogram`) puts every uniformly continuous
symmetric f of N elements of [l, u] in the deep-sets form ρ(Σᵢ φ xᵢ):
φ is a vector of soft counts (clamped ramps), and ρ is f composed with
a piecewise-linear decoder of order statistics. `UAT.Set` makes both
networks: `relu-deep-sets : IsArchimedean → ∀ N l u → l ≤ u →
DeepSets-UAT 1 N l u`, deep sets ρ(Σᵢ φ xᵢ) (`UAT.Net.Set`) with φ
exact at depth 1 and ρ from `relu-uat-box-log`, universal for the
uniformly continuous symmetric targets on [l, u]ᴺ. Every deep-sets
network is symmetric by construction (`⟦⟧ˢᵉᵗ-symmetric`). `UAT.SetD`
does elements in Aᵈ: `relu-deep-setsᵈ : IsArchimedean → ∀ d N l u →
DeepSetsᵈ-UAT d (suc ⌈log₂ (suc d)⌉ + 1) N l u`, with no hypothesis on
the box. It needs no decoder: product hats on N-tuples interpolate f,
Ryser's formula (`UAT.Poly.Ryser`) rewrites their symmetric sum as
signed products Πᵢ c(xᵢ) of exact scalar features, and one copy of
`relu-deep-sets` approximates the product Πᵢ zᵢ on [0, N]ᴺ.

**Phase 5 is done (2026-12-20).** Graphs with real features: n nodes,
edge features E v w in a box in Aᶜ, node features in a box in Aᵈ
(`UAT.Graph.Base`). The statement avoids colours of real features: the
targets are *message-passing targets* (`UAT.Graph.MPNN.MP`), R exact
rounds h′ v = G (E v w, h w)_{w<n} with G symmetric and uniformly
continuous, then a symmetric readout. `UAT.Net.Graph` has the networks
(`MPNN`: a deep set per round and output coordinate, then a deep-set
readout), invariant under relabelling by construction. `relu-mpnn :
IsArchimedean → ∀ c n lE uE d l u → MPNN-UAT c n lE uE d l u`: every
target is approximated by an MPNN with as many rounds, by induction
on rounds with `relu-deep-setsᵈ` at each, the states clamped back into
their boxes. `UAT.Graph.WL` defines colour refinement as a relation
(exact, no hashing) and proves the expressivity bound: MPNNs, and so
all message-passing targets, are constant on refinement classes
(`⟦⟧ᵍ-wl`, `mp-wl`). The converse is phase 8 (below), done 2026-12-21.

**Phase 6 is done (2026-12-20).** Transformers with mean-pooling attention
(W_Q = W_K = 0) are universal in the sup norm: `UAT.Transformer.Equivariant`
proves `relu-transformer-equivariant` for uniformly continuous equivariant
targets (marked deep sets, `relu-deep-setsᵈ`), `UAT.Transformer.Positional`
proves `relu-transformer-pos` for all uniformly continuous targets with
one-hot positions, and `UAT.Link.Transformer` carries both to the compiled
`NN.Transformer` models (`transformer-equivariant-nn`, `transformer-pos-nn`).
Hypotheses: `IsArchimedean` only (plus a well-formed box `l e ≤ u e` for the
positional one, and n > 0 in the compiled link). See "As built" in §4.

**Phase 7, steps 1–10 are done (2026-12-20): general activations, and their link to the compiler.**
`UAT.Act.Base` states `Shallow-UAT σ d l u` and `DeepUAT σ d D l u`
(`ReLU-UAT d` is `Shallow-UAT relu d`), with the σ-semantics
`⟦ N ⟧ᵈ⟨ σ ⟩` of phase 3's `Deep`; `⟦⟧ᵈ⟨relu⟩` shows that `⟦ N ⟧ᵈ` is
its instance, so phase 3 is untouched. It also has the hypotheses
`ApproxReLU σ` and `NonPoly σ`, and forward differences Δₕᵏ with
linearity, translation and dilation. `UAT.Act.Layer` and
`UAT.Act.Transfer` prove the transfer: if shallow σ-networks
approximate relu on every [−R, R] (σ respecting ≈), then
`DeepReLU-UAT d D l u → DeepUAT σ d D l u` at the same depth, and so
`ReLU-UAT d l u → Shallow-UAT σ d l u` and `DeepUAT σ d (suc ⌈log₂
(suc d)⌉) l u`. `UAT.Act.ReLULike` gives `ApproxReLU σ` for σ within a
constant of relu (one unit, no range bound) and for leaky ReLU (two
units, exactly). `UAT.Act.Sigmoidal` proves `Shallow-UAT σ 1 l u`
directly for bounded σ with limits 0 and 1 (staircases, no continuity),
hence `ApproxReLU σ`. Step 9 instantiates them (below).

Step 5 (`UAT.Act.Ridge`, with `Diff`, `Sum`, `RidgeSum`, `Shallow`):
`ridge-uat : IsArchimedean → ∀ σ → Cong σ → (∀ l u → Shallow-UAT σ 1 l u) →
∀ d l u → Shallow-UAT σ d l u`, so shallow universality in dimension one
gives it in every dimension. Bernstein polynomials on boxes (phase 4) are
sums of ridge powers c·(w·x + β)ᵏ (`RS`, `RS-Bernᴮ`; the product of two
ridge powers is such a sum by polarization, `UAT.Act.Diff.polar`), and
each ridge power is approximated by the one-dimensional theorem composed
with the form. Corollaries (`UAT.Act.Shallow`): `relu-uat-all :
IsArchimedean → ∀ d l u → ReLU-UAT d l u` (phase 0's statement in
full), and `shallow-uat : ApproxReLU σ → ∀ d l u → Shallow-UAT σ d l u`
with the ReLU-like, leaky and sigmoidal instances.
`UAT.Act.Diff` also proves the facts about Δₕᵏ that step 8 needs.

Step 6 (`UAT.Act.Smooth`, with `UAT.Act.DiffEst` and the staged
`Upstream.Derivative.MeanValue`): `smooth-uat : IsArchimedean → ∀ σ →
Cong σ → SmoothNonPoly σ → ∀ d l u → Shallow-UAT σ d l u`. Smooth
activations that are neither ReLU-like nor sigmoidal (sin, exp, Gaussian)
give universal shallow networks in every dimension. `SmoothNonPoly σ`:
for every k there are b, a radius 1/[1+ r ] and a chain σ = f 0, …, f k
of derivatives (agda-reals' `IsDerivative`) on [b − 1/[1+ r ], b +
1/[1+ r ]], with f k b # 0. The k-th difference in the weight is within
ε(δR)ᵏ of (δt)ᵏ f k b on ∣t∣ ≤ R, so a scaled copy is a (k+1)-unit
network within ε·Rᵏ/∣f k b∣ of tᵏ (`mono-approx`); step 5 was
refactored so that monomials are all it needs (`ApproxPow σ`,
`pow-uat`; `ridge-uat` is the corollary through `approx-pow`).

Step 7 and step 8 (`UAT.Act.Smoothing`, `Tower`, `SmoothApprox`, `Substitute`,
`UAT.Act.Leshno`, with `Upstream.Derivative.Primitive` and `Riemann`):
`leshno : IsArchimedean → IsCauchyComplete → ∀ σ → Cong σ → (∀ l u →
IsUniformlyContinuous l u σ) → NonPoly σ ⇔ (∀ d l u → Shallow-UAT σ d l u)`,
the constructive theorem of Leshno, Lin, Pinkus and Schocken: a σ that is
uniformly continuous on every interval gives universal shallow networks, in
every dimension, if and only if it is not a polynomial (`NonPoly σ`: for
every k some Δ[ k ] h σ x₀ # 0). The forward half `leshno-⇒` is
`UAT.Act.Smoothing.smoothing-uat`. The plan's B-spline convolution with a
Riemann integral is replaced by differences of antiderivatives (§4, "As
built, steps 7 and 8"); the one new analysis is the antiderivative of a
uniformly continuous function (`Upstream.Derivative.Primitive.antiderivative`),
which needs Cauchy completeness of the field: the only place in UAT that
does (a hypothesis, `IsCauchyComplete`). The converse `leshno-⇐ :
IsArchimedean → Shallow-UAT σ 1 0ᵖ 1ᵖ → NonPoly σ` (σ respecting ≈) was
done before steps 6 and 7, which it does not need.

Step 9 (concrete activations, `UAT.Act.{Rescale, Logistic, Piecewise, Gated,
SiLU, ELU, Softplus, ExpSmooth, SinSmooth}`), each corollary `Shallow-UAT σ d l u`
for every d, l, u (module parameters: F, L, and the structure named):
logistic, tanh, hard sigmoid (sigmoidal; `IsNaturalExp`, lattice); SiLU, GELU
(for any Φ with `SymGate`), ELU, softplus, leaky ReLU (ReLU-like or leaky); exp,
sin, cos (`smooth-nonpoly-∞`; `IsNaturalExp`, `IsTrig`). Softplus is stated for any
`IsLog` of the exponential (step 10), so it needs no completeness. Not done: Mish
and the Gaussian (§4, step 9).

Step 10 (`UAT.Link.{ActMLP, ActDeep, Activations}`, `NN.Activation`,
`Surface.Derived`): the links of phases 2 and 3 are generalised from relu to
any program activation f : `Body₁ s` (as `map₁` takes it) whose reference
semantics is an abstract σ (`sem : v ≈ x → ⟦ f ⟧ (v , tt) ≈ σ x`), in any
model with `LawfulReal` and `LawfulDeriv`: `ActMLP.Act.mlp-link` and
`mlp-universal` (from `Shallow-UAT σ d l u`), `ActDeep.Act.deep-link` and
`deep-universal` (from `DeepUAT σ d D l u`). The relu links are the instances
(`UAT.Link.MLP` and `Deep` keep their names and types; `mlp₂` and the stack
are the same terms as before). `UAT.Link.Activations` proves `sem` for the
compiler's logistic, tanh, SiLU, hard sigmoid, leaky ReLU, ELU, softplus, exp,
sin and cos, and with it `<name>-uat-mlp` (shallow, every dimension) and
`<name>-uat-deep` (⌈log₂ (d + 1)⌉ + 1 hidden layers). GELU, Mish and the Gaussian
have no program (no erf in the compiler).

**Phase 8 is done (2026-12-21): the WL converse.** The statement is
settled and type-checked in `UAT.Graph.Converse`; the necessity half
(`wl-modulus-mp`), R = 0 (`converse-0`), R > 0 given nets of the boxes
(`converse-net`, `UAT.Graph.ConverseNet`) and the grid nets
(`UAT.Graph.GridNet`) are proved, so `wl-converse` holds for every R
(§4, phase 8).

**The embedder half of PAIRS (2026-12-25; not a universal approximation
theorem).** `UAT.Pairs.Affine` (`pair⇒affine`, `pair⇒affineᵛ`): over an
Archimedean field, a uniformly continuous g on a box Πᵢ<d [lᵢ, uᵢ]
with lᵢ < uᵢ such that g y₁ + g y₂ depends only on y₁ + y₂ is affine;
it rescales the box to [−1, 1]ᵈ and applies agda-reals' Cauchy equation
on a box. `UAT.Pairs.Embedder` (`embedder-affine`): if the image of an
embedder tω is a box, the statistic tstar is uniformly continuous in tω
and sums of two embeddings determine sums of two statistics, then tstar
is affine in tω, so equal sums of embeddings give equal sums of
statistics at every sample size (`embedder-sum-sufficient`);
`embedder-affine-on-box` needs the image only to contain a box, and then
speaks of the data sent into it.
`UAT.Pairs.Connected` extends this to all data. The hypotheses are that
the image contains a box (`CoversBox`; tstar continuous in tω on the data
sent into it), and that every datum is joined to one sent into it by a
finite chain of steps, each moving the embedding by at most uᵢ − lᵢ in
coordinate i (`JoinedToBox`). Then tstar is affine in tω everywhere
(`joined-affine`), and equal sums of embeddings give equal sums of
statistics (`joined-sum-sufficient`). The chains exist if any two data are
joined by steps of at most 1/(n+1) for every n (`ChainConnected`), and so if
the data are parametrised by a box on which tω is uniformly continuous
(`FromBox`, `box-data-affine`; `network-affine` for a network on a box of
inputs). The sums alone need no continuity of tstar (`UAT.Pairs.Sizes`,
2026-12-26). Some connectedness is needed: for the data [0, 1] ∪ {10} and
tω x = x, nothing constrains tstar at 10. The
theorem is PAIRS (Wehenkel, Kagan, Heinrich and Pollard, 2026); its
statistical half is `QBS.Inference.PairsTheorem` in qbs, which assumes
the affine relation. Not done: an instance for the compiled networks.
On the same day the pin of agda-reals moved to 712c155, which took the
box continuity, the vertex sums and Bernstein polynomials and 63 staged
lemmas from here (§6).

**Pooling in any commutative monoid (2026-12-26; not a universal
approximation theorem).** `UAT.Exchange` asks when sufficiency on small
data sets gives sufficiency at every size, for an embedder t : X → M
pooled in a commutative monoid M. A posterior is only a relation between
data sets (`UAT.Exchange.Base`): an equivalence that ignores the order
of the data, and is a congruence for adding data. The statements are
types in `UAT.Exchange.Statements`.
- *The theorem* (`linked-theorem`): sufficiency up to size d gives it at
  size n if any two sets of size n with equal pools are linked by
  exchanges of at most d data. If common data can be cancelled, it is
  enough that they are linked once the same data are added to both
  (`stably-linked-theorem`). It is sharp for posteriors with this
  congruence (`sharp`).
- *When d = 2 is enough*: the embeddings are a submonoid
  (`submonoid-linked`); M is idempotent and the embeddings closed under
  the product (`idempotent-linked`); M is selective, such as the maximum
  on a total order, with no condition on t (`selective-linked`); a product
  of two such embedders (`product-linked`); sums in Aᵈ if the embeddings
  cover a box and the data are joined to it (`box-linked`,
  `box-sufficient`), without continuity, the Archimedean property,
  completeness or excluded middle.
- *When it is not*: `UAT.Exchange.Examples` has a cyclic group and an
  idempotent monoid where pairs fail at size 3.
- *Where the congruence comes from*: independent data
  (`independent-data`), or a minimal sufficient statistic with values in
  a commutative monoid (`minimal-congruent`).
- *The form of the statistic* (`affine-statistic`): with values in an
  abelian group, and if the embeddings are a submonoid, it is a
  homomorphism of the embedding times a constant. For sums this is the
  additive part of "affine".

**Which training sizes are enough (2026-12-26).** With t trained to be
sufficient on sets of size at most N, is it sufficient at every size?
Statements: `UAT.Exchange.SizeStatements`.
- *The criterion* (`criterion`): N is enough for every posterior that
  respects adding data if and only if any two sets of equal size with
  equal pools are linked by exchanges of at most N data. If common data
  can also be removed, as for independent data, it is enough that they
  are linked once the same data are added to both. If moreover xs and ys
  agree whenever k ≥ 1 copies of each do, as for independent data with
  positive likelihoods (`independent-rooted`), it is enough that some k
  copies of both are linked so. "Only if" is over all posteriors of the
  class; one posterior may need less.
- *One size* (`one-size`): for posteriors where common data can be
  removed, training at size N alone gives every size below it.
- *N = 1* is enough if and only if the pool determines the embeddings of
  the data up to order (`size-one`), as for one-hot embeddings.
- *Finitely many kinds of data* (`finite-data`): some N is enough, for
  every commutative monoid. This is a graded form of Rédei's theorem. The
  proof orders the vectors of counts lexicographically and uses Dickson's
  lemma (`UAT.Exchange.Dickson`); excluded middle is a hypothesis.
- *No N is enough for all*: for sums of the embeddings 0, 1 and N + 1,
  size N is not enough (`no-universal-size`), and for the embeddings 0
  and n! no size is (`no-size`).

**From one training size to every size (2026-12-26), in `stats/`.**
`join` (`Stats.Join`, statements in `Stats.JoinStatements`): data are
independent with positive likelihoods, and are pooled in any commutative
monoid. If the posterior of all parameters (θ, ψ) is exact at the single size
N, for one prior that sees every point, and equal pools are linked by
exchanges of at most N data (`RootLinked`), then the embedding is
sufficient at every size in every sense: equal posteriors and marginal posteriors under
every prior, equal profile likelihood ratios, and the factorisation of
Fisher and Neyman (qbs's `SufficientEverySense`).
- *One model* (`exact-up-to`, `join-model`): exact at N is the same as "the
  likelihood ratios do not change under exchanges of at most N data with the same
  pool", so N is enough for a model if that implies the same for all changes
  that keep the size and the pool. A particular model may need a smaller N than
  its embedding does for all models (`enough-for-all`).
- *No N for all* (`not-enough`, `Stats.JoinExample`): for every N there are three
  kinds of data, an embedding into ℕ and a two-point parameter with a posterior
  exact at N and an embedding that is not sufficient at N + 1.
- A head for θ alone is not covered, and that is what PAIRS trains if there is a nuisance ψ: see `Stats.Pairs.Marginal` below, and qbs's `Inference/Heads`, which needs
  all sizes from some size on, and joined points.

**The PAIRS theorem (2026-12-25), in the library `stats/`.**
`pairs-theorem` (`Stats.Pairs.Theorem`): for an exponential family over
any parameter space Θ, with η and A finite everywhere, an embedder that
is sufficient on sets of size 2 is sufficient on sets of every size.
*Sufficient at N* means that data sets of size N with equal sums of
embeddings have the same normalised posterior under every prior. The data
are independent given θ, and no nuisance is integrated out.
Hypotheses: the embeddings are a box with lᵢ < uᵢ. `pairs-theorem₂` needs
size 2 only for the priors with two atoms. If moreover the family is minimal
and the statistic is uniformly continuous in the embeddings, the statistic is
affine in the embedding (`statistic-affine`). Sufficiency at every size needs
neither.
`Stats.Pairs.Example` meets all the hypotheses for every family.
The image of a trained network is in general no box, so it may also only
contain one: `joined-pairs-theorem`, `connected-pairs-theorem`
and `box-data-pairs-theorem` have the hypotheses of `UAT.Pairs.Connected`
(`JoinedToBox`, `ChainConnected`, `FromBox`) in place of "the embeddings are
a box", and `pairs-theorem` is a special case of the first.
`Stats.Pairs.Shear` applies the last to (x, y) ↦ (x, x + y) on a square,
whose image is a parallelogram and no box (`shear-no-box`).
It applies `joined-affine` to ⟨η(θ₀) − η(θ₁), tstar⟩ for each pair of
parameters, at qbs's signed values, and qbs's `PosteriorContrast` passes
between posteriors and those products. Excluded middle is a hypothesis
(`lem₁`), as everywhere in qbs. `make check-stats` is separate from `make check`.

**Corollaries of the PAIRS theorem (2026-12-26), in `stats/`.** The
statements are types in `Stats.Pairs.CorollaryStatements`; the hypotheses on
an embedder are those of `joined-pairs-theorem`, in one type (`Regular`);
`RegularContinuous` adds that the statistic is uniformly continuous in it on
the data sent into the box, which the affine form asks.
- *One training size* (`smaller-size`, `one-size`): sufficient at M is
  sufficient at every N ≤ M, with no hypothesis on the embedder, since a datum
  added to both sets cancels. So one size M ≥ 2 is enough for every size
  (`one-size`), and with the continuity the statistic is affine in the
  embedding if the family is minimal (`one-size-affine`).
- *One prior* (`one-prior`, `one-size-one-prior`): sufficient at N under one
  prior μ is sufficient at N under every prior, if at size N the posteriors
  under μ are defined and μ sees every parameter (`Proper`). μ sees every
  parameter if it charges every neighbourhood of each (`charges-seen`;
  neighbourhoods as seen by η and A), or has an atom at each (`atoms-seen`).
  For two parameters δ_θ₀ + δ_θ₁ is proper (`pair-proper`).
- *Two embedders* (`same-class`): for a minimal family and two embedders that
  are `RegularContinuous`, the statistic is an affine function of each. The first is an affine function of the second if its
  matrix has a left inverse; without a condition this fails, since for the
  statistic x₁ both (x₁, x₂) and (x₁, x₂³) are sufficient. A left inverse
  exists only if the first has at most as many outputs as the statistic.
- *Networks* (`Stats.Pairs.NetworkCorollaries`): a network with a `PairsBox`,
  from any theorem of `Stats.Pairs.Network`, `Logistic` or `ReLU`, is
  `Regular` (`network-regular`). So all of the above holds for it
  (`network-one-size-one-prior`); the affine statistic asks for the
  continuity on the box besides (`network-regular-continuous`,
  `network-one-size-one-prior-affine`).

`Stats.Pairs.ExpContinuity` has the continuity of e^s that `charges-seen` needs.
Not done: that a named continuous prior, such as a Gaussian, charges every
neighbourhood; and deriving sufficiency from a global optimum of the loss.

**PAIRS without continuity (2026-12-26), item 90 of plan 07 in qbs.**
Sufficiency on sets of size 2 gives it at every size with no hypothesis on how
the statistic depends on the embedding. It needs only a box [l, u] in the
embeddings (lᵢ ≤ uᵢ will do) and every datum joined to it. (If only the sums
of m embeddings contain one, size 2m is enough: below.)
- `UAT.Pairs.Sizes`: `every-posterior`, for every posterior relation with a
  minimal sufficient sum, by `minimal-congruent` and `box-sufficient`;
  `pairs-to-lists` and `pairs-to-sums`, from sums of two statistics to sums of
  any number. The statistic need not be affine in the embedding (an additive
  function that is not linear is allowed).
- In `stats/`: `contains⇒sums` (`Stats.Pairs.Affine`), and then
  `pairs-theorem`, `joined-pairs-theorem`, `connected-pairs-theorem`,
  `box-data-pairs-theorem`, `PairsBox`, `one-size` and the network
  corollaries without continuity. What says that the statistic is affine
  keeps it: `statistic-affine`, `embedder-posteriors` and their `joined-`
  forms, `one-size-affine`, `same-class`.
- `Stats.Pairs.Unseen`: data in a square, the statistic the datum, the
  embedder its first coordinate, natural parameter (θ, 0). It is sufficient
  at every size (`unseen-theorem`), and the statistic is uniformly continuous
  in the embedding for no modulus (`unseen-discontinuous`), so the theorem as
  it was proved before did not cover it.

**PAIRS when only sums contain a box (2026-12-26), item 92 of plan 07 in
qbs.** An embedder with more outputs than the data have dimensions need not
contain a box in its image: (x, x²) traces a curve. The sums of m
embeddings can, and then sufficiency at one size M ≥ 2m gives it at every
size. The data must be chain-connected. Nothing is assumed of continuity of
the statistic.
- `UAT.Pairs.Tuples`: `tuples-linked` (two sets of equal size with equal
  pools are stably linked by exchanges of at most 2m data, if the sums of m
  embeddings cover a box and every m-tuple is joined to it), by `box-linked`
  with the m-tuples as data; `tuples-posterior`, for every posterior relation
  with a minimal sufficient sum; `tuples-connected`.
- `UAT.Pairs.Fold`: the strict derivative of the sum map
  (x₁, …, x_m) ↦ Σ φ xᵢ (`fold-strict`) is the Jacobians of φ at the m
  points side by side, so its image contains a box if that matrix has a right
  inverse (`fold-box`). This needs at most m p outputs for inputs of dimension
  p. `UAT.Pairs.Network` has the same for networks on a box of inputs
  (`sum-image`).
- In `stats/`: `tuple-pairs`, `tuple-one-prior`, `network-tuples` and
  `network-tuple-pairs` (`Stats.Pairs.Tuples`, statements in
  `Stats.Pairs.TupleStatements`). The right inverse of the Jacobians at m
  interior inputs is a hypothesis.
- `Stats.Pairs.Parabola`: inputs in [−2, 2], embedder and statistic
  x ↦ (x, x²), the statistic of a Gaussian with unknown mean and variance
  (the Gaussian family itself is not treated). The image contains no box
  (`parabola-no-box`), sums of two do (`parabola-box`), and sufficiency at
  size 4 gives every size (`parabola-theorem`).

**PAIRS with a nuisance integrated out (2026-12-26), item 91 of plan 07 in
qbs, in `stats/`.** The parameters are (θ, ψ) and only the posterior of θ is
asked for. *Marginally sufficient at N*: data sets of size N with equal sums
of embeddings give the same marginal posterior of θ under every prior of a
given family of joint priors. *Minimality of a statistic s for that
posterior* (equal marginal posteriors give equal sums of s) is a hypothesis
of the theorem, at one size M only: an integral can destroy it.
- `Stats.Pairs.Marginal` (statements in `Stats.Pairs.MarginalStatements`):
  `marginal-sums`, minimality of s at M ≥ 2m and marginal sufficiency of tω
  at M make sums of tω determine sums of s at every size (chain-connected
  data, sums of m embeddings containing a box); `marginal-every-size`, so tω
  is marginally sufficient at every size if s is; `marginal-joint`, if s is
  the statistic of the family, tω is sufficient for (θ, ψ) at every size;
  `joint-marginals`, sufficient for (θ, ψ) is sufficient for θ;
  `network-marginal`, for deep networks.
- `Stats.Pairs.GaussNuisance`: a Gaussian with unknown mean θ, its unknown
  variance integrated out. In the rate τ = 1/(2σ²) the density is
  e^{−τ(x−θ)² − b}, b a function of the nuisance. The priors are π(dθ) ρ(dψ)
  for one ρ and every π. If θ is unbounded both ways, τ ≥ 0 is not almost
  surely constant under ρ (`Spread`) and ∫ e^{−N b} dρ < ∞, then at size N the
  marginal posteriors determine Σx and Σx² (`gauss-minimal`). If τ is
  constant, Σx is enough (`gauss-known`), so (x, x²) is then not minimal
  if some data sets have equal Σx and different Σx². So with `Spread` and the
  moment, an embedder that is sufficient for the mean at one size M ≥ 2m
  determines Σx and Σx² at every size (`gauss-marginal`).
  `Stats.Pairs.GaussExample` meets the hypotheses on θ, ψ and ρ (whole numbers
  as means, two variances), and `Stats.Pairs.GaussParabola` all of them at
  once, with the embedder (x, x²) on [−2, 2], m = 2 and sets of 4. `GaussArithmetic`, `GaussIntegral` and
  `GaussWeight` are the arithmetic, two facts on integrals (a positive
  integrand, and a Chebyshev inequality without Fubini) and the marginal
  likelihood G.

**A head for θ alone, in any commutative monoid (2026-12-26), items 93 and
94 of plan 07 in qbs, in `src/UAT/Exchange` and `stats/`.** What a head
learns about θ is a relation ~ between data sets: "the same marginal
posterior of θ" or "the same profile likelihood ratios of θ". Neither is a
product over the data, so ~ need not respect adding or removing common data,
and `linked-theorem` does not apply to it. "Equal pools of s", for a
statistic s that is minimal for ~, does. Minimality is a hypothesis.
- `UAT.Exchange.Minimal`, for any relation ~ at all: `one-size-minimal`, if
  s has values in a cancellative monoid, is minimal for ~ at one size K ≥ d,
  and t is sufficient for ~ at K, the pool of t determines that of s at every
  size stably linked by exchanges of at most d data; `small-sizes-minimal`,
  for s in any commutative monoid, with minimality and sufficiency at all
  sizes up to d and linked pools; `from-statistic`, t is then sufficient for
  ~ wherever s is.
- `Stats.NuisanceHead` (statements in `Stats.NuisanceHeadStatements`): these
  for the marginal and the profile head. `marginal-every-sense` and
  `profile-every-sense`: if moreover the likelihoods are positive and s is
  sufficient for (θ, ψ), a head for θ alone, exact at one size, makes t
  sufficient in every sense at every size.
- `Stats.MaxExample`, a pool that is no sum: whole numbers pooled by the
  maximum, likelihood 1{x ≤ θ} w(ψ). The maximum is minimal for both heads at
  every size, so every embedder that is sufficient for either up to size d,
  with pools linked by exchanges of at most d data, determines the maximum
  (`profile-for-embedder`, `marginal-for-embedder`). `profile-met` and
  `marginal-met`: the hypotheses hold together, with d = 2.
- `Stats.Pairs.Profile` (statements in `Stats.Pairs.ProfileStatements`): for
  exponential families and sums, the profile version of
  `Stats.Pairs.Marginal`: `profile-sums`, `profile-every-size`,
  `profile-joint`, `joint-profiles`, `network-profile`. No prior occurs in
  them.
- `Stats.Pairs.GaussProfile` (2026-12-27; statements in
  `Stats.Pairs.GaussProfileStatements`): its minimality, for a Gaussian with
  unknown mean θ and every variance σ² > 0 allowed. `gauss-profile-minimal`:
  if θ is unbounded in both directions, the profile likelihood ratios
  determine Σx and Σx², at every size N. Replacing log σ by log σ + d turns
  the profile at one θ into that at another, so no supremum is computed. The
  profile is infinite at θ if all data equal θ, which the theorem allows.
  `Stats.Pairs.GaussProfileExample` meets all the hypotheses at once, with the
  embedder (x, x²), m = 2 and sets of 4. The slowest module takes 26 s.

**Corollary 2 of the paper, "if" (2026-12-27), in `stats/`** (statements in
`Stats.Pairs.MinimalStatements`). If the likelihood is an exponential family
in η with the per-datum statistic S, then ΣS is minimal sufficient at every
size.
- The paper asks that η is identifiable. That is not enough: for η = (φ, φ)
  with φ injective, on two parameter points, the statistic is not minimal at
  any size N ≥ 1 (`identifiable-not-enough`, `Stats.Pairs.MinimalExample`).
- `Stats.Pairs.Minimal`: it is enough that the differences η(θ₀) − η(θ₁) span
  ℝᵏ (`corollary-2-if`). That is the same as `Separates`
  (`spans-separates`, `separates-spans`), and it is needed if the sums of N
  statistics contain a box (`spanning-needed`).
- `Stats.Pairs.MarginalFamily`, with a nuisance of fixed prior ρ integrated
  out: if the *marginal* likelihood of N data is h(X) exp(⟨η′(θ), ΣS⟩ − A_N(θ)),
  as in the paper's (15), and η′ spans, then ΣS is minimal and sufficient for
  the marginal posterior (`family-minimal`, `family-sufficient`). So an embedder
  that is sufficient at one size M ≥ 2m is so at every size
  (`family-every-size`, with the same η′ at every size).
- Examples. (θ, τ) of a Gaussian spans if each takes two values
  (`gauss-spans`); `gauss-parabola-example` applies this with rates 1 and 2,
  without the normalising factor √τ. With known variance the hypothesis of the
  marginal version holds with S(x) = x (`Stats.Pairs.KnownVariance`): there is
  no example yet in which it holds and the nuisance is random.

**Corollary 2 of the paper, "only if", is false with a nuisance
(2026-12-27), in `stats/`** (`Stats.Pairs.ConverseStatements`; proofs in
`ConverseAlg`, `ConverseMinimal`, `ConverseFamily`, `ConverseExample`). The
model is x | θ, ψ ~ N(θψ, ½), with ψ equal to 1 or 2 with equal weight, and ψ
is integrated out.
- Σx is sufficient for θ at every size (`sufficient`), and minimal if θ takes
  two values θ₁ ≥ 2θ₀ > 0 (`minimal`). So (M) of the paper holds.
- At no size N ≥ 2 is the marginal likelihood of the form
  h(X) exp(⟨η′(θ), Σ S(xᵢ)⟩ − A(θ)), for any η′, any A, any h > 0 and any
  statistic S of any dimension (`no-family`). It is enough that the data take
  the values 0, u and 2u. (At N = 1 two parameter values always have that form.)
- `counterexample` is a closed model: θ is 1 or 2, and the data are all numbers.
  The first two results are for any space of parameters, so also for a
  continuous one. The modules take 14 to 23 s.

**Theorem 1 from almost every pair (2026-12-27), in `stats/`**
(`Stats.Pairs.AlmostStatements`; proofs in `AlmostLimit`, `Almost`,
`AlmostNull`). The paper assumes that the head gives the true posterior for
almost every data set of size 2, not for every one. A head is a log-weight on Θ
for each pooled embedding.
- If the head is continuous in the pooled embedding, and right on a dense set
  of data sets of size M, it is right on all of them, under every prior
  (`dense-head`), and tω is sufficient at size M (`dense-sufficient`). With
  M ≥ 2 and the hypotheses of `joined-pairs-theorem`, at every size
  (`dense-pairs`). *Dense* means: every data set has good ones as near as wanted
  in tω and in t*.
- If the distribution of the data has full support, the complement of a null
  set is dense (`null-dense`). So a continuous head that is right for almost
  every pair gives every size (`almost-pairs`).
- All of this also from one prior that sees every parameter
  (`one-prior-pairs`, `almost-one-prior-pairs`).
- The continuity of the head cannot be dropped for sets that are only dense: a
  dense set of pairs may contain no two with equal sums. Whether almost every
  pair is enough without it is open here. `Stats.Pairs.PerfectExample` has a law of full
  support (see "A perfect optimum" below). The modules take 14 to 20 s.

**The same with a nuisance that is never shown to the head (2026-12-28), in `stats/`**
(`Stats.Pairs.AlmostMarginalStatements`; proofs in `AlmostMarginal`, `AlmostMarginalBounded`, `AlmostMarginalNull`): step B23. The
model is a family in (θ, ψ), with any s-finite law of ψ given θ. The head is a log-weight on θ alone.
- *Every pair from almost every pair* (`almost-marginal`). If the head is continuous in the pool, and its posterior is the marginal
  posterior p(θ | xs) off a null set of a law of full support on data sets of size M, for each prior δ_θ₀ + δ_θ₁, it is right at
  every data set under every prior of θ, and tω is marginally sufficient at M. From one prior that sees every θ:
  `almost-one-prior-marginal`; from a dense set: `dense-marginal`, `one-prior-marginal`.
- *Every size* (`almost-marginal-pairs`). With the hypotheses of `marginal-joint` (sums of m embeddings contain a box, connected
  data, M ≥ 2m, t* marginally minimal at M), tω is sufficient at every size, for (θ, ψ) and for θ.
- *The new hypothesis* is that the logarithm of the marginal likelihood is continuous in Σ t*. It holds if, for each θ, the
  natural parameters are bounded in ψ and the marginal likelihoods are positive and finite (`bounded-continuous`): weights within a factor
  e^a have integrals within it (`logs-within`). It is not shown for unbounded ones, such as the Gaussian of
  `gauss-minimal`.
- *Example* (`AlmostMarginalExample`). θ and ψ are each 1 or 2, with the exponent 2θψt − θ²ψ² of the converse, and the statistic
  t = min(x, 1). The embedder is t itself and the head is right everywhere, so it shows only that the hypotheses can be met together.

The argument is the one without a nuisance, now stated for any weights in `Stats.Pairs.AlmostWeights`, which `Almost` uses too. The
modules take 15 to 31 s; `make check-stats` passes, and the heaviest of them at 1700M.

**Theorem 1 in the paper's form (2026-12-28), in `stats/`** (`Stats.Pairs.TheoremOneStatements`; proofs in `AffineFromSums`, `AlmostAny`,
`TheoremOne`, `OffNull`, and the algebra in `UAT.Pairs.SumsArithmetic`): steps B24a to B24c. The likelihood L x (θ, ψ) is any one, and ψ, integrated
out with any s-finite law given θ, is never shown to the head. s is the paper's t*.
- *The theorem* (`theorem-1`). Let the mean excess loss at one size M ≥ 2m be 0 under a law of full support, for one prior that sees every θ. Let s be
  minimal for the marginal posterior at M and sufficient at every size, and bounded on the m-sets sent into a box that the sums of m embeddings contain; let the data be chain-connected, and
  the head, the embedder and the log marginal likelihood continuous. Then tω is sufficient for θ at every size, the head is right on every set of size M under every prior
  of θ, and s = A tω + b. `theorem-1-right`: the same from a head that is right off a null set.
- *The parts*. `affine-from-sums-statement` (B24a) asks no continuity of s, only the bound. `one-dense` and `one-almost` (B24b) are `one-prior-marginal` and
  `almost-one-prior-marginal` for any likelihood and any notion of nearness of data.
- *Hypotheses, not results*: the continuity of the log marginal likelihood (derived in B24e for exponential families), and the minimality of s at M.
- *Example* (`TheoremOneExample`): the model of `AlmostMarginalExample`, with M = 2, m = 1 and s = tω, so it shows only that the hypotheses can be met together.

`make check` and `make check-stats` pass; each new module at 1700M too, in 15 to 22 s but for `TheoremOneExampleHyps` (50 s alone, near the limit: add nothing to it).

**Theorem 1 fails for a head that is only measurable (2026-12-28), in `stats/`** (`Stats.Pairs.MeasurableFailStatements`; proofs in `MeasurableFail`,
`MeasurableFailPosterior`, `MeasurableFailMeasurable`, `MeasurableFailNormal`; the arithmetic in `UAT.Pairs.AtomArithmetic` and `AtomField`): step B24d. The model is described in the plan below, at B24d.
- *The hypotheses hold* (`hypotheses-at-two`): all of `theorem-1-right` at M = 2 and m = 1 but `HeadContinuous`. The head is right at every pair of atoms, under every prior.
- *So do the paper's others* (`further`): s is sufficient and minimal at every size, and a second head is right at every atom at N = 1.
- *The conclusions fail* (`failure`): tω is not sufficient at size 3, and s is not affine in tω. The two data sets of size 3 consist of atoms, so they have positive probability.
- *So the continuity is needed* (`continuity-needed`): `theorem-1-right` without it is false, and this head is not continuous.
- *The heads are measurable* (`head-measurable`, `head₁-measurable`), jointly in the pool and θ. The pool is given as a difference of two points of [0, ∞].
- *The likelihood can be normalised* (`normalised`): for A θ = log Σₙ 2⁻⁽ⁿ⁺¹⁾ e^{θxₙ²}. The rest holds for any A.
- *Limits.* The law of x is discrete, with full support in [0, 1]. Whether a law with a density could replace the continuity of the head is open. The nuisance is idle: Ψ has two
  points, ψ is surely one of them, and the likelihood does not use it. That P has mass 1 is not stated; `Law` does not ask for it.

`make check` and `make check-stats` pass; the slowest new module, `MeasurableFailPosterior`, takes 31 s, and passes at 1700M.

**Theorem 1 with a nuisance that has no bounds (2026-12-28), in `stats/`** (`Stats.Pairs.UnboundedStatements`; proofs in `UnboundedContinuous`,
`UnboundedMarginal`, `UnboundedTheorem`; the arithmetic in `UAT.Pairs.UnboundedArithmetic`): step B24e. The model is an exponential family in (θ, ψ), Z(T) = ∫ e^{⟨η, T⟩ − M A} dρ_θ(ψ).
- *Continuity* (`corner-continuous`): if Z is finite at the 2ᵏ corners of a box around T and positive at T, then near T it is positive and finite, and log Z is continuous at T.
- *For data* (`corner-marginal`): if every θ and every data set of size M have such a box, which may depend on both, t is continuous and ρ_θ has positive mass, then the hypothesis
  `ContinuousMarginal` of `theorem-1` holds. That Z is positive is proved, from the positive mass.
- *Theorem 1* (`theorem-1-unbounded`): `theorem-1` for such a family, with these conditions in place of the continuity.
- *The old case* (`bounded-corner`): natural parameters bounded in ψ and finite marginal likelihoods meet the condition.
- A model with natural parameters that are really unbounded is in B24f, next.

`make check` and `make check-stats` pass; the slowest new module, `UnboundedMarginal`, takes 33 s, and passes at 1700M. `logOf` is abstract: unfolding a logarithm in a type exhausts the heap.

**Theorem 1 for a Gaussian mean with a hidden precision (2026-12-28), in `stats/`** (`Stats.Pairs.GaussTheoremStatements`; proofs in `GaussTheoremMoments`,
`GaussTheoremMarginal`, `GaussTheorem`; the example in `GaussTheoremLaw`, `GaussTheoremBound`, `GaussTheoremExample`; the arithmetic in `UAT.Pairs.GaussCornerArithmetic`): step B24f, in
dimension 1. The density is e^{−τ(x − θ)² − b}, with τ and b functions of ψ and one law ρ of ψ for every θ; t = s = (x, x²).
- *Theorem 1* (`theorem-1-gauss`): `theorem-1-unbounded` for this model. Minimality, sufficiency, positive mass, the corner condition and the continuity of the statistic are proved, from: means
  unbounded in both directions; τ ≥ 0; `Spread`; `ExpMoment`, ∫ e^{cτ − M b} dρ < ∞ for some c > 0; x continuous in the data.
- *The steps*: `gauss-corner`, `exp-moment`, `spread-mass`, `gauss-marginal-min`, `gauss-marginal-suff`, `value-continuity`. The hand proof held as written.
- *Example* (`gauss-unbounded-example`): τ = 1 + E with E exponential of rate 1, b = −½ log τ, so e^{−2b} = τ, as in the Gaussian density up to a constant factor. ρ is a probability, τ exceeds every
  K with positive probability, and `ExpMoment` holds at every M, with c = ¼.
- *Hypotheses, not results*: those on the embedder, the head, the training sets and the prior π of θ. As the means are unbounded, that π sees every θ is no longer a check of finitely many cases.
- *Not shown*: one instance of the whole theorem. The example is about ρ only; the unbounded means are in `gauss-example`. The paper's Gaussian is bivariate.

`make check` and `make check-stats` pass; the slowest new module, `GaussTheoremLaw`, takes 33 s; all pass at 1700M.

**A perfect optimum of the training loss gives every size (2026-12-27), in `stats/`** (`Stats.Pairs.PerfectStatements`;
proofs in `PerfectGibbs`, `Perfect`, `PerfectLaw`): step B8. The paper assumes that the head is right on pairs (A2, A4);
here both follow from the loss. The model is an exponential family, as in the record above.
- *Equality in Gibbs* (`kl-zero`). If Q has mass 1, ∫ ρ dQ = 1 and KL(ρ·Q ‖ Q) = 0, then ρ·Q = Q as measures, on any space. So the
  KL divergence from the true posterior to the head's is 0 exactly when they are equal (`zero-right`, `right-zero`).
- *The theorem* (`perfect-pairs`). Let the loss at a data set of size M ≥ 2 be that divergence, and let its mean under a law of
  full support be 0. If the head is continuous in the pool and tω satisfies `Regular`, tω is sufficient at every
  size. `perfect-head`: the head is then right on *every* data set of size M, under *every* prior.
- *At the law of the simulated data* (`PerfectLaw`). `kl-measurable`: the divergence is a measurable function of the data set, so
  that its mean makes sense; this is proved, not assumed. `law-support`: the marginal law has full support if the base measure
  has. `law-pairs` joins these.
- *Hypotheses to note.* Both posteriors must exist at every data set of the space, and the prior must see every parameter (qbs's
  `Seen`; an atom at each parameter is enough). `law` is the marginal law of the data only if the likelihood is normalised.
- *Example* (`PerfectExample`). Two parameters, a uniform against a truncated exponential law on [0, 1), and data sets of two. The
  head and the embedder are chosen exact, so this shows only that the hypotheses can be met together.

The loss is the mean KL divergence, so it is the training loss less its least possible value. A trained network does not reach 0:
that is B9, next.

**A small training loss on pairs gives every size (2026-12-27)** (`Stats.Pairs.SmallStatements`; proofs in `SmallUniform`,
`SmallPosterior`, `Small`; the algebra in `UAT.Pairs.SmallStatements` and `SmallSquare`): step B9, for finitely many parameters and
a head of any form. Let κ bound the mean of KL(true posterior ‖ head's) over pairs.
- *From a mean to every point* (`mean-to-uniform`). Let P be any measure, f any function and w f² ≤ G almost everywhere, with
  ∫ G dP ≤ K. If f stays within η/2 of v on a set of mass at least m, and 4 K < w η² m, then |v| ≤ η. No posteriors in it.
- *The theorem* (`small-loss`). If 64 κ < c η² m, the head is within η of the true log-likelihood ratio on *every* pair, and so
  (`small-loss-pairs`) `trained-pairs` bounds the KL divergence at every size N.
- *Hypotheses.* Off a null set of pairs, every true posterior gives every θ mass at least c, and the log of its ratio to the
  head's is at most 1. Around *every* pair there is a set of pairs of mass at least m on which the error moves by at most η/2 (`Balls`);
  `modulus-balls` derives this from a modulus of continuity. P is any measure on pairs, meant to be the law of the simulated ones.
- *Not assumed:* that the evidences exist (`evidence`) and that the loss is a measurable function (`kl-measurable`).
- *Example* (`SmallExample`). The model of `PerfectExample`, with a head off by a small constant at one parameter. Its loss is not 0
  (`loss-positive`), and `trained` gives η = 1. The error is the same at all data, so the sets of `Balls` are the whole space: this
  shows that the hypotheses can be met with κ > 0, but step 3 is used in its trivial case only.

Not proved: infinitely many parameters; `Balls` for a network, or in an example whose error varies with the data; that training
reaches a given κ. The bound is not a rate: that needs m as a function of η.

**The best head is the posterior given the pool (2026-12-27)** (`UAT.Pairs.SplitStatements`, `Stats.Pairs.SplitStatements`; proofs in
`UAT.Pairs.SplitAlgebra`, `Stats.Pairs.SplitParts`, `Split`, `SplitModel`): step B12, for finitely many parameters. Let p be the true
posterior given the data, r the posterior given the pool and q any head, a positive density on the parameters at each pool.
- *The split* (`split-law`). E KL(p ‖ q) = E KL(p ‖ r) + E KL(r ‖ q), in [0, ∞]: the first term is what the embedder loses, the
  second what the head loses. So r is the best head (`best-head`): E KL(p ‖ r) ≤ E KL(p ‖ q).
- *Consequences.* Two posteriors given the pool have E KL(r ‖ r′) = 0 if E KL(p ‖ r) is finite (`unique`). If p is a function of the
  pool, it is the posterior given the pool, and nothing is lost (`nothing-lost`).
- *Not assumed:* that any mean is finite (the plan asked for it), or that the divergences are measurable (`kl-exists`). The negative
  part of log (r/q) has mean at most 1 under r, so it cancels. The law need only be a finite measure.
- *Data sets of any size N* (`head-split`): the same with the head given by log-weights that are not normalised. The proof uses nothing
  about the model, so this is `split-law` in the form in which it will be used.
- *Hypothesis:* that r exists (`PoolPosterior`). It is a conditional expectation, which qbs does not have. `nothing-lost` gives it if
  the embedder is sufficient.
- *Example* (`SplitExample`, `loses`). One bit of data and an embedder that forgets it: E KL(p ‖ r) > 0, so every head has at least that
  mean divergence. It is degenerate: the pool is one point, so a head is one pair of numbers.

**Rates in the number of outputs (2026-12-27)** (`Stats.Pairs.RatesStatements`, proofs in `Stats.Pairs.Rates`; the grid is qbs's
`Inference/Grid`, items 87 and 96 of its `plans/ExpFam.md`): step B10; for networks see below. Let h = 1/(1 + m) and k = (1 + m)ᵈ.
- *The parameters* (`grid-rates`). Let θ have d measurable coordinates in [0, 1], and let s be L-Lipschitz in them, in the sup norm, for
  all data. The log-likelihoods at one parameter in each cell of a grid are an embedder with k outputs and error L h for each datum.
- *The data* (`histogram-rates`). Let x have d coordinates in [0, 1], and s be L-Lipschitz in them, for all θ. The indicators of the
  cells are such an embedder too. Its pool is a histogram.
- *So*, by B7: if the defect of tω on pairs is within η of that of every embedder with k outputs (`NearBest`), then under the box and
  chain hypotheses on tω, `Posteriors` and `NearlySufficientAt` hold with `chainEps J (8 L h + η)`, for every N.
- *How good.* The error is L k^{−1/d}, with d the smaller of the two dimensions if both apply. It is slow for large d. As KL ≤ (N ε)²,
  a fixed KL needs h of order 1/(N L). `fine-enough` of qbs: L h is below any ε > 0 for some m.

Not proved: `NearBest` for a trained network; better rates
for smoother s; a lower bound on k. `NearBest` compares with *all* maps D → Aᵏ, measurable or not. tω itself may have any number of outputs.

**One bound at size N (2026-12-28)** (`UAT.Pairs.FinalStatements`, `Stats.Pairs.FinalStatements`; proofs in `UAT.Pairs.FinalAlgebra`,
`Stats.Pairs.FinalMean`, `Final`, `FinalRates`): step B13, for finitely many parameters. It joins B5, B9, B10 and B12. Let P be the law
of data sets of size N, of mass 1, p the true posterior, r the posterior given the pool, and q any head with E KL(r ‖ q) ≤ κ_N.
- *From the embedder* (`separated-final`). If s is within ε per datum of a function linear in tω, then E KL(p ‖ q) ≤ (N ε)² + κ_N.
- *After training on pairs*, with C_J the constant of `trained-pairs`. ε = C_J δ for a defect δ (`defect-final`); C_J 2η for a head
  within η on every pair (`trained-final`), so also for a mean loss κ with 64 κ < c η² m (`loss-final`); and C_J (8ε + η) for an
  embedder within η of the best with k outputs, if k outputs allow ε (`near-best-final`).
- *The loss and the number of outputs together* (`joined-final`). k outputs with an error ε per datum allow a loss of (2ε)² on every
  pair (`least-loss`). So if the training loss is within κ of every loss that k outputs allow, and 64 ((2ε)² + κ) < c η² m, then
  E KL(p ‖ q) ≤ (N C_J 2η)² + κ_N. With k = (1 + m)ᵈ, ε = L/(1 + m) (`grid-final`, `histogram-final`).
- *The new lemma* (`kl-square`). If two log-weights on a finite set differ by at most e, up to a constant, the KL divergence of their
  posteriors is at most e². It replaces the step from measures to finite sums that the plan expected to be hard.
- *Example* (`FinalExample`, `error-bound`). All the hypotheses of `grid-final` hold together, at every N, with N independent data. Its
  embedder is sufficient, so the whole error is the head's, κ_N, and the first term is far above the truth. The heads are chosen, not
  trained, and the grid only serves to make ε small.

Not proved: that training reaches any κ or κ_N; that r exists (a hypothesis); infinitely many parameters; an example whose embedder
loses something. The laws of the pairs and of the data sets need not be related, so nothing is gained if they are.

**A nuisance that training does not observe (2026-12-28)** (`Stats.Pairs.HiddenStatements`; proofs in `HiddenLoss`, `HiddenNear`,
`HiddenMarginal`, `HiddenBound`, `HiddenSums`, `HiddenHead`, `Hidden`, and the algebra in `UAT.Pairs.HiddenNearAlgebra`): step B22, for finitely many θ,
any ψ and any law of ψ given θ. One ψ is shared by the whole data set; no head sees it, on small sets or at size N. The route is the one planned
under "A nuisance that training does not observe" below.
- *The bound* (`hidden-final`). Let the mean KL divergence from the marginal posterior to the head's be at most κ on sets of size M ≥ 2m, with
  64 κ < c e² b. Let the sum of t be strongly minimal at M: if the marginal ratios of θ at two data sets are within 2e, each coordinate of the sums is within w.
  Then, if Σⱼ |ηⱼ| ≤ H and the head used at size N has excess loss at most κ_N,
    E KL(p(θ | xs) ‖ q) ≤ (N H ζ)² + κ_N, with ζ = C_J w / m and C_J the constant of B6.
- *Its parts*: `set-loss` (a small loss puts the head within e of the marginal ratios on every set), `head-near` (then t is within ζ of an affine function
  of tω), `near-loss` and `near-final` (from there to size N).
- *Some such hypothesis is needed* (`UAT.Pairs.HiddenFail`): an embedder that is right for θ on sets of up to 2 data (`small`) and wrong on 3 (`large`), though its
  values fill every box (`fills`). The two laws of ψ have the same first two moments and not the same third.
- *Example* (`HiddenExample`; parts in `HiddenExampleModel`, `HiddenExampleMinimal`, `HiddenExampleBounds`, `HiddenExampleTraining`). Gaussian data with mean θψ, θ = 1 or 3,
  ψ = 1 or 2, and the statistic min(x, 1), which is strongly minimal on pairs as 3 > 2 · 1. All the hypotheses hold at every N. The embedder is the
  statistic itself and the head is exact (κ = 0), not trained, and the data sets are drawn from uniform laws, not from the model.
- *Hypotheses, not results*: that training reaches κ and κ_N; that the posterior given the pool exists; strong minimality, except in the example.

The modules take 14 to 50 s. `logm` in `HiddenMarginal` is abstract: otherwise Agda compares its values by unfolding the integrals, and
`HiddenHead` runs out of heap.

**Random training (2026-12-28)** (`Stats.Pairs.RandomStatements`, `RandomFinalStatements`, `RandomJoinedStatements`, `RandomHiddenStatements`; proofs in
`Random`, `RandomFinal`, `RandomJoined`, `RandomHidden`, `RandomHiddenFinal`): step B14, for finitely many θ. A point ω is everything random in one run of
training: the initial weights, the simulated data, the order of the batches. The embedder and both heads depend on ω; the model and the laws of the
data do not.
- *For any bound that holds run by run* (`Random`): if loss ≤ β + excess at every good run, then loss ≤ β + τ but for runs of mass at most
  v + E(excess)/τ, with v the mass of the bad ones (`high-probability`); the same from the mean and the variance of the excess, by Chebyshev's inequality; and
  E(loss) ≤ β + E(excess) if almost every run is good.
- *Without a nuisance* (`joined-high-probability`, `joined-mean`), from B13. Let the excess loss on pairs have mean at most K₁ and that at size N mean at
  most K₂, and let the other hypotheses hold but for runs of mass v, with the same constants. Then
    E KL(p(θ | xs) ‖ q) ≤ β + τ but for runs of mass at most v + K₁/κ + K₂/τ,
  with β = (N C_J 2e)² and κ as in `joined-final`. If almost every run meets the hypotheses, κ included, the mean over runs is at most β + K₂.
- *With a nuisance that training does not observe* (`hidden-high-probability`, `hidden-mean`), from B22: the same with β = (N H ζ)², and the loss on
  small sets in place of the excess on pairs.
- *Example* (`RandomExample`): two runs of masses 3/4 and 1/4 where the first bound is an equality (`large`), so it cannot be improved. It has no
  networks in it; no example meets the hypotheses of the other four.
- *Hypotheses, not results*: any value of K₁, K₂ or v for a training method (B15, B16), and that the losses are measurable in ω.

`RandomJoined` and `RandomHidden` need 1.7 GB, so `RandomHiddenFinal`, which puts `hidden-final` in at every run, is a module of its own.

**A nearly exponential family with a hidden nuisance (2026-12-29)** (`Stats.Pairs.NearlyStatements`; proofs in `NearlyMarginal` and `Nearly`,
arithmetic in `UAT.Pairs.NearlyArithmetic`): step B25a, for finitely many θ. The true log-likelihood of a datum is within ε, at every (θ, ψ),
of ⟨η, t x⟩ − A plus a function c of the datum (`Close`). Training and the posteriors are those of the true marginal likelihood.
- *The bound* (`nearly-hidden-final`). The hypotheses of `hidden-final`, with `StrongMinimal` asked of the family's marginals at
  2 (e + 2Mε) and with w ≥ 0. Then
    E KL(p(θ | xs) ‖ q) ≤ (N (H ζ + ε))² + κ_N, with ζ = C_J w / m.
- *Its parts*: `marginal-near` (the true log marginals at size N are within Nε of the family's plus Σ c), `nearly-loss` and `nearly-final`
  (from `StatisticNear ζ` to size N). `set-loss` and `head-near` are used as they are, as planned.
- *One hypothesis more than planned*: w ≥ 0 (ζ ≥ 0 in `nearly-loss` and `nearly-final`). With no statistic (k = 0) `StrongMinimal` and
  `StatisticNear` hold for every w and ζ, and a negative one could cancel Nε, which would make the bound false (by hand, not formalised). For ε = 0 the square hides the sign.
- *Example* (`NearlyExample`; parts in `NearlyExampleModel`, `NearlyExampleBounds`, `NearlyExampleLogs`, `NearlyExampleLoss`, `NearlyExampleNumbers`,
  `NearlyExampleTraining`). The model of `HiddenExample` with ε (t x)² added to the exponent at θ = 3, ψ = 2; the embedder is still t, the head
  the unperturbed model's, and ε = γ / 64 with γ a lower bound of the posterior masses, so ε > 0 (`0<ε`). Its loss is at most (2ε)².
- *Not proved in the example*: that the loss is not 0, or that the perturbation or ψ changes a posterior. The embedder is chosen, not trained,
  and the data sets are drawn from uniform laws, not from the model.
- *Pitfalls*: a `record` with `sixtyfour` in the type of a field exhausts the heap (in the positivity check); and writing out again the types of
  the facts of `choose` took over 30 s, so `NearlyExampleNumbers` keeps them as one product. `Val` is a function: a proof of `KLAt` whose value was not written with
  `truth` and `guess` themselves took 90 s, and written with them 0.2 s (`kl-at`). A bound of the parameters taken from another module, whose
  proof used its own private terms, took 150 s.

**No fixed basis is good for every model (2026-12-29)** (`UAT.Pairs.BasisStatements`, `Basis`, `BasisHat`; the linear system in `Upstream.Field.Kernel`): step B25b,
the part in `src/`. `noBasis`: for any k functions φ on [0, 1]ᵈ and (1 + g)ᵈ ≥ k + 2 there is a T, 1-Lipschitz in the sup norm, such that every b + ⟨w, Σ φ⟩ misses Σ T
by at least N t on some data set of size N in the cube, t = 1/(2g), for every N. T takes the values t and −t. One hypothesis more than planned: the order is decidable
(`DecidesOrder`), which `stats/` has from excluded middle. *Not done*: the instance in `stats/`, for which the image of T has to contain [−t, t].

**Errors as a distance (2026-12-29)** (`Upstream.Field.Distance`; statements `UAT.Pairs.MetricStatements`, `Stats.Pairs.MetricStatements`; proofs `UAT.Pairs.Metric`,
`Stats.Pairs.Distance`; use `Stats.Pairs.DistanceFinal`). Asked for by the user, to give the estimates identities and composition.
- *The layer*. `Near d f g`: f is within d of g + s for some constant s. It is a distance (`near-distance`), stated as a relation because a supremum need not exist.
  Steps of an estimate are non-expansive maps, closed under composition, and errors add (`composite`). A map on a domain that is monotone and commutes with constants (`IsTopical`)
  is non-expansive (`topical-near`). Integrating ψ out is topical (`marginal-topical`), and so is the supremum over ψ (`sup-topical`).
  `budget`: errors ε and ζ per datum give N (ε + ζ) after any topical map. `kl-loss`, `kl-final`: a distance e gives E KL ≤ e², once, at the end.
- *The bound* (`distance-loss`, `distance-final`): `nearly-loss` and `nearly-final` without the family's marginals ℓ at size N and the hypothesis `Marginals ℓ`.
  `nearly-final` follows (`DistanceFinal.nearly-final`). `nearly-hidden-final` still goes through `Nearly`, so it keeps that hypothesis.
- *It saved nothing*: about 260 lines without imports in the trial, against about 204 for the old proof. The errors are short; long are that the head's log-weight is finite and measurable
  (`between-near`, `log-marginal`) and the coordinates of the pool. It was adopted for the structure, the weaker hypotheses and the profile, not to save lines or tokens.
- *Not done*: `DistanceFinal` adds its errors with `near-Σ`, at qbs's sum, not through `budget`. B22 is not derived from it. For profiles there is no bound on a KL.
- *Pitfall*: a `where` definition without a signature, passed to `ft`, ran past 300 s; with its type written, the module took 11 s.

**Networks with a given number of outputs (2026-12-28)** (`Stats.Pairs.NetworkRatesStatements`, `NetworkFinalStatements`; proofs in
`UAT.Pairs.HatNet`, `NetworkAlgebra`, `Stats.Pairs.NetworkGrid`, `NetworkHats`, `NetworkRates`, `NetworkFinal`): step B10 for networks, item
88 of qbs's `plans/ExpFam.md`. The data lie in a box of Aᵖ, and h = 1/(1 + m).
- *Any activation* (`grid-network`) that is uniformly continuous on every interval and not a polynomial. Let s be L-Lipschitz in d
  coordinates in [0, 1] of the parameter, and uniformly continuous in the datum at each θ. Then for any depth ≥ 1 and every n
  some network with (1 + m)ᵈ outputs has error L h + 1/(1 + n) per datum. The weights are the indicators of the cells of θ, so
  the errors of the outputs do not add up.
- *ReLU* (`hat-network`). Let the data lie in [0, 1]ᵖ and s be L-Lipschitz in them. A network of depth 1 + p, whose (2 + m)ᵖ outputs
  are exactly the hat functions of a grid, has error L h.
- *PAIRS* (`grid-net-rates`, `hat-net-rates`). If the defect of tω on pairs is within η of that of every *network* with that depth and
  number of outputs, the bounds of `grid-rates` hold: `chainEps J (8 L h + η)`, at every N. The 1/(1 + n) is gone in the limit.
- *At size N* (`grid-net-final`, `hat-net-final`): `grid-final` with the training loss compared with that of networks only. This is a
  weaker hypothesis than before, and the one that training could meet.
- *Example* (`NetworkRatesExample`). Data in [0, 1], two parameters, s = 0 or x: the hypotheses of `hat-network` hold. It is not a normalised
  likelihood, and one output would do. The hypotheses of the other theorems are not shown to hold together for a network.

Not proved: any bound on the width; a lower bound on k; better rates for smoother s.

Still open: an example with a Gaussian in the plane with unknown mean and
covariance (5 outputs, inputs of dimension 2, so m = 3 and sets of 6), and a
theorem that gives weights or biases for which the Jacobians side by side
have a right inverse.

**Stability of the pair condition (2026-12-27), in `src/`**
(`UAT.Pairs.StableStatements`; proofs in `StableDefect`, `StableInterval`,
`StableBox`, `StableChain`): steps B2 to B4 of "Approximation quality under
PAIRS training" below. f : D → A is any scalar function of a datum, tω the
embedder with d outputs, and `Defect N δ` says that sets of size N with equal
pools have sums of f within δ.
- `defect-multiple`: `Defect (n M) δ` bounds n times the defect at M by δ.
  `affine-defect`: if f is within η of an affine function of tω x, then
  `Defect N (2Nη)` for every N.
- `segment-stable`: on a segment, an error that vanishes at both ends and is
  bounded is at most δ, the defect on pairs.
- `box-stable`: if the embeddings fill a box and f is bounded on it, then there
  f is within (2d − 1) δ of an affine function of tω x. Its coefficients
  (`intercept`, `slope`) are finite combinations of values of f at d + 1 data.
- `joined-stable`, `uniform-stable`: if every datum is joined to the box by a
  chain of at most J steps, the bound is E = ((2d − 1) + J (4d − 1)) δ for all
  data. `pairs-stable`: so `Defect N (2NE)` for every N.

The field must be Archimedean; f needs no continuity. These are statements
about one function f; the next record applies them to posteriors.

**Approximate PAIRS for posteriors (2026-12-27), in `stats/`**
(`Stats.Pairs.TrainedStatements`; proofs in `TrainedHead`,
`TrainedCoefficients`, `TrainedSufficient`, `TrainedPairs`): steps B1 and B5. The
log-likelihood s(θ, x) of a datum is any finite one, not an exponential family;
the embedder tω has k ≥ 1 outputs, and θ₀ is a fixed parameter.
- `linear-head`: if s(θ, x) is within ε of a(θ) + b(x) + ⟨w(θ), T x⟩, one head, a
  function of N and the pool, has KL ≤ (Nε)² from the true posterior, both ways,
  for every N, data set and prior with evidence in (0, ∞).
- `head-defect`: a head within η of the log-likelihood ratios of θ and θ₀ on every
  pair gives the defect 2η on pairs.
- `approximate-pairs`: if the defect on pairs is δ, the embeddings contain a box on
  which the ratios are bounded, and every datum is joined to it in at most J
  steps, then `linear-head` applies with ε = ((2k − 1) + J (4k − 1)) δ. The
  coefficients a and w are explicit (`separated`).
- `nearly-sufficient-at`: under the same hypotheses two data sets of size N with
  equal pools have posteriors within KL (2Nε)².
- `trained-pairs`: both, from a head within η on pairs, with δ = 2η.
- `in-box-pairs`: if all embeddings lie in the box, ε = (2k − 1) δ.

The hypotheses on pairs are uniform over all pairs and all θ. That is strong when
Θ is unbounded. For finitely many θ a small average loss gives it (`small-loss`, B9). B11 needs only a mean square error.

**Approximate PAIRS for sets of size M ≥ 2m (2026-12-27): step B6.** For an embedder whose image contains no box,
but whose sums of m embeddings do. Let ε = ((2k − 1) + J (4k − 1)) δ / m.
- *Scalar form* (`UAT.Pairs.TuplesStable`). `tuple-stable`: let f be a function of one datum, and let sets of size
  M ≥ 2m with equal pools have sums of f within δ. If f is bounded on the m-tuples sent into the box, every m-tuple
  is joined to it, and the tuples (x, …, x) in at most J steps, then f is within ε of a + ⟨w, tω x⟩ at every datum x.
  `tuple-every-size`: so the defect at every size N is at most 2Nε. `tupleEps-one`: for m = 1 this is the
  constant of `joined-stable`.
- *Likelihood ratios* (`UAT.Pairs.TuplesRatio`): `approximate-tuples`, and `trained-tuples` from a head within η on all sets
  of size M, with δ = 2η. No excluded middle.
- *Posteriors* (`Stats.Pairs.TuplesTrainedStatements`, `TuplesTrained`): the same two names. One head for all N has
  KL ≤ (Nε)² from the true posterior, and data sets with equal pools are within (2Nε)². Here J bounds all m-tuples.
  `Stats.Pairs.TrainedPairs` is used with m-tuples as data, so a and w are measurable in θ with no new argument.
- *Example* (`Stats.Pairs.TuplesExample`). `parabola-trained`: x in [−2, 2], tω x = (x, x²) and M ≥ 4, for any
  log-likelihood whose ratios to θ₀ are bounded in x at each θ. One J serves all data, Θ and log-likelihoods, but
  it is not a number one can read off, as the box comes from Newton's iteration. No particular model or head is given.

The proof is the one planned: m-tuples are the data, and the constant tuple gives one datum after division by m. Data beyond
2m are only padding, so a larger M helps only through a larger m with M ≥ 2m, if sums of that many embeddings are known to
contain a box as well.

**The image of a network contains a box (2026-12-25), for general
activations.** The hypothesis of the PAIRS theorem on the image, for
`Deep` networks of any widths and depth; nothing is specific to ReLU.
- *The criterion* (`UAT.Pairs.Newton`). If a map φ is strictly
  differentiable at x₀ (∣ (φ x − φ y) − J (x − y) ∣ ≤ ∣ x − y ∣/(n+1) for x, y
  near x₀) and J has a right inverse, the image under φ of every
  neighbourhood of x₀ contains a box, with a section (`strict⇒box`). The
  iteration x ↦ x + R (y − φ x) halves the residual at each step, so this
  needs an Archimedean Cauchy-complete field. An error of c ∣ x − y ∣ with
  ‖R‖ c ≤ 1/2 suffices (`approx⇒box`).
- *Networks* (`UAT.Pairs.Jacobian`, `network-box`). It suffices that σ has a
  slope at each pre-activation of x₀ (`SlopesAt`; kinks elsewhere do no
  harm) and that the Jacobian, the
  product of the weights and the slopes, has a right inverse.
- *Which networks.* (a) `UAT.Pairs.Layers`: every weight matrix has a right
  inverse and every slope is apart from 0; if σ′ vanishes nowhere (as for
  logistic) this holds at every input and for all biases. (b)
  `UAT.Pairs.Bias`: σ has a derivative on every interval and is not constant
  (in particular `NonPoly σ`), and the product of the weights has a right
  inverse; then there are biases, for the same weights, that send x₀ to a
  point where σ has slope s # 0 in every unit, so the Jacobian is a power
  of s times the product (`nonpoly-box`). That σ′ be continuous is no
  hypothesis: agda-reals' `IsDerivative` is uniform and implies it.
- *PAIRS*. `UAT.Pairs.Network` has the affine statistic (`jacobian-affine`,
  `regular-affine`, `nonconstant-affine`, `nonpoly-affine`), and
  `Stats.Pairs.Network` the theorem for exponential families
  (`jacobian-pairs`, `regular-pairs`, `nonconstant-pairs`, `nonpoly-pairs`).
  The data are the inputs in a box with x₀ in its interior. The conclusion
  is a box [l, u] of embeddings such that sufficiency at size 2 gives it at
  every size, on all the data, whatever the statistic.
  `Stats.Complete` proves that qbs's signed values are Cauchy complete.
  `Stats.Pairs.Logistic` has the case of the logistic function, and an
  instance that meets every hypothesis (identity weights, any depth and
  width, the output of the network as the statistic).
- *Activations that are only continuous* (`UAT.Pairs.Onto`), such as ReLU:
  σ uniformly continuous on every interval and not constant, and every weight
  matrix with a right inverse (more than for a differentiable σ, where the
  product suffices); biases chosen by the theorem. σ maps arbitrarily small
  intervals onto intervals (`continuous⇒onto`): on a fine grid some
  neighbouring points have different values, and σ takes every value between.
  Then layer by layer (`onto-box`): the bias puts every pre-activation at the
  centre of such an interval. The exact intermediate value theorem
  (`total-ivt` in `Upstream.Continuity.IntermediateValue`) needs a total
  order, an argument in `src/` and from `lem₁` in `stats/`. `onto-box` itself
  asks only for `LocallyOnto`, so a constructive proof of that, as for a
  strictly monotone σ, can replace it. Corollaries: `continuous-affine`,
  `continuous-pairs`, and `Stats.Pairs.ReLU` with an instance.

*Not proved.* (1) That a given trained network satisfies the hypotheses:
they are on its weights, or on its Jacobian at one input, and with weights 0
they fail. For a σ whose slope can vanish, the biases are chosen by
the theorem; for given biases use `jacobian-pairs`. (2) A box in the image of
an embedding of dimension larger than the input: the Jacobian then has no
right inverse, and a smooth image contains no box. The same holds if some
hidden layer is narrower than the embedding. The sums of m embeddings may
still contain one, which is enough from sets of size 2m (above), but not if
the last hidden layer is narrower than the embedding: all outputs, and so
their sums, then lie in a proper affine subspace. That the
Jacobians at m inputs side by side have a right inverse is a hypothesis
there. (3) A σ that is only continuous, if just the
product of the weights has a right inverse. (4) Merely generic weights: that the Jacobian has a right inverse for
almost all weights is not stated. (5) An instance for the compiled networks.

**Next steps** (all open; details in §4 and §5):
0. *PAIRS for networks, what is left.* The theorems above say when a given
   embedder that is exactly sufficient at size 2 is so at every size. For a
   network that is a strong hypothesis: for a minimal family and a statistic
   continuous in the embedding it makes the statistic affine in the embedding,
   so for ReLU piecewise linear. In this order:
   (a) *Large networks are nearly sufficient*: done on 2026-12-25, for every
   activation that is uniformly continuous on every interval and no polynomial.
   `UAT.Act.Stack` puts such networks side by side; `UAT.Act.Vector` has
   `continuous-uat`, universality at every hidden depth ≥ 1 for vector targets;
   `UAT.Pairs.Pooled` has `continuous-pooled`, one network whose sum over a data
   set is within N ε of that of the statistic, for every N. In `stats/`,
   `Stats.Pairs.Approximate` turns close sums into close posteriors
   (`posterior-close`, through qbs's `ExpSieve`; `contrast-close` for the
   log-likelihood ratios, with no bound on the parameter), and
   `Stats.Pairs.Universal` has `network-posteriors` (KL at most 2 N H ε, both
   ways, H the ℓ¹ bound of η), `nearly-sufficient` (4 N H ε) and the cases of ReLU
   and the logistic function. Not covered: networks of bounded width that only
   grow in depth, and a bound that does not grow with N.
   (b) *Nearly sufficient at size 2 ⇒ nearly sufficient at size N*, the
   approximate form of PAIRS, and how good an embedder trained on pairs is:
   planned on 2026-12-27, in "Approximation quality under PAIRS training" below.
   Steps B1 to B10, B9a, B11a, B11b, B12, B13, and B14, B18 to B20 (but B20e), B22, B23, B24, B25a and the `src/` part of B25b are done. Of B26, M ≥ m + 1 is proved, for posteriors too; `SmallSizesFail` has a statement only. Of B27 the finite bounds are proved (`ScalingStatements`), and the linear-Gaussian model (`GaussianStatements`), no limit of a smooth model and no law of training. B28 is proved for the linear-Gaussian limit.
   (c) Deep sets whose embedder is trained together with the readout: apply the
   theorem to the embedder part of `SetNetᵈ`.
   (d) *How many outputs k the embedder needs* for a given tolerance, by the
   smoothness of the log-likelihood in the parameters or in the data: done on
   2026-12-28 as an upper bound, for networks of unbounded width
   (`grid-network`, `hat-network`). Open: a bound on the width, a lower bound on
   k, and better rates for smoother log-likelihoods.
   (f) *A nuisance integrated out* (item 91): done on 2026-12-26
   (`Stats.Pairs.Marginal`, `Stats.Pairs.GaussNuisance`; above). Minimality of
   the statistic for the marginal posterior is a hypothesis, at one size; it is
   proved for the Gaussian mean with the variance integrated out; for a known
   variance Σx is enough. Open: that minimality for other families with a
   nuisance.
   (h) *A nuisance profiled out* (item 93): done on 2026-12-26
   (`Stats.Pairs.Profile`; above), with minimality as a hypothesis. That it
   can hold was shown on 2026-12-27, for the Gaussian mean with the variance
   profiled out (`gauss-profile-minimal`). Open: other families.
   (i) *Any commutative monoid, with a nuisance* (item 94): done on 2026-12-26
   (`UAT.Exchange.Minimal`, `Stats.NuisanceHead`, `Stats.MaxExample`; above).
   (j) *Which monoids can occur* (item 95). For independent data with positive
   densities and embeddings that form a submonoid, the likelihood ratio of a
   datum is a constant times a homomorphism from the monoid to ([0, ∞), ×).
   Also: a mean pool cannot learn a maximum. By hand so far.
   (k) *Corollary 2 of the paper, with and without a nuisance.* "If" is done
   (2026-12-27; above), and so is the second counterexample here. "Only if" (a
   finite minimal pool forces an exponential family) is a
   Koopman–Pitman–Darmois theorem, so it needs data that are independent
   given θ alone. With a nuisance ψ shared by the data and integrated out it is
   false as stated, although Theorem 1 still holds:
   - x | θ, ψ ~ N(θ + ψ, 1), ψ ~ N(0, τ²). Σx is minimal for θ at every size N,
     but θ enters the likelihood ratio through θ Σx / (1 + N τ²): the natural
     parameter depends on N, so no single η serves all sizes. By hand.
   - x | θ, ψ ~ N(θψ, 1), θ > 0, ψ ∈ {1, 2} with probability ½ each. Σx is
     again minimal at every size, but the log-likelihood ratio is not affine in
     Σx, so there is no exponential family even with an η for each size.
     Done, with variance ½ (`counterexample`, above).
   To do: the first counterexample in Agda; "only if" for independent data
   without a nuisance.
   (l) *Histograms as an approximating exponential family* (items 96–98 of
   qbs's `plans/ExpFam.md`, added 2026-12-27): the bin counts of independent
   data are the statistic of an exponential family, within L k^{−1/d} of the
   log-likelihood for k bins in d dimensions. To compare with Barron–Sheu
   bases and with learned embeddings. The proof belongs in qbs; the
   comparison with embedders trained on pairs is B7 and B10 of (b).
1. *Any non-polynomial activation, for every architecture* (§4, phase 9).
   It is proved for one hidden layer (`leshno`). Deep networks have the
   transfer but not the corollary; deep sets, graph networks and
   transformers are proved for ReLU only.
2. *WL converse, sharpenings* (the converse itself is done: §4, phase 8,
   `wl-converse`): a target within the MPNN class, not only `MP`, and
   the quantitative size of the target (§5).
3. *Open from phase 7* (§4): that a polynomial σ of degree k gives no
   universal networks at any fixed depth (step 8); Mish and the Gaussian
   (step 9); deep links at the other depths (d + 1 hidden layers) for the
   concrete activations, and GELU's program once the compiler has an erf
   (step 10).
4. *Deep sets with latent dimension N* (`UAT.Poly.Symmetric`: power sums,
   Newton's identities), and vector-valued outputs for the scalar
   theorems (§1, "Scalar outputs"; graph rounds and transformers already
   have them).
5. *Transformers with small width*: contextual mappings (Yun et al.,
   Kajitsuka and Sato) instead of mean pooling, and blocks with layer
   norm or masked attention (§4, phase 6).
6. *Parts of this library in agda-reals* (§6).
7. *Long term: generative models*, that is normalizing flows, flow
   matching and diffusion (§4, "Later").

### Approximation quality under PAIRS training

Planned on 2026-12-27, by hand. B1 to B5, B7, B11a, B11b and B18 are done in Agda
(2026-12-27; "Stability of the pair condition" and "Approximate PAIRS for posteriors", above, and
"What B7, B11 and B18 say in Agda", below); the other steps are not.
The question: an embedder tω with k outputs is trained on sets of size 2, and
is good there but not perfect. How good is it at size N, and how does that
compare with the best embedder with k outputs?

**B19: the likelihood version, without excluded middle** (asked for on 2026-12-27).
`stats/` assumes excluded middle because qbs does, for its numbers and its integral. The PAIRS
argument does not need it. So the main theorems are stated again in `src/`, over the abstract
field, with no measures and no priors (`UAT.Pairs.RatioStatements`):
- data D, parameters Θ (any type), a log-likelihood s : Θ → D → A, an embedder tω : D → Aᵏ;
- `SameRatios` xs ys: Σ s(θ₀, xᵢ) − Σ s(θ₁, xᵢ) is the same for ys, for all θ₀, θ₁;
- sufficient at N: data sets of size N with equal pools have `SameRatios`.

Done on 2026-12-27; all in `src/`, with no excluded middle and no total order.
- *Exact* (`UAT.Pairs.Ratio`). Pairs give every size: `box-sizes` (the embeddings contain a box and every
  datum is joined to it), `filled-sizes`, `connected-sizes`, `box-data-sizes`. One size M ≥ 2 is enough (`one-size`),
  or M ≥ 2m if only sums of m embeddings contain a box (`tuple-sizes`). The first two and the last two do not even
  need the Archimedean property. s need not come from an exponential family.
- *Approximate* (`UAT.Pairs.RatioStable`). `trained-pairs`, `in-box-pairs` and `near-optimal`, with the constants of
  the posterior version. At size N equal pools give log-ratios to θ₀ within 2Nε, and one head affine
  in the pool is within Nε of the true ones. `UAT.Pairs.TuplesRatio` starts from sets of size M ≥ 2m (B6).
- *Where pairs fail* (`UAT.Pairs.RatioFail`). For (x, eˣ) and N ≥ 3 there are data sets with equal pools whose
  log-ratios are apart, which is more than "not sufficient" (`exp-large-sizes`).
- *Agreement* (`Stats.Pairs.Ratios`). For an exponential family, sufficiency here and `SufficientAt` of
  `Stats.Pairs.Theorem` imply each other at each size (`here⇒sufficient`, `sufficient⇒here`). So the
  main theorem in `stats/` uses excluded middle only to speak of measures.
- *ReLU* (`UAT.Pairs.Active`). `active-sizes`: if the product of the weights has a right inverse, some biases
  keep every unit active on the box of inputs, and pairs give every size. This drops the total order of
  `continuous-affine`, and asks nothing of the single weight matrices.
Not included: KL, general priors, B11.

**B20: the categorical view** (asked for on 2026-12-27; done but for B20e).
A sufficient embedder is one through whose pool the posterior factorises:
  Xᴺ —tᴺ→ Mᴺ —multiply→ M —h_N→ posteriors,
for a commutative monoid M, an embedder t : X → M and a head h_N for each N.
- *Data sets* form the free commutative monoid F X: lists up to order, graded by size.
  So t is the same as a homomorphism t̂ : F X → M, the pool. The posterior is only a map
  P on F X, not a homomorphism.
- *Sufficient at N* says that t̂ xs = t̂ ys gives P xs = P ys for sets of size N. That is a
  factorisation of P through the *image* of t̂. A head on all of M needs an extension, and
  in qbs it must also be a morphism, that is measurable.
- *The size* belongs to the pool: x ↦ (1, t x) into ℕ × M turns the heads h_N into one.
- *PAIRS* is a statement about the relation "same size and same pool", a congruence on F X.
  Its pairs of sets of size ≤ d generate it at size n exactly when `LinkedAt d n` holds. So
  `linked-theorem` says: if it is generated in degree 2, a posterior that respects adding
  data factorises at every size once it does at sizes ≤ 2. Embeddings that fill a box
  give degree 2, up to cancellation. (x, eˣ) does not: B18.
- *The minimal pool.* Let xs ≈ ys if they have the same size and P (xs + zs) = P (ys + zs) for
  every zs. This is the largest congruence inside "same size, same posterior" (the syntactic
  congruence of P), and F X/≈ is a commutative monoid. t is sufficient at every size if and
  only if equal size and pool imply ≈, that is, if ℕ × M, cut down to the image, maps onto F X/≈
  by a homomorphism that commutes with the embedders. So x ↦ [x] is the terminal
  sufficient embedder: the minimal sufficient statistic, for any P.
- *With a nuisance* P does not respect adding data, but ≈ always does. So an embedder that
  gives the marginal posterior of θ at every size must determine ≈, which may keep more than
  that posterior does at one size.

| Part | Statement | Where |
|---|---|---|
| B20a, done (`free`) | t̂ is the unique homomorphism that extends t (the universal property of F X) | `src/UAT/Exchange/` |
| B20b, done (`factors-iff`, `factor-unique`) | Sufficient at N if and only if P factorises through the image of t̂ at size N | the same |
| B20c, done (`largest`, `sufficient-iff`, `terminal`) | ≈ is the largest congruence inside "same size, same posterior"; sufficient at every size if and only if equal size and pool give ≈; F X/≈ is terminal | the same |
| B20d, done (`generated`, `factorisation-theorem`) | `Linked d` is the congruence generated in degree ≤ d, so `linked-theorem` is the statement above | the same |
| B20e | The same in quasi-Borel spaces: t and h_N are morphisms. When has the factorisation a measurable head? | `stats/`, open |
| B20f, done (`small-sizes`, `one-size`, `marginal-small-settled`) | *A nuisance, with no minimal statistic to supply* (below) | `UAT.Exchange.Settled`, `Stats.NuisanceSettled` |
| B20g, done (`agree-at`, `factor`, `box-sizes′`) | *The main theorems restated categorically* (below), beside the proofs we have | `UAT.Exchange.Restated`, `UAT.Pairs.RatioRestated` |

a to d are algebra: no excluded middle, no measures (`UAT.Exchange.Free`, `Factor`, `Syntactic`, `Generated`; the
statements are in `CategoricalStatements`). The image of the pool is given as data sets that are equal when
their pools are, so no choice is made. In c, P must not depend on the order of the data.
`UAT.Pairs.RatioFactor` joins them to B19 with P = the likelihood ratios. Those add up over the data, so
≈ is just "same size, same ratios" (`syntactic-ratios`); and for an embedder that is sufficient on pairs, with
a box, they factorise through the pool at every size, by a unique map (`pairs-factor`).
`src/` may not import agda-categories, so state the universal properties directly over the
bundles of the standard library. F X is there: lists with `++` and permutation. Its quotients are setoids.
Related: Zaheer et al. for sums (§7.2), and sufficient statistics in Markov categories (Fritz 2020,
arXiv 1908.07021; not read for this plan, and to be compared before claiming novelty).

*B20f.* Let P be the posterior of θ alone, or the profile, and say that size K is *settled* if two sets of size K with the
same P still have the same P after adding any data, that is, if they are ≈. If the sizes ≤ d are settled and t is
sufficient for P there, t is sufficient for P at every size n with `LinkedAt d n`. From one size K ≥ d it needs that ≈ is
cancellative (it is not for a maximum). This replaces the minimal statistic s of `UAT.Exchange.Minimal`, which gives both
hypotheses (`from-minimal`, `cancel-minimal`, where s is sufficient for P at every size). "Same P" must be an equivalence. With
qbs's definitions it is one if every data set has a normalisable posterior of θ (`marginal-posterior`), or every
profile is in (0, ∞) (`profile-posterior`). For the priors (δ_θ₀ + δ_θ₁) ⋉ ρ it is enough that the marginal likelihood is
in (0, ∞) (`two-point`). The conclusion is about θ only, not about (θ, ψ). Not done: an instance with a nuisance. The maximum of
`Stats.MaxExample` is not one, as its likelihood takes the value 0. The Gaussian of `gauss-minimal` should be: its marginal
likelihoods are positive, but it is stated for all priors on θ and for `Fin N → D`, not for the two-point priors and lists.

*B20g* (asked for on 2026-12-27). Not to replace the proofs we have; to give statements and proofs that are easier to read.
Each theorem is split into *generation* (about the embedder only: which data sets generate "same size and pool") and
*algebra* (a homomorphism, or a congruence, that agrees on generators agrees everywhere):
1. *Theorem 1.* The log-likelihood ratios are a homomorphism from F X to a group. If the pairs generate the kernel of the pool,
   up to cancellation, the ratios factor through the pool once they do on pairs, and the factor is itself a homomorphism.
2. *The box.* Embeddings that fill or contain a box, with the data connected to it: the pairs generate. All topology is here.
3. *One size, sets of size 2m, any monoid.* The same with generators in degree d.
4. *Two sufficient, minimal embedders agree* up to an isomorphism of the images of their pools (`same-class`): a terminal
   object is unique.
5. *Exponential families.* A homomorphism on a box that is bounded is linear, so the ratios are linear in the pool.
6. *When pairs fail.* (x, eˣ) has a relation in degree 3 that the pairs do not generate (B18).
7. *A nuisance*: B20f.
The approximate and average theorems stay as they are: "within ε" is not a congruence. For them, look for a stable form of 5,
which B3 and B4 are.

*What B20g says in Agda, and whether it is simpler* (2026-12-27; `UAT.Exchange.Restated`, `RestatedProofs`,
`UAT.Pairs.RatioRestated`). Lines are counted without blanks, comments, imports and headers; both sides also use `box-linked`,
`tuples-linked`, `smaller-sizes`, `to-lists` and `from-lists`, which are the hard part and do not change.

| Statement | Before | Categorically | Verdict |
|---|---|---|---|
| 1 and 3. Right on pairs, at one size M ≥ 2 or at one M ≥ 2m, so right at every size, for ratios | `box-sizes`, `one-size`, `tuple-sizes`: 63 lines, and 15 generic (`stably-linked-theorem`) | `box-sizes′`, `one-size′`, `tuple-sizes′`: 36 lines, of which 2 for each theorem, and 31 generic (`agree-at`, `invariant`) | Simpler. The ratios are pooled in a group, so they ignore order, respect adding data and can be cancelled with no proof |
| 1. There is exactly one homomorphism from the image of the pool to the ratios (`box-factor`, `one-size-factor`, `tuple-factor`; conversely `factor-sizes`) | – | about 40 generic lines more | A stronger conclusion, not a shorter proof |
| 2. The pairs generate (`box-generates`) | `box-linked` | 3 lines from it | The same theorem in other words |
| 4. Sufficient and minimal embedders have the same image (`same-images`) | `same-class` | 29 lines, no measures, no continuity | Another theorem: the images are isomorphic, but nothing is said of the embedders being affinely related |
| 5. The ratios are linear in the pool (`linear-ratios`) | not stated in `src/` | the stability theorem B4 with defect 0; Archimedean, with ratios bounded on the box | No help from the categorical view |
| 6. (x, eˣ): the pairs do not generate at any size N ≥ 3 (`exp-not-linked`) | `exp-large-sizes` | 7 lines from it | A corollary that explains the failure; it does not find the relation |
| 7. A nuisance | `UAT.Exchange.Minimal` | B20f | Weaker hypotheses, about the same length |

So the gain is in the algebra, when the answer is itself a homomorphism, as it is for ratios of independent data. For a general
posterior, a marginal or a profile it is not, and the syntactic congruence (B20f) is what helps.

**The goal: a final PAIRS theorem** (set on 2026-12-27; all by hand, a plan and not a
result). It should say how well PAIRS approximates the true posterior, or the
true profile likelihood ratio, at every size N:
- (a) *at the optimum*: for the best embedder with k outputs and the best head;
- (b) *after training*: for the embedder and the head that training reaches.

The two meet in one split. Let q be the head used at size N, T the learned
embedder and p(θ | pool) the true posterior given the pool. Averaged over data
sets of size N,
  E KL(p(θ | xs) ‖ q) = E KL(p(θ | xs) ‖ p(θ | pool)) + E KL(p(θ | pool) ‖ q).
The first term is what the embedder loses, whatever the head; the second is the
excess loss of the head at size N (B12).

*With a nuisance ψ, PAIRS shows it to neither head* (Algorithm 1 of the paper: the losses of stage 1, the pretraining of the embedder, and of
stage 3, the training of the head at size N, are functions of θ and the pool). So in all that follows p(θ | xs) is the marginal
posterior, and R and R_N are excess losses on θ alone. B1–B13 are for models with no nuisance; B22 is the step for the others.

For (a) the second term is 0, and the first is at most (Nε)², as the best head is
no worse than the linear one of B5. If "best embedder" means least loss on pairs,
ε comes from that least loss by B9, and the least loss is at most of order ε_k²
by B1. If it means least defect, B7 is enough. B10 then gives ε as a function of k.

For (b) let R be the excess loss on pairs after training, over the least loss
with k outputs, and R_N that of the head fitted at size N. R feeds B9 and so the
first term; R_N is the second term. Both are random, through the initial weights,
the simulated data and the order of the batches. In increasing strength:
1. *Parametric* (B13): R and R_N at most given functions of the training effort n,
   for example c n^{−α} plus a floor, with constants fitted to experiments. The
   theorem turns them into a bound at size N. It is only as good as the fit.
2. *Mean and variance as hypotheses* (B14): from E R and Var R, a bound on the
   mean error at size N, and one that holds with probability ≥ 1 − v by
   Chebyshev's inequality.
3. *Mean and variance proved* (B15, B16), which would be best. For a head linear
   in its weights, on a frozen embedder, the loss is convex and the rates of
   stochastic gradient descent are classical. For the embedder the loss is not
   convex: a proof needs a further hypothesis, such as a Polyak–Łojasiewicz
   inequality, or networks so wide that they stay nearly linear.

| Step | Theorem | Needs | Where |
|---|---|---|---|
| B12, done for finitely many θ (`split-law`, `best-head`) | *The split* above; so p(θ given pool) is the best head, and its mean KL is at most that of any head | that p(θ given pool) exists: a hypothesis | both |
| B13, done for finitely many θ (`joined-final`, `grid-final`) | *Final theorem, parametric*: excess losses at most κ on pairs and κ_N at size N give a bound at size N in terms of N, k, κ, κ_N. Both may be functions of the training effort n | B5, B9, B12; B10 for the dependence on k | `stats/` |
| B23, done (`almost-marginal-pairs`, `bounded-continuous`) | *Theorem 1 from almost every pair, with a nuisance*: a head that is continuous in the pool and gives the marginal posterior of θ for almost every data set of size M gives it for every one, and so sufficiency at every N. Asked for by the user on 2026-12-28, before B22; the paper assumes no more than "almost every" (A4) | `almost-pairs`, `marginal-sums`; the marginal likelihood continuous in the sum of t, which holds if the natural parameters are bounded in ψ | `stats/` |
| B22, done for finitely many θ (`hidden-final`) | *A nuisance that training does not observe*: B13 when ψ is shared by the whole data set and the loss sees θ only (below) | B6, B9, B12, B13; a quantitative form of minimality, as a hypothesis | both |
| B14, done for finitely many θ (`joined-high-probability`, `hidden-high-probability`, `joined-mean`, `hidden-mean`) | *The same for random training*: mean, and high probability, both without a nuisance (B13) and with one that training does not observe (B22). State it once, for any bound that holds run by run, and apply it to both | B13, B22; Markov's and Chebyshev's inequalities | `stats/` |
| B24, done (`theorem-1`, `continuity-needed`, `theorem-1-unbounded`, `theorem-1-gauss`); before B15 (the user, 2026-12-28) | *Theorem 1 in the paper's form*, for any likelihood p(x given θ, ψ), with the affine conclusion, from a training loss of 0; the paper's version fails for a head that is only measurable. Steps B24a to B24f (below) | B8, B23, `marginal-sums` | both |
| B25, after B24 and before B15 (the user, 2026-12-28) | *Models that are only nearly exponential families*: with a hidden nuisance; against bases fixed in advance, such as histograms and Barron–Sheu bases; and the growth with N. Steps B25a to B25c (below) | B7, B10, B22; items 96–98 of qbs's `plans/ExpFam.md` | both |
| B15 | *Convergence for a linear head* on a frozen embedder: mean and variance of the excess loss under stochastic gradient descent, by its recursion | convexity of the log-partition function in the weights; conditional expectations along the run | qbs, or a library of its own |
| B16 | *Convergence with the embedder trained too*, under a Polyak–Łojasiewicz inequality or for very wide networks | B15; gradients of the networks | open, long term |
| B17 | *Profile likelihood ratios*: (a) and (b) for them. A bound e on the log-likelihoods, uniform in (θ, ψ), gives 2e for the ratios. The split is one for posteriors, so another loss is needed, e.g. a classifier's | B5; `Stats.Pairs.Profile`; a bound that is uniform and not only on average | `stats/` |

**Theorem 1 in the paper's form** (B24; agreed with the user on 2026-12-28, before B15; all steps are proved).
Theorem 1 (bis) of the paper assumes a statistic t* that is minimal sufficient at every N for the marginal likelihood (M), an embedder that is
a quotient map onto an image with an interior (A3), a head that is right almost everywhere at N = 1 and 2 (A4), and full support (S). It concludes that tω is
sufficient at every N and that t* = A tω + b. Before `theorem-1` our theorems had the argument, but no single one had this form:
`almost-marginal-pairs` needs an exponential family in (θ, ψ), and none with a nuisance had the affine conclusion or started from the loss.

*Setting.* Data D with a notion of nearness; any likelihood L x (θ, ψ); ψ given θ has a law ρ θ and is never shown to the head; s : D → ℝʲ is the paper's t*;
training sets have size M ≥ 2m.

*Hypotheses, against the paper's.*
- (M): s is minimal for the marginal posterior of θ at the size M only, and sufficient for it at every N.
- (A3): sums of m embeddings contain a box, and the data are chain-connected. The paper uses that X is connected without listing it. For m = 1 the box is
  its interior; it fails for a Lipschitz embedder with more outputs than the data have dimensions, as for the paper's own Gaussian (2 dimensions,
  5 outputs), and pairs can then really fail (B18). "Quotient map" is replaced by: s is bounded on the m-sets sent into the box, which holds if X is compact and s continuous.
- (A4): the mean excess loss is 0 at size M under a law of full support, for one prior of θ that sees every θ.
- New: the head is continuous in the pool, and so is the log marginal likelihood in the data. The paper's step from almost every x to every x
  uses that g is continuous, which is what it is to show; B24d says that this cannot be dropped.

| Step | Statement | Route |
|---|---|---|
| B24a, done | *Affine from sums.* If equal sums of tω give equal sums of s at every size, sums of m embeddings contain a box, the data are chain-connected and s is bounded on the m-sets sent into it, then s = A tω + b | T and S are the sums over an m-set. For m-sets f, g with T g − T f = d and p, q in the box with T p − T q = k d, sums at size (k + 1) m give k (S g − S f) = S p − S q, so ∣S g − S f∣ ≤ 2B/k: a modulus of continuity. Then `contains⇒affine` for the m-sets as data; the constant set (x, …, x) gives s x = A tω x + b/m |
| B24b, done | *Any likelihood.* `almost-one-prior-marginal` for any L and any nearness: head right off a null set ⇒ right at every set of size M, and tω marginally sufficient at M | the proofs of `AlmostMarginal` use the family only through `marginal-density` and the values of the marginal likelihood |
| B24c, done | *The theorem* (`theorem-1`): with the hypotheses above, tω is marginally sufficient at every N, the head is right on every set of size M under every prior of θ, and s = A tω + b | B24a, B24b, `tuple-sums`, and `zero-same` for the loss, which is already for any two weights |
| B24d, done | *A measurable head is not enough* (`continuity-needed`; below) | sums of two atoms determine the pair, by powers of 3 |
| B24e, done | *Unbounded nuisances* (`corner-continuous`, `corner-marginal`, `theorem-1-unbounded`). For a family in (θ, ψ): if ∫ e^{⟨η, T⟩ − M A} dρ is finite at the corners of a box around T and positive at T, its logarithm is continuous at T | e^{⟨η, h⟩} is at most the sum of its values at the corners of the box. With d = ⟨η, h⟩, for any Y and 0 ≤ r ≤ 1, e^{rd} ≤ e^{rY} + e^{−(1−r)Y} e^{d}, by cases on d ≤ Y; the same from T + rh back to T. No Hölder inequality and no convexity |
| B24f, done | *The Gaussian* (`theorem-1-gauss`, `gauss-unbounded-example`): `theorem-1` for a Gaussian mean θ with the precision as nuisance, with every hypothesis on the model discharged; those on the embedder, the head and the training stay (below) | `theorem-1-unbounded`, `gauss-minimal`; the paper's Gaussian itself is bivariate, first do dimension 1 |

*B24d, proved* (`continuity-needed`; record above). Let X = [0, 1], tω x = x, s x = x², Θ = {0, 1} and p(x given θ) = e^{θx² − A θ} against a law with an atom at each point of a countable dense E.
E consists of 0, 1/4 and 3/4, and for each n ≥ 0 of a point xₙ = (3 mₙ + 1)/3ⁿ⁺¹ in [0, 1], with mₙ chosen so that E is dense.
1. Sums of two points of E determine the pair: the largest n that occurs is seen in the power of 3 in the denominator (2 xₙ has it too), and cancels; for the
   three other points the sums 0, 1, 2, 3, 4, 6 (over 4) are distinct.
2. So a head can read x₁² + x₂² off x₁ + x₂ on E: it is right almost everywhere at N = 1 and 2, and measurable, as a countable supremum over the pairs. M, A3, A4 and S hold.
3. But 1/4 + 1/4 + 1/4 = 0 + 0 + 3/4, with sums of squares 3/16 and 9/16. So tω is not sufficient at N = 3, and x² is not affine in x.

Such a head is not continuous. That a law of tω with a density would do in place of a continuous head is likely, but not proved.

*B24f, by hand* (now proved). As in `gauss-minimal`: x has density e^{−τ(x − θ)² − b}, where τ ≥ 0 and b depend on ψ, and t x = (x, x²), so η = (2τθ, −τ) and A = τθ² + b.
1. Let T = (Σx, Σx²). The exponent at T + (±R, ±R) is −τ Σ(xᵢ − θ)² − M b ± 2τθR ∓ τR ≤ c τ − M b, for c = R (2∣θ∣ + 1).
2. So the corner condition holds if ∫ e^{cτ − M b} dρ < ∞ for *some* c > 0: take R = c/(2∣θ∣ + 1). It depends on θ, not on the data. With e^{−b} = √(τ/π) this holds for every
   law of τ whose tail falls exponentially, such as a Gamma law.
3. It implies the condition `Moment` of `gauss-minimal`. With `Spread`, that τ is not almost surely constant, (x, x²) is minimal. `Spread` gives a positive mass too, and sufficiency holds as this is the family's statistic.
4. So `theorem-1-gauss`: only hypotheses on ρ, the embedder, the head and the training remain. `gauss-minimal` asks for means that are unbounded in both directions.
   Then a prior that sees every θ needs care, as Θ is not finite: it stays a hypothesis at first.
5. Then one law, to show that the hypotheses on ρ can be met with τ unbounded: an exponential law, which qbs has (`Continuous/ExpFamilyRate`).

**Every training size, by hand** (B26; asked for by the user on 2026-12-29). M ≥ m + 1 is proved, in `src/`: `one-more-stable` and `one-more-every-size` (`UAT.Pairs.AnySize`),
`one-more-exact` (`UAT.Pairs.AnySizeExact`), as stated in `UAT.Pairs.AnySizeStatements`; for posteriors, `approximate-any` and `trained-any` (`Stats.Pairs.AnySize`, `AnySizeTests`). *Not proved*: `SmallSizesFail`, and `Steady` for any embedder with m > 1. Let m be a number of embeddings whose sums fill a box; for smooth embedders m ≥ k/d.

| Training size | What holds |
|---|---|
| M ≤ m | Can fail completely (`SmallSizesFail`) |
| M ≥ m + 1 | Proved (`one-more-exact`, `one-more-stable`, `trained-any`): enough, if the section of the box is steady; ε = J ((4k − 2) m + 1) δ per datum |
| M ≥ 2m | Proved (`trained-tuples`), with ε = ((2k − 1) + J (4k − 1)) δ / m and J for tuples, no steadiness |

*M ≥ m + 1.* Pad with copies of x₀ to M = m + 1. Let S z be the sum of f over the m data of the section at z.
1. If z + φ x = z′ + φ y then S z + f x and S z′ + f y are within δ.
2. Let the section at z be (xᵢ) and at z′ be (x′ᵢ). Start at c and exchange xᵢ for x′ᵢ, one i at a time: by 1, S (c + z′ − z) − S c is within m δ of S z′ − S z.
   All sums on the way must stay in the outer box: that is `Steady`. A continuous section has it for a small inner box; for m = 1 there is nothing between.
3. So S has defect m δ on pairs of points of the inner box, and `BoxStable` makes it affine there within (2k − 1) m δ, with slope w.
4. A step of a chain has φ x′ − φ x = z′ − z for two points of the inner box, so f x′ − f x is within δ of S z′ − S z, and so within (1 + (4k − 2) m) δ of ⟨w, φ x′ − φ x⟩.
   Add J of them from x₀.

In Agda the data for `BoxStable` are the points themselves, with the embedder that clamps each coordinate to the inner box.
For δ = 0 no bound on S is needed, nor that the field is Archimedean: by 3, 2ᵏ values of S sum to 2ᵏ times S at the mean, so the sum of S over any n points of the box depends only on n and their sum
(pad to 2ᵏ points with the lower corner). Each f x is f x₀ plus differences of S along its chain.

*M ≤ m.* For φ x = (x, …, xᵐ) the power sums of at most m data give the data up to order, so every f has defect 0. For f x = x^{m+1} this ends at m + 1:
the sets {1, 5, 6} and {2, 3, 7} have equal Σ x and Σ x², but Σ x³ is 342 and 378. For general m such sets are the roots of a polynomial of degree m + 1 with only real, simple
roots, before and after a small change of its last coefficient.

**Mean and variance over runs, by hand** (B27; asked for by the user on 2026-12-29). Statements drafted and type-checked, *not proved*: `UAT.Pairs.SpreadStatements`; revised below, in "How to parameterize the scaling".
Let a run end with a head whose p parameters are off by Δ, and let H_N be the mean over data sets of size N of the posterior covariance of the head's derivatives of log q.
1. The mean KL divergence at size N is Q = ½ ⟨Δ, H_N Δ⟩ up to a factor e^{± c}, if the head's log-weight is off by at most c between any two θ (`TiltKL`: KL is the integral of
   (1 − t) Var_t over the tilts between the two posteriors).
2. If Δ has the first four moments of a normal law with mean μ and covariance C (`QuadraticMean`, `QuadraticVariance`):
   E Q = ½ ⟨μ, H μ⟩ + ½ tr(H C), and Var Q = ½ tr(H C H C) + ⟨H μ, C H μ⟩.
3. For every μ, H ≥ 0 and C this gives Var Q ≤ 2 (E Q)²: the standard deviation is at most √2 times the mean (`SpreadByMean`; Cauchy–Schwarz for H).
4. A head that contains the true posterior, trained to the optimum on S simulated sets of size M, has μ ≈ 0 and C ≈ H_M⁻¹ / S for large S, as H_M is the Fisher information of
   one set. With R = H_N H_M⁻¹ (`AfterTraining`): **E KL ≈ tr R / (2S) and Var KL ≈ tr R² / (2S²)**. At M = N, tr R = p.
5. For a new head at size N on a frozen embedder, loss = floor + excess (`split-law`), so the means add and Var = Var floor + Var excess + 2 Cov (`SplitSpread`). For small Δ the floor is
   again such a form, with the Schur complement of the head's block in H_N in place of H_N.

*Example*: θ ~ N(0, 1), x ~ N(θ, 1), the head θ u Σx − c M θ²/2 with u and c trained. A simulation with the exact KL (100 000 runs for each of 16 settings:
N = 20 and 100, M from 1 to 20) agrees with 4: mean and standard deviation within 1.5 % of the formula for S ≥ 1000, and within 3 % and 7 % at S = 200. For N = 100:

| M | 1 | 2 | 4 | 10 | 20 | 50 | 100 |
|---|---|---|---|---|---|---|---|
| tr R: mean × 2S, for S sets | 296 | 99 | 38 | 12.8 | 6.4 | 3.0 | 2 |
| M tr R: mean × 2 S M, for S M data in all | 296 | 199 | 151 | 128 | 128 | 152 | 200 |
| standard deviation / mean | 1.41 | 1.40 | 1.38 | 1.31 | 1.21 | 1.06 | 1.00 |

So for a fixed number of simulated *sets* larger M is better, and for a fixed number of simulated *data* M hardly matters here beyond the smallest.
What is assumed and not derived: the normal moments and the covariance in 4, for any training method; early stopping or a poor optimum gives another μ and C, for which 2 and 3 still hold.
If only the initial weights vary and the simulated data are fixed, the error common to all runs is in μ. If the head cannot represent the posterior, μ includes that error too, and it depends on M.

**How to parameterize the scaling** (B27, revised; the user's question of 2026-12-29: later scaling laws in the size of the training set, of the network and of the embedding, in M and N, and large-N limits
of the profile and marginal likelihood). Agreed with the user the same day: finite bounds first, parametric in the errors of the embedder, of the head trained at M and of the head trained at N; then limits in M and N where needed, with
empirical laws for the neural errors if need be. The statements, `UAT.Pairs.ScalingStatements`, are *all proved* (2026-12-29): `capacity`, `large-size` (`ScalingSizes`), `finite-law`, `remainder-mean`,
`remainder-variance`, `two-stages`, `three-errors` (`ScalingMeans`), `mean-law`, `variance-law` (`ScalingQuadratic`), `spread-by-mean`, `transfer` (`ScalingSpread`); a form's Cauchy–Schwarz without division is in `ScalingCauchy`. They replace the ones on `NormalMoments` in `SpreadStatements`, which fix a normal law, a
head that contains the posterior, and an inverse of H_M (none if there are more parameters than sets).
The object is the error of a run in the head's log-density, u(θ, x), up to functions of x, with the form H_N(u, u′) = E_x Cov_{θ given x}(u, u′) at size N; KL ≈ ½ H_N(u, u). Then each dial has one place:

| Dial | Where it enters | What a later scaling law has to give |
|---|---|---|
| N, prior, truth | the form H_N only | its growth in N (the limit theorems) |
| M, also a mixture of sizes as in the paper, or a Poisson number of events | the form H_M of the training loss, linear in the mixture | H_N against H_M (`Transfer`, `Capacity`) |
| Number S of simulated sets, optimiser | the moments C, K₃, K₄ of the coefficients: 1/S, 1/S², 1/S³ for an average over S independent sets | C for the method. That the law is nearly normal is then a result |
| Width, depth, regularisation | the bias u₀, and tr(H_M C) S, an effective number of parameters | approximation rates for u₀; a bound for the effective number |
| Outputs k | the floor, by the share ρ of B28 | ρ as a function of k |
| Embedder, then head | two stages with their own sets (`TwoStages`) | the two laws |
| Marginal or profile likelihood | the target log-likelihood in θ, up to a function of x, after ψ is eliminated by any topical map (`Upstream.Field.Distance`) | that both have the information I_θθ − I_θψ I_ψψ⁻¹ I_ψθ in the limit |
| All that is not quadratic | a remainder, by its mean and mean square (`RemainderMean`, `RemainderVariance`) | its size in N and S |

Rules: every statement is an inequality at finite N, M, S, k, p, with its remainder, and limits are taken afterwards; so S and p may grow with N at any rate, and the order of limits is not fixed in advance.
KL does not change under θ = θ₀ + h/√N, so nothing need be rescaled in the statements; the limit is taken in h.
- *`ThreeErrors`, by hand.* At size N, loss = floor + headN. The floor is at most the loss at N of the head trained at M, as the best head is no worse, and that is at most c times its loss at M, embedder + headM, plus a rest.
  So E loss ≤ c (E embedder + E headM) + E headN + E rest; the mean square by (x₁ + x₂ + x₃ + x₄)² ≤ 4 Σ xᵢ². Nothing is assumed on the laws of the errors: a measured law bounds their means and mean squares.
  With c of order N/M this is the safe bound; where the floor is known to stay constant (B28), use loss = floor + headN itself.
- *`Capacity`, by hand.* Near the truth, H_n = V + n Σ βₐβₐᵀ with one β for each of the d coordinates of θ: V from the part of the error that averages out over data, β from the part that all data share. If G ≤ inverse of H_M in the sense
  form H_M (G x) (G x) ≤ form G x x (an inverse, a pseudo-inverse, a ridge), then t = ⟨β, Gβ⟩ has M t² ≤ t, so M t ≤ 1, and tr(H_N G) ≤ tr(H_M G) + d (N − M)/M. 20 000 random cases: no violation, and equality occurs.
- *What it says.* A head trained at M on S sets and *used as it is* at N, in the well-specified limit: E KL ≈ ½ [p_eff + d (N/M − 1)] / S at most. Only the d directions pay for N, whatever the network's size.
  A *new head at N*, as in PAIRS, has M = N in its own stage: p_eff / 2S₂, plus the embedder's floor, constant in N by B28 in the linear-Gaussian case.
- *`LargeSize`.* With an error per datum of shared part b and fluctuating part v (as squares), I · 2 KL ≤ N b + v. At large N a shared error must have b ≲ 1/N to be harmless.
- *Checks.* `MeanLaw` and `VarianceLaw` hold to 10⁻¹³ for 400 random finite laws, none normal. In the example above, `Capacity`'s form for H_n is a limit only: at N = 100 it gives tr R ≤ 6 at M = 20 against the true 6.4, and at N = 10⁴, M = 100,
  101 against 103; at M = 1, N = 100 it gives 101 against 296, as the prior and the curvature in θ matter at small M.
- *Order.* (1) `ScalingStatements`, finite algebra: done. (2) C, K₃, K₄ for an average over S independent sets; a linear head by ridge or stochastic gradients (B15). (3) (done, below) H_n for the linear-Gaussian model, profile and marginal together, exact at every N.
  (4) Smooth models: the remainder in N (Laplace, Bernstein–von Mises). (5) No sufficient statistic: the misfit of the likelihood and its rate in k (B29, below). (6) Rates in the width.

**The linear-Gaussian model** (B27, step 3; asked for by the user, *all proved* on 2026-12-29). Statements `UAT.Pairs.GaussianStatements`; proofs `profile-invariant`, `eliminate`, `efficient`, `divergence` (`GaussianNuisance`), `size-mean`, `growth`, `reuse`,
`reuse-fair` (`GaussianSizes`), `model-errors`, `retrained` (`GaussianRuns`), as by hand below; the comparison of inverses is `compare` in `GaussianForms`.
The model that `ThreeErrors` and `Capacity` ask for, at every N and M, for any number of coordinates of θ and ψ, and heads whose log-density is off by a function *linear* in θ, ⟨θ, Σ e(xᵢ)⟩.
1. *Profile and marginal at once* (`Eliminate`). Complete the square: with C K = Bᵀ and C r̂ = r, joint(θ, ψ) = ℓ(θ) + r·r̂/2 − ½ C(ψ − r̂ + Kθ). So every functional of ψ that commutes with constants and does not see a translation (`Invariant`)
   gives ℓ up to a constant: the supremum, and log ∫ exp. ℓ has score s − Kᵀr and precision A − BK, the Schur complement.
2. *The divergence* (`Divergence`). In the same way, with M in θ: M(b + e) − M(b) − ⟨e, S b⟩ = ½ ⟨e, S e⟩, S the posterior covariance. For log ∫ exp this is KL(p ‖ q); for the supremum it is how far the head's log-likelihood at the true best
   fit is below its maximum, half of its −2 log λ there. So the remainder of `ThreeErrors` is 0, and a KL bound is a bound on a shift of the profile likelihood.
3. *Sizes.* For a truth τ let b be the mean of e and V its covariance. Then loss_n = ½ E (n² ⟨b, S_n b⟩ + n tr(S_n V)), S_n = (P + n I)⁻¹ (`SizeMean`). From n I ≤ P + n I ≤ (n + π) I for P ≤ π I, and the lemma A ≥ t B ⇒ t A⁻¹ ≤ B⁻¹
   (0 ≤ B(y − t x) at y = B⁻¹e, x = A⁻¹e): n/(n + π) L_n ≤ loss_n ≤ L_n with L_n = ½ E (n ⟨b, I⁻¹ b⟩ + tr(I⁻¹ V)) (`Growth`). This is the large-N law with its rate, π/N: linear in N for a bias, constant for the rest.
4. *From M to N.* (π + M)(P + N I) ≥ (π + N)(P + M I) for M ≤ N, so loss_N ≤ (N/M)² (π + M)/(π + N) loss_M (`Reuse`), and with b = 0 the factor is (N/M)(π + M)/(π + N) ≤ 1 + π/M (`ReuseFair`).
5. *Over runs.* `ModelErrors`: these heads satisfy `Errors` with rest = 0. `Retrained`: for a new head at N, E loss ≤ (N/M)(π + M)/(π + N) E fair + E headN, with fair the loss at size M of an *unbiased* head for the embedder. It does not grow with N,
   and the error of the head trained at M drops out: it matters only through the embedder it leaves behind.
- *Why unbiased.* If the truth is random, the best head at size M shrinks towards the prior, so it has a bias b(τ), and used at N it costs N ⟨b, I⁻¹ b⟩/2. The best heads at M and N differ. An unbiased head exists if the mean of T over x is linear in that of φ over the truths.
- *Constrained nuisances* (`Efficient`). K = (Pψ + N Iψ)⁻¹ N Iψθ is the same at every N only if ψ has no prior, or is uncorrelated with θ. With an auxiliary measurement of ψ, as at the LHC, the target score T − Kᵀ U changes with N, so a head trained at M is biased at N
  even if perfect. A head trained at N is not. This is not quantified yet.
- *Nothing is assumed on the law of the data*: b and V are taken under any law, so a mismodelled simulation enters as a bias b, with a loss that grows like N.
- *Checks.* 1500 random models with 2 + 2 parameters, finite laws of the truth and the data, N up to 10⁴: the three identities (`Eliminate`, `Divergence`, `SizeMean`, the last by enumeration of the data) hold to 10⁻¹³; no violation of `Growth`, `Reuse`, `ReuseFair`, each nearly an equality in some case.
- *Not covered*: heads with a wrong posterior width (an error quadratic in θ; then the KL has a logarithm, as in B28), so the posterior given the pool, which is wider, is not in the class. That log ∫ exp satisfies `Invariant` belongs in `stats/`.

**No sufficient statistic** (B29; asked for by the user on 2026-12-29). B29a, d and e are proved (2026-12-29): statements in `UAT.Pairs.MisfitStatements`, proofs in `UAT.Pairs.MisfitShare` (`share`, `cells`, `every-truth`) and `UAT.Pairs.MisfitRuns` (`young`, `misfit-limit`, `four-errors`). B29c is proved too (2026-12-29): `Stats.Pairs.NearLinear` (`embedder-loss`, `uniform-loss`), `NearLinearPool` (`pool-only`) and `AnyEmbedder` (`histogram-mean`, `grid-mean`, `trained-mean`). B29b and f are open. `GaussianStatements` assumes that T and U are sufficient; only the embedder may miss part of them. What if no statistic of fixed size is
sufficient, but k outputs come close, as in Barron and Sheu? *Known*: likelihoods within ε per datum of a family, with a loss of order (N ε)² (`near-optimal`, `nearly-hidden-final`); outputs with ε = L/(1 + m) for (1 + m)ᵈ of them (`grid-rates`);
no k functions serve every model (`noBasis`). *Missing* before B29: the misfit as an error of its own in the bounds over runs, and the right growth with N.
The object is the misfit of the likelihood itself, m(θ, x) = log p(x given θ) − ⟨w θ, φ x⟩ − a θ, up to a function of x, for the best w and a. No t* appears. Three regimes, by hand, for ε(k) the size of m:

| Regime | Loss | Status |
|---|---|---|
| Worst case over data sets, ε uniform | (N ε)² | proved |
| On average over data, any θ | N ε², up to a constant, as in Barron and Sheu | proved, for a surrogate made from any k outputs (`uniform-loss`, B29c) |
| Smooth model, large N | constant in N: −½ log(1 − ρ(k)), with ρ(k) the largest share, over the truths θ₀, of the variance of the score ∂ log p(x given θ₀) that is not linear in φ | proved for the linear-Gaussian model (B28), with one ρ for all truths (B29d); the limit is open |

In the last, what is sufficient near θ₀ is the score at θ₀, which always exists for a smooth model. It changes with θ₀, and *that* is why no fixed t* exists: k outputs must approximate a whole family of scores in mean square, a Barron–Sheu problem for scores.
*Example*: the Cauchy location model, no sufficient statistic of fixed size. With k fixed histogram bins, for θ₀ in [−1, 1], numerically ρ(k) ≈ 8.8/k²: 0.117 at k = 8, 0.0085 at 32, 0.00054 at 128,
so a large-N loss of 0.062, 0.0043 and 0.00027 nats by the formula.

| Step | Statement | Route |
|---|---|---|
| B29a | *Misfit in the bounds over runs.* `Errors` with a fourth error, the misfit, apart from what the embedder loses by training; loss ≤ (1 + t) (the bound without it) + (1 + 1/t) (the misfit's), for any t > 0 | as `remainder-variance` |
| B29b | *Errors that are any function of θ*, in place of ⟨θ, e⟩: `SizeMean` for the variance under the posterior of Σ m(θ, xᵢ), so a part shared by all data and one that averages out | the form is Cov under the posterior; finitely many θ first |
| B29c | *N ε² on average* (B25c (i)), for any embedder and any likelihood; histograms and trained embedders as uses. Done (2026-12-29): `uniform-loss`, `histogram-mean`, `grid-mean`, `trained-mean`; statements in `Stats.Pairs.NearLinearStatements`, `HistogramStatements`, `TrainedMeanStatements` | `step-three`, which has the chain rule in it, and log z ≤ z − 1; below |
| B29d | *Scores in place of t**: the linear-Gaussian bounds at each θ₀ with φ the same for all, ρ = ρ(k) uniform in θ₀ | `floor-constant` as it stands, at each θ₀ |
| B29e | *Rates*: ρ(k) ≤ (L/(1 + m))² / I for scores with Lipschitz constant L in x and (1 + m)ᵈ bins; smoother scores and splines or polynomials later | `grid-rates`; Barron–Sheu for the smooth case |
| B29f | *The limit*: a smooth model against its linear-Gaussian one, with a remainder in N | Laplace, Bernstein–von Mises; large |

B29a, d and e need no limit, and give a bound in k, M, N and the numbers of simulated sets together. *By hand*, in the linear-Gaussian model at each truth t:
1. *`Share`.* If each combination z of the scores at t is within εε ∣z∣² in mean square of a linear function of φ, so is its fit (`fit-best`, as the fit of T and of U together is that of z). With information ≥ ι in every direction that is at most ρ = εε/ι
   of the score's variance. `EveryTruth`: `floor-constant` at each t, with one ρ. So the loss for one coordinate is at most −½ log(1 − ρ) at every N and t (`gap-bound`), and no t* was used.
2. *`Cells`.* In a cell every score is within ε of its centre; take the centre's combination as the weight, then Cauchy–Schwarz. The number of cells and a Lipschitz constant give ε as in `grid-rates`; that arithmetic is in `stats/`.
   The outputs of a histogram sum to 1, so centred scores have centred fits. For other φ a constant output must be among them, or φ centred at each t.
3. *`Young`.* 2 ⟨e, S m⟩ ≤ t ⟨e, S e⟩ + s ⟨m, S m⟩ for s t = 1, then means, by `size-mean`.
4. *`MisfitLimit`.* tr(J V) = E ⟨m, J m⟩ − ⟨b, J b⟩ ≤ κ E ∣m∣², and ⟨b, J b⟩ ≤ κ ∣b∣². So one formula, ½ κ (n β² + ε²), has two of the three regimes above: n ε² if the misfit may be biased, constant if it is not.
5. *`FourErrors`.* The best head at N is no worse than the fair one, trained ⊞ m; `Young`, then `ReuseFair` for the trained part and `growth` with `MisfitLimit` for m. The misfit is taken at size N, so it is not multiplied by c.
- *Checks.* 4000 random models (2 parameters, finite laws, N up to 1000, `build/scratch/misfit.py`): no violation of `Share` with `Cells`, of `EveryTruth`, `Young`, `MisfitLimit` or `FourErrors` (the last for one truth); all but `Share` are within 6 % of an equality in some case, `Share` within 27 %.
- *Two ways to count the misfit.* `EveryTruth` lets the head be the posterior given the pool; `FourErrors` keeps the head's width right and asks for one use of the outputs at all truths. The second is larger, but covers training.

*B29c, by hand.* The user asked for a statement that is not only about histograms (2026-12-29). Take any finite log-density s and any k outputs φ, and write s (θ , x) = a θ + b x + ⟨w θ, φ x⟩ + e (θ , x), ∣e∣ ≤ ε.
Let Z θ = E_θ exp (− e) and r = e + log Z. Then q = p e^{−r} is a density, and log q (θ , x) = c θ + b x + ⟨w θ, φ x⟩, so its posterior depends on the pool only (`PoolOnly`, by `pool-posterior`).
1. ∣e∣ ≤ ε gives ∣log Z∣ ≤ ε, so ∣r∣ ≤ 2ε. `step-three` needs r ≥ −1, hence 2ε ≤ 1.
2. log Z ≤ Z − 1 and exp (− e) ≤ 1 − e + e² (for e ≥ −1) give E_θ r ≤ E_θ e + Z θ − 1 ≤ E_θ e².
3. `step-three`: E KL + KL (marginals) = N E r, and the second term is not negative. So E KL ≤ N E e² (`EmbedderLoss`), the mean square as in Barron and Sheu, and ≤ N ε² (`UniformLoss`). The hypothesis there is qbs's `Separated`.
4. *Histograms*: a point in each cell gives `Separated` (`HistogramSeparated`, proved in qbs), so N ε² (`HistogramLoss`) and, with the grid, N (L/(1 + m))² for (1 + m)ᵈ cells (`GridLoss`). The cells may have mass 0.
5. *Trained embedders*: `separated` (`Stats.Pairs.TrainedPairs`) gives `Separated` with C = chainEps J (2η) from a head within η on every pair. So N C² on average (`TrainedLoss`), against (N C)² for the worst data set. b x = s (θ₀ , x) is a signed test. The outputs must be, too.
- *Checks* (`build/scratch/nearlinear.py`, `histogram.py`): 110 000 random finite models with random φ and 186 000 histograms, up to 4 parameters, N ≤ 3 by enumeration: no violation. The largest E r was 0.56 E e² (at ε = ½), so the constant could be near ½ for small ε.
- *Heap*: `TrainedStatements` alone needs over 1700M to import, as `RatesStatements` does too. Its hypotheses in a record or a data type exhaust 2 GB; as a plain definition (`Stats.Pairs.WithTrained`) they check in 12 s.
- *A correction in the proof*: the draft of `EmbedderLoss` claimed that e² is integrable. ∣e∣ ≤ ε bounds only the value of e, not its positive and negative parts, so this can fail; it is now a hypothesis. `UniformLoss` does not need it: its proof takes log (exp e) in place of e.
- *Not covered*: the error of the head that is trained at N, which comes on top; that training finds such a φ; a nuisance (next).

*B29c with a hidden nuisance* (done 2026-12-29: statements in `Stats.Pairs.NearLinearHiddenStatements`; `processing` in `Processing`, `marginalise` in `NearLinearHiddenMean`, `marginal-pool-only` in `NearLinearHiddenPool`, all cases in `AnyEmbedderHidden`). The prior is π ⋉ ρ, with ρ depending on θ or not, one ψ for the whole data set, and s within ε, at every (θ, ψ), of a function linear in φ x. Compared are the marginal posteriors of θ.
1. `Processing`: for a function g of the parameter, KL (g P ‖ g Q) ≤ KL (P ‖ Q). With v the density of g P by g Q, KL (P ‖ Q) = KL (g P ‖ g Q) + KL (P ‖ Q (v ∘ g)), and Q (v ∘ g) has mass 1, so the last term is not negative. The proof integrates one inequality for x = dP/dQ and u = v ∘ g in [0, ∞], x log x + u ≥ x + x log u (`ProcessingPoint.point`), which holds at 0 and ∞ too, so it needs no null sets. It does not use that Q has mass 1.
2. `Marginalise`: `LossAtMost` κ for (θ, ψ) gives `MarginalLossAtMost` κ for θ, by 1 at almost every data set. v is the ratio of the marginal likelihoods, normalised by the evidences. So every case of B29c carries over, with no new work for histograms, grids or trained embedders.
3. `MarginalPoolOnly`: `pool-only`, pushed forward.
- *Checks* (`build/scratch/nearlinear_hidden.py`): 51 000 random finite models, up to 3 values each of θ and ψ, N ≤ 3 by enumeration: no violation of 1 or of the bound N E e²; the largest mean divergence for θ was 0.50 N E e².
- *Enough, not necessary*: a φ that is poor for ψ may be good for θ (`hidden-free`). Nothing is said on how φ is trained, and ψ is shown to no head. A profiled ψ is not covered.

*A head trained at N* (done 2026-12-29: statements in `Stats.Pairs.HeadAtNStatements`; `new-head` in `NewHead`, `head-at-n` in `HeadAtNMean`, all cases in `HeadAtN`, from `NearCases`). The bounds of B29c are for a surrogate that we construct. Let κ be the mean KL from the posterior given the pool to the head's, with a hidden nuisance or not.
Then the head is within N ε² + κ of the true posterior of θ.
1. *Joint laws.* Everything is stated for laws of (θ, data): with the same law of the data, their KL is the mean of the KL of the posteriors. So θ may be in any space. `split-law` is for finitely many θ, and asks for log posteriors that are finite at every pool; with a hidden ψ the surrogate's need not be.
2. `NewHead`: P the truth, R the posterior given the pool, H the head, U any function of the pool. With v = dP/dU, u = dR/dU and w = dR/dH, dP/dH = v w / u. u and w are functions of the pool, so they have the same means under P and R, and KL (P ‖ H) = KL (P ‖ U) + KL (R ‖ H) − KL (R ‖ U). The proof integrates log a ≤ a − 1 for a = t u / (v w), t = dP/dH, against P (`NewHeadPoint.new-point`): it holds at 0 and ∞ too, so no null sets.
3. `HeadAtN`: this with the surrogate of `hidden-uniform` for U, which must be measurable in the pool: w and a are tests, but `PooledModel` does not say so, so it is built again from them.
- *Checks* (`build/scratch/head_at_n.py`): 105 000 random finite models with a hidden ψ, N ≤ 3, 83 000 of them with an embedder that loses something: the split holds to 3e−15, no violation of 2 or 3; the embedder's part was at most 0.50 N ε².
- *Assumed*: that the posterior given the pool exists. *Not covered*: that training makes κ small, or finds the embedder.

**Why the paper's Figure 1 works** (B28; the user's question of 2026-12-29). The statements for the linear-Gaussian limit, `UAT.Pairs.FloorStatements`, are all proved (2026-12-29): `fit-split`, `fit-best`
(`UAT.Pairs.Floor`), `floor-constant`, `hidden-free`, `hidden-share` (`FloorVariance`), `mean-kl`, `gap-bound` (`FloorGap`). The rest is by hand and numerical. The figure: x | θ, ψ ~ N(θ, ψ) in the plane, θ the target, the
covariance ψ hidden, 128 outputs, trained on sets of up to 2 and then with a new head at each N up to 10⁵.
- *No box theorem explains it.* With k = 128 and d = 2, sums of m embeddings fill a box only for m ≥ 64, so B26 starts at M = 65 and `trained-tuples` at 128. With so many outputs a generic pool of two data gives the
  data up to order, so the loss on pairs does not single out a good embedder. The paper's assumption (A3), an image with interior, fails too for a smooth embedder.
- *Exact sufficiency is not needed.* As N grows, the pool is an average, and normal in the limit. The information on the parameters that it keeps is Cov(T, φ) Cov(φ)⁻¹ Cov(φ, T), against Cov(T) in the
  data (T the statistic, φ the embedder, covariances under the model): the part of T that a *linear* function of φ explains. So for smooth models one expects, by the usual asymptotics,
  floor → −½ log det of that share, a *constant* in N, 0 if T is affine in φ. The bound (N ε)² grows because it is for the worst data set.
- *With the mean as target and the covariance hidden*, it is enough that x is affine in φ and that the pool determines ψ in the limit: the scores of mean and covariance are uncorrelated for a normal law. The other three
  coordinates of T matter only through ψ, so the floor goes to 0 even if they are not affine in φ.
- *Numbers.* One layer of random tanh features, *untrained*, at one θ and ψ like the paper's: the share of x₁ explained linearly is, in the median of 5 draws, 0.83 with 5 outputs, 0.9988 with 16 and 0.99999 with 40;
  the last two lose 6 · 10⁻⁴ and under 10⁻⁵ nats. For x₁² it is 0.96 and 0.999. So with 128 outputs the figure may say little about training on pairs. A test: the same figure for an untrained embedder, and
  for M = 1.
- *The counterexample `PairsFail` is mild in this sense.* For normal data with both parameters unknown, (x, eˣ) keeps the share (σ⁴/2) / (e^{σ²} − 1 − σ²) for the variance: the expected loss tends to 0.04 nats
  at σ = 0.5, 0.18 at σ = 1 and 0.91 at σ = 2, for all large N.
- *The statements*, for the linear-Gaussian limit, with any number of outputs and at every N. Let ρ be the largest share of a score's mean square that is not linear in φ. The posterior variance from the pool is
  at most 1/(1 − ρ) times that from the data (`FloorConstant`), so the mean KL divergence for one coordinate of θ is at most −½ log(1 − ρ) (`MeanKL`, `GapBound`). With a hidden ψ whose scores are uncorrelated with
  those of θ, a share ρ for θ and any ρ′ < 1 for ψ give 1 − ρ/(1 − ρ′) in place of 1 − ρ (`HiddenShare`); for ρ = 0 nothing is lost (`HiddenFree`): the case of the figure.
- *Proof, by hand.* The variance is v = sup 2⟨c, x⟩ − Q x y, so it falls as Q grows. The fit has energy at least 1 − ρ times that of the score (Pythagoras), so Q_pool ≥ (1 − ρ) Q_full. For `HiddenShare`, the cross term of the
  fits is minus that of the residuals, at most √(ρ ρ′) by Cauchy–Schwarz; complete the square in y.
  In Agda the order is not decided, so `hidden-share` uses that variances are not negative in place of the sign of 1 − ρ′ − ρ, and neither square roots nor a division by ρ′. The symmetry of the priors is not used.
  `gap-bound` needs exp > 0; the first draft left that out and was false (exp = −1).
- *Checks.* 20 000 random models: no violation, and `HiddenShare` can be nearly an equality. For a model that is not Gaussian, the limit was tested exactly: x in {0, 1, 2}, density ∝ exp(θ T x) with T = (0, 1, 4)/2, θ uniform on 41 points
  of [−1, 1], and φ = (0, 1, 3), which is exact on pairs and not on triples. The loss is 0 for N ≤ 2, 0.0007 at 3, 0.0027 at 10, 0.0039 at 80 and 0.0041 at 160; extrapolated in 1/√N it tends to 0.0047, against 0.0048 from the formula.
- *Not covered*: the limit itself (a quantitative Bernstein–von Mises theorem), a head that is not the best one, and why training keeps the statistic near the span (B21). Training on pairs does not enter these statements.

**Any smooth likelihood, to any precision, from one training size** (B30; asked for by the user on 2026-12-30). *A draft with a hand proof: nothing is stated or proved in Agda.* B6 and B26 give an error per datum of order k J δ/m and k m J δ, where J counts
the steps to a box of the *trained* embedder. Nothing bounds J as k grows, and with δ ≈ 4 M ε_k the factor k remains. Here there is no box, no J and, in B30b, no k in the error. The price is M of order k².

*Setting.* D is compact and path-connected (say [0, 1]ᵖ), tω : D → ℝᵏ continuous, f : D → ℝ continuous (a log-likelihood ratio s θ − s θ₀), δ the defect of f at size M: equal pools of M data give sums of f within δ. If tω D lies in an affine subspace, take its dimension for k.

| Step | Statement | Error per datum |
|---|---|---|
| B30a | If M ≥ 4k² + 8k, f is within 2 (k + 2) δ/M of the affine function of tω that agrees with it at k + 1 data v₀, …, v_k, the same data for every f | explicit, linear in k |
| B30b | If M ≥ 16k² + 26k + 4, f is within δ/M of some affine function of tω | at most twice the least possible, as δ ≤ 2 M × the error |
| B30c | Let ε_k be the least ε such that some continuous T with k outputs has s `Separated` within ε, and let the defect of tω at size M be at most η above that of every such T, for all θ. Then with M as in B30b, s θ − s θ₀ is within e = 4 ε_k + η/M of affine in tω, and if 2 e ≤ 1 the mean KL at size N is at most N e², for *every* N | goes to 0 with ε_k and η/M |
| B30d | ε_k → 0 for every s continuous on D × Θ, both compact. If the ratios have r derivatives in x, bounded for all θ, ε_k ≤ C k^{−r/p}; the same with d for p if in θ | known approximation theory; here only r = 1 is proved (`grid-rates`, `histogram-rates`; the cells of the latter are not continuous, those of `hat-network` are) |

In place of near-best training, a head within η′ of the true ratio on all sets of size M gives δ ≤ 2 η′ (`HeadDefectAt`), so e = 2 η′/M.

*The frame.* Choose v₀, …, v_k in D so that the simplex of the tω vᵢ has the largest volume. By Cramer's rule every tω x has all k + 1 barycentric coordinates in [−1, 1]. Use coordinates with tω v₀ = 0 and tω vᵢ = eᵢ; so ∣tω x∣ ≤ 1 in the sup norm. This is what replaces J:
the frame is affine-invariant and is chosen after training.

*Filling.* For every n, the pools of n k data contain the cube [k + 1, n − k − 1]ᵏ.
1. Let γᵢ be a path in D from v₀ to vᵢ. For t in [0, n]ᵏ take on each axis i ⌊tᵢ⌋ copies of vᵢ, one datum at time tᵢ − ⌊tᵢ⌋ of γᵢ, and copies of v₀ up to n data. The pool Φ t is continuous in t.
2. ∣Φ t − t∣ ≤ k + 1: in one coordinate, each of the k − 1 other axes adds at most 1 and the axis itself at most 2.
3. For z in the cube, t ↦ z − (Φ t − t) maps [0, n]ᵏ to itself, so by Brouwer it has a fixed point, and Φ t = z.
All of these data but k (the moving ones) are among the vᵢ.

*B30a.* Let g be f minus the affine function that agrees with it at the vᵢ, G = sup ∣g∣. g has the same defect as f, and g vᵢ = 0.
1. Take x with barycentric coordinates λᵢ. The positive ones sum to A ≤ (k + 2)/2, as they sum to 1 with the negative ones and ∣λᵢ∣ ≤ 1; the negative ones to 1 − A.
2. Put n = 2k + 4 and L = ⌊(M − n k)/A⌋. On the left L copies of x and ⌊L ∣λᵢ∣⌋ of vᵢ for each λᵢ < 0; on the right ⌊L λᵢ⌋ of vᵢ for each λᵢ > 0. Each side has at most M − n k data.
   The pools differ by r with ∣r∣ ≤ 1 in each coordinate, as v₀ counts for nothing.
3. Add on the right n/2 copies of each vᵢ, i ≥ 1, with pool (n/2, …, n/2); on the left n k data with pool (n/2, …, n/2) − r, which is in the cube of *Filling* as n/2 − 1 = k + 1. Fill both sides to M with v₀.
4. Now the pools are equal. The sums of g are L g x + (k values) and 0, so L ∣g x∣ ≤ δ + k G, and G ≤ δ/(L − k). For M ≥ 4k² + 8k = 2 n k, L ≥ M/(k + 2) − 1, and L − k ≥ M/(2 (k + 2)) as M ≥ 2 (k + 1)(k + 2).

*B30b.* Now let g be f minus its *best* affine approximation, E = sup ∣g∣.
1. By the characterisation of best uniform approximation (duality of linear programs, Carathéodory) there are probabilities P and Q on D with at most k + 2 points together, with the same mean of tω, and g = E on P, g = −E on Q.
2. Put n = 4k + 6. On the left ⌊(M − n k) pᵢ⌋ copies of each point of P, on the right the same with Q. The pools differ by r with ∣r∣ ≤ k + 2. Correct as above: n/2 − (k + 2) = k + 1.
3. All data but at most c = 2 n k + k + 2 = 8k² + 13k + 2, both sides together, are points of P on the left or of Q on the right. So the sums of g differ by at least 2 M E − 2 c E. Hence E ≤ δ/(2 (M − c)), which is at most δ/M if M ≥ 2c.
The correction costs only c E, *the error that is being bounded*: that is why neither k nor J is left.

*B30c.* If s is separated by T within ε, the ratios are within 2 ε of affine in T, and T has defect at most 4 M ε. So δ ≤ 4 M ε_k + η, and B30b gives e. Then b x = s θ₀ x turns the ratios into the form that `uniform-loss` assumes.
- *Order of limits.* For a precision e₀ take k with ε_k ≤ e₀/8, then M ≥ 16k² + 26k + 4, then train until η ≤ M e₀/2. N is free. Smoothness only sets the rate; with the factor k J of B6 it would need r > p, and J bounded.
- *Checks* (`build/scratch/no_box.py`, 2026-12-30). k = 1, exactly, with embedders that move by steps of at most 1 on a grid, so that sums of integers fill as in *Filling*: no violation of B30a or b in up to 150 random cases for each M; E M/δ was at most 0.507 at M = 46 (0.5 is the least possible), and at most 0.75 even at M = 2.
  k = 2 and 3, 40 and 10 random curves: the data of B30a were found each time, with equal pools, and all the counts hold. B30b was tested for k = 1 only.
- *What it does not say.* M of order k² is a proof's size: with k = 128 it is 265 476. With a curve, M ≤ k can fail (B26), so M must grow with k, but whether of order k is enough for B30b is open; better rounding of the weights would lower r. If m embeddings are known to fill a cube of half-width k + 2 in the frame, M ≥ 4m + 2k + 4 is enough.
  η is a uniform defect, not a training loss; from a loss it needs the analogue of B9 or B11b at size M. D must be connected: counts and categories are out, and so are embedders that are not continuous.
  With a hidden ψ the set's log-likelihood is not a sum over data, so B30 does not apply as it stands: `hidden-uniform` covers N, but not what training at M says about the embedder.
- *For Agda.* `src/`: B30a with *Filling* and the frame as hypotheses is algebra (floors need the Archimedean property, and a cut of A ≤ (k + 2)/2 without deciding signs). Then the frame (a maximum over a compact set: up to a factor 1 + τ constructively) and *Filling* (Brouwer: not in this library, agda-reals or qbs; Sperner's lemma gives pools within any τ,
  so a defect for nearly equal pools would avoid the exact zero). B30b besides needs the certificate P, Q: take it as a hypothesis first; for approximate ones the bound changes by a multiple of their error. `stats/`: B30c from `uniform-loss`.

**The main theorem: fixed k, training at M, use at N, with ψ marginalised** (B31; agreed with the user on 2026-12-30). *The bound for one run (`quality-kl`, B31c) and bounds for the mean and the variance over runs (`quality-runs`, B31e) are proved in Agda (2026-12-30); the leading order (B31f) and the spread over data sets (B31g) are a plan with hand proofs and numerical tests.*
Wanted, in the style of Barron and Sheu: for any k, M and N, an upper bound on the mean KL divergence between the true and the estimated *marginal* posterior of θ, then approximate means and variances of it, in terms of the errors of training. ψ is hidden throughout, and M is not tied to k.
Profiled versions come after (B31p). B30 is the case with no nuisance and M large; it is not needed here.

*The quantities.* One run gives an embedder φ with k outputs, a head q_M trained with it on sets of size M, and a new head q_N trained on the frozen φ at size N. All means are over θ, ψ and the data.

| Symbol | Meaning |
|---|---|
| ε_k | the least error per datum, at every (θ, ψ), of the log-likelihood against functions affine in k outputs (`Near`) |
| D_n(φ) | what the embedder loses at size n: mean KL from the marginal posterior to the posterior given the pool |
| e_φ | error of training the embedder: D_M(φ) less M ε_k², or 0 if that is negative |
| e_M | error of the fixed-M head: its mean KL from the posterior given the pool, at size M |
| e_N | error of the fixed-N head: the same for q_N at size N |
| Δ(M, N) | the mismatch of sizes: what is lost at N by an embedder that is perfect at M |

*The theorem.* For every s, s′ > 0 with s s′ = 1, and κ = D_M(φ) ≤ M ε_k² + e_φ,

  **loss_N = D_N(φ) + e_N,  D_N(φ) ≤ (1 + s) Δ(M, N) + (1 + s′) (N/M) ½ (e^{2κ} − 1).**

To first order, and with Δ = 0 (then s′ = 0): **loss_N ≤ N ε_k² + (N/M) e_φ + e_N**. The three terms are approximation, training of the embedder and training of the head at N.
- *The fixed-M head.* It is thrown away, so e_M does not enter the loss at N. It enters what can be *measured*: the loss at M is D_M(φ) + e_M, so e_φ + e_M can be estimated and e_φ alone cannot; putting the sum in place of e_φ is safe. Its harm to the embedder is part of e_φ. If q_M is *used* at N, `reuse` applies, with a factor of up to (N/M)².
- *The factor N/M* is for the worst direction of the error (B32a: only for what the embedder's error sees of ψ; with no nuisance the factor is 1). `Capacity` says that only the directions that all data share pay it, and `four-errors` that a misfit without bias costs a constant: the bound is safe, not sharp, in most cases.

| Step | Statement | Re-used | New |
|---|---|---|---|
| B31a | *Optimal at N*: the best embedder with k outputs and the best head lose at most N ε_k², for 2 ε_k ≤ 1; with a trained head, N ε_k² + e_N. Any model, any M | `hidden-uniform`, `head-loss`, `hidden-histogram` and the other cases: *proved* | e_N as an excess log-loss over all functions of the pool, so that it can be measured and the posterior given the pool need not exist (was the next step before B30) |
| B31b | *At M*: κ ≤ M ε_k² + e_φ, and the loss at M is κ + e_M | B31a at size M; `split-law`, `new-head` | bookkeeping |
| B31c, **proved** in the form of `quality-kl` (goal 1) | *From M to N, for any model*: if D_N ≤ (1 + s) Δ + (1 + s′) c D_M holds for φ (`Carries`), then the theorem with c for N/M | `three-errors` | `Carries` as a hypothesis, to be supplied by B31d, or by `hidden-final` (M ≥ 2m, strong minimality). **Assembled** for one coordinate of θ and any head at M: `UAT.Pairs.Quality`; "The assembled theorem", below |
| B31d | *`Carries` in the linear-Gaussian model*: **proved** (2026-12-30), for one direction of θ at a time, any number of coordinates of θ and ψ, any k; the mismatch explicit | `FloorStatements`, `FloorVariance` (`sharper`) | `UAT.Pairs.SizeTransfer`, `SizeTransferLoss`; the divergence for several directions at once is left |
| B31e, **proved** in the form of `quality-runs` (goal 2), with the variance | *Mean over runs*: E loss_N ≤ (1 + s) Δ + (1 + s′)(N/M) E ½(e^{2κ} − 1) + E e_N. *Mean square*, so an upper bound for the variance, by (x + y + z)² ≤ 3 Σ | `Expectation`, `three-errors`, `Random` for high probability | short |
| B31f | *Approximate mean and variance over runs*, small errors: the KL is a quadratic form in the errors of φ and q_N, with moments C, K₃, K₄ | `mean-law`, `variance-law`, `spread-by-mean`, `two-stages`, `remainder-mean`, `remainder-variance`; `Capacity` for the growth in N | the form for an embedder's error: H_N on the errors of φ |
| B31g | *Over data sets, one run*, linear-Gaussian: KL = Σᵢ ½ [log (1 + yᵢ) + (χᵢ² − 1) yᵢ/(1 + yᵢ)], 1 + yᵢ the eigenvalues of the ratio of the two posterior covariances. Mean D = ½ Σ log (1 + yᵢ), variance ½ Σ (yᵢ/(1 + yᵢ))² ≤ 2 D². The total variance is the mean over runs of this plus the variance over runs of the mean | `mean-kl`, `two-stages` | fourth moment of a normal law, as a hypothesis on moments |
| B31h | *Smooth models*, **the main goal now, with B32**: 1, remainders as parameters; 2, a two-sided bound for any smooth model at every size ("Smooth models: a two-sided bound at every size", below). `HiddenFail` shows that small training sets can hide what is lost at N, whatever the training | B31d; qbs `Entropy`, `KLDiv` | Stam's inequality, and the step from M to N |
| B31i | *Rates*: ε_k ≤ C k^{−r/p} for r derivatives in the data | `grid-rates`, `histogram-rates` for r = 1 | splines or polynomials |
| B31p | *Later: the profile versions of a to i.* In the linear-Gaussian model `eliminate` gives the same score and precision for the profile, so B31d carries over, and `divergence` says what the KL means there. For other models first settle which loss a head has for a profile (B17) | `eliminate`, `profile-invariant`, `sup-topical` | after B31a–h |

*Order* (changed on 2026-12-30): d (done), h-1, h-2a to f, then B32 with the two-sided bound; of the linear-Gaussian steps only what those need; c, b, e, a when the theorem is assembled; g, i, p last.
*Now* (goals 1 to 3 reached, 2026-12-30): first the size of mismatch, gap, S and Λ in realistic models, by numbers and then as a goal 4; the choices are in NEXT.md.

*When there is a mismatch.* The sufficient statistic does not depend on the size: here it is (T, U), the scores for θ and ψ. But in this model the posterior of θ from n data uses only T − K_n U, K_n = n I_θψ (n I_ψψ + Π)⁻¹, Π the prior precision of ψ; so (T, U) is not *minimal* at size M, and training there need not notice that U is lost.
`theorem-1` assumes minimality, which excludes this: then a perfect fit at M is perfect at N, and Δ = 0. So Δ is a worst case, for likelihoods where size M is (nearly) blind to part of the statistic, not a floor for every model. Many embedders keep U anyway.

*B31d in Agda* (statements `UAT.Pairs.SizeTransferStatements`, proofs `SizeTransferForms`, `SizeTransfer`, `SizeTransferLoss`, example `SizeTransferExample`). v and u are the posterior variances of ⟨c, θ⟩ from the data and from the pool, w the mean square error at N of the best estimate at M, λ = M/N.
- `size-transfer`: u_N ≤ v_N + (1 + s)(w − v_N) + (1 + s′)(u_M − v_M), for s s′ = 1 and any prior. `risk-least`, `shrink` (λ v_M ≤ v_N), `same-size`.
- `mismatch-prior`: w − v_N ≤ (1 − λ) × the part of v_M that is due to the prior. `mismatch-quarter`, for a flat prior on θ: **w − v_N ≤ ¼ (variance at M with a flat prior on ψ − variance at M with ψ known)**. No eigenvalues and no r; it implies Δ ≤ N t/(8M) below, direction by direction.
- `no-mismatch`: w = v_N for a flat prior on θ, if ψ has one too or the scores are uncorrelated.
- `carries-loss`: 2 KL_N ≤ (N/M)((1 + s) t/4 + (1 + s′)(e^{2κ} − 1)); `carries-free`: 2 KL_N ≤ (N/M)(e^{2κ} − 1) without a mismatch.
- `example-transfer`, `example-quarter`: one θ, one ψ, one output, M = 1, N = 2: 3/2 ≤ 5/6 + 2/24 + 2/2, with a mismatch of 1/24 and an embedder that loses.
- *Not covered*: ½ log det for several directions at once; the bound from two training sizes (5 below).
- *Checks*: the statements on 39 742 random models (`build/scratch/size_transfer.py`), no violation beyond rounding. Each module 4 to 11 s, at most 1.0 GB resident. The proofs were written by a Sonnet agent from the hand proof, and the statements were not changed.

*B31d, the first proof by hand* (that in Agda is by completing squares, without estimators or eigenvalues). θ has a flat prior. Let S_n be the best unbiased estimator of θ from n data that is linear in the scores, and V_n = P_n⁻¹ its covariance.
1. The posterior given the pool is at least as sharp as any unbiased linear function of the pool. The best such function at M is S_M + δ with δ uncorrelated with S_M, so E δδᵀ = V_M(J) − V_M, and ½ log det (1 + P_M E δδᵀ) = κ gives tr (P_M E δδᵀ) ≤ e^{2κ} − 1.
2. Use the same function at size N, rescaled by M/N. The mean square of δ does not grow: the part that all data share stays, the rest falls by M/N. And P_N ≤ (N/M) P_M, as N I + Π ≤ (N/M)(M I + Π). So its mean square in the norm P_N is at most (N/M)(e^{2κ} − 1).
3. S_M at size N differs from S_N by a function with mean square 2 Δ in that norm: Δ(M, N) = ½ tr (P_N Cov (S_M − S_N)). Both parts are uncorrelated with S_N, so by the triangle inequality
   **D_N ≤ ½ log det (1 + P_N Cov) ≤ ½ (√(2Δ) + √((N/M)(e^{2κ} − 1)))²**, and Young's inequality gives the form with s.
4. *The mismatch.* Diagonalise Π by I_ψψ − I_ψθ I_θθ⁻¹ I_θψ: mᵢ is the number of data that tell as much about coordinate i of ψ as its prior. Then S_M − S_N has coefficients of order mᵢ (N − M)/((N + mᵢ)(M + mᵢ)), and as (M + mᵢ)² ≥ 4 M mᵢ,
   **Δ(M, N) ≤ (N/(8M)) t**, t = tr (I_θθ⁻¹ I_θψ (I_ψψ − I_ψθ I_θθ⁻¹ I_θψ)⁻¹ I_ψθ), whatever the prior of ψ. For one θ and one ψ of correlation r, t = r²/(1 − r²), and exactly 2Δ = t m₀ (N − M)²/((M + m₀)² ((1 + t) N + m₀)) ≤ r² N/(4M).
   Δ = 0 if the scores of θ and ψ are uncorrelated, if ψ has a flat prior or is known, or if N = M.
5. *Two sizes remove it* (one ψ, N ≥ M′ > M): S_N = α S_M + (1 − α) S_M′ with ∣α∣ ≤ (M + m₀)/(M′ − M) and ∣1 − α∣ ≤ (M′ + m₀)/(M′ − M), so
   D_N ≤ ½ (∣α∣ √((N/M)(e^{2κ} − 1)) + ∣1 − α∣ √((N/M′)(e^{2κ′} − 1)))². No Δ, but large weights if the sizes are close and m₀ is large.

*B31f, to leading order* (from B27, not a result about any training method): if both stages are trained to the optimum on their own S_M and S_N simulated sets, with p_φ and p_N effective parameters, then E e_φ ≈ p_φ/(2 S_M), E e_N ≈ p_N/(2 S_N), with variances p_φ/(2 S_M²) and p_N/(2 S_N²), which add as the stages are independent; bad optimisation adds a bias. To be replaced by measured laws.
- *Checks* (`build/scratch/fixed_k.py`, `hidden_sizes.py`, 2026-12-30). 29 711 random models with 1 or 2 coordinates of θ and of ψ, 1 to 4 outputs with noise, κ ≤ 5, N/M up to 100: no violation of 3, 4 or 5, all three nearly equalities in some case. The exact formula for one θ and one ψ: to 4e−13 on 100 000 models. B31g for one θ: mean 1.181 and standard deviation 0.639 by simulation against 1.183 and 0.641.
  Not tested: B31f, B31h, and anything on a model that is not Gaussian.

**Smooth models: a two-sided bound at every size** (B31h-2; the user, 2026-12-30: the realistic models and the comparison B32 are what matters, with the linear-Gaussian model as a special case, and little more work on that model for its own sake). *A hand proof from classical inequalities, and a test; in Agda from those inequalities as hypotheses (`UAT.Pairs.Sandwich`).*
θ has one coordinate here, ψ any number. Everything is averaged over the prior, the truth and the data. For *any* likelihood that is smooth in (θ, ψ), any prior density that is smooth and falls to 0 at the ends, any statistic Z of n data:

| Symbol | Meaning |
|---|---|
| D_n | mean KL from the posterior of θ given the data to that given Z, with ψ integrated |
| v_n, u_n | mean square errors of the best estimates of θ (posterior means) from the data and from Z |
| J_n, Ĵ_n | Fisher information in θ of the posterior given the data, and given Z: E (∂_θ log p(θ given ·))² |
| S_n = ½ log (J_n v_n), Ŝ_n = ½ log (Ĵ_n u_n) | how far the two posteriors are from normal ones of one width; not negative |

  **½ log (u_n/v_n) − Ŝ_n ≤ D_n ≤ ½ log (u_n/v_n) + S_n = ½ log (J_n u_n).**

In the linear-Gaussian model S = Ŝ = 0 and both are equalities. u_n in the upper bound may be the error of *any* estimate from Z, so it can be shown to be small by exhibiting one.

*Proof.* D_n = h(θ given Z) − h(θ given data), h the mean differential entropy, as Z is a function of the data.
1. *Largest entropy*: a law with mean square deviation u has h ≤ ½ log (2πe u) (Gibbs against a normal law); then Jensen for the mean over the data.
2. *Stam*: a law with Fisher information J has h ≥ ½ log (2πe/J) (the logarithmic Sobolev inequality in one dimension); then Jensen, as −log is convex.
3. Use 1 for Z and 2 for the data: the upper bound. Use 2 for Z and 1 for the data: the lower one.
4. *The nuisance*: ∂_ψ of the joint posterior integrates to 0 over ψ, so the marginal score is the mean over ψ of ∂_θ − K ∂_ψ for any constants K, and
   J_n ≤ the least over K of the joint one = P_θ + n I_θθ − n² I_θψ (P_ψ + n I_ψψ)⁻¹ I_ψθ, with I averaged over the prior and P the information of the prior. That is the precision of the linear-Gaussian model with the *mean* information: no limit, no Laplace approximation, no remainder to estimate.
   As in van Trees' inequality, also v_n ≥ 1/J_n, so S_n ≥ 0.

*What S costs.* It does not go to 0 for large n if the information varies over the prior: then J v tends to E I × E I⁻¹. KL does not depend on the coordinate of θ, u, v and J do: a coordinate in which the information is constant removes that part for θ. What is left is the variation with ψ, and at small n that the posteriors are not normal. A bound within cells of the prior is another way.

*What it does for the plan.*

| Step | What | From what we have | New |
|---|---|---|---|
| B31h-1 | *Remainders as parameters*: in the linear-Gaussian model **KL_N ≤ (N/M) KL_M** with no mismatch, by 1 + r(eˣ − 1) ≤ e^{rx} for r ≥ 1. It is linear, so it can be averaged over truths, each with its own linear-Gaussian model: D_N ≤ (N/M)(D_M + rem_M) + rem_N for any model | B31d | done: `UAT.Pairs.Smooth` |
| B31h-2a | *The sandwich from its inputs*: Jensen and the arithmetic, over an abstract field, with 1 and 2 as hypotheses for each data set | `Expectation`, `Gap` | done: `UAT.Pairs.Sandwich` |
| B31h-2b | *Input 1*, largest entropy | qbs `Entropy`, `KLDiv`, Gaussian densities (`ExpFamilyGaussKL`) | moderate |
| B31h-2c | *Input 4*, the marginal score | – | the projection is done (`efficient`); left: integration by parts for a density that vanishes at the ends |
| B31h-2d | *Input 2*, Stam in one dimension | – | the largest piece; a hypothesis until then |
| B31h-2e | *An estimate from the pool*, so a bound for u_N: from outputs that approximate the scores within ε, u_N ≤ v_N (1 + C ε²) + bias² | `every-truth`, `cells`, `fit-split` | the bias of an estimate that is not linear in θ |
| B31h-2f | *From M to N, a head that is linear in the pool* | B31h-2a | done: `UAT.Pairs.LinearHead`; below |
| B31h-2g | *From M to N, **any head** at M*: the goal (the user, 2026-12-30: "that's what we need in the end") | 2f | done for blocks (any head), and for one pool with a head that is smooth in the average output or near an affine one: `UAT.Pairs.AnyHead`, `SmoothHead`; below. sharper for a curved head: B31h-2g′ |
| B31h-2g′ | *A curved head, sharply*: the noise at M replaced by the curvature | `SmoothHead` | done: `UAT.Pairs.CurvedHead`; below |

- *B31h-2a in Agda* (2026-12-30; `UAT.Pairs.SandwichStatements`, `Sandwich`, `SandwichExample`; 7 s for `Sandwich` and its example). For any mean over data sets: `jensen`; `upper`, exp (2D) ≤ J u; `lower`, exp (−2D) ≤ Ĵ v; `excess-nonneg`, S ≥ 0; `between`, the two-sided bound;
  `better`, one summary with its head's error beats another if (g₁ + S) + e₁ < (g₂ − Ŝ₂) + e₂, g = ½ log (u/v), which is what B32 needs; `efficient`, the projection in step 4.
  Hypotheses: inputs 1 and 2 for each data set, D as the difference of the mean entropies, and for `efficient` that the marginal score is the mean of ∂_θ − K ∂_ψ over ψ. The example: with the same entropy for all data the two bounds meet.
- *B31h-2f, a linear head* (2026-12-30; in Agda: `UAT.Pairs.LinearHeadStatements`, `LinearHead`, `LinearHeadExample`). Let f be one linear combination of the outputs, as fitted at size M, with mean m(θ, ψ) and variance s²(θ, ψ) for one datum, scaled so that E mθ = E θ² = σ² (θ centred). With
  **b = E (m − θ)²** (what is not linear in θ, and what f sees of ψ) and **w = E s²**, the best linear estimate from n data has mean square error u_n with 1/u_n = 1/σ² + 1/(b + w/n), *exactly*, for any model (`drawn-sum`, `precision`). With P + n I a bound for the information of the posterior (step 4 with one K), and D_n the loss of the best head at n:
  **exp (2 D_n) ≤ P σ² · max (1, I (w + n b))** (`ceiling`; `at-size` is the sharper form (P + n I) u_n). So only b pays for a larger n; with b = 0 there is one ceiling for all n, though the model is not linear-Gaussian. From M to N the bound grows by (N − M) I b (`from-size`).
  *The converse* (`grows`): with a normal head linear in f, σ² b ≤ exp (2 D_n) v_n (σ² + b), so the loss grows without bound if b > 0 and v_n → 0.
  *The head at n* may be any head as good as this one. It is f that must come from a fit linear in the pool.
  *What b is*: KL does not depend on the coordinate of θ but b does, so one may choose the coordinate in which E f is linear. What f sees of ψ cannot be removed that way. b can be measured with simulated data at size M or 1, as the truths are known. `bias`: b ≤ (1 + r) (that of any other estimate) + (1 + 1/r) (the distance to it).
  *Why not D_M alone*: b/(w/M) may be of order 1 while D_M is small, so the loss at M bounds N b only up to the factor N/M; with b known apart, that factor is on b only.
  *Checks* (`build/scratch/linear_head.py`, `linear_head2.py`): the two models and 6 embedders below. `at-size` with K and f from M = 2, 4, 8 holds in all 72 cases with M < N ≤ 16, at most 0.29 above the true loss (0.07 for the mixture); `ceiling` holds in all 90 with n = 1 to 16, but is loose while the prior matters, by over 1 where the data say little about θ. A first version that charged N/M for the shrinkage by the prior as well held too, but was looser (0.29 to 1.07 for the mixture).
- *B31h-2g, any head* (2026-12-30; in Agda: `UAT.Pairs.PowerLaw`, `AnyHeadStatements`, `AnyHead`, `AnyHeadExample`, `SmoothHeadStatements`, `SmoothHead`). q is the estimate that the head at M makes, any function of M data, u = E (q − θ)² its mean square error and b = E (E [q | θ, ψ] − θ)². θ has one coordinate and the data of one truth a finite law; largest entropy, Stam and a bound for the information are hypotheses, as in 2f. In 1 and 2, q is scaled so that E qθ = E θ².
  1. *Blocks* (`blocks`, `coarse`). A head at N = (1 + n) M that sees the pool of each block of M data: with P + (1 + n) I a bound for the information, **exp (2 D_N) ≤ P σ² max (1, I (u + n b))**, for *any* head at M. As b ≤ u, not knowing b costs at most ½ log (N/M).
  2. *One pool, nearly affine* (`close`, `pooled`). If the average of a function g of one datum (a linear combination of outputs, `through`) is within δ in mean square of q, the head at N = M + j needs only the pool of all N data, and I (u + n b) becomes I ((1 + r) (M u + j b) + (1 + 1/r) N δ), I per datum.
  3. *One pool, smooth* (`settles`, `forward`, `backward`, `reused`, `transferred`). The head is h of the *average* output, with (h x − h y)² ≤ Λ |x − y|²; it need not be nearly affine. With V = E Σⱼ var φⱼ and b₀ = E (h (E φ | θ, ψ) − θ)², the error with infinitely many data: √u_N ≤ √b₀ + √(Λ V/N) and √b₀ ≤ √u_M + √(Λ V/M) (in Agda with weights r and 1/r in place of the roots), and exp (2 D_N) ≤ J_N u_N, J_N the information. So only b₀ pays for a larger N.
  *Not true*: that a small loss at M is enough, with no condition on the head. The outputs 0, 1, 3, 9 on four bins tell all sets of 2 data apart, so D₂ = 0, but D₁₆ = 0.47 in the exponential family. Λ is what sees this: at M = 2, Λ V/M is 4 there, and 0.2 to 0.5 for the ordinary embedders with one output. Nor is a small δ or Λ needed: with 0, 1, 17, 289 nothing is lost up to N = 16, though both are large.
  *Checks* (`build/scratch/any_head.py`, `smooth_head.py`; the two models, 8 embedders, M = 1 to 8, N ≤ 16; for 1 and 2 without (0, 1, 1, 2) in the mixture, where no affine function of the pool sees θ; for 3 with one output and M ≥ 2). The bounds of 1 and 2 hold in all 150 cases, that of 3 in all 84. 1 is 0.05 to 1.1 above the loss of the head it is for. 2 is as good as 1 where δ is small, and up to 3 nats too large where it is not. 3 is 0.12 to 0.68 above the loss of a normal head with the same h, with b₀ known, and 0.3 to 1.2 with u_M alone, for the ordinary embedders; up to 5 nats for the two that encode the data.
- *B31h-2g′, a curved head, sharply* (2026-12-30; in Agda: `UAT.Pairs.CurvedHeadStatements`, `CurvedHead`, `CurvedHeadExample`). As in 3, and at each truth h is within K |x − c|² of its tangent at the centre c. Averaging over data removes the linear part, so the mean of h (average of n) is within K V(ω)/n of h(c) (`shift`). With bias_n = E (E [h (average of n) | ω] − θ)² ≤ u_n and W = E (Σⱼ var φⱼ)²: bias_n ≤ u_n ≤ bias_n + Λ V/n (`split`), √b₀ ≤ √bias_M + K √W/M (`to-limit`), and
  **u_N ≤ (√bias_M + K √W/M + K √W/N)² + Λ V/N** (`from-limit`, `sharp`; in Agda with weights in place of the roots). The noise at M is gone, and the noise at N has the factor 1.
  The example is the average sign clipped at ½, with K = Λ = 1.
  *Checks* (`build/scratch/curved_head.py`; h a cubic spline through the best estimates at M; K and Λ the least that do at the pools attained at M and N). It holds in all 84 cases. For the 5 ordinary embedders it is 0.04 to 2.0 above the loss of a normal head with the same h, against 0.3 to 1.3 for `transferred`, and is the better of the two in 54 of 60 cases. For the two that encode the data it is worse in all 24.
  *Why not always better*: K and Λ are worst cases over all pools, the unlikely ones included, and both grow with M when h is fitted at M: K = 0.5, 2.2, 8.2 at M = 2, 4, 8 for (0, 0, 1, 0) in the exponential family, which cancels 1/M². Yet b₀ and bias_M differ by at most 0.054 for the ordinary embedders, in both models, where they are 0.26 to 0.98. So a mean-square curvature in place of K would be the next gain; both b₀ and bias_M can also be measured on simulated data, and then only `from-limit` or `forward` is needed.
- *B31c, **The assembled theorem*** (2026-12-30; in Agda: `UAT.Pairs.Joint`, `QualityStatements`, `Quality`, `QualityExample`). One coordinate of θ, any hidden ψ, data with finitely many values, any head at M with estimate q, N = B·M. centre_n is the posterior mean from n data and v_n its mean square error.
  1. `excessM`: x = E (q − centre_M)² ≤ v_M (exp (2κ) − 1), κ the loss at M of a normal head with mean q (for another head, its loss plus what its log-loss lacks of ½ log (2πe · error)).
  2. `averaged`: over B blocks the mean square of the average error is x/B + (1 − 1/B) d ≤ x, d the part that the blocks of one truth share.
  3. `quality`, `from-loss`: **exp (2 D_N) ≤ J_N (v_N + (√mismatch + α √x + √gap)²)**, with mismatch = E (α · average of centre_M + c − centre_N)², the model's alone, and gap = E (g − (α · average of q + c))², g the estimate at N (weights r, p in place of the roots).
  4. `main`: loss_N ≤ S_N + ½ y + e_N if (…)² ≤ y v_N, with κ ≤ floor + e_φ + e_M. The floor is not derived here (`Stats.Pairs.HeadAtN`: M ε_k²).
  With perfect training, no mismatch and no gap only S_N is left. Hypotheses: largest entropy and Stam for each data set, centre_n the posterior mean. *Not shown*: that the gap is small; it is what an embedder that encodes each block loses. e_N is measured against the normal head with mean g.
  The example (two truths, one sign for each block, B = 2) meets every hypothesis of `quality` and `from-loss` but for the loss D, which is any number below its bound; it does not apply `main`.
  *Checks* (`build/scratch/quality.py`): all 480 cases hold (two models, 8 embedders, M = 1 to 8, N ≤ 16, heads at M with noise); 0.01 to 0.57 nats above the loss of that head in the sharp form, 0.01 to 0.95 from the loss at M alone.
  *Pitfall*: with a concrete `joint` over a `power` law each use of a `Posterior` took about 47 s; making the expectation over truths abstract brought the example from about 400 s to 12 s.
- *Next, **any dimension and any head*** (the user, 2026-12-30: "we want all heads, with normal perhaps a simple or limiting case"). *Now in Agda over abstract expectations; see "The parts of the goal" below.* θ in any space, T(θ) a vector of features, Δ the difference between the posterior means of T and those of the head.
  1. *At M, any head*, for each data set, from the Gibbs variational inequality: ½ Δᵀ C⁻¹ Δ ≤ KL (posterior ‖ head), C a sub-Gaussian proxy of the head. Equality for a normal head of the same covariance. No largest entropy, no Stam.
  2. *At N*, the best head of any kind is at least as good as one that we exhibit. With a normal one of fixed covariance: **loss_N ≤ S_N + ½ (√mismatch + √(2λ D_M) + √gap)² + e_N**, S_N the mean KL from the posterior to the ideal normal head, D_M the loss at M of the best head for the embedder, λ the price of going from M to N, at least about N/M. S_N is slack of the proof, not a loss.
  3. *Refinement*: choosing the covariance gives (p/2) log (1 + y/p) in place of y/2, p the number of coordinates of θ. The two agree for small errors.
  *Checks* (`build/scratch/any_family.py`): 2 coordinates of θ, one ψ, 192 cases with best heads and tilted, bimodal ones; 1 and the bound with 3 hold in all. With the best head at M the bound from D_M is 0.03 to 0.73 above the true loss in the median, by embedder, and at most 1.7; with a badly tilted head it is 2 to 4 more. With a fixed covariance up to 11 above. Not tested: other reference families, more than 2 coordinates, trained networks.
- *The goal in Agda, and **The parts of the goal*** (2026-12-30; the user asked for the goals to be stated first and split step by step). *Reached the same day*: `quality-kl` in `Stats.Pairs.QualityKL`, safe, with no postulate; `stats/Goals.agda` only imports it. The abstract parts, and `quality` from them, are proved in `UAT.Pairs.Feature` (11 s; written by a Sonnet agent from the hand proofs, statements unchanged); `law-mass`, `iid` and `floor-at` in `Stats.Pairs.QualityFloor`, `QualityIid` and `QualityLaw`, `kl-within` and `within-kl` in `GibbsWithin`, `WithinGibbs` and `GibbsPoint` and `exists` and `products-of` in `LawExpectation` (the same way). Statements: `UAT.Pairs.FeatureStatements` (abstract scalars and expectations) and `Stats.Pairs.QualityStatements` (the KL of qbs, ψ integrated out, heads that see the pool only, any head at M). So `quality-kl` says: k outputs, an embedder trained at M and frozen, a new head at N = B·M,
  **KL (truth ‖ head at N) ≤ S + ½ (√mismatch + √(2λ (M ε² + e_φ)) + √gap)² + e_N**. The errors e_φ and e_N are excesses in KL over every head of a class: on any embedder with k outputs at M, on the trained embedder at N. The covariance at N and the rescaling from M to N are absorbed in the features: T at N is scaled so that the exhibited head has covariance 1, and U at M includes the rescaling, so one number λ says how wide the tails of the head at M are.
  KL (P ‖ Q) ≤ k is said without densities (`Within`): exp (E_P f − k) ≤ E_Q exp f for every f.

  | Part | Why it is true |
  |---|---|
  | `loosen`, **proved** | exp is monotone |
  | `transport`, **proved** | with Δ = est − centre take f = a·(U − est) − ½ λ ∣a∣², a = −Δ/λ. Under the head E exp f ≤ 1; under the truth E f = E ∣Δ∣²/(2λ), as centre is the posterior mean. So E ∣Δ∣² ≤ 2 λ k |
  | `average-square`, `averages`, **proved** | each block has the law of size M; the square of an average is at most the average of the squares |
  | `triangle`, **proved** | Cauchy–Schwarz: E (u v) ≤ (p + δ)(q + δ) for every δ > 0, by the weighted square, then δ → 0 |
  | `regret-normal`, **proved** | the log-density of the head with mean s by that with mean c is l = (s − c)·(T − c) − ½ ∣s − c∣², and E_P l = −½ dist². Use f + l as the test for the head with mean c. Not used by the main goal, which takes the regret as a hypothesis; it supplies it for normal heads |
  | `exists`, `products-of`, **proved** | the expectation of a probability measure, taken to be 0 where the function is not integrable; ∣f g∣ ≤ f² + g², on parts only after both functions are normalised so that one part is 0 at each point |
  | `kl-within`, **proved** | w log w − w log u + u − w ≥ 0 (`point` in `ProcessingPoint`) at w = the density and u = e^(f − c), c = E_P f − k. Integrated over Q: KL − (E_P f − c) + e^(−c) E_Q e^f ≥ 1. As KL ≤ k, e^c ≤ E_Q e^f |
  | `within-kl`, **proved** | with t the density and f = log t cut off at ±n, e^f ≤ t + e^(−n), so E_Q e^f ≤ 1 + e^(−n) ≤ exp (e^(−n)) and E_P f ≤ k + e^(−n). Then n → ∞ by monotone convergence, as E_P log⁻ t is finite |
  | `law-mass`, **proved** | at each (θ, ψ) the product of n laws of mass 1 has mass 1, and so has the prior |
  | `iid`, **proved** | the data are independent given (θ, ψ), and the unused ones integrate to 1 |
  | `floor-at`, **proved** | the law U of the surrogate q of B29c has KL ≤ n ε² from the truth. Its density by the prior and the law of the data is ∫ qⁿ dρ(ψ given θ) / ∫∫ qⁿ, and qⁿ = e^(Σ b xᵢ) e^(n c + ⟨w, pool⟩): the first factor cancels, so it is a function of the pool |
  *An example that meets every hypothesis* of the abstract `quality` (2026-12-30): `exists-example` in `UAT.Pairs.FeatureExample`, stated in `FeatureExampleStatements` (proofs by a Sonnet agent, statements unchanged). θ and ψ are fair signs, ψ hidden. A datum is a sign, strong or weak with probability ½: a strong sign is that of θ with probability 5/8 or 7/8, by ψ, and a weak one is noise.
  The embedder keeps the sign and drops the strength. M = 1, N = 2, T(θ) = ±1. The heads give θ = + the probability ½ + c · pool, and every class of heads has two members, the trained one and a better one. floor = 1/15, e_φ = 1/128, e_N = 27/2048, mismatch = 457/10752, gap = 0 (the head at M is affine in the pool), S = 1/16, λ = 64/9.
  *What it shows*: the hypotheses can hold together, with every error but the gap positive. *What it does not*: that the bound is sharp. It is 1755/2048 ≈ 0.86, the loss is 0.064, and a head that ignores the data loses 0.12. λ is 4 times what Hoeffding's lemma would give (`tails` uses exp x ≥ 1 + x only), and two data say little about θ. Numbers in exact fractions: `build/scratch/feature_example.py`.
  General lemmas on the way: `jensen`, `change` (a head against another whose density is at least 1/(1 + l) of it) and `tails` (a bounded function has sub-Gaussian tails) in `UAT.Pairs.FeatureTools`; `UAT.Pairs.FeatureFractions`, elements of the field with their fractions, compared by computing in ℕ.
  At most 16 s and 819 MiB for each module. *No example yet* for `quality-kl` itself, with qbs's measures.
- ***Goals 2 and 3*** (stated 2026-12-30). *Both are reached the same day*: `quality-runs` in `Stats.Pairs.QualityRuns` and `rivals` in `Stats.Pairs.Rivals`, safe, no postulate; `stats/Goals.agda` only imports them. Checks: 40 000 random finite laws of runs, `build/scratch/runs_rivals.py`, no violation; `remains`, `end-to-end`, `mean-order`, `apart`, `loss-nonneg` and `loss-loosen` by hand only.
  *One identity carries both*: in run r, **loss = best + e_N**, best the least loss of any head on the frozen embedder of that run. 0 ≤ best, and goal 1 bounds it from above.
  **Goal 2, the mean and the variance over runs** (`QualityRuns` in `Stats.Pairs.QualityRunsStatements`; B31e and the part of B31f that needs no law of training). Runs may have any law, and e_φ and e_N may depend on each other. With w w′ = 1 and s t = 1,
  E e_N ≤ **E loss ≤ E e_N + budget**, budget = E S + ½ (1 + w) E (√mismatch + √gap)² + (1 + w′) Λ (M ε² + E e_φ);
  **Var loss ≤ (1 + t) Var e_N + (1 + s) spread**, and the same with loss and e_N exchanged, spread = 3 (E S² + ¼ (1 + w)² E (√mismatch + √gap)⁴ + (1 + w′)² Λ² ((M ε² + E e_φ)² + Var e_φ)).
  So for a small budget the mean and the variance are those of e_N. The user's laws for E e_φ, Var e_φ, E e_N and Var e_N go in as they are.

  | Part | Why it is true |
  |---|---|
  | `PerRun`, **proved** | cancel e_N; then ½ (u + q)² ≤ ½ (1 + w) u² + ½ (1 + w′) q² for u = p + g (`young`), and ½ q² = Λ x |
  | `from-terms`, **proved** | `PerRun` in each run, with G r = (p + g r)²; the squares are fields of `Terms` |
  | `runs-mean`, **proved** | e_N ≤ loss as best ≥ 0; loss ≤ bound + e_N; `mean-mono` and linearity |
  | `RunsSquare`, **proved** | 0 ≤ best ≤ x + y + z gives best² ≤ 3 (x² + y² + z²); and E (floor + e_φ)² = (floor + E e_φ)² + Var e_φ |
  | `runs-variance`, **proved** | `RemainderVariance` (`UAT.Pairs.ScalingMeans`) for loss and e_N, both ways round, as their difference is best |
  | `loss-nonneg`, **proved** | the Gibbs form (`kl-within`) at f = 0: exp (− k) ≤ 1, so 0 ≤ k; or qbs `KL-nonneg` |
  | `loss-loosen`, **proved** | the same density; ≤ is transitive in [−∞, ∞] |

  *All proved* (by a Sonnet agent, statements unchanged): `UAT.Pairs.Runs` (`per-run`, `from-terms`, `runs-mean`, `runs-square`, `runs-variance`; 7 s) and `Stats.Pairs.QualityRuns` (17 s, 1.0 GB). `UAT.Pairs.RunsExample`: two runs whose numbers meet `Terms`, with errors that differ between them; the bounds are far from sharp there, and the numbers do not come from trained heads.
  *Not covered*: the spread over data sets in one run (B31g), as a loss is a mean over θ and the data; the leading order from a quadratic form (`mean-law`, `variance-law`), which can be put in for e_N; a lower bound for best but 0.
  **Goal 3, when is a rival better?** (`Rivals` in `Stats.Pairs.RivalsStatements`; costs in `UAT.Pairs.RivalsStatements`.) For a rival trained end to end at N with k outputs, ψ hidden: star is the least loss with any embedder, and its loss is star + e_E. As a head on the embedder from M is one of its candidates, star ≤ best. So
  **PAIRS wins a run exactly when (best − star) + e_N < e_E**. On average it wins if E e_N + budget < star + E e_E, and it does not if E e_E ≤ E e_N. Between the two only the size of best − star decides, which goal 1 bounds by the budget.

  | Part | Why it is true |
  |---|---|
  | `remains`, `end-to-end`, `mean-order`, **proved** | arithmetic, and means are linear and monotone |
  | `chance`, **proved** | d = l₂ − l₁ has mean m ≥ δ ≥ 0. Where l₂ ≤ l₁, d ≤ 0 and (d − m)² ≥ m² ≥ δ²; so δ² χ ≤ (d − m)² everywhere |
  | `apart`, **proved** | E d² − (E d)² with E l₁ l₂ = E l₁ E l₂ |
  | `budget`, `best-split`, **proved** | x² c₂/c₁ + y² c₁/c₂ ≥ 2 x y; equality if c₁ y = c₂ x |
  | `crossing`, `lines`, **proved** | multiply by the cost c > 0, and move terms |

  *All proved* (by a Sonnet agent, statements unchanged): `UAT.Pairs.Rivals` (7 s) and `Stats.Pairs.Rivals` (15 s, 1.1 GB). `UAT.Pairs.RivalsExample`: with floors 1 and 0 and z² − (x + y)² = 7, PAIRS is better at a budget of 3 and the rival at 10; and two runs of which PAIRS wins one, and is better on average. The numbers do not come from trained networks.
  *Other rivals.* `chance`, `crossing` and `lines` hold for any two methods, with their losses and prices as parameters. For the per-datum likelihood L, which sees ψ, `hidden-uniform` gives a loss of at most N ε_L² for an error ε_L per datum, plus e_int for the integral over ψ; so L is better if N ε_L² + e_int < star + e_N. A *lower* bound for L is proved in the linear-Gaussian model only (`size-mean`, `growth`), so "PAIRS beats L" remains conditional on one.
  `lines` with n = the number of data sets compares the costs, where L pays N T evaluations for each (B32j). Not stated: L′, R and H by themselves.
  *Not covered by the goal*: that mismatch, gap, S or λ is small, e_M (the head at M is any head; its own error can be counted in e_φ), and the log form.
- *Why g is hard.* The best estimate at size M is any function of the pool, and only its nearly affine part carries over to N. For M = 1 an embedder that is one to one on the data has D₁ = 0 whatever it does at N, so Ŝ₁ hides everything. Either the head is restricted (linear in the pool, as in `loss-sizes`, or smooth), or M ≥ 2m makes it nearly affine (Theorem 1's argument, approximately).
- *For B32* this gives what was missing: a lower bound outside the linear-Gaussian model. Method 2 is worse than method 1 if ½ log (u₂/v) − Ŝ₂ + h₂ > ½ log (u₁/v) + S + h₁, h their heads' errors. It holds for any summary, so for P, E, L′, R and H; L has no pool, and its loss is bounded through the error of its likelihood.
- *Several coordinates of θ*: 1 and 2 hold with determinants, h ≤ ½ log det (2πe u) and h ≥ −½ log det (J/(2πe)).
- *Checks* (`build/scratch/realistic_upper.py`, `realistic.py`, 2026-12-30). Data in 4 bins, one ψ, normal priors, all sums exact but for the grids in θ and ψ; an exponential family with correlated scores and a mixture that is not one; 6 embedders, n = 1 to 16. The sandwich holds in all 60 cases (tolerance 10⁻³); S is 0.001 to 0.057, or 0.006 to 0.110 with the efficient information of 4 in place of J_n. D is near the middle of the two bounds.
  Against the linear-Gaussian value averaged over truths, n = 2 to 28: D is at most 0.018 above it and 0.069 below. D_N ≤ (N/M) D_M with no remainder fails by a factor of up to 1.7 at M = 2, 1.5 at M = 4, 1.13 at M = 8, and holds at M = 16; these models have correlated scores, so part of it is the mismatch.
  Not tested: larger n, continuous data, more than one θ, trained networks.

**When are the rivals of PAIRS better?** (B32; asked for by the user on 2026-12-30.) *A plan with hand proofs and small numerical tests; in Agda: what is marked as proved, and for E against P steps d, h and i with the budget lemma (`rivals`, `UAT.Pairs.Rivals`; "Goals 2 and 3" above).*
Wanted: for each alternative, exactly when it beats PAIRS, in bounds, means and variances of the KL divergence at size N, with ψ marginalised. Errors of training stay parameters, as in B31, so that anyone can put in a model of error against cost.
"Exactly when" needs lower bounds as well as upper ones. In the linear-Gaussian model we have equalities; for other models only the upper bounds of B29 and B31, which can show that a method is good, but not that a rival is worse.

*The methods.* S sets or data are simulated, p is a number of effective parameters.

| | Method | What is trained | Sees ψ in training |
|---|---|---|---|
| P | PAIRS | φ at size M, then a new head at N | no |
| E | end to end | φ and head together, at N | no |
| L | per-datum likelihood or ratio in (θ, ψ), summed over the data, then ψ integrated | one function of (x, θ, ψ) | yes |
| L′ | the same outputs, summed, then a head trained at N | as L, and a head | yes, in the first stage |
| R | regression of the scores for θ and ψ at a reference point t₀, summed, then a head at N | k + n outputs | yes, and the scores of the simulator |
| H | fixed summary: a histogram or a classifier's output, with templates; ψ profiled or integrated | templates | yes |
| C | H for a classifier trained at one nominal point (θ₀, ψ₀), the standard in high energy physics (B32k, below) | a classifier, then templates in (θ, ψ) | not by the classifier; by the templates |

*One form for all.* In the linear-Gaussian model, to second order in the errors, **mean KL at N = A + N B + h**: A from what averages out over the data or is lost in the pool, B from an error that all data share and that nothing corrects, h from the head trained at N.

| | A | B | h |
|---|---|---|---|
| P | D_N(φ): (N/M) × leak + the rest once (B32a), and at most −½ log (1 − ρ) at every N | 0 | e_N |
| E | D_N(φ_E), at most −½ log (1 − ρ) | 0 | its head's error; e_E for both together |
| L | ½ tr (J V) | ½ ⟨b, J b⟩ | 0 |
| L′ | −½ log (1 − ρ) at most, no mismatch of sizes | 0 | e_N |
| R | as L′, with ρ growing with the distance from t₀ | 0 | e_N |
| H | the share lost by binning | from the finite templates and from ψ-dependence left out | 0, or e_N |

b and V are the mean and the covariance over data of the error of the per-datum score, J the inverse information, ρ the largest share of a score that is not linear in the outputs.

*The steps.*

| Step | What | From what we have | New |
|---|---|---|---|
| B32a | *The growth of the embedder's loss, split*: u_M − v_M = data + leak, data = M E δ², leak = the prior form of what δ sees of ψ. Then with λ = M/N: **u_N ≤ v_N + (1 + s)(w − v_N) + (1 + s′)(λ data + leak)**. So relative to v_N ≈ λ v_M only the leak pays N/M. With no nuisance, or a flat prior on θ and ψ, **D_N(φ) = D_M(φ) exactly** | step D of B31d; `floor-constant` for the ceiling | done but for the ceiling: `UAT.Pairs.SizeSplit` |
| B32b | *Two-sided loss of L*: n/(n + π) × ½(n⟨b, J b⟩ + tr (J V)) ≤ loss ≤ ½(n⟨b, J b⟩ + tr (J V)) | `size-mean`, `growth` (both directions): *proved* for a linear error in θ; `Processing` (marginal ≤ joint), `eliminate` for the marginal score b_θ − K_Nᵀ b_ψ | the lower bound for the marginal when ψ has a proper prior, as K_N depends on N |
| B32c | *P against L*: P is better at every N with ½ N² ⟨b, J b⟩/(N + π) > −½ log (1 − ρ) + e_N. L is better if ½(N ⟨b, J b⟩ + tr (J V)) < D_N(φ) + e_N. So b ≠ 0 means a crossing at N* ≈ 2(A_P + e_N)/⟨b, J b⟩, and with b = 0 (the class of functions contains the truth, and enough data) L can stay better for ever | B32b, `floor-constant`, `gap-bound` | the crossing |
| B32d, **proved** (`rivals`) | *E against P, at the optimum*: E's best loss is never above P's, for any model, as (φ_P, q_N) is one of E's candidates. So P can only win through the errors of training: exactly when D_N(φ_P) + e_N < D_N(φ_E) + e_{N,E} | `split-law`, `new-head` | one line; and E started from P's result is no worse than P, if training does not raise the loss |
| B32e | *E against P, mean and variance at one budget* of B simulated data (below) | `mean-law`, `variance-law`, `capacity`, `transfer`, `two-stages` | the budget lemma |
| B32f | *P against L′ and R*: the ceiling −½ log (1 − ρ) holds for each. L′ and R need outputs for ψ too (k + n in place of k), P pays the mismatch (B31d). For R, ρ ≤ (ε² + Λ² ∣t − t₀∣²)/ι, Λ how fast the scores change with t | `share`, `every-truth`, `floor-constant`, `cells`; `mismatch-quarter` once proved | `Close` at t from `Close` at t₀; a lower bound for the share, so that R can be shown to lose |
| B32g | *H*: binning costs a share (`cells`, `histogram-mean`); templates of S_T data per point act as L with one parameter per bin. In the linear-Gaussian model profiling and integrating ψ agree | `cells`, `histogram-mean`, `eliminate`, B32b | the templates' b and V |
| B32h, **proved** (`chance`, `apart`) | *The probability that one beats the other*: with means m₁ < m₂ and variances V₁, V₂ of independent runs, method 1 is better with probability at least 1 − (V₁ + V₂)/(m₂ − m₁)² | qbs `WeakLawCheb` (Chebyshev), `Expectation` | short |
| B32i, **proved** for errors x²/cost (`budget`, `best-split`, `crossing`) | *A cost model as a parameter*: errors a function of cost (e.g. e = a/cost + floor), a budget split over stages; which method has the smaller mean | the budget lemma | the user's model goes in here |
| B32j | *The price of integrating ψ explicitly, for L* (raised by the user): a cost for each observed data set, and an error of its own, e_int (below). L's loss is A + N B + e_int, and its cost has a part D × N × T, D the number of data sets analysed and T the evaluations per datum | B32i | the error of prior draws in the linear-Gaussian model |
| B32k | *C against P*: what a histogram of a classifier trained at a nominal point loses, and when that is more than PAIRS loses (asked for by the user on 2026-12-30; below) | `cells`, `floor-constant`, `new-head`, `eliminate`, `chance`, `crossing` | `ratio`, `nominal` and `append`, below |
| B32l | *Beyond the linear-Gaussian model*: what a method with a fixed reference loses because the score changes with (θ, ψ), for several θ and ψ (the user, 2026-12-30; below) | `Better`, `Efficient`, `every-truth`, `floor-constant`, `cells` | `lost`, `marginal-lost`, `curved`, `chain`, `better-each`, below |

*Order* (changed on 2026-12-30): a (it is in proof), d (any model), then the comparisons through the two-sided bound of B31h-2, h, i and j, which do not depend on the model; e as the approximate means and variances. b, c, f and g in the linear-Gaussian model only as far as those need them.

*B32a and B31h-1 in Agda* (2026-12-30; proofs by a Sonnet agent, statements unchanged; 7 s for each pair of modules, at most 0.7 GB resident).
- `UAT.Pairs.SizeSplit`: `split-loss`, `split-transfer`, `no-leak`, `same-loss` (flat priors on θ and ψ: u_N v_M = u_M v_N).
- `UAT.Pairs.Smooth`: `bernoulli`; `linear-free` (flat prior on θ, no mismatch: KL_N ≤ (N/M) KL_M); `linear-loss` (with the mismatch); `any-model` and `any-model-loss`, the averages over truths, with rem_M and rem_N as hypotheses. No bound on the remainders is proved.
- `split-transfer` repeats some 40 lines of `size-transfer`, whose steps are local; a shared lemma would remove them.

*B32a, by hand.* In the notation of B31d, [a] = λ M E(Ŝp − S z_M)² + P[p − z_M], and the two terms at size M, without λ, add up to u_M − v_M. B31d used λ ≤ 1 on the first. With no nuisance and a flat prior on θ, every variance is proportional to 1/n, so u_N/v_N = u_M/v_M.

*B32e, to leading order.* For a head and embedder that contain the truth and are trained to the optimum, E loss = p/(2S) and variance p/(2S²), S the number of *sets*. This is an assumption on training (moments C ≤ H⁻¹/S), as in B31f.
A set costs M or N data, so with B data in all and a part β for the embedder:
- P: mean g M p_φ/(2βB) + N p_N/(2(1 − β)B), at least (√(g M p_φ) + √(N p_N))²/(2B), reached at the best β. Here g = tr (H_N H_M⁻¹)/p_φ is the growth of the embedder's loss: 1 with no leak, at most N/M.
- E: mean N (p_φ + p_N)/(2B).
- So with r² = g M/N and q² = p_N/p_φ: **P is better exactly when r² + 2 r q < 1.** With no leak and a small head that is nearly any M < N, by a factor of up to N/M. With a full leak, r = 1, E is always better.
- Variances: with the budget split, P has M² tr ((H_N H_M⁻¹)²)/(2β²B²) + N² p_N/(2(1 − β)²B²), E has N² (p_φ + p_N)/(2B²).
- L: about (p_L − p_b + N p_b)/(2B) with the class containing the truth, p_b the number of directions in which all data share the error; plus ½ N ⟨b, J b⟩ if it does not. So for a well-specified class L is about as good as P or better, before the integral over ψ is paid for.
- The budget lemma: x²/β + y²/(1 − β) ≥ (x + y)² for 0 < β < 1, as the difference is ((1 − β) x − β y)²/(β(1 − β)).
- This counts each datum once. N-sets that are simulated anyway can be cut into M-sets to train P's embedder, which only helps P; the pieces of one set share (θ, ψ), so they are not independent and count for less than N/M sets. If a new θ costs more than a new datum, small sets lose part of their advantage.

*B32j, by hand.* P integrates ψ once, in training, by drawing it in the simulations; then a data set costs N embeddings and one head. L costs N T evaluations of its network for each data set, T the number of points (θ, ψ) visited: Gᵏ⁺ⁿ on a grid with G points a side, or the steps of a Markov chain, whose samples give the marginal of θ by dropping ψ.
- Draws of ψ from its prior: with one coordinate and m data's worth of prior information, the relative variance of one draw's weight is at least (m + N)/√(m (m + 2N)) − 1, so the number of draws for a fixed error grows as √(N/m) for each coordinate of ψ. A chain or a Laplace approximation around the best fit avoids that growth.
- If L's network is linear in k′ outputs of the datum, log r = ⟨w(θ, ψ), f x⟩ + a(θ, ψ), the data enter through Σ f x only: N evaluations of f, then T of w and a, whatever N is. So the factor N T is for a general network, not for every L.
- In exchange L can change the prior of ψ, and N, with no new training. P needs a new head for each.

*B32k, a histogram of a classifier trained at a nominal point, by hand* (2026-12-30; nothing in Agda). The classifier separates (θ₀, ψ₀) from (θ₁, ψ₀), or signal from background at ψ₀. Its output t is cut into K bins, and templates simulated over (θ, ψ) give the likelihood of the counts, from which ψ is integrated out (in practice often profiled).
The counts are a pool of K − 1 fixed outputs. So C is PAIRS with another embedder: one that never saw ψ vary, needs no size M, and has templates for a head.

1. *What does no harm*: a badly calibrated classifier. Any one-to-one function of t gives the same bins, and a wrong t only loses information, as long as the templates are right.
2. *`ratio`: where nominal training is enough.* If p = f S + (1 − f) B with S and B fixed, then for every f and f₀ the ratio p_f/p_f₀ is a function of S/B. So the ideal classifier is sufficient at every signal strength, and C loses only by binning. This is why C works so well for one signal strength with few systematic errors; PAIRS can then at best be equal, and pays e_φ and e_N.
3. *`nominal`: what is lost once ψ matters.* Let I be the information of one datum on (θ, ψ), at the nominal point, with t a function of the score s_θ and fine bins. As s_θ depends on t only, the histogram keeps I_θθ **and** I_θψ, and of I_ψψ only Ĩ_ψψ = Var E[s_ψ given t] ≤ I_ψψ. With prior precisions π_θ and π_ψ,
   J_C = π_θ + N I_θθ − (N I_θψ)²/(π_ψ + N Ĩ_ψψ), J the same with I_ψψ, and **the loss is ½ log (J/J_C)** to leading order.
   It is 0 if I_θψ = 0, if s_ψ is a function of t, or in the limit of a strong prior (auxiliary measurements) on ψ. Otherwise finer bins do not remove it. It grows with N to a constant: lost information costs a factor in the variance, not a bias. (For p > 1 parameters of interest one classifier also loses part of I_θθ.)
4. *Away from the nominal point* s_θ changes with ψ, and with θ unless 2 applies, so I_θθ is lost too: as for R (B32f), a share of order Λ² ∣(θ, ψ) − (θ₀, ψ₀)∣².
5. *Templates*: with S_T simulated data in each, the errors are shared by all N data, so unlike 3 their cost grows with N, as N/S_T; their number grows with the coordinates of (θ, ψ), unless ψ is interpolated one coordinate at a time, which is an error of its own. If their uncertainty is put in the likelihood it becomes a loss of information. e_C stands for all of this.

*When PAIRS is better*: exactly when best_P + e_N < best_C + e_C, with best_C from 3 and 4 and best_P at most the budget of `quality-runs` without E e_N. So, as a guess:

| C is better or equal | PAIRS is better |
|---|---|
| one signal strength, S and B known (2) | ψ changes shapes in directions that t does not see, and s_ψ correlates with s_θ |
| strong auxiliary measurements of ψ, N π_ψ⁻¹ I_ψψ small | N large enough that the data constrain ψ themselves |
| the truth is near (θ₀, ψ₀) | wide priors, or shapes that change much with ψ |
| M small and the mismatch large; little simulation for training | several parameters of interest, many coordinates of ψ (templates) |
| N changes from one analysis to the next (C needs no new head) | N fixed |

*`append`: both at once.* Give the head at N the K − 1 counts of C **and** k outputs trained by PAIRS. A head may ignore the latter, so its best loss is at most best_C, for any model and any M: with e_N small enough this is never worse than C. That is the safest claim for users of C, and needs no smallness of mismatch or gap. PAIRS alone has no such guarantee.
Stronger rivals than C, to be compared later: classifiers with the parameters as inputs (L), a second classifier for ψ or control regions (both raise Ĩ_ψψ), and training on the expected error after profiling (E in this table).

- *To prove*: `append` (from `new-head` or the infimum over heads, any model); `ratio` (algebra); `nominal` for finitely many values of the data (I_θψ is kept, Ĩ_ψψ ≤ I_ψψ, so J_C ≤ J, with equality conditions). Then a lower bound for C beyond leading order, through the two-sided bound of B31h-2: that is what "PAIRS beats C" needs.
- *Checks* (`build/scratch/nominal_classifier.py`, 2026-12-30). 20 000 random finite models: I_θψ is kept to 4e−16, and I_ψψ never grows. Then x = (u, v) with 10 % signal, a bump in u, and ψ that tilts the background; K = 20 bins of equal probability at the truth, the exact ratio S/B at ψ = 0, priors of variance 1 on f and ψ, information only (leading order). Loss ½ log (J/J_C) at N = 10, 100, 1000, 10⁵:

  | ψ tilts along | truth ψ = 0 | truth ψ = 1.5 |
  |---|---|---|
  | u + v | 0.073, 0.298, 0.379, 0.390 | 0.363, 0.740, 0.891, 0.913 |
  | u | 0.026, 0.088, 0.106, 0.108 | 0.205, 0.511, 0.606, 0.619 |
  | v, which signal and background share | 0.002, 0.002, 0.002, 0.002 | 0.174, 0.166, 0.165, 0.165 |

  With ψ known, at ψ = 0 and with 200 bins, the loss is at most 10⁻⁴. With ψ hidden and tilting along u + v, 200 bins still lose 0.17 at N = 1000. (0.39 is a posterior 1.5 times as wide.)
  *Not computed*: the loss of PAIRS in the same model, exact posteriors, finite templates, trained classifiers.

*B32l, beyond the linear-Gaussian model, by hand* (2026-12-30; nothing in Agda, not begun, not checked numerically). The user's points:
- PAIRS is meant for (a) measuring one parameter, (b) measuring several, (c) cases where nuisances matter. So θ and ψ both have several coordinates.
- In (a) the optimal function of an event changes with θ in general, so a classifier or score at a reference is right only near it. The rivals other than histograms are not amortised, and histogram fits can be costly too.
- In a linear-Gaussian model nobody needs a histogram: the score at one point is sufficient everywhere. So at least the first term beyond it must be kept. And proofs are preferred to numerical comparisons.

*Notation.* t = (θ, ψ), t₀ the reference, δ = t − t₀; s_t the score of one event at t, s = s_{t₀}, h the second derivative of its log-likelihood at t₀, so s_t = s + h δ + r, r of order δ². I(t) = Cov_t s_t.

*Two corrections, not one.*
1. The score changes with t. This costs a share of the information of order δ² (curvature), which does **not** fall with N. It is 0 if h is constant, as in the linear-Gaussian model.
2. The posterior is not normal at finite N. For smooth models this should cost about 1/N in KL. Hard with explicit constants (Laplace, Bernstein–von Mises).

| Step | Statement | Route | Difficulty |
|---|---|---|---|
| `lost` | At each truth t, a summary T of single events (a bin) keeps Cov_t E_t[s_t given T], so it loses **Lost(t) = E_t Cov_t (s_t given T)** ≥ 0. For a *pool* of outputs φ, the mean given T becomes the best *linear* fit of s_t by φ, which loses at least as much. The two agree for counts of bins | law of total covariance, finitely many values; for the pool as in `every-truth` | moderate |
| `marginal-lost` | With prior precision Π, J = Π + N I and J̃ = J − N Lost: the information on θ after ψ is integrated out, min over K of (1, −K)ᵀ J (1, −K), is never larger for J̃. More generally, if Lost₁ ≤ Lost₂ as matrices, summary 1 is at least as good at every N | the minimum over K, so no inverses | moderate |
| `curved` | If T determines s, then Lost(t) = E_t Cov_t (h δ + r given T): the form δᵀ Γ δ to leading order, Γ from the part of h that T does not determine. Wanted: a lower bound with an explicit remainder from a bound for r | weighted squares | moderate |
| `chain` | *Several θ*: the loss is the sum over j of the mean loss for θⱼ given θ₁ … θⱼ₋₁, with the later ones and ψ as nuisances | chain rule for KL; no determinants. Each term is a problem in one coordinate, as `Better` needs | moderate |
| `better-each` | `Better` for each draw ω: loss ≥ −½ E log (info Z · spread X), and the same from above | `widest` and `sharpest` hold for each ω already, so leave out Jensen; needs a log or its values as a hypothesis | short |
| `remainder` | For each truth, info and spread are those of the matrices above up to a factor 1 + O(1/N) | first a hypothesis, then one smooth class | hard, the only large piece |

*Why `better-each`*: `Better` averages the information over truths first. If it varies with t, as here, the slack ½ log (E info · E spread) does not vanish at large N.

*What the first five give*: with `remainder` as a hypothesis, a method with a fixed reference is worse than PAIRS when its curvature loss exceeds what PAIRS's own Lost, its training errors and the remainder cost. Training errors stay parameters: the model does not determine them, so the theorem is a threshold on them.

*Examples to fit in.* One signal strength with S and B fixed: every s_t is a function of S/B, so Γ = 0 for a fine histogram of S/B (`ratio`), but not for a pool of the score at t₀ alone. A classifier for θ at the nominal point does not see s_ψ: then Lost(t₀) is not 0 already (`nominal`), and there are terms of first order in δ.

*What this says about PAIRS.*
- In the linear-Gaussian model with one training size M and a proper prior on ψ, p outputs can be perfect at M and still lose at N: the best combination of scores is s_θ − K_Mᵀ s_ψ, K_n = (π_ψ + n I_ψψ)⁻¹ n I_ψθ, which depends on n unless the prior of ψ is flat or I_ψθ = 0. So a small loss at M alone does not decide.
- *How weakly pairs reward ψ* (`pairs-weak`, linear-Gaussian, θ and ψ with one coordinate each). A summary that keeps I_θθ and I_θψ but loses Δ of I_ψψ per event has, for little information per event, D_M ≈ M³ I_θψ² Δ/(2 π_ψ² π_θ). With precisions 1 and informations 0.01 that is 4e−6 at M = 2 and 5e−4 at M = 10. An embedder with an excess loss of that size at M may be no better than such a summary. At small M the expansion should be redone in moments around the prior, as the posterior is not near a normal law at the truth.
- Within that family only, D_n falls strictly in what is kept of I_ψψ at every n (if I_θψ ≠ 0), so the better summary at M is the better one at every N. In general the order can change with N (`order-fails`, a counterexample to write down).
- To keep s and all of h takes up to d + d (d + 1)/2 outputs, d the number of coordinates of t. Only directions with curvature count.

*Cost, for the claim that PAIRS comes close to the best loss at a lower total cost.* D data sets (toys for coverage, expected limits), T points or evaluations per fit: PAIRS needs D N embeddings and D heads; a ratio in (θ, ψ) is amortised in training but needs about D N T evaluations, or D (N + T) if it is linear in features of the event; a classifier or score at a reference is retrained when θ moves; a histogram needs templates over t and a fit for each data set. `lines` has the crossing in D. Against PAIRS: its head must be accurate over the whole prior while the posterior narrows as 1/√N, and it depends on N.
Not covered anywhere: profiled ψ, a Poisson number of events.

*What this says about PAIRS.* It should win where N is large, the embedder is large and the head small, the leak is small, and either ψ cannot be shown to a network or has too many coordinates to integrate, or the class of functions misses the truth. It should lose to E when the leak is large or simulation and compute are cheap; to L when the class is well specified or N is small and ψ is easy to integrate; to R near a known reference point when the scores are available.

- *Checks* (`build/scratch/rivals.py`, 2026-12-30). B32a: 18 761 random models with 0 to 2 nuisances, no violation; data + leak = u_M − v_M to 3e−11; with no nuisance D_N = D_M to 4e−13.
  B32e, one θ, no nuisance, x in 20 dimensions, linear embedder, N = 100, M = 2, B = 20 000 data, 60 runs, mean KL (predicted): E 0.068 (0.053; only 200 sets for 21 parameters), P 0.0127 (0.0119) with half the data for each stage, its embedder alone 0.0020 (0.0019), L 0.0036 (0.0025), L with a 2 % error of scale that training cannot remove 0.49 (0.5). Standard errors are about 0.003, 0.0015, 0.0001, 0.0006 and 0.011.
  Not tested: the variances against their formulas, B32f, B32g, any growth g with a nuisance, networks, models that are not Gaussian.

**Models that are only nearly exponential families** (B25; agreed with the user on 2026-12-28, after B24 and before B15; B25a is proved, and B25b in `src/`; the rest is not).
The question: how well does PAIRS do on a generic likelihood, compared with a histogram or a Barron–Sheu basis? Known without a nuisance: if
log p(x given θ) is within ε of a(θ) + b(x) + ⟨w(θ), T x⟩ for some T with k outputs, the best posterior from T has KL ≤ (N ε)², and a trained embedder
nearly that (`near-optimal`, `joined-final`). Missing: the same with a hidden nuisance, a lower bound for fixed bases, and the right growth with N.

| Step | Statement | Route |
|---|---|---|
| B25a, done for finitely many θ (`nearly-hidden-final`; record above) | *A nearly exponential family with a hidden nuisance.* `hidden-final` for a likelihood within ε per datum, at every (θ, ψ), of the family, up to a function of x. With strong minimality of the family at 2e + 4Mε in place of 2e, E KL(p ‖ q) ≤ (N (H ζ + ε))² + κ_N, with ζ = C_J w / m | below; `set-loss` and `head-near` can be used as they are, as they hold for any ℓ; `near-final` asks that ℓ is the family's marginal, so it needs a version with an error Nε |
| B25b, done in `src/` (`noBasis`); the instance in `stats/` is not | *No fixed basis is good for every model.* For any k functions φ on [0, 1]ᵈ there is a T, 1-Lipschitz, such that for the family exp(θ T x − A θ), θ ∈ {0, 1}, every head linear in the pool of φ is wrong in the log-odds by at least N t on some data set of size N, for every N; t = 1/(2g), where (1 + g)ᵈ ≥ k + 2, so t is of order k^{−1/d}. The embedder T, with one output, is exact, and `connected-pairs-theorem` applies to it | below; linear algebra on k + 2 points, in `src/` |
| B25c | *Growth with N.* (i), done as B29c: histograms on average: E KL ≤ N ε², not (N ε)² (item 97 of qbs's `plans/ExpFam.md`). (ii) An example in which the best head loses a bounded amount for all N | (i) the chain rule for KL, or `average-bound`; (ii) below |
| Possible, after B25b | *The bound at size N for a profiled nuisance*, from `sup-topical`: which posterior a head trained on θ only is compared with is to be settled first, as in B17 | `Upstream.Field.Distance`, `Stats.Pairs.Distance` |

*B25a, by hand.* Let ℓ be the log marginal likelihood of the family and ℓ̃ the true one, after taking off the function of x.
1. The joint log-likelihoods of M data are within Mε, and integrating ψ out keeps this bound (step 5 of B22). So ∣ℓ̃ − ℓ∣ ≤ Mε at size M, and ≤ Nε at size N.
2. The training loss is about ℓ̃. `SetLoss` is for any function of data sets, so it gives a head within e of the ratios of ℓ̃. A ratio is a difference of two values, so
   the head is within e + 2Mε of the ratios of ℓ. `HeadNear` for ℓ then gives ζ, from strong minimality at 2e + 4Mε.
3. At size N the log marginal likelihood of the family is within N H ζ of a function of the pool, so the true one is within N (H ζ + ε). Then `kl-square` and `split-law`.

Even with perfect training (e = 0) there is a floor, from ε and from w at 4Mε. If the family is weakly minimal at size M, a small ε can cost much.

*B25b, by hand.* Take k + 2 points of the grid of mesh 1/g.
1. The functions 1, φ₁, …, φ_k span at most k + 1 dimensions on them, so there are c, not all 0, with Σ c_p = 0 and Σ c_p φⱼ(p) = 0 for each j.
2. Let T(p) = t if c_p > 0 and −t otherwise. Different points are at least 1/g = 2t apart in the sup norm, so T is 1-Lipschitz on them, and min_p (T(p) + ∣x − p∣) extends it to the cube.
3. For any a and w, Σ c_p (T(p) − a − ⟨w, φ(p)⟩) = t Σ ∣c_p∣. So at some p, ∣T(p) − a − ⟨w, φ(p)⟩∣ ≥ t. For N copies of p take a/N for a: the error is at least N t.
4. T takes both values ±t, as Σ c_p = 0, and is continuous on a connected cube. So its image contains a box, and the data are chain-connected.

What it does not say: T depends on φ, so it is a different model for each basis, and a smooth model may suit a given basis well. The lower bound is for heads *linear in the pool*, that is, for
exponential families with statistic φ, as in Barron and Sheu. For a histogram any head fails: two points of one cell with different T give equal pools. The classical rate for r derivatives is
k^{−r/d}, and a smooth T should give that as a lower bound; first do r = 1. And finding T costs simulations, which nothing here counts.

*B25c (ii), by hand.* θ ~ N(0, 1), x = (θ + e₁, a θ + e₂) with independent standard normal errors, and the embedder x₁. The pool loses
E KL(p ‖ r) = ½ log((1 + N (1 + a²)) / (1 + N)) ≤ ½ log(1 + a²), for every N. In general one expects ½ log of (the information in x) / (the information that the pool keeps) for smooth
models with one parameter, as N grows. That is a heuristic, not a plan: it needs a Bernstein–von Mises theorem.

**A nuisance that training does not observe** (B22; asked for by the user on 2026-12-28; the plan, now carried out: see
"A nuisance that training does not observe (2026-12-28)" above. The easier first case below was not needed).
Let ψ be *global*: one ψ for all the data of a set. The simulator draws (θ, ψ) and then the data, but training sees only θ and the
data. The loss −log q(θ | pool) then has as its target the marginal posterior p(θ | xs), with ψ integrated out under the
simulator's prior. This is so in both stages: when the embedder is pretrained at size M and when the head q is trained at the final size N.
That small training sets are enough is *not* obvious here:
- The marginal likelihood of M data does not split into a term for each datum. So B5, B6, B9 and B13, which start from s(θ, x),
  do not apply to it. Taking (θ, ψ) as the parameter does not help: it needs a head trained on ψ too.
- A few data may say little about ψ, and more data more. Then an embedder can be nearly right for θ at size M and still drop
  what θ needs at size N, by way of ψ. The exact theorem (`marginal-sums`) excludes this by a hypothesis, that the statistic is
  *minimal* at size M. The approximate one needs a quantitative form of it.

The model: a family exp(⟨η(θ, ψ), t(x)⟩ − A(θ, ψ)), Σⱼ |ηⱼ| ≤ H, finitely many θ (and at first finitely many ψ), and a fixed prior
of ψ given θ. S is the sum of t over a data set, and ℓ_M(θ, S) the log of the marginal likelihood at size M.
- *Strong minimality at M, with constant λ* (hypothesis): if the ratios ℓ_M(θ, S) − ℓ_M(θ₀, S) of two data sets of size M are within δ for
  every θ, then each |Sⱼ − S′ⱼ| ≤ λ δ. λ is large if ψ matters little at size M: this is the price of not observing ψ.

The route:
1. *The target.* E KL(p(θ | xs) ‖ q) is the loss on θ up to a constant. The split B12 is about any posterior, so it holds for this one.
2. *Loss to every set.* B9 with ℓ_M in place of the sum of the s: a mean KL ≤ κ on sets of size M, with 64 κ < c η² b, puts the head
   within η of the marginal ratios on every set of size M. The proof should carry over, as it uses only the error of the head.
3. *Back to the statistic.* Sets of size M with equal pools have marginal ratios within 2η, so sums of t within 2 λ η.
4. *Stability.* B6 for each coordinate tⱼ, from M ≥ 2m: tⱼ(x) is within ζ = 2 C_J λ η / m of an affine function of tω x.
5. *Up to size N.* The joint log-likelihood is within N H ζ of a function of (θ, ψ) and the pool. Integrating ψ out keeps this
   bound, as weights within a factor e^{±a} have integrals within it. By `kl-square` and B12,
     E KL(p(θ | xs) ‖ q) ≤ (N H ζ)² + κ_N.
   For M = 2 and m = 1 this is B13 with the extra factor H λ.
6. *Random training* (B14): κ, κ_N, η and the box depend on the run; H and λ belong to the model and do not.

*An easier first case*, which is the paper's reading of its assumption (M): the marginal likelihood of N data is itself
h · exp(⟨η′(θ), S⟩ − A′(θ)), with the same η′ at every N (`MarginalFamilyAt`), and η′ spans. Then strong minimality holds, with λ from the
coefficients of the spanning, step 5 needs no integral, and H bounds η′. But the hypothesis is strong: `counterexample` has a minimal sum
and no such family.

The example with a real nuisance and the counterexample are done (above). Not covered: a t for which no family is known (as `Stats.NuisanceSettled`
does for the exact theorem), and profiles (B17), whose training needs another loss.

Two points to settle early. B9 turns an *average* loss into a *uniform* defect, and
loses a power of R in doing so; B11a avoids that for linear heads and B11b for free ones, and
(b) is where it matters most. And a mean of R says nothing by itself about the
floor: that is the least loss with k outputs, from (a), so (a) comes first.

**Setting.** N independent data, any log-likelihood s(θ, x) (no exponential
family), tω : D → Aᵏ. For θ₀, θ₁ let f(x) = s(θ₀, x) − s(θ₁, x). The *defect* δ_N is
the least bound on |Σ f(xᵢ) − Σ f(yᵢ)| over all θ₀, θ₁ and all sets xs, ys of size N
with equal pools. It is 0 exactly if tω is sufficient at size N. If some head is
within δ of the true log-odds on all sets of size N, then δ_N ≤ 2δ.

**The main step** (stability of Cauchy's equation on a box, with no limits). Let
the embeddings fill a box. On one edge, subtract from f the affine function that
agrees with it at the two ends, and call the rest e. Every point u of the edge
is the midpoint of an end and another point v, so 2e(u) = e(v) + (0 at the end),
up to δ₂. So a bound B on |e| improves to (B + δ₂)/2, and |e| ≤ δ₂ by iteration.
Joining k edges costs δ₂ each time. So
  |f(x) − a − ⟨w, tω x⟩| ≤ (2k − 1) δ₂ for every x,
with a and w explicit: differences of f at k + 1 data sent to a corner and its
neighbours. It needs some bound B, and the Archimedean property. A small linear
program on grids (k ≤ 3) found 1, 1, 2 for k = 1, 2, 3 where this proves 1, 3, 5: so
the bound holds there, is sharp for k = 1, and may be improvable to about k − 1.

| Step | Theorem | Needs | Where |
|---|---|---|---|
| B1, done (`linear-head`) | *Linear heads.* If the head has the form N a(θ) + ⟨w(θ), pool⟩ and is within ε per datum at size 1, up to a function of x, it is within Nε at every N, so KL ≤ (Nε)². No box, no condition on k, constant 1 | `separated-posterior-sq` of qbs, which nearly is this | `stats/` |
| B2, done (`defect-multiple`) | *The defect grows at least linearly*: n δ₂ ≤ δ_{2n}, by repeating a pair n times. So an error on pairs costs a factor N/2 in the worst case, and training on size 2n bounds δ₂ by δ_{2n}/n | nothing | `src/UAT/Pairs/` |
| B3, done (`segment-stable`) | *Stability on an interval*: the main step for k = 1 | Archimedean field | `src/UAT/Pairs/` |
| B4, done (`box-stable`, `joined-stable`) | *Stability on a box*: the bound (2k − 1) δ₂ if the embeddings fill a box; if they only contain one, each step of a chain to it adds at most (4k − 1) δ₂ | B3 | `src/UAT/Pairs/` |
| B5, done (`approximate-pairs`, `trained-pairs`) | *Approximate PAIRS.* With B4, s(θ, x) is within ε = (2k − 1) δ₂ of a(θ) + b(x) + ⟨w(θ), tω x⟩: the model is nearly an exponential family with statistic tω. So for every N some head has KL ≤ (Nε)², both ways, and δ_N ≤ 2Nε. With B2, δ_N is linear in N up to a factor of order k. `pairs-theorem` for a filled box is the case δ₂ = 0 | B1, B4; a and w are measurable in θ as they are finite sums of log-likelihoods | `stats/` |
| B6, done (`tuple-stable`, `trained-tuples`) | *Sets of size M ≥ 2m*, if only sums of m embeddings contain a box: B5 with the defect at size M, and ε divided by m | B4 on m-tuples, as in `UAT.Pairs.Tuples` | both |
| B7, done (`near-optimal`) | *PAIRS is nearly optimal.* Let ε_k be the per-datum error of the best embedder with k outputs. It has δ₂ ≤ 8 ε_k. So an embedder whose defect on pairs is within η of the least possible is within (2k − 1)(8 ε_k + η) per datum, at every N | B5 | `stats/` |
| B8, done (`perfect-pairs`, `kl-zero`) | *A perfect optimum of the loss*: E KL(true posterior ‖ head) = 0 gives the true posterior for almost all pairs, and by `almost-pairs` for all, if the head is continuous. Closes (A2) and (A4) of the paper | the equality case of Gibbs' inequality (qbs has `KL-nonneg` only); then `AlmostOnePriorPairs` | `stats/` |
| B9, done for finitely many θ (`small-loss`, `mean-to-uniform`) | *A small loss*: E KL ≤ κ on pairs with 64 κ < c η² m puts the head within η on every pair, so δ₂ ≤ 2η. c is the least posterior mass, m the mass of a set around each pair where the error moves by at most η/2 | a lower bound of KL by squared log-odds (`ratio-square`) | both |
| B9a, done (`loss-sizes`, `pair-kl`) | *A small loss, linear heads*: if the excess loss on pairs of a head linear in the pool is κ, then at every N some head linear in the pool, with the same slope, has E KL ≤ 4 (1 + C²) N κ. For likelihoods with p_θ ≤ C p_θ′ and a head within a factor e of the true posterior on every pair (below) | B11a (`renormalised-bound`) | `stats/` |
| B10, done (`grid-rates`, `histogram-rates`; networks: `grid-net-rates`, `hat-net-rates`) | *Rates*: B7 with ε_k = L k^{−1/d} from a grid in θ (87) or a histogram of the data (96), in qbs's `plans/ExpFam.md`; and for networks (88), of unbounded width | B7 and those items | both |
| B11a, done (`average-bound`) | *On average, linear heads*: mean square error κ of the log-likelihood on pairs gives E KL ≤ N κ/2 at every N. No box, and N in place of N² (the plan is below) | Gibbs' inequality, the joint measure and its powers (in qbs) | `stats/` |
| B11b, done (`affine-bound`, `free-kl`) | *On average, free heads*: mean square error κ on pairs puts the log-likelihood ratio within 2 (1 + I R) κ of an affine function in mean square, so E KL ≤ 2 N (1 + I R) κ (the plan is below) | a score with E\|σ\|² ≤ I and a Poincaré constant R for the law of T x | `stats/` |
| B11c | *A law that meets the hypotheses of B11b*: T x Gaussian, with R the largest variance. And derive that z, the log of the normaliser, is integrable, from E_θ r² − E_θ r ≥ z ≥ −E_θ r | integration by parts and the Poincaré inequality for a Gaussian, which qbs lacks | qbs, then `stats/` |
| B18, done (`not-sufficient`, `sufficient-small`) | *Pairs can fail for k larger than the dimension of the data*: tω x = (x, eˣ) is sufficient at sizes 1 and 2 for N(μ, σ²) and at no size N ≥ 3 (by hand, below) | the exponential and logarithm in agda-reals or qbs | `stats/` |
| B19, done (`box-sizes`, `here⇒sufficient`) | *Likelihood ratios*: the main theorems with no excluded middle, measures or priors (above) | `UAT.Pairs.*` | `src/`, a bridge in `stats/` |
| B20, done but for measurable heads (B20e) | *The categorical view*: sufficiency as a factorisation through the pool, the minimal pool as a terminal object, and PAIRS as a congruence generated in degree 2 (above) | `UAT.Exchange.*` | `src/UAT/Exchange/`; measurable heads in `stats/` |
| B30, drafted with a hand proof (2026-12-30) | *Any continuous likelihood to any precision*: from sets of one size M of order k², s is within 4 ε_k + η/M per datum of affine in tω, with no box and no factor k (above) | Brouwer or Sperner; duality of best approximation; `uniform-loss` | `src/`, then `stats/` |
| B31, the bound for one run (`quality-kl`) and those for the mean and variance over runs (`quality-runs`) done, 2026-12-30; **the main line now** | *Fixed k, training at M, use at N, ψ marginalised*: loss_N ≤ N ε_k² + (N/M) e_φ + e_N to first order, plus a mismatch of sizes that is 0 under minimality; then means and variances over runs and data. Steps B31a to B31i, profiles later (above) | `hidden-uniform`, `head-loss`, B27, B28 | both |
| B32, end-to-end training done (`rivals`, goal 3, 2026-12-30); the other rivals open | *When the rivals of PAIRS are better*: end-to-end training at N, per-datum likelihoods, score regression, histograms; bounds, means and variances with the training errors and the cost model as parameters (above) | `growth`, `floor-constant`, `every-truth`, `mean-law`, `variance-law`, `capacity`, B31d | both |
| B21, possible later, not planned | *Why more outputs than data dimensions often work*: a wide random embedder has the statistic within ε of the span of its outputs with high probability, so `linear-head` gives a bound at every N (below) | random features and a concentration bound; `linear-head` | `stats/`, perhaps qbs |

**Order.** B2, B3, B4, B1, B5 is the core, and needs nothing new from the other
libraries; it is done, as are B6, B7, B8, B11a, B11b and B18. So are B19 and B20, and B9a, which
joins B11a to the training loss, and B9, B12 and B13 for finitely many parameters, and B10. So are B23, B22 and B14, which covers B22 too.
B10 and B12 complete part (a) of the goal, B13 and B14 give part (b) with the
convergence of training as a hypothesis,
B17 is the profile version, and B15 and B16 prove the convergence. B24, Theorem 1 in the paper's form, comes before B15:
B24 is done. B25, models that are only nearly exponential families, comes next, before B15; B25a is done, and B25b in `src/`.

**B11a, by hand.** Let p_θ be the density of a datum, π the prior, and
q_θ(x) = p_θ(x) e^{−r_θ(x)} = exp(a(θ) + b(x) + ⟨w(θ), T x⟩) a normalised surrogate: r is
the error of the linear head's log-likelihood for one datum. Expectations are over
θ ~ π and data independent given θ, so they are those of the simulations.
1. *Pairs to one datum.* E (r(x₁) + r(x₂))² = 2 E r² + 2 E_θ (E r)² ≥ 2 E r². So a mean
   square error κ on pairs gives E r² ≤ κ/2.
2. *Square to KL.* If r ≥ −1, then e^{−r} ≤ 1 − r + r². As E e^{−r} = 1,
   KL(p_θ ‖ q_θ) = E r ≤ E r².
3. *One datum to N.* The posterior of q given xs depends on N and the pool only. With m_p
   and m_q the marginal densities of the data,
   E KL(p(θ | xs) ‖ q(θ | xs)) = N E_θ KL(p_θ ‖ q_θ) − KL(m_p ‖ m_q) ≤ N E_θ KL(p_θ ‖ q_θ),
   by Gibbs' inequality for the marginals.

Together: E KL ≤ N κ/2. The training loss on pairs sees r only up to a function of x,
and the surrogate must be normalised; that a small loss gives such a surrogate is
B9a, under its two hypotheses.

**B12, by hand, for finitely many parameters** (2026-12-27; proved in Agda, without finite means: see the record of `split-law` above). Let p(θ | xs) be the true posterior, T the pool, P the
law of data sets of size N, and q(θ, z) and r(θ, z) two heads, functions of the pool, positive and with sum 1 over θ. Say that r is
*the posterior given the pool* if E [p(θ | xs) g(T xs)] = E [r(θ, T xs) g(T xs)] for each θ and every g for which both sides are finite.
1. log p/q = log p/r + log r/q at each θ and xs, so KL(p ‖ q) = KL(p ‖ r) + Σ_θ p(θ | xs) log (r/q)(θ, T xs).
2. log (r/q)(θ, ·) is a function of the pool. Take it as g: the mean of the last sum is E Σ_θ r log (r/q) = E KL(r ‖ q).
3. So E KL(p ‖ q) = E KL(p ‖ r) + E KL(r ‖ q) ≥ E KL(p ‖ r), by Gibbs' inequality: r is the best head.
That r exists is a hypothesis: it is a conditional expectation, which qbs does not have. With tω sufficient the true posterior is a
function of the pool, so r = p and the first term is 0.

**B9a, by hand** (2026-12-27; proved in Agda with 4 for e, see below). From the loss on pairs to every size, for
heads linear in the pool. Let q_θ(x) = exp(a(θ) + b(x) + ⟨w(θ), T x⟩) be positive weights, not normalised,
and q(θ | xs) ∝ π(θ) Π q_θ(xᵢ) the head's posterior. The excess loss on pairs is
κ = E KL(p(θ | x₁, x₂) ‖ q(θ | x₁, x₂)). Let r_θ = log p_θ − log q_θ and λ(θ, x₁, x₂) = log p(θ | x₁, x₂) − log q(θ | x₁, x₂),
which is r_θ(x₁) + r_θ(x₂) + g(x₁, x₂). Assume, for all θ, θ′ and x,
(i) p_θ(x) ≥ c p_θ′(x) with c > 0, and (ii) |λ| ≤ 1.
1. *Loss to square.* The posterior q(θ | x₁, x₂) has mass 1, so E_{p(θ | x)} e^{−λ} = 1. As t + e^{−t} − 1 ≥ t²/e for |t| ≤ 1, E λ² ≤ e κ.
2. *A second parameter.* Let θ′ ~ π be independent of (θ, x₁, x₂). By (i), p(θ′ | x₁, x₂) ≥ c² π(θ′), so
   E λ(θ′, x₁, x₂)² ≤ c⁻² e κ. Then g cancels: with d = r_θ − r_θ′,
   E (d(x₁) + d(x₂))² ≤ 2 (1 + c⁻²) e κ.
3. *Pairs to one datum.* Given θ and θ′ the data are independent, so as in B11a, E d² ≤ (1 + c⁻²) e κ.
4. *Choose b.* Let r̃_θ(x) = r_θ(x) − E_θ′ r_θ′(x). This only changes b(x), so not the head's posterior. By
   Jensen E r̃² ≤ (1 + c⁻²) e κ. By (ii) at x₁ = x₂, |d| ≤ 1, so r̃ ≥ −1.
5. *Every size.* B11a's `renormalised-bound` for r̃: E KL ≤ N E r̃² ≤ e (1 + c⁻²) N κ, for the head whose a(θ) is
   shifted by the log of the normaliser.

So a trained linear head need only have its intercept corrected to be good at every N. (i) is strong: it
fails for a Gaussian mean on the whole line, and holds on a bounded range of data and parameters. κ is the
excess over the least possible loss, which is not observable.

**B9, by hand** (2026-12-27; proved in Agda, with weaker hypotheses: see the record of `small-loss` above). From a small loss on pairs, for any head, to the uniform error that `trained-pairs`
needs. Let Θ be finite. Let λ(θ, xs) be the log of the ratio of the true posterior density to the head's at the pair xs, κ the mean of
KL(true ‖ head) over simulated pairs, and assume |λ| ≤ 1 and that every true posterior gives every θ mass at least c > 0.
1. *Loss to square.* As in B9a, E_θ|xs λ² ≤ 4 KL(xs). So |λ(θ, xs)|² ≤ 4 KL(xs) / c for each θ.
2. *The evidences cancel.* Let D(θ, xs) = λ(θ, xs) − λ(θ₀, xs), which is the error of the head's log-ratio of θ to θ₀. Then
   |D|² ≤ 16 KL(xs) / c, with mean at most 16 κ / c.
3. *Mean to uniform.* Let D(θ, ·) change by at most L r when each datum moves by r, and let every ball of radius r around a pair have
   probability at least m(r) > 0. If |D| = η at some pair, then |D| ≥ η/2 on the ball with r = η/(2L), so
   η² m(η/(2L)) ≤ 64 κ / c.
So η → 0 as κ → 0, and `trained-pairs` gives KL ≤ (N C η)² at every N. If m(r) ≥ m₀ r^{2p} for data of dimension p, η is of order
κ^{1/(2p+2)}: the price of asking for a uniform bound. B11 avoids it, where it applies.

**What B9a says in Agda** (2026-12-27; `Stats.Pairs.Loss*`, statements in `LossStatements`).
- `loss-sizes` (`LossTheorem`): E KL ≤ N · 4 (1 + C²) κ at every N, for the surrogate p e^{−r̃−z}, which is normalised.
  If the head is linear in the pool, so is the surrogate, with the same w and T, and its posterior depends on
  the pool only (`LinearForm`). The bound itself holds for any finite r, linear or not.
- The constant is 4 and not e, from e^{−t} ≥ (1 − t/2)². `all-sizes` takes any K with t² ≤ K (t + e^{−t} − 1) for |t| ≤ 1.
- `pair-kl` (`LossKL`): the integrand of the loss is the KL divergence of the two posteriors at almost every pair.
  `loss-finite`: its mean is finite, so κ exists; this is proved, not assumed.
- Hypotheses (`Loss`): π and every p_θ have mass 1; p_θ ≤ C p_θ′ with C finite (C = 1/c); |λ| ≤ 1 at *every* pair, not
  almost every, as step 4 uses x₁ = x₂; and a finite measurable g, the log of the ratio of the evidences, is given
  and not constructed.
- `LossExample` meets them, but only where the data do not depend on θ, so with κ = 0. Not proved: an example
  with κ > 0, that g exists, and (ii) for almost every pair only.

**B11b, by hand** (2026-12-27; after Johnson and Barron). Free heads, one θ at a time. Let
Y = T x have, for x ~ p_θ, a law with score σ (the gradient of its log-density), E σ = 0,
E|σ|² ≤ I, and a Poincaré inequality Var G ≤ R E|∇G|². Let f be the log-likelihood ratio of
one datum to a reference θ₀, and h the head's on pairs, with error
e(x₁, x₂) = h(T x₁ + T x₂) − f(x₁) − f(x₂) and E e² ≤ κ.
1. *Average the head.* G(y) = E h(y + Y₂). At y = T x₁ it is f(x₁) + E f + E₂ e(x₁, ·).
2. *Move the derivative onto the law.* ∇G(y) = −E h(y + Y₂) σ(Y₂) = w − E₂ e σ(Y₂), with
   w = −E f σ, as E σ = 0. By Cauchy–Schwarz, E|∇G − w|² ≤ I κ.
3. *Poincaré* for G − ⟨w, ·⟩: G(Y) is within I R κ of an affine function of Y in mean square.
4. So f is within (1 + √(I R))² κ ≤ 2 (1 + I R) κ of an affine function of T x in mean square.

No box is used. Then B11a's step 2 without a normalised surrogate: for r ≥ −1,
E r + log E e^{−r} ≤ E r + E e^{−r} − 1 ≤ E r². So E KL ≤ 2 N (1 + I R) κ at size N, with I and R
bounds for every θ. The law of T x must be smooth, so k is at most the dimension of the data.

**Pairs can fail when k exceeds the dimension of the data, by hand** (2026-12-27). Take
x ~ N(μ, σ²), both unknown, with statistic (x, x²), and tω x = (x, eˣ).
- *Sufficient at sizes 1 and 2.* With u = eˣ, v = eʸ, the pool gives u + v and u v = e^{x+y}, so
  it gives the pair up to order.
- *Not at size 3.* {log 1, log 5, log 8} and {log 2, log 2, log 10} have equal pools, as
  1 + 5 + 8 = 2 + 2 + 10 and 1·5·8 = 2·2·10. Their sums of squares differ by
  2 log 2 (3 log 2 − log 5) > 0. For N > 3, add equal data to both.

So a perfect optimum on pairs need not be sufficient at larger sizes. The image is a curve: it
has no interior, which is where (A3) of the paper fails.

**What B7, B11 and B18 say in Agda** (2026-12-27; all in `Stats.Pairs.*`, each module within
2 GB and 60 s).
- *B7* (`TrainedOptimal`). `near-optimal`: let T* be any embedder under which the log-likelihood is
  separated within ε. If tω has defect δ + η on pairs whenever T* has δ, then under the box and
  chain hypotheses on tω, `Posteriors` and `NearlySufficientAt` hold with `chainEps J (8ε + η)`.
- *B11a* (`Average*`, statements in `AverageStatements`). `average-bound`: π, p_θ and q_θ = p_θ e^{−r_θ}
  have mass 1, r ≥ −1 everywhere, and (r(x₁) + r(x₂))² has mean at most κ on pairs. Then at every N
  2 E KL ≤ N κ. `per-datum-bound` is the form E KL ≤ N E r². Both posteriors exist for almost
  every data set, and E KL + KL(m_p ‖ m_q) = N E r (`step-three`). r need not be bounded above. That q's
  posterior depends on the pool only is `pool-posterior`, for q_θ(x) = exp(a θ + b x + ⟨w θ, T x⟩).
- *B11b* (`AverageFree*`). `affine-bound` is steps 1 to 4 at one θ; `free-kl` is E KL ≤ 2 N (1 + I R) κ.
  Hypotheses beyond the hand proof:
  - I > 0, and I, R, κ are the same for every θ;
  - f, σ and T x are square integrable, and so is the head on pairs, also with either datum fixed;
  - z θ, the log of the normaliser, is integrable against the prior; r² is integrable;
  - `Regular R` is one hypothesis for step 2's identity ∇G = −E h σ and step 3's Poincaré
    inequality. It is about the head at hand. **No law is shown to satisfy it yet**: that is B11c.
  And r ≥ −1 is asked of the residual of the affine function, not of the head.
- *B18* (`PairsFail`). `sufficient-small`: (x, eˣ) is sufficient at sizes 1 and 2 for every exponential
  family with statistic (x, x²). `not-sufficient`: at no N ≥ 3 for normal laws whose precision takes
  two values; `example` is one. `no-box`: its image contains no box.

**What the plan shows already.**
- *Pairs are not enough for large k.* The embeddings fill a box only if k is at
  most the dimension d of the data. Otherwise sets of size M ≥ 2m with m ≥ k/d are
  needed, and B6 is the approximate theorem for them. For scalar x and tω x = (x, x²), equal pools of pairs are equal pairs,
  so *every* model has δ₂ = 0, and training on pairs with a free head says nothing
  about larger sets. So a larger k, to approximate better, asks for larger
  training sets.
- *Linear heads avoid this* (B1): the form of the head does the work of the box.
- *The factor 2k − 1 matters for slow rates.* If ε_k falls like k^{−r/p}, B7 gives
  k^{1−r/p}, which is useful only for r > p. For log-likelihoods analytic in θ,
  ε_k is exponentially small and the factor is harmless.
- *Histograms contain no box at all*, as their embeddings are finitely many
  points. For them use B1.
- *A nuisance.* B5 is for the posterior of (θ, ψ), and PAIRS does not train on ψ. A bound e on the joint
  log-likelihoods passes to the marginal and to the profile likelihood, so
  their ratios are within 2e. An embedder trained on the marginal posterior
  alone needs a stable form of minimality, which is open.

**Does training find embedders that generalise when k exceeds the dimension d of the data?** (B21; noted on 2026-12-27 as a
possible direction, not to be worked on now. Nothing here is proved unless a name is given.)
- *The loss on pairs does not select them.* For k well above 2d a generic embedder determines each pair up to order, so
  with a flexible head it is optimal on pairs whether or not it generalises. A preference must come from the
  architecture, the initialisation or the optimiser.
- *Evidence in the paper.* Its bivariate Gaussian has d = 2 and 128 outputs, and is trained on N ≤ 2 only. The box theorem does not apply, yet
  it follows the exact posterior up to N = 10⁵, where 128 numbers cannot encode the data. Training on N = 1 only, which
  rewards no additivity, does well on two of four tasks and badly on the others: a bias exists, but is not reliable.
- *A possible reason.* For an exponential family it is enough, at every N, that the statistic is affine in the outputs, and more
  outputs make that easier. (x, eˣ) has two, and x² is not in their span. A conjecture: simple heads favour such
  embedders, as decoding a pair from its pool is badly conditioned.
- *A statement to prove.* A wide random embedder, not trained, has the statistic within ε of its span with high probability;
  then `linear-head` gives KL ≤ (Nε)². This grows with N, so an error too small to see on pairs can matter at large N. It says nothing
  about trained features, which may lose directions that pairs do not need.
- *Without any implicit bias:* a head linear in the pool (`loss-sizes`, under its hypotheses), or sets of size 2m with
  m ≥ k/d (B6), which for the Gaussian above is 128.

**Phase 7 is done (planned 2026-12-19; steps 1–10 done 2026-12-20): general
activations** (§4). The full theorem of Leshno, Lin, Pinkus and Schocken, constructively: a
continuous σ gives universal one-hidden-layer networks on every box if
and only if σ is not a polynomial, with "not a polynomial" stated
positively. On the way: ReLU-like and sigmoidal activations, deep σ
networks by replacing each ReLU, and the shallow theorem `ReLU-UAT d`
for every d.

Lemmas about agda-reals' structures alone are staged in `src/Upstream/`
for agda-reals and listed in [UPSTREAM.md](UPSTREAM.md) (§2).

## 1. Conventions

- **The setting.** Every module is parametrised like agda-reals'
  analysis modules: an ordered Heyting field `F` and a pseudo-ordered
  lattice `L` (`Data.Real.Abstract`).
  - The lattice join `_⊔_` is total and gives both `∣ x ∣` and
    `relu x = x ⊔ 0`. ReLU therefore has no tie case, unlike the
    program's `max` in `Semantics.Lawful`; see §5, "The link".
  - No `Float` appears anywhere, and nothing here depends on the
    compiler.
- **Errors are 1/[1+ n ].** A precision is a natural number n, and a
  modulus is a function ℕ → ℕ, as in agda-reals'
  `IsUniformlyContinuous` and `Derivative.Base`. That keeps the
  statements constructive and the bounds quantitative.
- **Errors of log-weights** are distances up to a constant: `Near` of
  `Upstream.Field.Distance`. State a step of a new estimate as a map that
  does not expand it, and the errors add by composition.
- **Families are indexed by ℕ.** Points (`Point = ℕ → A`), weights and
  biases are ℕ-indexed families. Only the first d coordinates or h
  units count, and boxes and closeness quantify over `i < d`. This
  lets agda-reals' finite sums `Σ[< n ] f` (`Series.Base`) and their
  lemmas apply directly (linearity, order, splitting, the triangle
  inequality).
- **Scalar outputs.** The theorems are stated for targets Aᵈ → A. For
  Aᵈ → Aᵐ, approximate each output separately and stack the networks
  in parallel. That is one lemma per architecture (width adds up),
  done once the scalar theorem stands.
- **The domain.**
  - Compact boxes Πᵢ<d [ lᵢ , uᵢ ], and the sup norm over them. Lᵖ
    versions need integration, which agda-reals lacks, so they are
    out of scope.
  - For deep sets, graphs and sequences, the domain is the finite
    multisets, graphs or sequences built over such a box.
- **Statements before proofs.** A theorem's statement is a definition
  of type `Set` (e.g. `ReLU-UAT`), written and type-checked before its
  proof. `--safe` forbids postulates, so an unproved statement is a
  type, never an assumption.
- **Constructive proofs.** The network is computed from n and the
  target's evidence, its modulus. Classical proofs are not usable as
  they stand: Cybenko uses Hahn–Banach and Riesz, and Leshno et al. use
  distributions. Prefer explicit constructions: interpolation,
  Bernstein polynomials, quantisation.
- **Case splits on the order.** `x ≤ y` is defined as `¬ (y < x)`, so
  every bound `∣ f x - g x ∣ ≤ ε` is a negative statement. Inside its
  proof, the case split "x below or above a grid point" is available:
  `¬¬ (t < x ⊎ x ≤ t)` holds constructively, and a negative goal can
  eliminate double negation. Use this when a proof needs to know which
  segment x lies in. That is not decidable over constructive reals,
  but it is never needed outside a ≤ goal. The other tool is
  cotransitivity of `<`, as in agda-reals' `uc⇒bounded`.

## 2. Hierarchy

Modules and what each holds. *Done* marks what exists.

```
UAT
├── Base                 setting, boxes, continuity, Within (agda-reals'), Universal (done)
├── Family               ℕ-indexed families side by side (pick)        (done)
├── Net
│   ├── Shallow          one hidden layer, ⟦_⟧ˢ, relu, ReLU-UAT            (done)
│   ├── Deep             ReLU networks of any depth; side by side, an
│   │                    appended layer, max, min, identity, balanced
│   │                    max/min trees                                    (done)
│   ├── Set              deep sets ρ (Σᵢ φ xᵢ): SetNet, ⟦_⟧ˢᵉᵗ, symmetric by
│   │                    construction, DeepSets-UAT; elements in Aᵈ
│   │                    (SetNetᵈ), and sums of blocks                   (done)
│   ├── Graph            message passing: a deep set per round and output
│   │                    coordinate over (E v w, h w), a deep-set readout;
│   │                    invariant by construction; clampˢ              (done)
│   └── Transformer      TNet: residual mean-pooling attention and residual
│                        token-wise ReLU layers, ⟦_⟧ᵗ, equivariant       (done)
├── Pairs                the embedder half of PAIRS
│   ├── Affine           pair condition on a box ⇒ affine                  (done)
│   ├── Embedder         an embedder sufficient on sets of size 2
│   │                    determines an affine statistic                    (done)
│   ├── Connected        the same if its image only contains a box and the
│   │                    data are chain-connected                          (done)
│   ├── Sizes            sufficiency on sets of size 2 gives it at every
│   │                    size, with no continuity                          (done)
│   ├── Stable*          a small defect on pairs ⇒ nearly affine, with an
│   │                    explicit constant; the defect at every size         (done)
│   ├── Tuples           the same from size 2m, if only the sums of m
│   │                    embeddings cover a box                            (done)
│   ├── Fold             the sum of φ over m inputs: its strict derivative
│   │                    is the m Jacobians side by side                   (done)
│   ├── Strict           strict derivatives of maps between points, and the
│   │                    chain rule                                        (done)
│   ├── Newton           a strict derivative with a right inverse ⇒ the
│   │                    image contains a box, with a section              (done)
│   ├── Jacobian         the Jacobian of a deep network                    (done)
│   ├── Layers           it has a right inverse if every weight matrix has
│   │                    and no slope vanishes                             (done)
│   ├── Bias             or, for suitable biases, if σ is not constant and
│   │                    the product of the weights has one                (done)
│   ├── Onto             or, for suitable biases, if σ is only continuous and
│   │                    not constant and every weight matrix has one       (done)
│   └── Network          the affine statistic for deep networks            (done)
├── PL                   piecewise-linear functions
│   ├── Interval         interpolation by ramps on a grid of step 1/[1+ M ];
│   │                    the error bound                                   (done)
│   ├── Lattice          Freudenthal hat functions on a grid in a box:
│   │                    support, partition of unity, the error bound
│   │                    (agda-reals' Approximation.Grid)               (done)
│   ├── Histogram        symmetric f ≈ ρ (Σᵢ φ xᵢ): soft counts φ, order
│   │                    statistics decoded from them (no polynomials)  (done)
│   └── Product          product hats Πᵢ hat (V (g i)) (xᵢ) on N-tuples:
│                        partition of unity, the error bound            (done)
├── ReLU
│   ├── Interval         relu-uat : ReLU-UAT 1 l u                        (done)
│   └── Box              deep ReLU networks on Πᵢ<d [lᵢ, uᵢ], depth d + 1
│                        and ⌈log₂(d+1)⌉ + 1                               (done)
├── Poly
│   ├── Bernstein        Weierstrass via Bernstein polynomials on [0, 1]ᵈ,
│   │                    with the degree from the modulus
│   │                    (agda-reals' Approximation.Bernstein)         (done)
│   ├── Ryser            Ryser's formula for the permanent; surjections
│   │                    of [N] are permutations (pigeonhole)            (done)
│   └── Symmetric        power sums, Newton's identities (later: latent N)
├── Act                  general activations                                (done)
│   ├── Base             Shallow-UAT σ, DeepUAT σ, ⟦⟧ᵈ⟨σ⟩; the hypotheses
│   │                    ApproxReLU, NonPoly; finite differences Δₕᵏ        (done)
│   ├── Layer            a relu net with each relu replaced by a shallow
│   │                    σ-net: same depth, exact semantics                (done)
│   ├── Transfer         σ-nets approximating relu ⇒ the ReLU theorems for σ,
│   │                    by layerwise error propagation                    (done)
│   ├── ReLULike         ∣σ − relu∣ ≤ C ⇒ σ(λx)/λ → relu, uniformly on A;
│   │                    leaky ReLU gives relu exactly                     (done)
│   ├── Sigmoidal        staircases: bounded σ with limits 0 and 1          (done)
│   ├── Gated            x · g x within a constant of relu (SiLU, GELU)     (done)
│   ├── Sum, RidgeSum    sums and ridge precomposition of shallow nets;
│   │                    sums of ridge powers c·(w·x + β)ᵏ                 (done)
│   ├── Ridge            monomials from ridge powers; one hidden layer,
│   │                    1-D ⇒ boxes (pow-uat, ridge-uat)                  (done)
│   ├── Shallow          relu-uat-all, shallow-uat and its instances       (done)
│   ├── Diff             differences of polynomials, polarization          (done)
│   ├── DiffEst, Smooth  σ⁽ᵏ⁾(bₖ) # 0 ⇒ xᵏ by finite differences in the weight,
│   │                    via the mean-value inequality (smooth-uat)        (done)
│   ├── Tower, Smoothing, SmoothApprox, Substitute
│   │                    continuous ⇒ smooth by differences of
│   │                    antiderivatives (smoothing-uat)                   (done)
│   ├── Leshno           NonPoly σ ⇔ shallow σ-networks are universal       (done)
│   ├── Continuity       a deep σ-network is uniformly continuous on boxes  (done)
│   ├── LogisticSmooth   the derivative of logistic, which vanishes nowhere (done)
│   └── Rescale, Logistic, Piecewise, SiLU, ELU, Softplus, ExpSmooth, SinSmooth
│                        logistic, tanh, hard sigmoid, SiLU, GELU, ELU,
│                        softplus, leaky ReLU, exp, sin, cos               (done)
├── Series               sums over families of indices (subsets, maps,
│                        N-tuples of vertices), sums over permutations   (done)
├── Set                  relu-deep-sets: deep sets universal for symmetric
│                        targets, elements in A                           (done)
├── SetD                 relu-deep-setsᵈ: elements in Aᵈ                 (done)
├── Graph
│   ├── Base             graphs as edge and node features, cat, relabelling,
│   │                    Invariant                                       (done)
│   ├── MPNN             relu-mpnn: MPNNs universal for message-passing
│   │                    targets                                          (done)
│   └── WL               colour refinement as a relation; MPNNs and the
│                        targets are constant on its classes             (done)
├── Transformer
│   ├── Layout           reading and writing coordinates of the residual
│   │                    stream                                           (done)
│   ├── Embed            deep nets on each token as blocks, exact         (done)
│   ├── Mark             marking a token: Σⱼ φ (xⱼ, [i = j])                (done)
│   ├── Chain            a marked deep set as a chain of blocks, exact     (done)
│   ├── Bounded          uniformly continuous ⇒ bounded on the box         (done)
│   ├── Target           Equivariant, IsUCᵗ, the marked target             (done)
│   ├── Equivariant      relu-transformer-equivariant (marked deep sets)   (done)
│   ├── Positional       relu-transformer-pos (one-hot positions)          (done)
│   └── Width            feed-forward nets padded to one hidden width      (done)
└── Link                 in agda-mlir, not here: the part that imports the compiler
    ├── ActMLP           shallow σ-networks as NN.MLP with any program activation (done)
    ├── ActDeep          deep σ-networks as NN.Layer stacks, any program activation (done)
    ├── MLP              UAT.Net.Shallow as NN.MLP: relu, the instance of ActMLP (done)
    ├── Deep             UAT.Net.Deep as NN.Layer stacks: relu, the instance of ActDeep (done)
    ├── Activations      logistic, tanh, SiLU, clamp, leaky ReLU, ELU, softplus, exp,
    │                    sin, cos as programs, ≈ UAT.Act.* (done)
    ├── ActRows          the link lemma row by row, for any batch shape (done)
    ├── Set              SetNet, SetNetᵈ as NN.Set models (done)
    ├── Graph            MPNN as NN.Graph models, by wide rounds (done)
    └── Transformer      TNets as NN.Transformer blocks, W_Q = W_K = 0 (done)
```

The dependency rule:
- `UAT.*` imports only the standard library, agda-reals' `Data.Real.*`,
  and `Upstream.*` (lemmas staged for agda-reals, which import only the
  first two and each other; [UPSTREAM.md](UPSTREAM.md)).
- `UAT.Link.*` may import anything, and so is in agda-mlir.
- A lemma that is only about agda-reals' structures goes in
  `Upstream.*` with a ledger row, not in a `UAT` module
  ([docs/STYLE.md](docs/STYLE.md)).
  Phase 1's order, lattice and `∣_∣` lemmas moved there on 2026-12-19.

`make layout` checks the rule, and that `AgdaNN.Everything` imports every
module; `make upstream` checks the ledger of `Upstream.*`.

## 3. Theorems to state

Each target is a `Set`, in the module named. Phase 0 has the first.
The rows about `NN` models are proved in agda-mlir.

| Statement | Module | Phase |
|---|---|---|
| `ReLU-UAT d l u`: shallow ReLU networks are universal for uniformly continuous targets on the box | `UAT.Net.Shallow` | 1 (d = 1) |
| `relu-uat`: `ReLU-UAT 1 l u` holds in every Archimedean field, with width 2 + 2K·(1 + ω n) for u − l ≤ K | `UAT.ReLU.Interval` (done) | 1 |
| Every such network is an `NN.MLP` (batch 1) whose lawful semantics is `⟦_⟧ˢ`; so `NN.MLP` is universal wherever `Shallow` is | `UAT.Link.MLP` (done) | 2 |
| Every `Deep` network is an `NN.Layer` stack (batch 1) whose lawful semantics is `⟦_⟧ᵈ`; `relu-uat-deep`: such stacks with d + 1 hidden layers are universal on boxes; `relu-uat-deep-log`: with ⌈log₂(d+1)⌉ + 1 | `UAT.Link.Deep` (done) | 3 |
| The same for any program activation f with reference semantics σ (`ActMLP.Act`, `ActDeep.Act`), and for the compiler's logistic, tanh, SiLU, clamp, leaky ReLU, ELU, softplus, exp, sin, cos (`<name>-uat-mlp`, `<name>-uat-deep`) | `UAT.Link.{ActMLP, ActDeep, Activations}` (done) | 7 |
| `relu-uat-box`: `DeepReLU-UAT d (suc d) l u`, ReLU networks with d + 1 hidden layers are universal on boxes in every Archimedean field; (N + 1)ᵈ hats, N = K·(1 + ω n) for Σᵢ ∣uᵢ − lᵢ∣ ≤ K. `relu-uat-box-tree`: depth k + 1 whenever d < 2ᵏ; `relu-uat-box-log`: depth ⌈log₂(d+1)⌉ + 1 | `UAT.ReLU.Box` (done) | 3 |
| `bernstein`: on [0, 1]ᵈ, the Bernstein polynomial of degree m + 1 is within 1/[1+ n ] of f, for m computed from ω (n ⊗ 1), a bound M on ∣f∣ and d (error ε + 2M·W²·d/(m + 1), W = 1 + ω) | `UAT.Poly.Bernstein` (done) | 4 |
| `bernstein-box`: on every box Πᵢ [lᵢ, uᵢ], f is within 1/[1+ n ] of `Bernᴮ`, the unit-box Bernstein polynomial of f((l + K·y) ⊓ u) at y = (x − l)/K, K ≥ uᵢ − lᵢ; no lᵢ ≤ uᵢ assumed | `UAT.Poly.Bernstein` (done) | 4 |
| `histogram`: a uniformly continuous symmetric f of N elements of [l, u] is within 1/[1+ n ] of f (decodeᴴ (Σᵢ φᴴ xᵢ)), with φᴴ k y = σ k ((y − l)·S) the soft count of y ≤ l + k/S and decodeᴴ the order statistics read off the counts; latent dimension K + 1 ≈ S·(u − l), S = (1 + ω)(N + 1) | `UAT.PL.Histogram` (done) | 4 |
| `relu-deep-sets`: `DeepSets-UAT 1 N l u` for l ≤ u, deep sets ρ(Σᵢ φ xᵢ) are universal for uniformly continuous symmetric targets on [l, u]ᴺ; φ exact (one hidden layer, 2(K + 1) units), ρ by `relu-uat-box-log` on the box [0, N]ᴷ⁺¹ of soft counts (depth 1 + ⌈log₂(K + 2)⌉) | `UAT.Set` (done) | 4 |
| Every deep-sets network is symmetric (`⟦⟧ˢᵉᵗ-symmetric`) | `UAT.Net.Set` (done) | 4 |
| Deep sets for elements in Aᵈ: f ≈ Σᵥ f(v) Πᵢ Hᵥᵢ(xᵢ) (product hats), rewritten by Ryser's formula as signed sums of products Πᵢ c(xᵢ) of scalar features, each by `relu-deep-sets` | `UAT.PL.Product`, `UAT.Poly.Ryser`, `UAT.SetD` (done) | 4 |
| Deep-sets networks are `NN` models (φ on a batch of N elements, a sum over that axis, ρ), so the theorem holds for them | `UAT.Link.Set` (done) | 4 |
| MPNNs are `NN.Graph` models (φ on the n × n messages, a sum over w, ρ on the nodes; a deep-set readout), so `relu-mpnn` holds for them | `UAT.Link.Graph` (done) | 5 |
| Deep sets with latent dimension N (power sums, Newton's identities) | `UAT.Poly.Symmetric` | later |
| `Shallow-UAT σ d l u` and `DeepUAT σ d D l u`: the ReLU statements with σ in place of relu (`ReLU-UAT d = Shallow-UAT relu d`) | `UAT.Act.Base` (done) | 7 |
| Transfer: if shallow σ-networks approximate relu on every interval (`ApproxReLU σ`) and σ respects ≈, then `deep-transfer`: `DeepReLU-UAT d D ⇒ DeepUAT σ d D` (same depth, widths times the approximant's), `shallow-transfer`: `ReLU-UAT d ⇒ Shallow-UAT σ d`, and `deep-uat-log`; conversely `approxReLU`: `Shallow-UAT σ 1` on every interval gives `ApproxReLU σ` | `UAT.Act.Layer`, `UAT.Act.Transfer` (done) | 7 |
| ReLU-like σ (∣σ x − relu x∣ ≤ C for all x: softplus, SiLU, GELU, ELU, Mish): σ(λx)/λ is within C/λ of relu everywhere (`relu-like-approx`); leaky ReLU gives relu exactly (`leaky-approx`); with Transfer, `relu-like-shallow-1`, `relu-like-deep-log` and the leaky versions | `UAT.Act.ReLULike` (done) | 7 |
| Sigmoidal σ (bounded, within 1/[1+ n ] of 0 below −Yₙ and of 1 above Yₙ; no continuity needed): `sigmoidal-uat`: `Shallow-UAT σ 1 l u` by staircases (Cybenko's and Hornik's activations, Heaviside, hard sigmoid), and `sigmoidal-approx : ApproxReLU σ` | `UAT.Act.Sigmoidal` (done) | 7 |
| Ridge: xᵅ = (1/k!) Σ_{β≤α} (−1)^{∣α−β∣} C(α,β) (β·x)ᵏ for ∣α∣ = k; with Bernstein on boxes, `Shallow-UAT σ 1 ⇒ Shallow-UAT σ d` for every d; so `ReLU-UAT d` for every d | `UAT.Act.Ridge`, `UAT.Act.Shallow` (done) | 7 |
| Leshno et al., constructive: for σ uniformly continuous on intervals, `NonPoly σ ⇔ ∀ d l u → Shallow-UAT σ d l u`, where `NonPoly σ` = for every k, some x₀ and h with Δₕᵏσ(x₀) # 0 (the forward half needs `IsCauchyComplete`) | `UAT.Act.Leshno` (done) | 7 |
| `relu-mpnn`: `MPNN-UAT c n lE uE d l u`, MPNNs are universal for message-passing targets (R rounds of symmetric uniformly continuous updates of (E v w, h w)_{w<n}, a symmetric readout) on n-node graphs with features in boxes, with R rounds | `UAT.Graph.MPNN` (done) | 5 |
| `⟦⟧ᵍ-wl`, `mp-wl`: MPNNs and message-passing targets with R rounds are constant on R-round colour-refinement classes (exact, relational) | `UAT.Graph.WL` (done) | 5 |
| `WL-Converse c n lE uE d l u R`: every F with `WLModulus … R F` (a modulus ω: graphs in the boxes that agree up to 1/[1+ ω m ] after R rounds, with every comparison of features "within δ", have targets within 1/[1+ m ]) is within 1/[1+ m ] of a message-passing target with R rounds, on the boxes, for every m | `UAT.Graph.Converse` (statement; `wl-modulus-mp`: every message-passing target has a modulus; `modulus-wl`: a modulus gives constancy on exact classes; `converse-0`: R = 0) | 8 |
| `converse-net`: `WL-Converse` for R = suc R′, given `Net` δ for every δ = 1/[1+ k ] (reference graphs in the boxes with a layout of their nodes, and every graph in the boxes within δ of one, in a double negation); the target is R′ + 1 rounds of matching distances to the reference nodes and a readout max over the reference graphs of F a − Λ · D_a | `UAT.Graph.ConverseNet` (done; with `UAT.Graph.{Perm, Match, Ref, RefRounds, RefMP}`) | 8 |
| `wl-converse`: `WL-Converse c n lE uE d l u R` for every R, from `IsArchimedean`, lE ≤ uE and l ≤ u; the grid `Net` of every mesh 1/[1+ k ] (reference graphs: base-(K + 1) digits on a grid of the boxes, the layout idx a u = a·n + u with division and remainder proved without `NonZero`) | `UAT.Graph.GridNet` (with `UAT.Graph.{Digits, GridArr}`) | 8 (done) |
| Transformers (mean-pooling attention, Q = K = 0) are universal in the sup norm for uniformly continuous equivariant sequence-to-sequence targets (fixed length n); with positional encodings, for all such targets | `UAT.Transformer.{Equivariant, Positional}` (done: `relu-transformer-equivariant`, `relu-transformer-pos`) | 6 |
| The same for the compiled `NN.Transformer` models | `UAT.Link.Transformer` (done: `transformer-equivariant-nn`, `transformer-pos-nn`) | 6 |

## 4. Phases

Each phase ends with every module type-checked under the binding
limits, and with §0 updated.

**Phase 1: one dimension, ReLU.** *Done 2026-12-19.* The exit was that
`ReLU-UAT 1 l u` is proved. The plan changed in two ways while
writing it:
- *The grid does not divide [l, u].* Its step is h = 1/[1+ ω n ],
  whose inverse is the natural number 1 + ω n, so no division is
  needed. It has N = 1 + K·(1 + ω n) segments (with u − l ≤ K, from the
  Archimedean property), which reach past u. The target is sampled at
  the clamped points tₖ ⊓ u, which stay in the box.
- *Ramps, not hinges.* The interpolant is
  v₀ + Σₖ Dₖ · (relu (x − tₖ) − relu (x − tₖ₊₁)), Dₖ = (vₖ₊₁ − vₖ)·(1 + ω n),
  so the planned `UAT.PL.Hinge` (an Abel summation) was not needed.
  Each ramp is two hidden units, giving width 2N.

The modules:
1. *`UAT.PL.Interval`.* The grid, the ramps (full below the segment of
   x, empty above it, linear on it), `locate` (the segment of x, under
   ¬¬), `interp-seg` (on segment j, the interpolant is
   vⱼ + (vⱼ₊₁ − vⱼ)·ρ with ρ ∈ [0, 1]), and `bound` (a convex
   combination of the errors at the segment's two ends).
2. *`UAT.ReLU.Interval`.* `pick` places two families side by side as
   the hidden units. `Net.net≈interp` shows the network computes the
   interpolant, and `relu-uat` assembles the theorem from the modulus,
   the Archimedean bound and `bound`.

**Phase 2: the link to the compiler (done).** Do this early: it
checks the spin-off boundary, and it makes the theorem about networks
that are run.
- `UAT.Link.MLP`: a `Shallow` network of width h on Aᵈ gives
  parameters for `NN.MLP` (`dense ⊳ relu ▹ dense`, batch 1), and the
  reference semantics of that `mlp`, in a model with
  `Semantics.Lawful.LawfulDeriv`, equals `⟦ N ⟧ˢ d relu`.
- This needs a law relating the program's `max` with 0 to the lattice
  join at ties (§5). Corollary: the phase-1 theorem for `NN.MLP`.

As done:
- *The tie laws.* `LawfulTies` already bounded `max` above at ties
  (`⊔-lub`); it now also asks that `max` is an upper bound (`⊔-ubˡ`,
  `⊔-ubʳ`). Together they make `max` the lattice join, by uniqueness of
  joins (`Semantics.Lawful.⊔≈∨`), so no continuity argument is needed.
- *Points and batches.* `fromPoint d p` is the batch of one row
  (p 0, …, p (d − 1)); `params d N` sets W₁ (i, j) = wⱼᵢ, b₁ = b,
  W₂ (j, 0) = cⱼ, b₂ = c₀. The MLP's semantics unfolds by computation
  to its entries (`matmul-entry`); `∑-Σ` turns the compiler's sums over
  `Fin n` into agda-reals' `Σ[< n ]`.
- *The statement.* `MLP d` is a hidden width with its parameters, and
  `mlp-universal : ReLU-UAT d l u → Universal d (MLP d) ⟦_⟧ᵐ l u …`.
  Phase 3's box theorem for `Shallow`, should it come, transfers the
  same way; deep networks will need `NN.Layer` stacks (`UAT.Link`
  grows with phase 3).

**Phase 3: boxes, deep ReLU.** `UAT.Net.Deep` (layers, composition,
parallel sum), then `UAT.PL.Lattice` and `UAT.ReLU.Box`. The routes
considered:
- (a) *Lattice route.* Continuous piecewise-linear interpolation on a
  triangulated grid (Kuhn/Freudenthal). Then the max–min
  representation of CPWL functions (Arora et al.), giving depth
  ⌈log₂(d+1)⌉ + 1.
- (b) *Polynomial route.* Approximate x² by sawtooth compositions
  (Yarotsky), hence products, then use phase 4's Bernstein polynomials.
  This reuses more of phase 4, but the networks are larger.

Chosen (2026-12-19): the lattice route, through hat functions rather
than a general max–min representation, which needs only the max and
min of networks:
1. *`UAT.Net.Deep` (done).* `Deep m D n`; `fromShallow`; `diag` and
   `∥` (side by side, by `UAT.Family.pick`); `∘ᵃ` and `snoc` (an
   affine map after the output, by `Σ-swap`); `maxᵈ`, `minᵈ`, `padᵈ`
   (one layer deeper; x ⊔ y = x + (y − x) ⊔ 0, x ⊓ y = x − (x − y) ⊔ 0,
   x = x ⊔ 0 − (−x) ⊔ 0). The lemmas about reals alone are staged in
   `Upstream.Field.Lattice` and `Upstream.Series.Base`.
2. *`UAT.PL.Lattice` (done).* The grid t i k = l i + k·h
   (h = 1/[1+ M ], vertices v : ℕ → ℕ, v i ≤ N) and the hat at v,
   written as the length of an interval cut by one grid cell per
   coordinate:
   φᵥ(x) = s · ((h ⊓ minᵢ (t i (vᵢ+1) − xᵢ)) − (0 ⊔ maxᵢ (t i vᵢ − xᵢ))) ⊔ 0
   (s = 1 + M). This is the Freudenthal hat: s times the length of the
   τ ∈ [0, h) for which x + τ·(1, …, 1) lies in the cube at v. Proved:
   0 ≤ φᵥ (`hat-nonneg`); a nonzero hat has x within h of tᵥ
   (`hat-near`); the partition of unity Σᵥ φᵥ(x) = 1 on the box
   (`Σᵛ-hat`); and the error bound (`bound`), a convex combination.
   *Plan change:* the partition of unity needs no sorting of
   coordinates. Sum over vertices one coordinate at a time (`Σᵛ`): the
   first coordinate's cell shrinks the interval, induction adds up the
   rest, and the first coordinate's cells add up by telescoping
   (`Σ-cut-length`, from the lattice identity `cut-⊔0`). The only ¬¬
   split is "the cut is empty or x is near v", once per vertex in
   `bound`.
3. *`UAT.ReLU.Box` (done).* Each term φᵥ·f(pt v) is a `Deep` network
   (`termᵈ`): the max of 0 and the d maps t i vᵢ − xᵢ by a chain of
   `maxᵈ` (`loᵈ`), the min likewise (`hiᵈ`), side by side, then one
   layer for s·f(pt v)·relu (hi − lo). The terms are summed by `Σᵈ`
   over the vertices (`Σᵛᵈ`, following `Σᵛ`). The grid has
   N = K·(1 + ω n) steps per coordinate, with Σᵢ ∣uᵢ − lᵢ∣ ≤ K.
   *Plan changes:* chains instead of balanced trees, since a chain
   follows `PL.Lattice`'s left fold step by step and needs no
   associativity; the price is depth d + 1 instead of
   ⌈log₂(d+1)⌉ + 1. Vertices are summed one coordinate at a time
   (`Σᵛ`), not by mixed radix. New in `UAT.Net.Deep`: `post`,
   `constᵈ`, `coordᵈ`, `padTo`, `zeroᵈ`, `⊕ᵈ`, `Σᵈ`, `castᵈ`, `+ᵗ`
   (a depth addition under which a chain's depth computes), and the
   statement `DeepReLU-UAT`.
4. *`UAT.Link.Deep` (done).* `stackᴸ m ws n` is the `NN.Layer`
   stack `dense ⊳ relu ▹ … ▹ dense` for hidden widths ws; `widths` and
   `paramsᵈ` read a `Deep` network's. `fwd-link` is by induction on
   the network, for a forward pass in any context whose input and
   parameters have the network's values (`Match`); the reference
   semantics of each layer unfolds by computation, so no substitution
   lemma is needed. `deep-universal` transfers `DeepReLU-UAT`, and
   `relu-uat-deep` is the box theorem for `NN.Layer` stacks.
5. *Log depth (done).* `maxTᵈ k P`/`minTᵈ k P` are balanced trees over
   the leaves P 0, …, P (2ᵏ − 1), at depth k. For d < 2ᵏ the leaves are
   the seed and the d grid maps, the index clamped to d so the last one
   repeats (a repeat does not change a max). *Plan change:* a tree is
   not proved equal to the chain by associativity and commutativity.
   Instead both are the least upper (greatest lower) bound of the same
   values (`maxT-ub`, `maxT-lub`; `PL.Lattice.lo-lub`, `hi-glb`), so they
   agree by antisymmetry, and no leaf needs padding. The chain and
   tree networks share one proof, `box-theorem`:
   `relu-uat-box-tree` (depth k + 1 for d < 2ᵏ) and `relu-uat-box-log`
   (k = ⌈log₂(d+1)⌉, with n ≤ 2 ^ ⌈log₂ n⌉ proved by halving);
   `relu-uat-deep-log` for `NN.Layer` stacks.

**Phase 4: polynomials and deep sets.** `UAT.Poly.Bernstein`,
`UAT.PL.Histogram`, `UAT.Net.Set`, `UAT.Set` (steps 1–4 done
2026-12-19); `UAT.Series`, `UAT.PL.Product`, `UAT.Poly.Ryser`,
`UAT.SetD` (step 5 done 2026-12-20); `UAT.Link.Set` (step 6, done 2026-12-20).
- Elements in A first: soft histograms (plan change, step 3). Done.
- Elements in Aᵈ next (step 5): products over the set and Ryser's
  formula (plan change: no decoder exists for d ≥ 2). Done.
- The link to the compiler last (step 6), once NN has the model. Done.

The steps:
1. *`UAT.Poly.Bernstein` (done).* Directly on the unit box [0, 1]ᵈ,
   with no separate 1-D theorem first. *Plan changes:*
   - The basis is defined by de Casteljau's recursion,
     b (n+1) k = (1 − y)·b n k + y·b n (k − 1), so no binomial
     coefficients appear. One lemma (`S-step`) gives every moment:
     Σₖ bₙₖ = 1, Σₖ k·bₙₖ = n·y, Σₖ k²·bₙₖ = (n² − n)·y² + n·y, hence
     the variance Σₖ (k·h − y)²·bₙₖ = h·y·(1 − y) for n·h = 1.
   - The box basis is the product Πᵢ b n vᵢ xᵢ, summed by
     `PL.Lattice`'s `Σᵛ`. Its variance is Σᵢ h·xᵢ(1 − xᵢ) ≤ d·h.
   - The error is bounded without splitting the sum into near and far
     vertices. Every vertex satisfies
     ∣f x − f (v·h)∣ ≤ ε + 2M·W²·Σᵢ(vᵢh − xᵢ)², by a ¬¬ split on whether
     x and v·h are δ-close (W·δ = 1). Summing against the basis gives
     ε + 2M·W²·d·h.
   - `bounded`: a uniformly continuous f on [0, 1]ᵈ is bounded, by a
     chain from 0 to z in 1 + ω 0 steps.
2. *General boxes (done).* For f on Πᵢ [lᵢ, uᵢ], take K ∈ ℕ with
   uᵢ − lᵢ ≤ K and g(y) = f((l + K·y) ⊓ u) on [0, 1]ᵈ. Clamping is
   nonexpansive, so g has the modulus ω n ⊗ (K − 1), and
   Bern g ((x − l)/K) is a polynomial in x (`Bernᴮ`, `bernstein-box`).
   Nothing divides by uᵢ − lᵢ, so degenerate boxes need no case.
   *Plan change:* g lands in the box only if lᵢ ≤ uᵢ, which is not
   assumed. Each x of the box gives it, so the unit-box theorem is split
   (`bernstein′`): the degree is computed from ω alone, and the
   estimate `Est` is an argument of the bound, supplied at x.
3. *`UAT.PL.Histogram` (done).* *Plan change (2026-12-19):* the power-sum
   route (latent dimension N) needs Newton's identities, coefficient
   extraction by finite differences, multisets of grid vertices with a
   symmetry argument, and rewriting high power sums through p₁, …, p_N:
   several times the work. Instead, soft histograms:
   - φ k y = σ k (z y), z y = (y − l)·S, where σ k w = clamp₀¹(k + 1 − w)
     is the soft indicator of w ≤ k. Σᵢ φ k xᵢ is a soft count of the
     xᵢ ≤ t k on the grid t k = l + k/S. Each φ k is exactly a ReLU
     network (two ramps).
   - decode C j = (l + (1/S)·Σₖ σ j (C k)) ⊓ u. For a sorted list s of
     naturals, Σₖ σ j (Cnt k s) = s j (`ostat`): the k with at most j
     entries ≤ k are those below s j.
   - The proof quantises x to grid points m under ¬¬ (`cells`), sorts m
     with stdlib's verified sort on ℕ lists (`Symmetric` is stated with
     stdlib's `_↭_`), and compares histograms: each element moves one
     soft count by at most 1, so the histograms of x and m differ by at
     most N in ℓ¹ and the decoded points by N/S. Error: two moduli at
     1/[1+ n ⊗ 1 ], with S = 1 + ω (n ⊗ 1) ⊗ N.
   - The latent dimension is K + 1 ≈ S·(u − l), growing with precision.
     Latent dimension N (power sums) moves to "Later"; it becomes cheap
     once phase 7 has finite differences and Newton's identities.
4. *`UAT.Net.Set`, `UAT.Set` (done).*
   - `UAT.Net.Set`: `SetNet Dφ` holds the latent dimension K, φ :
     `Deep 1 Dφ K` and ρ : `Deep K Dρ 1`, with
     ⟦ net ⟧ˢᵉᵗ N x = ρ (Σᵢ<N φ (x i)). `⟦⟧ˢᵉᵗ-symmetric`: every such
     network is `Symmetric N` (a sum over a list respects `_↭_`).
     `DeepSets-UAT Dφ N l u` is `Universal` for the symmetric uniformly
     continuous targets.
   - φ is exact: clamp₀¹ w = relu w − relu (w − 1) (`rampᵈ`, from the
     staged `x-[x-y]⊔0` and `[x⊔0-c]⊔0`), and the K + 1 ramps sit
     side by side (`UAT.Net.Deep.stackᵈ`).
   - ρ approximates g = f ∘ decode on the box [0, N]ᴷ⁺¹ of soft counts
     (each count is a sum of N values in [0, 1]). When every count
     moves by δ, each decoded point moves by at most h·(K + 1)·δ ≤
     (K + 1)·δ (σ j and ⊓ u are nonexpansive), so g has the modulus
     ω m ⊗ K. Errors: 1/[1+ n ⊗ 1 ] from `histogram` and from
     `relu-uat-box-log`.
   - *Plan change:* `l ≤ u` is a hypothesis. decode lands in [l, u]ᴺ
     only then, and g needs a modulus on all of its box before any x
     is given (`bernstein-box` avoided this because its estimate is
     used only at x; `relu-uat-box` takes the modulus whole). For
     N ≥ 1 the box is empty otherwise, so nothing is lost classically.
5. *Elements in Aᵈ (done 2026-12-20; how it went is after the plan).*
   *Plan change (2026-12-19): no decoder exists for d ≥ 2.* The plan
   was lexicographic histograms: soft orthant counts, then the j-th
   point in lexicographic order read off their cumulative sums, as in
   step 3. That fails:
   - *Counterexample (d = 2, N = 2).* Let a lie on a column boundary,
     so its mass splits between cells (m₁, 5) and (m₁ + 1, 5). Let b
     lie in cell (m₁, 9), between those two cells in lexicographic
     order. The decoder then returns two points whose second
     coordinate is 7, while the true values are 5 and 9. The error can
     reach u − l.
   - *No route of this kind can work.* The proof of step 3 compares
     decode (hist x) with an ordering of x. So the continuous map
     decode ∘ hist would be within δ of some ordering of every x. On
     the configurations whose points are more than 3δ apart, that
     ordering is then locally constant. But for d ≥ 2, two such
     points can be moved around each other and back to the start,
     with their labels swapped. In topological terms, the ordered
     configuration space is a connected N!-sheeted cover of the
     unordered one, so it has no section. Step 3 works only because A
     is ordered.
   So ρ must use f's symmetry itself, as power sums do. The route,
   with every constant explicit:
   1. *`UAT.PL.Product`: product hats.* Let H_w, for w on a grid in
      [l, u]ᵈ, be `UAT.PL.Lattice`'s hats, a partition of unity that is
      exact as ReLU networks. Over N-tuples v of grid points, the
      products Πᵢ H_vᵢ(xᵢ) are again nonnegative and sum to 1, and a
      nonzero term has every xᵢ within h of vᵢ. So
      T x = Σᵥ f(v)·Πᵢ H_vᵢ(xᵢ) is within ε of f, by the argument of
      `PL.Lattice.bound`, and T is symmetric when f is. The sums over
      N-tuples are nested `Σᵛ`, one element at a time.
   2. *`UAT.Poly.Ryser`: Ryser's formula,*
      Σ_{S ⊆ [N]} (−1)^(N − ∣S∣) Πᵢ (Σ_{j ∈ S} Yᵢⱼ) = Σ_{π bijective} Πᵢ Yᵢ,πᵢ.
      Subsets are {0, 1}-vectors, and products of sums expand to sums
      over functions g : [N] → [N]. Inclusion–exclusion keeps the
      surjective g, which are the bijections (pigeonhole on `Fin`).
      With Yᵢⱼ = H_vⱼ(xᵢ) and f symmetric (reindex the tuple by π):
      T x = (1/N!)·Σᵥ f(v)·Σ_S (−1)^(N − ∣S∣)·Πᵢ c_{v,S}(xᵢ), with
      c_{v,S}(y) = Σ_{j ∈ S} H_vⱼ(y) ∈ [0, N]. It is pure algebra, so
      it is a candidate for agda-reals or the stdlib.
   3. *`UAT.SetD`: the networks.* Πᵢ c(xᵢ) is a symmetric, uniformly
      continuous function of N scalars in [0, N] (modulus from
      ∣Πc − Πc′∣ ≤ N·N^(N−1)·max∣cᵢ − c′ᵢ∣), so `relu-deep-sets`
      approximates it to any ε′. The features are c_{v,S} (exact)
      followed by the scalar features (exact). ρ is the signed sum of
      the scalar readouts, so its error is ε′ times the total
      coefficient mass ≤ M·∣grid∣ᴺ·2ᴺ/N!, which is fixed before ε′ is
      chosen. This needs a composition of `Deep` networks and a
      block-diagonal sum of many readouts (`diag`, iterated).
   - *Latent dimension.* It is exponential, about ∣grid∣ᴺ·2ᴺ scalar
     blocks: this is an existence proof. Power sums (`UAT.Poly.Symmetric`,
     "Later") would give a polynomial latent dimension, but they need
     the generation theorem for multisymmetric functions.
   - *Risks.* Sums over N-tuples of grid points, and reindexing them by
     a permutation (`Σ-swap`, applied along a list permutation). The
     index bookkeeping of (v, S) blocks in φ and ρ.

   *As built (2026-12-20).* Plan changes, all simplifications:
   - *No reindexing of sums by a permutation.* The interpolation bound
     is proved for W g V x = Πᵢ hat (V (g i)) (xᵢ) for every permutation
     g at once (`PL.Product.bound-W`): the factors grouped by the value
     of g (staged `Π-fiber`) are one hat each, so Σ_V W g V x = 1, and
     f (pt ∘ V) ≈ f (pt ∘ V ∘ g) by symmetry is used only at the vertices
     near x. Then Ryser's right-hand side Σ_g ε g · X g is a sum of
     interpolants, each within ε of f x.
   - *1/N! is c⁻¹, c = Σ_g ε g.* Counting permutations is not needed:
     c ≥ ε id = 1 (`Σᶠ-single≤`), so c is invertible, and R = c⁻¹·Σ_g ε g·X g
     is a weighted mean of the X g.
   - *Symmetry is stated with permutations of [N]* (`Symmetricᵀ`, via
     `IsPerm`: an inverse on [N]) rather than with lists; deep-sets
     networks satisfy it by `Σ-perm`. The ¬¬-free pigeonhole step
     (`Ryser.perm`: a surjection of [N] has an injective section, which
     is onto by stdlib's `pigeonhole` on `Fin`) gives the inverse.
   - *Sums over families* (`UAT.Series`): one `IsSum` record (congruent
     on a domain, linear, monotone, ∣Σ∣ ≤ Σ∣∣) and one recursion `Σᶠ`
     give subsets {0, 1}ᴺ, maps [N] → [N], vertices and N-tuples of
     vertices, with `Σ-Π` (sum of products = product of sums) and
     `Σᶠ-swap`. Networks mirror them (`Net.Set.Σᶠᵇ`).
   - *One product network.* Every (V, s) block shares net′, the deep
     set for Πᵢ zᵢ on [0, N]ᴺ (`prod-uc` from the staged `Π-lip`;
     `prod-symmetric`). Its features are c_{V,s} ▷ φ′ (`Net.Deep._▷_`,
     composition, with φ′'s first layer absorbing c's output layer), so
     every block has the same φ depth and ρ depth, and the blocks add
     up by `⊕ᵇ` (φ side by side, readouts added).
   - *No hypothesis l ≤ u.* Each element x i of the tuple puts the
     clamped vertices in the box (`Lattice.Hats.pt∈`), and the grid
     choice is shared with the box theorem (`ReLU.Box.reach`).
   - *Size.* `UAT.SetD` checks in 8.4 s, the slowest UAT module. 15
     new staged lemmas (44 in all): finite products `Π[<_]_` with their
     algebra, `Π-fiber`, `Π-∣∣≤`, `Π-lip`, and `δ-refl`, `δ-≢`,
     `Σ-single≤` (`Upstream.Series.Base`). Ryser's formula is pure
     algebra over a commutative ring, a proposal rather than staged.
6. *`UAT.Link.Set` (done 2026-12-20, with `NN.Set`; agda-mlir's PLAN.md §4,
   "Set, graph and attention models", steps 1–3).* NN's deep-sets
   model is the φ stack on a batch of N elements, a sum over the batch
   axis, then the ρ stack. φ runs on N rows, so the link needs phase 3's
   `fwd-link` row by row, over stacks of dense layers on any batch shape
   (`NN.Stack`). Then every `SetNet` and `SetNetᵈ` is an `NN.Set` model
   with the same semantics, and `relu-deep-sets` and `relu-deep-setsᵈ`
   hold for it.
   As built: `UAT.Link.ActRows` (`module Rows`, the link lemma row by
   row, generic in the dense family; `UAT.Link.ActDeep` is its
   instance at one row, all old names kept) and `UAT.Link.Set`:
   `setnet-link : ⟦ model (netˡ N net) ⟧ (fromTuple N d X , paramsˢ N net) (zero , zero) ≈ ⟦ net ⟧ˢᵉᵗᵈ N X`,
   `relu-deep-setsᵈ-nn : ∀ d N l u → DeepSetsᵈ-NN d (suc ⌈log₂ (suc d)⌉ + 1) N l u` and
   `relu-deep-sets-nn : ∀ N l u → l ≤ u → DeepSets-NN 1 N l u`, the
   models being `SetModel N d Dφ` (latent width, ρ's hidden widths and
   all parameters) with `⟦_⟧ᴹ`.

**Phase 5: graphs.** *Done 2026-12-20.* By deep sets at each node and
at the readout; it needed phase 4, step 5, since after one round node
states are vectors and the messages are multisets in Aᶜ⁺ᵈ. The plan
changed when the statement was settled:
- *Targets are message-passing targets, not "constant on 1-WL
  classes".* The planned statement needed colours of real features
  (refinement on quantised features, with a class of targets that
  must not depend on the grid). Instead a target is given by its
  rounds: G_r symmetric and uniformly continuous on the messages, and
  a readout; that is refinement with continuous, not necessarily
  injective, hashes. Refinement itself is a relation with exact
  equality of features, so no grid enters anywhere. The relation to
  "constant on refinement classes" is the expressivity bound (proved)
  and its converse (phase 8).
- *Edge features, not a Boolean adjacency.* A graph is E v w ∈ Aᶜ for
  all pairs; the adjacency with a self bit is the case c = 2, and a
  sum over all w of φ (E v w, h w) is then a neighbour sum, a global
  sum and a self term (an adjacency matmul). Every node aggregates
  over n elements, so neighbourhoods of different sizes need no
  padding, and the deep-sets theorem for fixed N applies.
- *Rounds are wide deep sets with clamping.* Each output coordinate of
  a round is its own deep set (`relu-deep-setsᵈ` is scalar), and its
  output is clamped into the next state box (two ReLU layers), so the
  next round's deep sets are evaluated where they are accurate. The
  proof (`robust`) carries input errors through the rounds: half of
  each round's budget to the deep sets, half to G's modulus.

As built:
1. *`UAT.Graph.Base`.* Edges, `cat` (an edge feature next to a node
   state, with `cat-ind` for pointwise facts), boxes of edges,
   relabelling, `Invariant`, and `IsUniformlyContinuousᵀᵛ` (maps to Aᵏ
   with one modulus).
2. *`UAT.Net.Graph`.* `MPNN c d`, `step`, `⟦_⟧ᵍ`, congruence,
   `⟦⟧ᵍ-invariant`, `clampˢ`.
3. *`UAT.Graph.MPNN`.* `MP`, `⟦_⟧ᵐᵖ`, `MPNN-UAT`, `relu-mpnn`.
4. *`UAT.Graph.WL`.* `WL`, `WLᴳ`, `WL-step` (a network round turns
   agreement after r + 1 rounds into agreement of the new states after
   r), `⟦⟧ᵍ-wl`, `mp-wl` (by density: `relu-mpnn` gives MPNNs with the
   same number of rounds; `Within-all⇒≈`).

Staged: `∣x-clamp∣≤`, `∣-∣-tri`, `Within-all⇒≈` (47 in all). Slowest
new module `UAT.Graph.MPNN`, 2.2 s.

5. *`UAT.Link.Graph` (done 2026-12-20, with `NN.Graph`; agda-mlir's PLAN.md §4,
   "Set, graph and attention models", steps 4–5).* NN's round takes
   edge features E over n × n and states over n. φ runs on the batch
   of n × n messages; its first layer is split as W_E·E + W_h·h, so it
   needs no concatenation. A sum over w follows, then ρ with k outputs
   on the n nodes. A round of `MPNN` has a deep set per output
   coordinate, each with its own K and Dρ. A new wide network in
   `UAT.Net.Graph` makes them one: φ₀ ∥ … ∥ φₖ₋₁, and the ρⱼ padded to
   one depth (`padᵈ`) and put side by side (`diag`). Then every `MPNN`
   is an `NN.Graph` model with the same semantics, and `relu-mpnn`
   holds for it.
   As built: `UAT.Net.Graph` has `WideNet m k Dφ`, `widen`/`toWideNet`
   (with `⟦toWideNet⟧`: coordinate j < k is the j-th deep set),
   `MPNNʷ`, `toWide` and `⟦toWide⟧ : ⟦ toWide g ⟧ʷᵍ n E h ≈ ⟦ g ⟧ᵍ n E h`.
   `UAT.Link.Graph`: `graph-link` (round by round, `split-link` for the
   split first layer, the sum over w by `NN.Aggregate`),
   `⟦⟧ᴳ-link : ⟦ n ⟧ᴳ g E h ≈ ⟦ g ⟧ʷᵍ n E h`, and
   `relu-mpnn-nn : ∀ c n lE uE d l u → MPNN-NN c n lE uE d l u` with
   the round count preserved.

**Phase 6: transformers (planned 2026-12-20; done 2026-12-20, see "As built" below).** NN has attention now
(`NN.Attention`, `NN.Transformer`; entry laws `NN.Attention.Entry.attn-entry`,
`A-sum`; block equivariance `NN.Transformer.Equivariance.block-rowEq₂`).

*Route (decided 2026-12-20): not Yun et al.'s.* Their theorem is density in
Lᵖ: the quantisation is a step function, which no continuous network
approximates uniformly near the steps. We have no integrals, and every
other theorem here is uniform. So phase 6 proves the **uniform** theorem by
a different, simpler route, and attention is used as **mean pooling**: with
W_Q = W_K = 0 every score is 0, the softmax weights of a row are all equal,
and `A-sum` makes them 1/n *exactly* (no limit, no ties, no exp(0) = 1
law needed). A transformer then contains every equivariant deep set:
- *Equivariant targets.* f : (Aᵈ⁰)ⁿ → (Aᵈ¹)ⁿ, uniformly continuous on the
  box, with f (X ∘ π) ≈ f X ∘ π. Mark token i: F (Z) = Σⱼ mⱼ · fⱼ (X) on
  zⱼ = (xⱼ, mⱼ) ∈ Aᵈ⁰ × [0, 1] is symmetric in the zⱼ, uniformly continuous
  on the box, and f_i X = F ((xⱼ, [j = i]))ⱼ. Per output coordinate,
  `relu-deep-setsᵈ` (d = d₀ + 1) gives F ≈ ρ (Σⱼ φ zⱼ), so
  f_i X ≈ ρ (Σⱼ φ (xⱼ, 0) + φ (x_i, 1) − φ (x_i, 0)).
- *A transformer computes that exactly.* Each token-wise ReLU layer is one
  block with V = O = 0 (attention adds 0) and a feed-forward network that
  writes relu (W x + b) into fresh coordinates of the residual stream; the
  last affine map folds into the last W₂, b₂. One block with Q = K = 0, V
  reading the φ (x, 0) coordinates and O writing into fresh ones adds
  (1/n) Σⱼ φ (xⱼ, 0) to every token; ρ absorbs the factor n. The model
  dimension, heads, width and depth are chosen large enough for every
  block (unused parameters 0).
- *Positional encodings are a corollary.* For any uniformly continuous
  F : (Aᵈ⁰)ⁿ → (Aᵈ¹)ⁿ, pad each token with n coordinates and let the
  positional encoding put eᵢ there. On tokens zⱼ = (xⱼ, pⱼ) the target
  f̃_i Z = Σₖ (p_i)ₖ · Fₖ (Σⱼ pⱼ ⊗ xⱼ) is equivariant and uniformly
  continuous on the box (p ∈ [0, 1]ⁿ), and on one-hot p it is F_i X. So the
  equivariant theorem at d₀ + n gives the positional one.

What this shows and does not: transformers are universal in the sup norm
on boxes, for equivariant targets without positional encodings and for all
targets with them; the construction uses attention only as an average
(Kajitsuka and Sato's and Yun et al.'s constructions use it for contextual
mappings, with far smaller width). Widths are existence-proof sized, as in
`UAT.SetD`. Masked attention and layer norm are not used.

Steps, in order:
1. *`UAT.Net.Transformer`* (pure; no NN imports). The mathematical model:
   tokens in Aᴰ, a block is a residual mean-pooling attention (matrices V,
   O; output (1/n) Σⱼ O V xⱼ added to every token) then a residual one-
   hidden-layer ReLU network on each token; `TNet D n` a list of blocks,
   `⟦_⟧ᵗ`, pad and projection of coordinates. Lemmas: a block with V = O = 0
   is the token-wise residual ReLU layer; a block with zero feed-forward is
   the mean; the semantics is equivariant (`⟦⟧ᵗ-equivariant`, by
   `UAT.Series.Σ-perm`).
2. *Deep nets and deep sets as TNets* (`UAT.Transformer.Embed`). Every
   `Deep m D k` net on each token, written into fresh coordinates, is a
   TNet of D blocks (`deep-tnet`, exact: ≈ on the coordinates, the input
   kept); every `SetNetᵈ` (and the marked form above, one per output
   coordinate) is a TNet (`setnet-tnet`, exact). Reuse `UAT.Net.Set`'s
   block combinators and `UAT.Link.Graph`'s widening idea where they fit.
3. *`UAT.Transformer.Equivariant`.* The statements `Equivariant n f` and
   `Transformer-UAT d₀ d₁ n l u` (for every ε, a TNet with
   ∣proj (⟦ net ⟧ᵗ (pad X)) i c − f X i c∣ ≤ ε on the box) and the theorem
   `relu-transformer-equivariant` by the marking argument and
   `relu-deep-setsᵈ`. Uniform continuity and boundedness of F from f's.
4. *`UAT.Transformer.Positional`.* `PosTransformer-UAT` (a TNet after a
   positional encoding P : n × D, added) and `relu-transformer-pos` from
   step 3 by the one-hot argument above.
5. *`UAT.Link.Transformer`.* `NN.Transformer.blocks` and `transformer` with
   W_Q = W_K = 0 compute `⟦_⟧ᵗ`: the softmax weights of a constant score
   row are equal (congruence), so 1/n by `A-sum`; then `mix-entry`,
   `out-entry` and `UAT.Link.ActRows` for the feed-forward part. Gives
   `transformer-equivariant-nn` and `transformer-pos-nn` for the compiled
   models (with fixed padding and projection, as `padᵈ` in UAT.Link.Graph).
6. Docs: §0, §2, §3, the README rows; agda-mlir's PLAN.md work log (done 2026-12-21).

*As built (2026-12-20).* Modules: `UAT.Net.Transformer` (`Block`, `TNet`,
`⟦_⟧ᵗ`, `Mean`, `padᵗ`/`projᵗ`, `⟦⟧ᵗ-equivariant`), `UAT.Transformer.{Layout,
Embed, Mark, Chain, Bounded, Target, Equivariant, Positional, Width}`,
`UAT.Link.Transformer`. Main statements:
- `relu-transformer-equivariant : IsArchimedean → ∀ n d₀ d₁ l u f →
  Equivariant n d₁ f → IsUCᵗ n d₀ d₁ l u f → ∀ m → Σ D, Σ net : TNet D,
  ∀ μ → Mean n μ → ∀ X ∈ box, ∀ i<n, c<d₁ → ∣ projᵗ d₀ (⟦ net ⟧ᵗ μ n (padᵗ d₀ X)) i c − f X i c ∣ ≤ 1/[1+ m ]`
  (the network works for every μ with n·μ ≈ 1, so for the exact mean).
- `relu-transformer-pos : IsArchimedean → ∀ n d₀ d₁ l u F → (∀ e<d₀, l e ≤ u e) →
  IsUCᵗ n d₀ d₁ l u F → ∀ m → …` on `padᵗ (d₀ + n) (posEnc d₀ X)`.
- `transformer-equivariant-nn`, `transformer-pos-nn`: the same for the compiled
  models, with the existential `(D, L, w, θ)` (model dimension, blocks, hidden
  width, parameters), readout at `toℕ e ≡ d₀ + c` (resp. `(d₀ + n) + c`).
Deviations from the plan:
- *Per-coordinate chains.* Each output coordinate gets its own chain of
  fresh coordinates (frontier layout, `UAT.Transformer.Layout`/`Chain`); the
  final model dimension is the frontier.
- *Per-coordinate moduli.* `IsUCᵗ` carries a modulus `ω c m` per output
  coordinate c < d₁, and `Equivariant` is only required for c < d₁.
- *Boundedness.* The marking argument needs F bounded on the box; this is
  derived from uniform continuity and Archimedes by a Bernstein-style chain
  (`UAT.Transformer.Bounded`), so there is no extra hypothesis.
- *Positional clamp.* The positional target is evaluated at
  `clampT l u (mixT …)`, which needs the well-formed box hypothesis `wf`.
- *Link.* H = 1 and key width k = suc D (so the softmax normaliser is
  apart from 0); all scores are 0, so every weight is `μ₀ n k = e₀ ÷ T₀`, and
  `Mean-μ₀` needs n > 0. Hidden widths of the blocks are padded to a common
  w (`UAT.Transformer.Width`, `padNet-≈`).

**Phase 7: general activations (planned 2026-12-19; steps 1–10 done 2026-12-20).** The goal is the
full one-hidden-layer theorem of Leshno, Lin, Pinkus and Schocken
(§7.1): a continuous σ gives universal networks if and only if σ is
not a polynomial. The classical proof is not constructive in three
places, and each has a replacement:
- *"Not a polynomial"* is negative. State it positively, as
  `NonPoly σ`: for every k there are x₀ and h with Δₕᵏσ(x₀) # 0 (the
  k-th forward difference, apart from 0). For continuous σ this is
  classically equivalent (a continuous σ whose k-th differences all
  vanish is a polynomial of degree < k).
- *Baire's theorem* finds one b at which every derivative of a smooth
  non-polynomial σ is nonzero. The proof only needs, for each k
  separately, some bₖ with σ⁽ᵏ⁾(bₖ) # 0, which `NonPoly` gives
  directly.
- *Mollifying* a continuous σ by convolution needs an integral.
  Convolve with B-splines instead, by Riemann sums: each Riemann sum
  is itself a shallow σ-network, and the uniform convergence comes
  from σ's modulus. The derivatives of σ * Bₘ are finite differences of
  σ against lower-order splines, so no derivative of σ is needed.

The statements generalise phase 0's: `Shallow-UAT σ d l u` (so
`ReLU-UAT d = Shallow-UAT relu d`) and `DeepUAT σ d D l u`, with `Deep`'s
semantics parametrised by σ (`⟦_⟧ᵈ` stays the relu instance, so phase
3's proofs are untouched). The steps, in order; 1–4 need nothing from
phase 4, 5–8 need Bernstein on boxes:
1. *`UAT.Act.Base`.* The statements, the hypotheses, and forward
   differences Δₕᵏ with their algebra (linearity, Δ of a translate and
   a dilate, Δₕᵏ of a polynomial of degree < k is 0, Σ ∣coefficients∣ =
   2ᵏ). Generalise `⟦_⟧ᵈ` to `⟦_⟧ᵈ⟨ σ ⟩`.
2. *`UAT.Act.Transfer`.* Suppose shallow σ-networks approximate relu
   on every [−R, R] (`ApproxReLU σ`). In a ReLU network, replace each
   unit relu (a x) by the approximant at a x: its hidden layer is
   affine in x and its output layer merges into the next affine map,
   so the depth is unchanged. The error propagates layer by layer:
   each layer is Lipschitz with the largest ℓ¹ norm of its weight
   rows, and the pre-activations stay within a bound R computed from
   the box and the weights (plus 1, for the errors). This gives
   `DeepUAT σ d (suc ⌈log₂ (suc d)⌉)` from `relu-uat-box-log`, and `Shallow-UAT σ 1`
   from `relu-uat`.
3. *`UAT.Act.ReLULike`.* If ∣σ x − relu x∣ ≤ C for every x, then
   σ(λx)/λ is within C/λ of relu on all of A: one unit, no range bound.
   This covers softplus (C = log 2), SiLU, GELU, ELU and Mish. Leaky
   ReLU with slope α ≠ 1 gives relu exactly: relu x = (σ x − α x)/(1 − α),
   with x = (σ x − σ (−x))/(1 + α).
4. *`UAT.Act.Sigmoidal`.* For bounded σ that is within 1/[1+ n ] of 0
   below −Yₙ and of 1 above Yₙ (a modulus, as everywhere here), the
   staircase f(t₀) + Σₖ (f(tₖ₊₁) − f(tₖ)) σ(λ(x − tₖ − h/2)) is within ε
   of f on [l, u]: on segment j the terms below j are near 1, those
   above near 0, and term j is at most B·ε. Locating x on the grid is
   the ¬¬ split of phase 1. This needs no continuity of σ, so it
   covers the logistic function, tanh (an affine image of it),
   Heaviside and the hard sigmoid. Gives `Shallow-UAT σ 1`, hence
   `ApproxReLU σ` and step 2.

As built, steps 1–4 (*done 2026-12-20*):
1. *`UAT.Act.Base`.* `Shallow-UAT`, `DeepUAT`, `⟦_⟧ᵈ⟨_⟩` (`⟦⟧ᵈ⟨relu⟩ :
   ⟦ N ⟧ᵈ⟨ relu ⟩ x ≡ ⟦ N ⟧ᵈ x`; `DeepReLU⇒DeepUAT`, `DeepUAT⇒DeepReLU`),
   `toShallow` and `Shallow-UAT⇔DeepUAT σ d 1` (so the shallow transfer
   is a corollary of the deep one), `ApproxReLU σ` (R : ℕ), `NonPoly σ`,
   and Δ, Δ[ k ] with congruence, linearity, `Δ[]-translate`,
   `Δ[]-dilate` and `Δ[]-const`. Translation and dilation need the
   function to respect ≈ (`Cong f`), since Δ compares f at x + h and x.
   Changed from the plan: "Δₕᵏ of a polynomial of degree < k is 0" and
   "Σ ∣coefficients∣ = 2ᵏ" are not here. They need the binomial
   expansion of Δ[ k ], and only step 8 uses them, so they go there.
2. *`UAT.Act.Layer` and `UAT.Act.Transfer`.* Proved for deep networks
   (the shallow case is `fromShallow`/`toShallow`). `Layer.tr P N`
   turns a relu network into a σ-network of the same depth, exactly
   equal to N with relu replaced by `ap`, the approximant as a function
   (`tr-sem`); the blocks of units are built by recursion with `stack`
   and `diagAff`, so there is no division or remainder on indices.
   `Transfer.err` bounds the replacement error layer by layer:
   `ρ A` (the sum of all ∣weights∣, at least each row's ℓ¹ norm) is the
   Lipschitz constant of a layer and `pre N S` (a sum over layers of
   ρ A · S + β A, with S + 1 for the next layer) the range R the
   approximant must cover; `Lip N` and `Cst N` give the error
   `Lip N · δ + Cst N · ε`, which is `Cst N · ε` at δ = 0. R and a bound
   on `Cst N` are natural numbers (Archimedean), chosen after N and
   before the approximant. Changed from the plan: the hypothesis `Cong σ`
   (σ respects ≈) is needed here and nowhere else; the shallow transfer
   is a corollary, not a separate proof; `approxReLU` (the converse,
   `Shallow-UAT σ 1` on every interval ⇒ `ApproxReLU σ`) is here too.
3. *`UAT.Act.ReLULike`.* `relu-like-approx` and `leaky-approx` give
   `ApproxReLU σ`; universality is then `Transfer`'s. For ReLU-like σ
   one unit σ(Λ t)/Λ suffices for every t, with Λ = 1 + (n ⊗ K) for a
   natural K ≥ C, so no range R is used (and no `Cong σ`). Leaky ReLU
   `σ x ≈ α x + (1 − α) relu x` with (1 − α²) # 0 has relu t = κ (σ t +
   α σ (−t)), κ = (1 − α²)⁻¹: two units, no error. Corollaries:
   `relu-like-shallow-1` (every interval, one layer, from phase 1),
   `relu-like-deep-log` (every d), and the leaky versions.
4. *`UAT.Act.Sigmoidal`.* The record `Sigmoidal σ` (bound B, modulus
   Y). The staircase uses units σ(Λ(2(x − tₖ) − h)), not
   σ(λ(x − tₖ − h/2)), so no halving is needed; the neighbouring-value
   bound is for every k (all grid points are clamped into the box), and
   the error is (B + 2) ε_f with ε_σ = 1/[1+ N ] (N = the number of
   grid cells). `sigmoidal-uat` does not go through Transfer;
   `sigmoidal-approx` gives `ApproxReLU σ`, and Transfer then gives the
   deep and shallow theorems for σ. No instance (logistic, tanh) is
   proved here: see step 9.

Staged: `*1/[1+]-⊗≤`, `[-x]⊔0`, `[c*x]⊔0`, `Σ-const`, `Σ-bound-const`
(52 in all). Slowest new module `UAT.Act.Sigmoidal`, 3.1 s.

As built, step 5 and the converse of step 8 (*done 2026-12-20*); the plan
text of items 5 and 8 below stays as the statement of intent:
5. *`UAT.Act.Ridge`* (with `Diff`, `Sum`, `RidgeSum`, `Shallow`). Changed
   from the plan: no monomial expansion at all. `RS d f` (`RidgeSum`) is
   an inductive predicate, "f is pointwise a finite sum of ridge powers
   c·(w·x + β)ᵏ", closed under sums, scalars and products. The product of
   two ridge powers is a sum of ridge powers by polarization,
   n!·sᵖ·tᵠ = Σ_b Σ_c Sg p b · Sg q c · (b·s + c·t)ⁿ (n = p + q), whose
   proof is Δ[ p ] s (Δ[ q ] t xⁿ) at 0 = n!·sᵖ·tᵠ (`Diff.polar-Δ`) and the
   expansion Δ[ k ] h f x = Σⱼ Sg k j · f (x + j h) (`Diff.Δ[]-expand`),
   with Sg k j = (−1)^(k−j) C(k, j) by Pascal's rule, so no binomial
   theorem is used. The univariate theory has no coefficient lists: `Lt r f`
   (degree < r, Horner form: zero, c + x·g, sums, scalars); Δ lowers the
   degree; Δ[ k ] kills degree < k and takes xᵏ to k!·hᵏ; Δ h xⁿ⁺¹ =
   (n+1)·h·xⁿ + (degree < n). Bernstein polynomials are ridge sums by
   induction on de Casteljau's recursion (`RS-b`, `RS-Bᵈ`, `RS-Σᵛ`,
   `RS-Bernᴮ`). `Ridge.approx-ridge` approximates c·(w·x + β)ᵏ: R is a
   natural bound for the form on the box (`Bd`, `lin-bound`), the target
   c·tᵏ on [−R, R] has modulus n ⊗ Λ (`Diff.pow-lip`: ∣sᵏ − tᵏ∣ ≤ k·Rᵏ·∣s − t∣
   for R ≥ 1), and `Sum.precomp` composes the one-dimensional network
   with the form; `Sum.⊕` adds networks (`pick` of units). `ridge-uat`
   splits 1/[1+ n ] as the Bernstein error at n ⊗ 1 and the network error
   at n ⊗ 1; no l ≤ u is needed. It needs `Cong σ` (the composed unit
   applies σ to an argument only ≈ to the original). `UAT.Act.Shallow`:
   `relu-uat-all`, `shallow-uat`, and the instances.
8⇐. *`UAT.Act.Leshno.leshno-⇐`.* As planned, with k-th differences at
   step 1/k: the network within 1/[1+ n ] of xᵏ on [0, 1] has k-th
   difference at least ½ k!/kᵏ at 0 (the bound 2ᵏ/[1+ n ] is
   `Diff.Δ[]-bound`, from Σⱼ ∣Sg k j∣ ≤ 2ᵏ, `Diff.Sg-abs`), a positive sum
   over the units (`net-diff`), so one unit gives a positive term and
   T # 0 (`0<Σ⇒0<`, `0<*⇒#0ʳ`). The hypothesis is only `Shallow-UAT σ 1 0ᵖ 1ᵖ`.
   NonPoly 0 comes from k = 1 and cotransitivity of #. The polynomial of
   fixed depth D (no universality for polynomial σ at any depth) is not
   done.

Staged: `0<+⇒0<⊎0<`, `0<*0<` (`Upstream.Field.Properties`), `0<Σ⇒0<`
(`Upstream.Series.Base`): 55 in all. `make profile`: 119.7 s from scratch,
peak 2.5 GB; slowest new modules `UAT.Act.Diff` 2.9 s, `UAT.Act.Leshno` 1.5 s.

Plan correction for step 6. The induction sketched there (the k-th
difference Δ_ηᵏ g(y) is within k·ηᵏ·ω(kη) of ηᵏ g⁽ᵏ⁾(y) "from the
first-order bound") does not go through: writing Δ_η g = η g′ + r, the
remainder r is only o(η), and Δ_ηᵏ⁻¹ r is not o(ηᵏ) without more
smoothness. The proof that works uses the mean-value inequality: with
g_k = Δ_ηᵏ⁻¹ f − ηᵏ⁻¹ f⁽ᵏ⁻¹⁾, the induction hypothesis for f′ bounds g_k′
by ε·ηᵏ⁻¹, so ∣g_k(y + η) − g_k(y)∣ ≤ ε·ηᵏ; add ηᵏ⁻¹ times the
first-order estimate for f⁽ᵏ⁻¹⁾. That needs (a) the mean-value inequality
(∣g′∣ ≤ M on [x, y] ⇒ ∣g(y) − g(x)∣ ≤ M∣y − x∣, by subdividing; agda-reals
has only the local `derivative⇒lip`), (b) derivatives of a difference
(shift, sum, scalar: `Derivative.Rules`), (c) uniform continuity of
f⁽ᵏ⁾ as an assumption on the chain. Step 6 should be stated for a chain
f₀, …, f_k with IsDerivative at each link and f_k uniformly continuous.

As built, step 6 (*done 2026-12-20*):
6. *`UAT.Act.Smooth`* (with `UAT.Act.DiffEst`, `Upstream.Derivative.MeanValue`,
   and the step 5 refactor of `UAT.Act.Ridge`).
   - *Refactor.* `Ridge.ApproxPow σ = ∀ k R n → Σ[ N ] ∀ t, ∣t∣ ≤ fromℕ R →
     ∣ pow t k − ⟦ N ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ]` is all that
     `approx-ridge` needs (it uses `scaleˢ c N`, new, for the constant c, and
     `Sum.precomp`); `pow-uat : ApproxPow σ → ∀ d l u → Shallow-UAT σ d l u`.
     `approx-pow` derives `ApproxPow σ` from `Shallow-UAT σ 1` on every
     interval (`pow-lip`), and `ridge-uat` keeps its type, as
     `pow-uat ∘ approx-pow`.
   - *Mean-value inequality* (`Upstream.Derivative.MeanValue`, staged for
     `Derivative.Theorems`): `mvi-ε`, `mvi`, `mvi-abs`. For `IsDerivative l u g g′`
     and `∣ g′ x ∣ ≤ M` on [l, u]: `∣ g y − g x ∣ ≤ (M + 1/[1+ n ]) (y − x)` for
     x ≤ y, then `≤ M (y − x)` (the ε is dropped by Archimedes, `small-modulus`
     with `*1/[1+]-⊗≤`), then `≤ M ∣ y − x ∣` for any x, y (a ¬¬ split on the
     order). The proof is the grid induction of `Derivative.Increasing`.
   - *Differences* (`UAT.Act.DiffEst`). `Δ-derivative`, `Δ[]-derivative`: if
     `IsDerivative l u h h′` and `∣ η ∣ ≤ ρ`, then Δ[ j ] η h has derivative
     Δ[ j ] η h′ on [p, q] when l + jρ ≤ p and q + jρ ≤ u (the modulus of Δ η is
     n ↦ ω (n ⊗ 1): two remainders, each at half). `Chain l u k f` (f 0, …,
     f k, each the derivative of the one before) and
     `est : Chain l u k f → ∀ n → Σ[ m ] ∀ ρ η y, 0 ≤ ρ ≤ 1/[1+ m ] → ∣ η ∣ ≤ ρ →
     l + kρ ≤ y → y + kρ ≤ u → ∣ Δ[ k ] η (f 0) y − ηᵏ · f k y ∣ ≤ 1/[1+ n ] · ρᵏ`,
     by induction on k with the chain shifted. Two simplifications on the plan's
     correction: (i) no uniform continuity of f_k is needed, since the
     first-order term is estimated by the derivative estimate of f_{k−1}
     itself, whose derivative is f_k; (ii) the step η is of either sign, and
     the bound is stated for a ball of radius ρ ≥ ∣ η ∣ (the window
     [y − ρ, y + ρ] contains y and y + η), which avoids a case split on the
     sign of η and so negative weights.
   - *Monomials and the theorem* (`Smooth`): `SmoothNonPoly σ`, `mono-approx`,
     `smooth-approx-pow : SmoothNonPoly σ → ApproxPow σ`, `smooth-uat`. The
     network is q · Σⱼ Sg k j · σ(jδt + b) with q = Λ κ⁻¹, Λ = (1 + J)ᵏ,
     δ = 1/[1+ J ], κ = f k b: no division by δᵏ (Λ δᵏ = 1, `pow-inv`) and
     only κ⁻¹, bounded by `inv-bound` from 1/[1+ K ] ≤ ∣ κ ∣ (`small-ℕ` and the
     staged `#0⇒0<∣x∣`). k = 0 is the output bias. The parameters are chosen
     backwards: Q ≥ (1+K)·Rᵏ, ε = 1/[1+ n ⊗ Q ], then m from `est`, then
     J = (r + m) ⊗ (k·R) so that the ball k δ R lies in the interval and below
     1/[1+ m ]. `smooth-nonpoly-∞` is the case "derivatives of all orders on
     every interval, none vanishing at one b". No concrete σ is an instance
     here: see step 9.
   Staged: `mvi-ε`, `mvi`, `mvi-abs` (`Upstream.Derivative.MeanValue`) and
   `#0⇒0<∣x∣` (`Upstream.Field.Abs`): 59 in all. `make profile`: 133 s from
   scratch, peak 2.6 GB; slowest new modules `UAT.Act.DiffEst` 2.3 s,
   `UAT.Act.Smooth` 2.1 s, `Upstream.Derivative.MeanValue` 1.8 s (slowest
   overall still `UAT.SetD`, 8.8 s).

As built, steps 7 and 8 (*done 2026-12-20*): the B-spline convolution and Riemann
integral of the plan are replaced by differences of antiderivatives.
7. *`UAT.Act.Smoothing`* (with `Tower`, `SmoothApprox`, `Substitute`, and
   `Upstream.Derivative.Primitive`, `Upstream.Derivative.Riemann`). For σ
   uniformly continuous on every interval and Δ[ k ] h σ x₀ # 0, let f 0, …,
   f k = σ be a tower of antiderivatives on [x₀ − E, x₀ + E], E = 1 + k∣h∣, and
   g = h⁻ᵏ Δ[ k ] h (f 0).
   - *Antiderivative* (`Upstream.Derivative.Primitive.antiderivative :
     IsArchimedean → IsCauchyComplete → l < u → IsUniformlyContinuous l u f →
     Σ[ G ] (IsDerivative l u G f × Cong G)`; `primitive` is an Agda keyword).
     G is the limit, by completeness, of the piecewise-linear primitives
     Gₙ x = Σᵢ f tᵢ · cl (x − tᵢ) of step approximations of f (cl z = (z ⊔ 0) ⊓ h
     is a ramp, cl z = relu z − relu (z − h), so the ramps telescope: Σᵢ cl (x − tᵢ)
     = x − l, `Clamp.part`); tᵢ = l + i h, h = 1/[1+ N ], K(1 + N) cells with
     u − l ≤ K. The local estimate ∣ Gₙ b − Gₙ a − f p (b − a) ∣ ≤ ε (b − a) for
     p ∈ [a, b] needs only that the weights are ≥ 0, sum to b − a, and vanish
     unless the cell meets [a − h, b] (a ¬¬ split: the goal is a ≤). For two
     grids it makes D = Gₙ − Gₘ locally 2ε-Lipschitz, hence globally (`Local.global`,
     the grid induction of `mvi-ε` refactored out of `Upstream.Derivative.MeanValue`),
     and D l = 0, so Gₙ x and Gₘ x differ by at most 1/[1+ k ] once both grids are
     fine enough; with S j increasing and S j ≥ j the sequence Gₛ₍ⱼ₎ x is regular.
     G x is its limit at the clamp (x ⊔ l) ⊓ u (so G is defined on all of A and
     respects ≈, by uniqueness of limits). The derivative estimate for G passes
     to the limit by `≤-lim` (x ≤ y + 2/[1+ j ] for all large j ⇒ x ≤ y). No
     division into cases on where x lies. The uniform continuity of G is
     agda-reals' `derivative⇒uc` (it needs l < u).
   - *Tower* (`UAT.Act.Tower.tower`): by recursion on k, each step the
     antiderivative of the top (`Tower`: f k ≡ σ, `Chain l u k f`, every f i
     respects ≈, f 0 uniformly continuous).
   - (a) *The chain of g* (`Smoothing.Mono`): gᵢ = h⁻ᵏ Δ[ k ] h (f i) is a chain on
     [x₀ − 1, x₀ + 1] (`Δ[]-derivative` with η = h, ρ = ∣h∣, scaled by
     `derivative-const-*`) with g k x₀ # 0, so `Smooth.mono-approx-shape` gives a
     g-network within ε of tᵏ on [−R, R]. `mono-approx-shape` is `mono-approx` with
     its shape: the units' arguments stay within 1/[1+ r ] of b, and Σⱼ ∣cⱼ∣ ≤ a
     natural C.
   - (b) *g is a limit of σ-networks* (`SmoothApprox.approx-tower : Approx (E − k∣h∣)
     (Gk k (f 0))`, Approx r g: for every m some σ-network is within 1/[1+ m ] of g
     on [x₀ − r, x₀ + r]): by induction on k over any tower (so no index
     arithmetic). With Q = Gk k (f 0), Qd = Gk k (f 1) (Q′ = Qd on the ball of radius
     r = E − k∣h∣, `Δ[]-derivative`), Gk (k+1) (f 0) x = h⁻¹ (Q (x + h) − Q x) is
     within 1/[1+ m ] of (1/n) Σ_{c<n} Qd (x + c h/n) for n large
     (`Upstream.Derivative.Riemann.riemann-est`, the telescoped cell estimates; the
     points stay in the ball of radius r while x is in that of radius r − ∣h∣); each
     Qd is replaced by the network of the induction hypothesis, translated
     (`Sum.precomp`) and scaled (`scaleˢ`), and the n terms added (`Substitute.sumˢ`).
     Nothing locates x on a grid.
   - (c) *Substitution* (`Substitute.subst`, `subst-err`): replacing the g in each
     unit of the g-network by the σ-network M changes the output by at most
     (Σⱼ ∣cⱼ∣)·ε′, so ε′ is chosen after the g-network (precision (n ⊗ 1) ⊗ C).
   - *h # 0* (`Smoothing.h-apart`): NonPoly gives Δ[ k ] h σ x₀ # 0 but not h # 0.
     By cotransitivity ∣h∣ is above 0 or below a θ at which uniform continuity of σ
     on [x₀ − 1, x₀ + 1] makes all k + 1 points x₀ + j h within ε of σ x₀, so
     ∣ Δ[ k ] h σ x₀ ∣ ≤ 2ᵏ ε (`Δ[]-bound`) is below the bound of the difference:
     contradiction. No sign split on h anywhere (balls of radius ∣h∣).
   Main statements: `smoothing-approx-pow : IsArchimedean → IsCauchyComplete →
   (σ : Op₁ A) → Cong σ → (∀ l u → IsUniformlyContinuous l u σ) → NonPoly σ →
   ApproxPow σ` and `smoothing-uat` (the same hypotheses, `∀ d l u → Shallow-UAT σ d l u`,
   by `pow-uat`). Changed from the plan: no B-splines, no integral, no
   Cong-by-convolution; completeness enters; σ needs uniform continuity on
   every interval (not just continuity: the same thing for continuous σ on
   compact intervals, but here it is the hypothesis); k = 0 is the output bias.
8. *`UAT.Act.Leshno`.* `leshno-⇒ : … → NonPoly σ → ∀ d l u → Shallow-UAT σ d l u`
   (`smoothing-uat`), the equivalences `leshno : NonPoly σ ⇔ (∀ d l u → Shallow-UAT σ d l u)`
   and `leshno-1 : NonPoly σ ⇔ Shallow-UAT σ 1 0ᵖ 1ᵖ` under the hypotheses of both
   directions (Archimedean, Cauchy complete, σ respecting ≈ and uniformly
   continuous on every interval). Not done: the fixed-depth polynomial result
   (a polynomial σ of degree k gives no universal networks at any fixed depth).

Staged: `antiderivative`, `≤-lim` (`Upstream.Derivative.Primitive`, target
`Derivative.Theorems` and `Archimedean`), `riemann-est` (`Upstream.Derivative.Riemann`):
62 in all; `Upstream.Derivative.MeanValue` gains `Local.global` (a module, so
not a ledger row). `make profile`: 145 s from scratch, peak 2.5 GB; slowest new
modules `Upstream.Derivative.Primitive` 3.9 s, `UAT.Act.SmoothApprox` 2.9 s,
`UAT.Act.Smoothing` 2.2 s (slowest overall still `UAT.SetD`, 8.6 s).

5. *`UAT.Act.Ridge`.* For ∣α∣ = k,
   xᵅ = (1/k!) Σ_{0≤β≤α} (−1)^{∣α−β∣} C(α,β) (β·x)ᵏ
   (apply the α-th difference in β to the multinomial expansion: only
   the γ = α term survives, with value α!). So a polynomial on a box is
   a finite sum of univariate polynomials of β·x, each approximated on
   the interval that β·x ranges over. With phase 4's Bernstein
   polynomials on boxes, `Shallow-UAT σ 1` for all intervals implies
   `Shallow-UAT σ d` for all boxes, widths adding up. In particular
   `ReLU-UAT d` holds for every d, phase 0's statement in full.
6. *`UAT.Act.Smooth`.* If σ is k times uniformly differentiable
   (agda-reals' `Derivative`, with a modulus) and σ⁽ᵏ⁾(b) # 0, then the
   k-th difference in the weight,
   Σⱼ (−1)^{k−j} C(k,j) σ(jδx + b) / (δᵏ σ⁽ᵏ⁾(b)),
   is within ε of xᵏ on [−R, R] for δ small, by the induction
   ∣Δ_ηᵏ g(y) − ηᵏ g⁽ᵏ⁾(y)∣ ≤ k·ηᵏ·ω(kη) from the first-order bound. So
   every monomial, hence (Bernstein) every target in 1-D. This covers
   smooth activations that are neither ReLU-like nor sigmoidal: sin,
   exp, the Gaussian.
7. *`UAT.Act.Smoothing`.* (*Plan replaced by the route of "As built, steps 7 and 8" below; kept for the record.*) For σ uniformly continuous on intervals:
   Riemann sums of σ(x − t)·Bₘ(t) are shallow σ-networks in x and
   converge uniformly on [−R, R], so g = σ * Bₘ is approximable; g is
   m − 1 times differentiable with g⁽ᵏ⁾ = Δᵏσ * Bₘ₋ₖ (unit step, up to
   scaling); and from Δₕᵏσ(x₀) # 0, with the spline scaled to width
   below σ's modulus at h, g⁽ᵏ⁾ is apart from 0 near x₀. Then step 6
   applies to g. This needs a Riemann integral for uniformly continuous
   functions on an interval (a Cauchy sequence of sums, using
   agda-reals' completeness), which agda-reals lacks: stage it in
   `Upstream`.
8. *`UAT.Act.Leshno`.* ⇒: steps 7, 6, then 5 (done, below). ⇐ (also constructive, done):
   a polynomial of degree < k has Δₕᵏ = 0, while Δ_{1/k}ᵏ(xᵏ) = k!/kᵏ;
   since Δ has coefficients of total size 2ᵏ, a network within
   k!/(2k)ᵏ of xᵏ on [0, 1] has some k-th difference apart from 0, and
   a finite sum apart from 0 has a term apart from 0 (cotransitivity),
   so some Δᵏσ(x₀) # 0. The same bound shows a polynomial σ of degree
   k gives no universal networks of any fixed depth D (they are
   polynomials of degree ≤ kᴰ).
9. *`UAT.Act.Instances`.* The logistic function is sigmoidal and
   softplus, SiLU and ELU are ReLU-like, from agda-reals' `Exp` and
   `Log` (tails from eʸ ≥ 1 + y). GELU and Mish need erf and tanh;
   state them by hypothesis until agda-reals has them.
10. *`UAT.Link`.* Per activation the compiler offers (sigmoid and
   softplus from its exp and log), a lawful link as in phase 3, with
   the activation's float deviations in agda-mlir's PLAN.md §1.8.

As built, step 9 (*done 2026-12-20*). Corollaries are stated for module
parameters F, L and the structure named; "arch" is `IsArchimedean`:
- `UAT.Act.Rescale`. `rescale-uat : Cong σ → (∀ x → τ x ≈ a σ(c x) + e) →
  a α ≈ 1 → c κ ≈ 1 → Shallow-UAT σ d l u → Shallow-UAT τ d l u`: the input
  weights and biases times κ, the output weights times α, and e cancelled in
  the output bias (`⟦rescale⟧`: the two networks have equal values).
- `UAT.Act.Logistic` (`IsNaturalExp F exp`): `logistic x = (1 + exp (− x))⁻¹`,
  `logistic-sym : logistic x + logistic (− x) ≈ 1`, `logistic-tail`
  (x ≤ − n ⇒ logistic x ≤ 1/[1+ n ], by 1 + y ≤ exp y and the new staged
  `⁻¹-anti-≤`), `logistic-sigmoidal : Sigmoidal logistic` (B = 1, Y n = n; the
  upper tail is the lower tail of − x), `logistic-uat : arch → ∀ d l u →
  Shallow-UAT logistic d l u`; `tanh x = 2 logistic (2 x) − 1`, `tanh-uat :
  arch → ∀ d l u → Shallow-UAT tanh d l u` by `rescale-uat` (a = c = 2, e = −1).
- `UAT.Act.Piecewise` (lattice only): `hardSigmoid x = (x ⊔ 0) ⊓ 1` (the clamp
  to [0, 1], not (x + 1)/2: no ½ needed; Y n = 1) with `hardSigmoid-uat`;
  `leakyReLU α x = (α x) ⊔ x` with `leakyReLU-leaky` (α ≤ 1: no case split,
  from `x+[y-x]⊔0` and `[c*x]⊔0`) and `leakyReLU-uat : arch → 0 ≤ α → α < 1 →
  ∀ d l u → Shallow-UAT (leakyReLU α) d l u` (1 − α² # 0 from α < 1).
- `UAT.Act.Gated` (F, L only): `Gated C g` (∣ x g x ∣ ≤ C for x ≤ 0,
  ∣ x (1 − g x) ∣ ≤ C for x ≥ 0) gives `ReLULike C (λ x → x * g x)`
  (`gated-like`; the sign split is a ¬¬ split inside the ≤ goal). `SymGate C g`
  (g respects ≈, 0 ≤ g, g x + g (− x) ≈ 1, u g (− u) ≤ C) implies `Gated`, and
  `gelu-uat : arch → SymGate C Φ → ∀ d l u → Shallow-UAT (λ x → x * Φ x) d l u`:
  GELU is stated for any Φ with those properties (agda-reals had no erf, and now has its power series but no bounds; the
  standard normal distribution function has them with C = φ(0)). The brief's
  condition `0 ≤ g` became part of `SymGate`; `Gated` itself does not need it.
- `UAT.Act.SiLU` (`IsNaturalExp`): `logistic-symGate : SymGate 1 logistic`,
  `silu x = x logistic x`, `silu-relu-like : ReLULike 1 silu`, `silu-uat`.
- `UAT.Act.ELU` (`IsNaturalExp`): `elu α x = relu x + α (exp (x ⊓ 0) − 1)`,
  `elu-relu-like : 0 ≤ α → ReLULike α (elu α)`, `elu-uat : arch → 0 ≤ α →
  ∀ d l u → Shallow-UAT (elu α) d l u`.
- `UAT.Act.Softplus` (`IsNaturalExp`; module arguments arch and
  `IsCauchyComplete`, for agda-reals' `Logs`; *since step 10 any `IsLog`, no
  completeness, `softplus-uat arch`*): `softplus x = log (1 + exp x)`,
  `softplus-relu-like : ReLULike 1 softplus` (with t = softplus x,
  exp t = 1 + exp x, so every bound is read off exp: 0 ≤ t ≤ 1 for x ≤ 0, and
  x ≤ t, exp (t − x) = exp (− x) + 1 ≤ 2 ≤ exp 1 for x ≥ 0; `log-≤-x-1` is
  not used) and `softplus-uat : ∀ d l u → Shallow-UAT softplus d l u`.
- `UAT.Act.ExpSmooth` (`IsNaturalExp`): `exp-uat : arch → ∀ d l u →
  Shallow-UAT exp d l u` (every derivative is exp, `exp-derivative`; exp 0 = 1).
  `UAT.Act.SinSmooth` (`IsTrig F L sin cos`): the derivatives cycle (`cyc`: sin,
  cos, − sin, − cos), all apart from 0 at the single point q = ½ (sin q ≥ q² and
  cos q ≥ 1 − q², from `sin-small` and `cos-small`, so no π and no
  Archimedean property is used there); `sin-uat`, `cos-uat` (module argument
  arch) `: ∀ d l u → Shallow-UAT sin d l u`, and cos.
- Not done: Mish (x · tanh (softplus x) is gated, but its gate needs
  tanh (softplus x) = (E² + 2E)/(E² + 2E + 2), E = exp x, from exp (2 t) =
  (1 + E)², and bounds on that rational function: a few hundred lines for one
  more instance of `Gated`) and the Gaussian exp (− x²) (its k-th derivative
  is a Hermite polynomial times the Gaussian, and "a polynomial with no
  non-root" needs the leading coefficient and a point beyond its roots; `leshno`
  also gives it once it is shown not to be a polynomial).
- Staged: `⁻¹-anti-≤` (`Upstream.Field.Properties`): 63 in all. `make profile`:
  142.5 s from scratch, peak 2.48 GB; slowest new modules `UAT.Act.Logistic`
  0.85 s, `UAT.Act.SinSmooth` 0.79 s, `UAT.Act.Softplus` 0.74 s (slowest
  overall `UAT.SetD`, 8.2 s).

As built, step 10 (*done 2026-12-20*). Statements below are in a model
`Rs ops s law dlaw` (`LawfulReal`, `LawfulDeriv`); `ties` (`LawfulTies`) only
where max appears.
- `NN.Activation.actᵗ : Body₁ s → Tm Γ (Tsr Z s) → Tm Γ (Tsr Z s)`, `map₁ id′`
  of a scalar body. `NN.MLP.relu` is `actᵗ (λ a → max a (lit 0))`: the same
  term, so `mlp₂` and the relu stacks are unchanged (the NN code is
  untouched, and the MNIST runs did not move).
- `UAT.Link.ActMLP` (`Rs ops s law dlaw`): `fromPoint`, `params`, `∑-Σ`, `inner`,
  `pre-entry` (moved from `UAT.Link.MLP`), and `module Act (f : Body₁ s)
  (σ : Carrier → Carrier) (sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ f ⟧ (v , lift _)
  ≈ σ x)` with `mlpᴬ b n h m = model (dense ⊳ actᵗ f ▹ dense)`,
  `mlp-link d N p : ⟦ mlpᴬ 1 d h 1 ⟧ (fromPoint d p , params d N) (0 , 0) ≈
  ⟦ N ⟧ˢ d σ p`, `MLP`, `⟦_⟧ᵐ`, and `mlp-universal : ∀ d l u → Shallow-UAT σ d
  l u → Universal d (MLP d) ⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)`.
  `sem` is stated at values ≈ x, so no `Cong σ` is needed in the links.
- `UAT.Link.ActDeep`: `widths`, `denseParams`, `DenseMatch`, `_≗ᵖ_`,
  `dense-link`, and `module Act f σ sem` with `stackᴬ`, `ParD`, `paramsᵈ`,
  `Match`, `fwd-link` (induction on the network), `deep-link : ⟦ model
  (stackᴬ m (widths N) n) ⟧ (fromPoint m y , paramsᵈ N) ≗ᵖ ⟦ N ⟧ᵈ⟨ σ ⟩ y`,
  `DeepMLP`, `⟦_⟧ᴰ` and `deep-universal : ∀ d D l u → DeepUAT σ d D l u →
  Universal d (DeepMLP d D) ⟦_⟧ᴰ l u (IsUniformlyContinuousᴮ d l u)`.
- `UAT.Link.MLP` and `UAT.Link.Deep` are the relu instances: `reluB a = max a
  (lit 0)`, `relu-sem : v ≈ x → ⟦ reluB ⟧ (v , tt) ≈ relu x` (`⊔≈∨`, the only
  place `LawfulTies` is used for relu), then `mlp-link`, `mlp-universal`,
  `relu-uat-mlp`, `deep-link`, `fwd-link`, `deep-universal`, `relu-uat-deep`,
  `relu-uat-deep-log` with the same names and types (`stackᴸ = stackᴬ reluB`,
  `stackᴸ-unfold` checks the recursion by `refl`; ⟦ N ⟧ᵈ⟨ relu ⟩ is turned into
  ⟦ N ⟧ᵈ by `⟦⟧ᵈ⟨relu⟩`, and `DeepReLU⇒DeepUAT` converts the hypothesis).
- `Surface.Derived` (beside `tanh`): `neg`, `min` (− max (− x) (− y), no min
  generator), `abs`, `logistic x = 1 / (1 + exp (0 − x))`, `hardSigmoid`,
  `leakyReLU p q` (slope p / q), `silu`, `elu p q`, `softplus x = max (x, 0) +
  log (1 + exp (− ∣x∣))` (not log (1 + exp x), which overflows).
- `UAT.Link.Activations` (needs `ties`): for each, `sem` against the step-9
  activation: `exp-sem`, `sin-sem`, `cos-sem` (congruence of e^, sine, cosine);
  `logistic-sem` (÷ is `· z⁻¹` for z # 0; `0 − x ≈ − x`; the literal 1 ≈ 1);
  `tanh-sem` (the program's `1 − 2 / (e²ˣ + 1)` against step 9's `2 logistic (2x)
  − 1`: with p = (t + 1)⁻¹, q = (1 + e)⁻¹, t e = 1 one has q = p t by uniqueness of
  inverses, and `tanh-alg` finishes by ring steps); `silu-sem`;
  `min-sem` (`-‿⊔`) and `hardSigmoid-sem`, `leaky-sem`, `elu-sem` (`⊔≈∨`);
  `softplus-sem` (exp-injectivity: both sides have exp = 1 + e^x, by `exp-+`,
  `exp-log` and a ¬¬ split on the sign of x, as the step-9 bound). Corollaries,
  each with the model's `isArchimedean`: `exp-uat-mlp`, `sin-uat-mlp`,
  `cos-uat-mlp`, `logistic-uat-mlp`, `tanh-uat-mlp`, `silu-uat-mlp`,
  `hardSigmoid-uat-mlp`, `softplus-uat-mlp : ∀ d l u → Universal d
  (<Name>Net.MLP d) <Name>Net.⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)`, and for
  slopes `leaky-uat-mlp p q : 0 ≤ slope p q → slope p q < 1 → …`,
  `elu-uat-mlp p q : 0 ≤ slope p q → …` (`slope p q = fromℕ p ÷ fromℕ q`, as the
  program computes it). Deep versions `<name>-uat-deep` (depth ⌈log₂ (d + 1)⌉ + 1,
  from `Transfer.deep-uat-log` and `approxReLU`, `Cong σ` from step 9, and for
  tanh and SiLU proved here) for all of these.
- `UAT.Act.Softplus` is generalised to any `IsLog F exp log` (module arguments
  `N` and `isL`; only `exp-log` and `log-cong` were used): `softplus-uat : arch →
  ∀ d l u → Shallow-UAT softplus d l u`, with no `IsCauchyComplete`. The
  compiler's `ln` is such a logarithm in a lawful model (`LawfulReal.isLog`).
- Tests: `make test-linalg` has 13 activation cases at f32 and f64 (tanh,
  logistic, clamp, leaky 1/100, SiLU, ELU 1/1, softplus on −5 … 5; all but
  softplus again on −100 … 100), against the oracle (relative 1e-5 at f32,
  1e-12 at f64). Checked that it can fail: changing one expected value by 0.1%
  makes the comparison report it. The float deviations are in
  agda-mlir's PLAN.md §1.8.
- Not done: GELU and Mish programs (no erf, and Mish's gate is not proved);
  deep versions at d + 1 hidden layers for the new activations (only the
  log-depth ones, by `deep-log`; the same call with `Transfer.deep-transfer` and
  `relu-uat-box`); a test that fixes the *emitted* `mlpᴬ` network for a non-relu
  activation against `⟦ N ⟧ˢ` end to end (the link is a proof; the activations
  are tested pointwise).
- Staged: none (63 in all). `make profile`: 149.8 s from scratch, peak 2.50 GB;
  new modules `UAT.Link.Activations` 1.6 s, `UAT.Act.Softplus` 0.95 s (was 0.74 s),
  `UAT.Link.ActMLP` 0.50 s, `ActDeep` 0.49 s (slowest overall `UAT.SetD`, 8.6 s).
  `make check`, `upstream`, `test-linalg` (2098 elements), `test-grad`,
  `test-io`, `test-random N=50 SEED=31`, `test-rng` and the MNIST runs pass, with
  the reference numbers unchanged.

**Later:** minimal-width results (Kidger–Lyons, Park et al.); rates
(Barron, Yarotsky); vector outputs for every architecture; polynomial
activations with growing depth (x² gives products, so Bernstein; the
converse in step 8 is for fixed depth); deep sets with latent dimension
N (`UAT.Poly.Symmetric`: power sums p₁, …, p_N, Newton's identities,
coefficients by phase 7's finite differences).

**Later: generative models** (added 2026-12-24; nothing is started). Each
splits into a part about functions, which fits this library as it is, and
a part about distributions, which needs `qbs` and so belongs in the planned
statistical part.
- *Normalizing flows.* Networks that are invertible by construction
  (coupling or autoregressive layers). Functions: they approximate
  sufficiently smooth invertible maps on a box. Distributions: the image of
  a fixed base measure approximates a target.
- *Flow matching.* The network is a velocity field v(t, x). Approximating a
  uniformly continuous field on a box is today's theorem in dimension d + 1,
  once outputs may be vectors. New: solutions of x′ = v(t, x), and a
  Grönwall estimate that turns closeness of the fields into closeness of the
  flows. agda-reals has no theorem on differential equations yet.
- *Diffusion.* The network is the score. The deterministic (probability
  flow) sampler reduces to the case of flow matching; the stochastic one
  needs stochastic differential equations, which none of the libraries has.

Flow matching looks like the best first target, since most of it is about
functions. Start with a survey of the published theorems and their
hypotheses (§7 has none for these models).

**Phase 8: the WL converse.** *Statement settled and proved for every R, 2026-12-21.*
Phase 5 proved that targets with R rounds are constant on R-round
refinement classes (`mp-wl`). The converse needs a hypothesis that is
usable constructively.

*The statement* (`UAT.Graph.Converse`, quoted):
```
WL~ᴳ n c d R δ E E′ h h′     -- WLᴳ with "‖·‖∞ ≤ δ" in place of "≈", the same δ at every level,
                             -- and without the component "also agreed at the previous level"
WLModulus c n lE uE d l u R G =
  Σ[ ω ∈ (ℕ → ℕ) ] ∀ m E E′ x x′ → E, E′ in the edge box → x, x′ in the state box →
    WL~ᴳ n c d R 1/[1+ ω m ] E E′ x x′ → ∣ G E x - G E′ x′ ∣ ≤ 1/[1+ m ]
WL-Converse c n lE uE d l u R =
  ∀ G → WLModulus … R G → ∀ m → Σ[ T ∈ MP c n lE uE d l u ]
    (roundsᵗ T ≡ R × ∀ E x in the boxes → ∣ G E x - ⟦ T ⟧ᵐᵖ E x ∣ ≤ 1/[1+ m ])
```
*Why this hypothesis.*
- Plain constancy on exact classes is too weak to use: it gives no bound
  from "nearly refinement-equivalent" to "nearly equal values", and a
  uniform approximation needs exactly that. Classically, on compact
  boxes, the two are equivalent (a sequence of δ-related pairs with
  δ → 0 has a convergent subsequence, the bijections being finite).
  Constructively the modulus is the "modulus of injectivity" that §5
  asked for, stated as a hypothesis instead of derived.
- It is the right strength: `wl-modulus-mp` shows every message-passing
  target with R rounds satisfies it (induction on the target;
  `step~`: one round turns agreement up to δ after r + 1 rounds into
  agreement up to 1/[1+ e ] of the new states after r, with δ below
  G's modulus at e and below 1/[1+ e ]; the bijection is the same at
  every round, and G's symmetry absorbs the matching). So the
  statement is sharp.
- It implies the properties one expects (`modulus-wl`: constancy on
  exact classes, as `WL⇒WL~` makes exact agreement agree up to every
  δ; with π = id, uniform continuity; with a relabelling, invariance),
  so none is assumed separately.
- *No self component.* `WL`'s step also asks that v and v′ agreed at
  the previous level. A round of a message-passing target sees only the
  messages (E v w, h w), not v's own state, unless the edge features
  mark the self loop. The refinement that message passing can compute
  is the one without that component, and it is the one the converse
  needs (the distances below carry no self term). It is coarser than
  `WL`, so the hypothesis is stronger and `WL⇒WL~` still holds.
- One δ at every level rather than δ_r per round: equivalent up to the
  composition of moduli, and the induction is simpler. R rounds, not n:
  refinement stabilises after at most n rounds, so R = n covers every
  graph. A hash of colours on a grid is not used: it would make the
  class of targets depend on the grid (phase 5).

*The proof for R = suc R′* (`converse-net`), by distances to reference
graphs; no inverse of a hash, so no injective multiset encoding.
1. `UAT.Graph.Perm`: `goodB n f`, a Boolean test that f is a permutation
   of [n] (into, injective, onto), with `goodB⇒IsPerm` (an inverse is
   found by the bounded search that the test certifies) and
   `IsPerm⇒goodB`, composition and inverse of `IsPerm`.
2. `UAT.Graph.Match`: `matchD n t cost y`, the minimum over all maps
   [n] → [n] (`Fun`: one entry at a time, no lists) of the largest cost
   `cost j (y (f j))`, with maps failing `goodB` counting as t, and the
   value clamped to t. Proved: `match-≤σ` (a permutation bounds it),
   `match-≤t`, `0≤match`, `match-perm`/`match-sym` (symmetric in the
   messages), `match-sound` (matchD < δ ≤ t gives a permutation with
   every cost < δ), `match-lip` (costs within ε give distances within ε).
   Also `maxᵗ`, `supᵗ`, `minᵗ` with their lemmas.
3. `UAT.Graph.Ref`: layouts (`Layout n`: the coordinate idx a u of
   node u of reference graph a, and a decoding), the costs
   `cost¹` (first round: edge and node features against the reference
   node's neighbours) and `cost²` (later rounds: edge feature, and the
   state read at the neighbour's coordinate), both 1-Lipschitz.
4. `UAT.Graph.RefRounds`: the rounds G¹, G² and the states
   `st r E x`; `st-complete`: WL~ (r + 1) δ (Ea a) E … u v ⇒
   st r E x v (idx a u) ≤ δ, and `st-sound`: that coordinate < δ ≤ 1 ⇒
   WL~ (r + 1) δ … u v. So a state coordinate measures refinement up to
   δ against a reference node.
5. `UAT.Graph.RefMP`: G¹ and G² are message-passing rounds (`Gen`:
   symmetric, uniformly continuous with modulus id, into [0, 1]ᵏ), the
   target `Target.full R′ ρ` (round 1, R′ rounds, a readout ρ) with
   `rounds-full` and `sem-full : ⟦ full ⟧ᵐᵖ E x ≡ ρ (st R′ E x)`.
6. `UAT.Graph.ConverseNet`: `Net δ` (a layout, reference graphs in the
   boxes, and `cover`: every graph in the boxes is, under ¬¬, within δ of
   one node for node), the readout
   ρ s = max_a (F(Ea a, xa a) − Λ · D_a s) with D_a the matching
   distance of the final states to the reference nodes of a, a bound
   Mn for F from a coarse net (`bounded`), and `converse-net`. The error
   analysis: a reference term is at most F x + ε when D_a < δ_w (the
   modulus applies) or when D_a > δ_h = δ_w/2 (then Λ·D_a ≥ 2Mn + 1
   makes the term negative enough); and F x ≤ ρ + ε because the net
   point a₀ near x has D_{a₀} ≤ δ_c (`Dg-complete`) and Λ·δ_c ≤ ε. Λ,
   δ_h and the net's fineness are explicit natural-number moduli
   (`_⊗_`). The case split between the two uses cotransitivity; the
   cover is used under `¬¬-≤`.

*Proved (the pieces).* `wl-modulus-mp`, `modulus-wl`, `WL⇒WL~`, `converse-0 : IsArchimedean
→ … → (∀ i < d, l i ≤ u i) → ∀ E₀ in the box → WL-Converse c n lE uE d l u 0`
(T = readoutᵗ (λ x → G E₀ (clampᵀ x)); the clamp makes the readout
symmetric and uniformly continuous on all of Aⁿᵈ), and
```
converse-net : IsArchimedean → (∀ k → Net c n d lE uE l u 1/[1+ k ]) → ∀ R′ →
               WL-Converse c n lE uE d l u (suc R′)
```
*The nets* (`UAT.Graph.{Digits, GridArr, GridNet}`; no hypothesis is left):
- `Digits`: division and remainder by recursion on the dividend
  (`dm d j = (j / suc d, j % suc d)`, `dmz` for any divisor), with
  `dm-at` (`dm d (q·suc d + r) ≡ (q, r)`), `dm-ok`, `dmz-lt`; base
  digits `dig`, `enc` (the number with given digits), `dig-enc` and
  `enc-lt`. No `NonZero`.
- `GridArr`: for an array f r i (rows r < R, columns i < C) with column
  boxes [lo i, hi i], and ε = 1/[1+ k ], the grid points
  `ref i m = (lo i + m·ε) ⊓ hi i` (in the box, by the clamp); `cell-close`
  (a cell of width ε of (z − lo)/ε gives a grid point within ε, with
  `∣x-t⊓u∣≤`); `widths` (a natural number bounding the widths, from
  `IsArchimedean`); and `Arr.arr`: every array in the box is, under ¬¬,
  within ε entrywise of the grid array of a digit string
  a < (K + 1)^(R·C), K = W·(k + 1), by `Histogram.cells` over the
  flattened entries (decoded with `dmz`).
- `GridNet`: the layout `idx a u = a·n + u`, `dec = dmz n`; `net`: the
  reference graph a has edge coordinate (v, w, i) the grid point of digit
  (v·n + w)·c + i of a mod P and node coordinate (v, i) that of digit
  v·d + i of a div P (P = (K_E + 1)^(n·n·c), N = (K_X + 1)^(n·d) · P),
  and the cover is the two array covers with a = aX·P + aE.
  `wl-converse : IsArchimedean → ∀ c n lE uE d l u → (∀ i < c, lE i ≤ uE i) →
  (∀ i < d, l i ≤ u i) → ∀ R → WL-Converse c n lE uE d l u R`: R = 0 is
  `converse-0` with the graph that is lE everywhere, R = suc R′ is
  `converse-net` with `net`.
- The number of reference graphs, and so the state dimension, is
  (K + 1)^(n²c + nd): irrelevant to the theorem, prohibitive to run.

*Other routes, not recommended.* (a) Stone–Weierstrass, as Azizian and
Lelarge: needs the same separation, classically. (b) Factor F through
the refinement map and approximate the factor: needs a continuous
inverse of the multiset encoding with a modulus (power sums and
Newton's identities, phase 4 "later"); more analysis, and no gain,
since the distances already separate.

**Phase 9: any non-polynomial activation, for every architecture** (planned
2026-12-24). The goal: the theorems of phases 3–6 with relu replaced by any
σ that `leshno-⇒` accepts (uniformly continuous on every interval,
`NonPoly σ`, over a Cauchy complete field).

"Any nonlinear σ" would be false: a polynomial such as x² is not linear, and
its one-hidden-layer networks are polynomials of bounded degree
(`leshno-⇐`). "Not a polynomial" is the exact condition for one hidden
layer, and here it is only shown to be sufficient.

| Architecture | relu | General σ |
|---|---|---|
| One hidden layer, `Shallow` | done | done: `leshno`, if and only if |
| Deep, `Deep`, ⌈log₂ (d + 1)⌉ + 1 hidden layers | done | `deep-uat-log`, given `ApproxReLU σ`; the corollary for every `NonPoly σ` is not stated |
| Deep sets, `SetNet`, `SetNetᵈ` | done | open |
| Graph networks, `MPNN` | done | open |
| Transformers | done | open |

Route: do not prove the theorems again; transfer the finished ReLU networks,
as `UAT.Act.Transfer` does for `Deep`.
1. *Deep.* `leshno-⇒` in dimension 1, then `approxReLU`, then
   `deep-uat-log`. This should be a few lines in a new module.
2. *Semantics.* The networks of `UAT.Net.{Set,Graph,Transformer}` use
   `⟦_⟧ᵈ`, which fixes relu. Give each a version over `⟦_⟧ᵈ⟨ σ ⟩`, with the
   present one as its instance at relu, so that no existing statement changes.
3. *Vector outputs.* φ and the rounds have several outputs. The error bound
   `err` already covers them all; `deep-transfer` states it for one. Add the
   version for n outputs.
4. *Deep sets.* The error of φ is summed over N elements and passes through
   ρ, which is Lipschitz (`Lip`); then ρ's own error is added. The inputs of
   ρ leave their range by at most that error, so its range is enlarged
   first.
5. *Graph networks*, by induction on the rounds with step 4. *Transformers*
   the same way through the blocks; attention does not change (mean pooling).
6. *The compiler.* Links in agda-mlir for each, as `UAT.Link.ActDeep`, if
   wanted there.

Steps 1–3 come first: they show whether the transfer composes. Steps 4 and 5
are a route on paper, not checked.

## 5. Risks and open questions

- **Locating x on the grid** is not decidable. Every use must sit
  inside a ≤ goal, or go through cotransitivity (§1). If a proof
  needs it elsewhere, restate the lemma as a bound.
- **Gaps in agda-reals.** The analysis there is mostly one-dimensional
  (`IsUniformlyContinuous` on [l, u]). The box versions, once
  in `UAT.Base`, are agda-reals' `Continuity.Box` since 712c155, with
  agreement at d = 1 (`uc⇒ucᴮ`, `ucᴮ⇒uc`).
- **Checking cost.** Ring-solver proofs are heavy. Keep lemmas small,
  and measure with `make profile` after each module (60 s limit).
- **The link (resolved in phase 2).** `NN.MLP`'s `relu` is the
  program's `max` with 0, which `LawfulReal` leaves unconstrained at
  ties. `LawfulTies` now asks that `max` is an upper bound of its
  arguments, which with `⊔-lub` makes it the lattice join. IEEE
  `maximumf` returns one of its arguments (−0 and +0 are equal in a
  model), so it satisfies the law away from NaN (agda-mlir's
  PLAN.md §1.8).
- **The WL converse (phase 8: done, `wl-converse`).** Azizian
  and Lelarge prove that MPNNs are dense in the continuous functions
  constant on 1-WL classes by a Stone–Weierstrass theorem for separating
  classes. Constructively, a target constant on refinement classes
  factors through the refinement map, but a modulus for the factor needs
  a modulus of injectivity on the compact input set. Phase 8 takes that
  modulus as the hypothesis (`WLModulus`), proves it necessary
  (`wl-modulus-mp`), and proves R > 0 by distances to a finite net of
  reference graphs (`converse-net`), which avoids injective multiset
  encodings. The net is a grid of the boxes, enumerated by base-(K + 1)
  digits (`UAT.Graph.GridNet`). Risk: none for the statement; the
  state dimension is (K + 1)^Z · n, which is irrelevant to the theorem
  and prohibitive to run.
- **Activations must respect ≈ (phase 7).** `deep-transfer` asks
  `Cong σ`: the σ-network built from a ReLU network applies σ to
  arguments that are only ≈ to the ones in the proof. Every concrete
  activation respects ≈, and step 9's instances discharge it (`logistic-cong`, …). The
  sigmoidal theorem and the ReLU-like and leaky approximations do not
  need it.
- **Phase 7, step 8 inputs: proved.** Δₕᵏ of a polynomial of degree < k is
  0 (`Diff.Lt-vanish`), Σ ∣coefficients∣ ≤ 2ᵏ (`Diff.Sg-abs`), and the
  expansion Δ[ k ] h f x = Σⱼ Sg k j f (x + j h) (`Diff.Δ[]-expand`) are
  in `UAT.Act.Diff`; `Leshno.leshno-⇐` uses them.
- **Phase 7, steps 6–8: done.** Step 6 needed a mean-value inequality for
  uniformly differentiable functions, which agda-reals lacks; it is staged
  (`Upstream.Derivative.MeanValue`). Step 7 needed the antiderivative of a
  uniformly continuous function, also missing from agda-reals and staged
  (`Upstream.Derivative.Primitive`, and `Riemann` for the Riemann-sum estimate
  of the increment). **Completeness is a new hypothesis**: the antiderivative is
  a limit of piecewise-linear primitives, so `IsCauchyComplete` enters
  `smoothing-uat` and `leshno-⇒`, and nothing before it. Over a field that
  is merely Archimedean the smooth case (`smooth-uat`) and the converse
  (`leshno-⇐`) still hold. The forward direction also asks σ uniformly
  continuous on every interval, as a hypothesis. Still open: a polynomial σ of
  degree k gives no universal networks at any fixed depth.
- **Floats.** The theorems are about abstract reals. For the f32
  code that agda-mlir emits, they hold only up to the rounding of its
  PLAN.md §1.8.

## 6. Spinning off

Done 2026-12-24: this library, `agda-nn`, depends on the standard library
and agda-reals. The history of the moved files was kept, `src/Upstream/`
and its ledger came with them, and `UAT.Link.*` stayed in agda-mlir. No
module was renamed. Since the same day agda-mlir uses this library as the
pinned submodule `lib/agda-nn`, and its own copies are deleted.

Done 2026-12-25, in agda-reals 712c155: the box continuity of
`UAT.Base` is `Data.Real.Abstract.Continuity.Box`, and `UAT.Family`'s
`_∷ᶠ_`, `UAT.PL.Lattice` and `UAT.Poly.Bernstein` are in
`Data.Real.Abstract.Approximation`. The modules here re-export them under
the same names. 63 staged lemmas went with them, and their six
`Upstream.*` modules are deleted ([UPSTREAM.md](UPSTREAM.md),
"Upstreamed"). Earlier entries of §4 name the modules as they were then.

Possible later, for parts of it:
- *Upstream into agda-reals* the rest of `PL` and `Poly`, less so the
  network models. Ask the maintainer first.

[Factorization.md](https://github.com/cspollard/agda-mlir/blob/main/Factorization.md) in agda-mlir
lists what else might leave that repository.

## 7. Literature and proof routes

Citations are from memory: check each against the paper before relying
on it. Look for existing formalisations (Lean, Isabelle, Coq) before
starting a phase.

### 7.1 MLPs

**MLPs** (fully connected, one input in ℝⁿ):
- Cybenko (1989): one hidden layer with a continuous sigmoidal
  activation is dense in C([0,1]ⁿ) under the sup norm.
- Hornik, Stinchcombe and White (1989): the same holds for any
  squashing activation, and also in Lᵖ(μ). Hornik (1991): for any
  bounded, nonconstant activation.
- Leshno, Lin, Pinkus and Schocken (1993): with a continuous
  activation (more generally, locally bounded and a.e. continuous),
  one hidden layer is dense in C(K) if and only if the activation is
  not a polynomial. This covers ReLU. Pinkus (1999, Acta Numerica)
  surveys these results.
- Deep and narrow: Lu et al. (2017), ReLU nets of width n+4 are dense
  in L¹. Hanin and Sellke (2017), ReLU width n+m suffices for uniform
  approximation on compacts. Kidger and Lyons (2020), width n+m+2 for
  continuous nonpolynomial activations that are differentiable at
  some point with nonzero derivative. Park, Yun, Lee and Shin (2021),
  minimal width max(n+1, m) for ReLU in Lᵖ.
- Rates: Barron (1993), O(1/√N) in L² for N hidden units, for targets
  with a finite Barron (Fourier moment) norm. Yarotsky (2017), rates
  for deep ReLU nets on Sobolev balls.
- *Constructive route (proposed first target).* ReLU, one dimension:
  the piecewise-linear interpolant of f on a grid of mesh δ(ε) (from
  the modulus) is within ε of f, and it is exactly a one-hidden-layer
  ReLU net, a sum of hinges. That is elementary and explicit. n
  dimensions: continuous piecewise-linear interpolation on a
  triangulated grid. Every continuous piecewise-linear function is a
  ReLU net of depth ⌈log₂(n+1)⌉+1 (Arora, Basu, Mianjy and Mukherjee,
  2018), via max/min lattice formulas. This gives a deep-ReLU UAT
  with explicit size, and agda-mlir's `NN.MLP` (dense layers and ReLU) is the
  architecture. Other activations are phase 7: ReLU-like and sigmoidal
  ones by approximating the ReLU, then Leshno's theorem, made
  constructive (§4).

### 7.2 Deep sets

**Deep sets** (functions of finite multisets, invariant under
permutation):
- Zaheer et al. (2017): every permutation-invariant function on sets
  from a countable universe has the form ρ(Σᵢ φ(xᵢ)). Equivariant
  layers have the form λI + γ11ᵀ.
- Wagstaff, Fuchs, Engelcke, Posner and Osborne (2019): for continuous
  ρ, φ and sets of N reals, a latent dimension of N suffices (power
  sums, by Newton's identities) and is necessary. A smaller latent
  dimension is not enough for continuous decompositions.
- Maron, Fetaya, Segol and Lipman (2019, "On the universality of
  invariant networks"), and Segol and Lipman (2020, "On universal
  equivariant set networks"): invariant and equivariant set networks,
  DeepSets and PointNet, are universal for continuous invariant and
  equivariant functions on compacts.
- Dym and Gortler ("Low-dimensional invariant embeddings for universal
  geometric learning"): injective invariant embeddings of dimension
  about 2·(intrinsic dimension)+1, for multisets in ℝᵈ, d > 1.
- Syed, Nambiar and Siegel (2026, arXiv 2605.08377; its proof was read, not
  checked in detail): for scalar targets on sets of n points in [0, 1]ᵈ, universality needs a
  latent dimension of at least d(n − 1), even if φ may depend on the target. With φ fixed
  it needs nd, as the pool must be injective on sets of n.
  *For training on sets of size M* (by hand), with k outputs and data of dimension p:
  - k ≤ M p / 2 is necessary for the 2m theorem: M ≥ 2m, with m p ≥ k;
  - if k < M p, no continuous pool is injective on sets of M, so sufficiency at M always asks
    something of the embedder;
  - from k = 2 M p + 1 on (Dym and Gortler), and from k = M for p = 1, some pools are injective
    on sets of M. Such an embedder is sufficient at size M for every model, and
    training there says nothing about larger sets. (x, eˣ) at M = 2 is one.
  At a fixed k no embedder is universal for all N, so PAIRS must assume a model near an
  exponential family; it is not a gap in the proof.
- *Constructive route.* Elements in ℝ, set size N: the power sums
  pₖ = Σ xᵢᵏ for k ≤ N determine the multiset (Newton's identities,
  algebraic). A continuous invariant f is uniformly approximated by
  symmetric polynomials (Weierstrass via Bernstein polynomials is
  constructive; then symmetrise by averaging). These are polynomials
  in the pₖ. Then approximate φ = (x ↦ xᵏ)ₖ and the outer polynomial
  ρ by MLPs, using the MLP theorem twice. For d > 1, multisymmetric
  power sums take the place of the pₖ, with a larger latent dimension.
  The architecture needs a sum over a set axis: agda-mlir's `sum`/reduction
  over a Naperian index, with permutation invariance a lemma over the
  index's automorphisms.

### 7.3 Graph networks

**Graph networks** (invariant or equivariant under relabelling the
nodes):
- Expressivity bound: message-passing networks distinguish no more
  graphs than the 1-WL (colour refinement) test (Xu, Hu, Leskovec and
  Jegelka, 2019, GIN; Morris et al., 2019, k-GNNs match k-WL). So no
  MPNN is universal over all graphs.
- Chen, Villar, Chen and Bruna (2019): approximating every invariant
  function is equivalent to distinguishing all non-isomorphic graphs.
- Universality up to WL: Azizian and Lelarge (2021, ICLR): MPNNs are
  dense in the continuous invariant functions that are constant on
  1-WL classes, with the analogue for higher-order (k-WL) networks.
  The proof uses a Stone–Weierstrass theorem for separating classes.
- Full universality needs high-order tensors: Maron et al. (2019) and
  Keriven and Peyré (2019, NeurIPS) show invariant/equivariant
  networks with tensors of order up to n (the number of nodes) are
  universal. That is exponential in size, as expected: a polynomial
  universal architecture would decide graph isomorphism.
- *Constructive route.* Fix the node count n and features from a
  compact set. Colour refinement is a fixed-point iteration of a
  deep-sets aggregation, so each round is the deep-sets theorem with
  a node's neighbourhood as the multiset. After n rounds the colours
  are stable, and the readout is one more deep-sets step. The result
  is "dense in functions constant on 1-WL classes". The architecture:
  an adjacency tensor over `ι n ⊗ ι n`, aggregation as a matmul with
  it, and the deep-sets pieces above.

### 7.4 Transformers

**Transformers** (sequences of fixed length n, tokens in ℝᵈ):
- Yun, Bhojanapalli, Rawat, Reddi and Kumar (2020, ICLR): transformers
  without positional encodings are dense, in Lᵖ on compacts, in the
  continuous permutation-equivariant sequence-to-sequence functions.
  With positional encodings, they are dense in all continuous
  sequence-to-sequence functions. The proof is constructive in
  spirit:
  - quantise the input with feed-forward layers;
  - give each quantised sequence a unique "contextual mapping" using
    attention (with hardmax in the construction, then softmax as its
    limit);
  - map values with feed-forward layers.
- Later refinements (check before citing): one-layer, single-head
  attention with low-rank weights already gives universality (Kajitsuka
  and Sato, 2024), and there are results with sparse attention (Yun
  et al., 2020, NeurIPS).
- Turing completeness (Pérez, Marinković and Barceló, 2019/2021) is a
  different claim, about computation with unbounded precision and
  length. It is not approximation; record it as such if stated.
- *Route taken here (2026-12-20):* not Yun et al.'s; see phase 6 in §4.
  Their result is in Lᵖ, which needs integrals and cannot be made uniform
  through a step-function quantisation. Mean-pooling attention over
  marked deep sets gives the uniform theorem.
- *Their constructive route, for reference.* Follow Yun et al. with the hardmax-as-limit
  step made explicit: softmax with temperature β → ∞ converges to
  hardmax uniformly away from ties, so ties must be excluded by the
  quantisation. This step needs care with the modulus. Needed
  architecture: attention, layer norm (optional for the theorem),
  positional encodings (agda-mlir's PLAN.md, "Reach and impact" item 4,
  builds these).
