# agda-nn

Neural networks as functions over an abstract ordered field, and proofs
in Agda that they are universal approximators.

- **The networks** are mathematical objects, given by their weights:
  one hidden layer, deep, deep sets, message passing on graphs, and
  transformers with mean-pooling attention (`src/UAT/Net/`).
- **The theorems** say that a uniformly continuous target is
  approximated uniformly on a box, to every precision 1/(n + 1), by a
  network computed from the target's modulus of continuity.
- **The proofs are constructive** and hold in every Archimedean ordered
  Heyting field with a pseudo-ordered lattice
  ([agda-reals](https://github.com/cspollard/agda-reals)'
  `Data.Real.Abstract`). Every module is `--without-K --safe`, with no
  postulates. What else a theorem needs, such as Cauchy completeness, is
  one of its arguments.

| Theorem | Module | What it says |
|---|---|---|
| `relu-uat-all` | `UAT.Act.Shallow` | ReLU networks with one hidden layer are universal in every dimension |
| `relu-uat-box-log` | `UAT.ReLU.Box` | Deep ReLU networks with ⌈log₂(d + 1)⌉ + 1 hidden layers are universal in dimension d |
| `leshno` | `UAT.Act.Leshno` | For an activation that is uniformly continuous on every interval: universal if and only if it is not a polynomial (Leshno, Lin, Pinkus and Schocken; needs Cauchy completeness) |
| `continuous-uat` | `UAT.Act.Vector` | For such an activation that is not a polynomial: networks of every hidden depth ≥ 1 are universal, for targets with any number of outputs |
| `relu-deep-setsᵈ` | `UAT.SetD` | Deep sets are universal for symmetric targets |
| `relu-mpnn` | `UAT.Graph.MPNN` | Message-passing networks are universal for message-passing targets |
| `pair⇒affine` | `UAT.Pairs.Affine` | A uniformly continuous g on a box, with g(y₁) + g(y₂) depending only on y₁ + y₂, is affine |
| `embedder-affine` | `UAT.Pairs.Embedder` | An embedder whose image is a box and which is sufficient on sets of size 2 determines an affine statistic, if the statistic is uniformly continuous in the embedding (the embedder half of PAIRS; Wehenkel, Kagan, Heinrich and Pollard, 2026) |
| `joined-affine`, `network-affine` | `UAT.Pairs.Connected` | The same if the image only contains a box and the data are joined to it by chains of small steps, for example the data in a box of inputs of a uniformly continuous network |
| `every-posterior`, `pairs-to-sums` | `UAT.Pairs.Sizes` | Sufficiency on sets of size 2 gives it at every size, with no continuity of the statistic, if the image contains a box and the data are joined to it |
| `box-stable`, `pairs-stable` | `UAT.Pairs.StableBox`, `UAT.Pairs.StableChain` | An approximate form: if sums of a function over pairs with equal pools agree within δ, the function is within (2d − 1) δ of an affine function of the d outputs, on a box they fill; if they only contain a box and the data are joined to it by chains of bounded length, the same with a larger constant. So the error at size N grows at most linearly in N |
| `tuples-posterior`, `fold-box` | `UAT.Pairs.Tuples`, `UAT.Pairs.Fold` | If only the sums of m embeddings contain a box (and every m-tuple is joined to it), sufficiency at one size M ≥ 2m gives it at every size (`tuple-stable` in `UAT.Pairs.TuplesStable` is the approximate form); the sum map at m inputs has a box in its image if their Jacobians side by side have a right inverse |
| `one-more-exact`, `one-more-stable` | `UAT.Pairs.AnySizeExact`, `UAT.Pairs.AnySize` | One size M ≥ m + 1 is already enough, exactly or approximately, if the section of the box is steady (`Steady`: a small move of the sum can be made one datum at a time without leaving a larger box that is filled too) and the data are joined by short steps |
| `floor-constant`, `hidden-share`, `hidden-free`, `gap-bound` | `UAT.Pairs.FloorVariance`, `UAT.Pairs.FloorGap` | Why the paper's Figure 1 works, for a linear-Gaussian model: if all but a share ρ of the variance of the scores is linear in the outputs, the posterior variance from the pool is at most 1/(1 − ρ) times that from the data at every size N, so the mean KL for one coordinate is at most −½ log(1 − ρ). A hidden nuisance with uncorrelated scores costs nothing if the statistic for θ is linear in the outputs |
| `size-transfer`, `no-mismatch`, `mismatch-quarter`, `carries-loss`, `carries-free` | `UAT.Pairs.SizeTransfer`, `UAT.Pairs.SizeTransferLoss` | An embedder trained at size M and used at N, for a linear-Gaussian model with a hidden nuisance, one direction of θ at a time: with a flat prior on θ, and no mismatch of the sizes, twice the mean KL at N is at most (N/M)(e^{2κ} − 1), κ the mean KL at M. The mismatch is at most a quarter of what not knowing ψ adds to the variance at M; it is 0 if ψ has a flat prior or uncorrelated scores |
| `split-loss`, `split-transfer`, `same-loss` | `UAT.Pairs.SizeSplit` | In the same model, the embedder's loss at M is a part from the data and a leak, what its error sees of the parameters; from M to N only the leak grows by N/M relative to the posterior variance. With flat priors on θ and ψ the mean KL is the same at every size |
| `linear-free`, `linear-loss`, `any-model`, `any-model-loss` | `UAT.Pairs.Smooth` | In the same model, with a flat prior on θ and no mismatch, the mean KL at N is at most N/M times that at M. For any model, averaged over truths: D_N ≤ (N/M)(D_M + rem_M) + rem_N, where the remainders are hypotheses: how far the model is from a linear-Gaussian one at each truth |
| `between`, `better`, `efficient` | `UAT.Pairs.Sandwich` | For any model, any summary Z of the data and any n, with a hidden nuisance and one coordinate of θ: the mean KL from the posterior given the data to that given Z is between ½ log(u/v) − Ŝ and ½ log(u/v) + S, where v and u are the mean square errors from the data and from Z, and S and Ŝ say how far the posteriors are from normal ones of one width. So one summary is shown better than another. Hypotheses: a normal law has the largest entropy, Stam's inequality, and the KL as a difference of entropies; the marginal score has at most the efficient information, if it is the projection |
| `precision`, `ceiling`, `from-size`, `grows`, `bias` | `UAT.Pairs.LinearHead` | From one size to every other for any model with a hidden nuisance and one coordinate of θ, for outputs fitted with a head linear in the pool: the best linear estimate from n data has 1/u = 1/σ² + 1/(b + w/n) exactly, and twice the mean KL is at most log(P σ²) + log max(1, I(w + n b)). Only b grows with n: what the mean output has that is not linear in θ, a leak of the nuisance included. With b = 0 one bound does for every n; with b > 0 the loss of a normal head linear in the pool grows without limit as the data become precise. Hypotheses: Stam's inequality and the largest entropy (as for `between`), and P + n I at least the information |
| `blocks`, `coarse`, `pooled`, `reused`, `transferred` | `UAT.Pairs.AnyHead`, `UAT.Pairs.SmoothHead` | From size M to size N with any head at M, for any model with a hidden nuisance, one coordinate of θ and finitely many values of a datum. u is the mean square error of the head's estimate at M and b that of its mean given the truth. A head at N = (1 + n) M that sees the pool of each block of M data has twice the mean KL at most log(P σ²) + log max(1, I(u + n b)). A head that sees one pool has the like if the head at M is within δ of an affine one, or, with no such condition, if it is Lipschitz in the average output: the error at N is at most (1 + r) times its limit for infinitely many data plus (1 + 1/r) Λ V/N, and that limit is bounded by the error at M in the same way. Hypotheses as for `ceiling` |
| `shift`, `split`, `to-limit`, `from-limit`, `sharp` | `UAT.Pairs.CurvedHead` | Sharper for one pool, when the head is also within K times the squared distance of its tangent at the mean output of each truth: the mean square error at N is at most (√bias + K√W/M + K√W/N)² + Λ V/N, with bias the part of the error at M that averaging over data does not remove, V the mean variance of the outputs and W its mean square. The noise at M does not enter. It beats `transferred` when K is moderate, not when the head has to decode the data from the pool |
| `quality`, `from-loss`, `main` | `UAT.Pairs.Quality` | The pieces put together, for one coordinate of θ and a hidden nuisance: the loss at N = B·M from the loss at M, with any head at M. exp(2 D_N) ≤ J (v + (√mismatch + α√x + √gap)²), with x ≤ v_M (exp(2κ) − 1) and κ the loss at M; so the loss at N is at most S + ½ log(1 + (…)²/v) plus the error of the head trained at N, and κ at most the floor for k outputs plus the errors of training the embedder and the head at M. The mismatch is the model's alone; the gap is what one pool loses against one pool for each block. Data with finitely many values. Hypotheses: the largest entropy and Stam's inequality (as for `between`), and that the ideal estimates are posterior means |
| `quality`, `transport`, `regret-normal` | `UAT.Pairs.Feature` | The same for any head at M and at N and θ in any space, over abstract expectations: loss_N ≤ S + ½ (√mismatch + √(2λ (floor + e_φ)) + √gap)² + e_N. A loss is said by the Gibbs variational inequality, so no density, no largest entropy and no Stam is needed. `transport`: the loss of any head bounds the error of its means of the features of θ, with λ for the width of its tails. `regret-normal`: how a normal head loses when its mean moves. Hypotheses: the head at M has tails no wider than a normal law's, and some head at N has a loss of S plus half the squared distance of its means from the ideal ones (normal heads do). For real likelihoods with a hidden ψ, `law-mass`, `iid` and `floor-at` (`Stats.Pairs.QualityFloor`, `QualityIid`) are proved: the last gives floor = M ε². `kl-within` and `within-kl` (`Stats.Pairs.GibbsWithin`, `WithinGibbs`): this form of a loss is the KL divergence of real measures. `quality-kl` below puts them together |
| `quality-kl` | `Stats.Pairs.QualityKL` | **The quality of PAIRS for any real likelihood, any k, M and N = B·M, θ in any space, with a hidden nuisance ψ**: the mean KL from the true marginal posterior to a head trained at N on the frozen embedder is at most S + ½ (√mismatch + √(2λ (M ε² + e_φ)) + √gap)² + e_N. ε: what some embedder with k outputs attains per datum; e_φ and e_N: the excess losses of training at M and at N. mismatch, gap, S and λ are inputs, not bounded here. An example meets every hypothesis of the abstract `quality` (next row), none yet those of `quality-kl` itself |
| `quality-runs` | `Stats.Pairs.QualityRuns` | **Its mean and variance over training runs**, whatever the law of the runs. With e_N the loss of the trained head above the best one on the same embedder: E e_N ≤ E loss ≤ E e_N + E S + ½ (1 + w) E (√mismatch + √gap)² + (1 + 1/w) Λ (M ε² + E e_φ) for every w > 0, and the variances of the loss and of e_N bound each other up to a term from the means and variances of the same errors. Hypotheses as for `quality-kl` in every run, with one bound Λ for the width of the tails. The part over abstract runs is `UAT.Pairs.Runs`, with an example in `UAT.Pairs.RunsExample`. Not covered: the spread over data sets in one run |
| `rivals`, `chance`, `crossing`, `lines` | `Stats.Pairs.Rivals`, `UAT.Pairs.Rivals` | **When training end to end at N is better than PAIRS**, for any real likelihood with ψ hidden from both. star is the least loss with any embedder of k outputs, e_E what the rival loses above it, best the least loss on the embedder of PAIRS: PAIRS wins a run exactly when (best − star) + e_N < e_E. It wins on average if E e_N + budget < star + E e_E, with the budget of `quality-runs`, and does not if E e_E ≤ E e_N. The chance that it does not win is at most Var (difference)/δ² if it is better by δ on average. For any two methods, with losses and prices as parameters: at which budget the better one changes when errors fall as 1/cost, and when losses or costs grow linearly. Example: `UAT.Pairs.RivalsExample`. Not covered: a lower bound for the loss of a per-datum likelihood that sees ψ, but in the linear-Gaussian model |
| `exists-example` | `UAT.Pairs.FeatureExample` | A finite model that meets every hypothesis of `quality` in `UAT.Pairs.Feature` at once, with a hidden ψ and an embedder that loses information; every error but the gap is positive. It shows that the hypotheses are consistent, not that the bound is sharp: the bound is 0.86, the loss 0.064 |
| `three-errors`, `mean-law`, `variance-law`, `capacity` | `UAT.Pairs.ScalingMeans`, `UAT.Pairs.ScalingQuadratic`, `UAT.Pairs.ScalingSizes` | Finite bounds for scaling laws: the mean and mean square over training runs of the error at size N from those of the embedder, of the head trained at M and of the head trained at N, whatever their laws; the exact mean and variance of a quadratic loss; and only as many directions as θ has coordinates pay for a larger N, if the form is the large-size one |
| `eliminate`, `divergence`, `growth`, `reuse`, `retrained` | `UAT.Pairs.GaussianNuisance`, `UAT.Pairs.GaussianSizes`, `UAT.Pairs.GaussianRuns` | The linear-Gaussian model at every size, for heads whose log-density is off by a function linear in θ: profiling and every other functional that does not see a translation leave the same likelihood of θ; the divergence is exactly ½⟨e, S e⟩; the large-N law of the loss with its rate; the price of using at N a head trained at M ≤ N; and a new head at N has a mean loss that does not grow with N but for its own error |
| `share`, `cells`, `every-truth`, `misfit-limit`, `four-errors` | `UAT.Pairs.MisfitShare`, `UAT.Pairs.MisfitRuns` | Likelihoods with no sufficient statistic of fixed size, linear-Gaussian at each truth: if the outputs approximate the scores at every truth to ε² in mean square and a datum has information at least ι, the share they miss is at most ε²/ι at every truth and every N; histograms do so. Over training runs the misfit is a fourth error, at most ½κ(Nβ² + ε²) with β its bias |
| `embedder-loss`, `uniform-loss`, `pool-only`, `histogram-mean`, `grid-mean`, `trained-mean` | `Stats.Pairs.NearLinear`, `Stats.Pairs.NearLinearPool`, `Stats.Pairs.AnyEmbedder` | Any real likelihood and any embedder: if the log-likelihood of a datum is within ε ≤ ½ of a function linear in the outputs, some surrogate that sees only the pool has a mean KL divergence of at most N ε² (N times the mean square error) at every size N; for histograms, for grids and a Lipschitz log-likelihood, and for an embedder trained on pairs |
| `hidden-uniform`, `hidden-embedder`, `hidden-histogram`, `hidden-grid`, `hidden-trained`, `processing` | `Stats.Pairs.AnyEmbedderHidden`, `Stats.Pairs.Processing` | The same bound N ε² for the marginal posterior of θ with a hidden nuisance ψ, whose prior may depend on θ, if the log-likelihood is within ε at every (θ, ψ); from the fact that no function of the parameters increases a KL divergence |
| `head-loss`, `head-histogram`, `head-grid`, `head-trained`, `new-head` | `Stats.Pairs.HeadAtN`, `Stats.Pairs.NewHead` | A head trained at N, with a hidden nuisance and θ in any space: if its mean KL divergence from the posterior given the pool is κ, that from the true posterior of θ is at most N ε² + κ, for a log-likelihood within ε of linear in the outputs. Assumes that the posterior given the pool exists |
| `noBasis` | `UAT.Pairs.Basis` | No fixed k functions on [0, 1]ᵈ serve every model: some 1-Lipschitz T has sums that every affine function of their sums misses by a multiple of N, on some data set of each size N (needs that the order is decidable) |
| `strict⇒box` | `UAT.Pairs.Newton` | A map that is strictly differentiable at a point, with a derivative that has a right inverse, sends every neighbourhood of the point onto a box, with a section (Newton's iteration; needs Cauchy completeness) |
| `jacobian-affine`, `regular-affine`, `nonpoly-affine` | `UAT.Pairs.Network` | The image of a deep network contains a box, and sufficiency on sets of size 2 determines an affine statistic on the inputs sent into it. For general activations: if the Jacobian has a right inverse at one interior input; if σ′ vanishes nowhere and every weight matrix has a right inverse; or, for suitable biases, if σ is differentiable and no polynomial and the product of the weights has a right inverse |
| `continuous-affine` | `UAT.Pairs.Network` | The same for a σ that is only continuous and not constant, for example ReLU, for suitable biases, if every weight matrix has a right inverse. Assumes a total order (excluded middle) for the exact intermediate value theorem |
| `continuous-pooled` | `UAT.Pairs.Pooled` | One such network whose mean over a data set is within ε of the mean of the target, for data sets of every size N at once (the sum within N ε) |
| `linked-theorem`, `stably-linked-theorem` | `UAT.Exchange.Theorem` | Pooling in any commutative monoid: sufficiency on data sets of size ≤ d gives it at size n, if any two sets of size n with equal pools are linked by exchanges of at most d data (or are once the same data are added to both). For any posterior that respects adding the same data to two sets |
| `submonoid-linked`, `idempotent-linked`, `selective-linked`, `product-linked` | `UAT.Exchange.Linked`, `UAT.Exchange.Product` | Pairs are enough at every size if the embeddings form a submonoid, if the pool is idempotent and the embeddings closed under it, for every maximum on a total order, and for products of these |
| `small-sizes`, `one-size` | `UAT.Exchange.Settled` | The same with no statistic s: if data sets of the training sizes with the same answer keep it whatever data are added, an embedder that gives the answer there gives it at every linked size. The answer must be an equivalence, and for one training size cancellative |
| `one-size-minimal`, `small-sizes-minimal` | `UAT.Exchange.Minimal` | The same for what a head learns, with no property asked of it (a posterior with nuisance parameters integrated or profiled out): if a statistic s is minimal for it at the training size, the pool of the embedder determines that of s at every linked size |
| `box-sufficient` | `UAT.Exchange.Box` | Pairs are enough for sums in Aᵈ if the embeddings cover a box and the data are joined to it by small steps, with no continuity of the statistic |
| `criterion`, `size-one`, `finite-data`, `no-size` | `UAT.Exchange.SizeCriterion`, `UAT.Exchange.SizeFinite`, `UAT.Exchange.SizeExamples` | Which training sizes N are enough for every size: exactly those for which sets with equal pools are linked by exchanges of at most N data. N = 1 if the pool determines the embeddings up to order; some N if there are finitely many kinds of data; for some embedders of infinitely many, none |
| `wl-converse` | `UAT.Graph.GridNet` | A target with a modulus for colour refinement (1-WL) is approximated by message-passing targets |
| `relu-transformer-equivariant` | `UAT.Transformer.Equivariant` | Transformers are universal for equivariant targets |
| `relu-transformer-pos` | `UAT.Transformer.Positional` | With one-hot positions, for all targets on sequences of fixed length |

[UAT.md](UAT.md) gives the statements in full, the hypotheses, the
proof routes and what is open.

The library was split off from
[agda-mlir](https://github.com/cspollard/agda-mlir) on 2026-12-24, with
its history. The proofs that agda-mlir's compiled networks compute these
functions (`UAT.Link.*`) stay there. Comments and documents here
still mention agda-mlir's modules (`NN.*`, `Semantics.*`, …).

The directory `stats/` is a second library, `agda-nn-stats`, for what
needs both this one and [qbs](https://github.com/cspollard/qbs) (measures
and statistics, with excluded middle as a hypothesis). It has the whole
PAIRS theorem (`pairs-theorem` in `Stats.Pairs.Theorem`): for independent
data from an exponential family, with no nuisance parameter integrated
out, an embedder that is sufficient on sets of size 2 is sufficient on
sets of every size, if its values fill a box. The statistic need not be
continuous in them; it is affine in them if it is uniformly continuous and the
family is minimal (`statistic-affine`; `Stats.Pairs.Unseen` is a case that is
not continuous). The values need only contain a
box if the data are connected (`connected-pairs-theorem`), as when they
are a box of inputs on which the embedder is uniformly continuous
(`box-data-pairs-theorem`). If only sums of m values contain a box, as for
(x, x²), sufficiency at one size M ≥ 2m is enough (`tuple-pairs`,
`Stats.Pairs.Parabola`; for networks, `network-tuples`). PAIRS never reveals a nuisance to the
head, neither when the embedder is pretrained nor when the head is trained at size N, so its
target is the posterior with the nuisance integrated out. This
is treated in `Stats.Pairs.Marginal`: if the statistic s is minimal for the marginal
posterior of the parameter of interest at one size M ≥ 2m (a hypothesis), and the
embedder is sufficient for that posterior at M, its sums determine those of s at
every size (`marginal-sums`). The minimality is proved for a Gaussian with unknown
mean and its variance integrated out, where s = (x, x²) (`gauss-minimal`,
`Stats.Pairs.GaussNuisance`; if the variance is known Σx is enough, `gauss-known`;
`Stats.Pairs.GaussParabola` meets all the hypotheses). `Stats.Pairs.Profile` has the
same theorems for the profile likelihood, the nuisance maximised out (`profile-sums`),
with the minimality again proved for the Gaussian mean, every variance allowed
(`gauss-profile-minimal`, `Stats.Pairs.GaussProfile`),
and `Stats.NuisanceHead` both for a pool in any commutative monoid; for the maximum
all hypotheses are met in `Stats.MaxExample`. `Stats.Pairs.Network` proves
the theorem from size 2 for deep
networks of any widths and depth with general activations: for the given
biases if the Jacobian at one interior input has a right inverse
(`jacobian-pairs`), and for suitable biases if the activation is
differentiable and no polynomial and the product of the weights has a right
inverse (`nonpoly-pairs`). If every weight matrix has a right inverse, an
activation that is only continuous and not constant is enough, again for
suitable biases (`continuous-pairs`). Concrete cases: the logistic function
(`Stats.Pairs.Logistic`) and ReLU (`Stats.Pairs.ReLU`).
`Stats.Pairs.Universal` shows that sufficiently large networks are nearly
sufficient, for any activation that is continuous and no polynomial: if the
natural parameter is bounded by H in ℓ¹, the posterior from the pooled outputs of
one network is within KL 2 N H ε of the true one, in both directions, for every N
and every prior with a finite, positive evidence (`network-posteriors`). Nothing in `src/` depends on
it, so users of `agda-nn` do not need qbs.

The PAIRS argument itself needs no excluded middle and no measures. In `src/`,
`UAT.Pairs.Ratio` has it for likelihood ratios and any finite log-likelihood: an embedder
whose sums over pairs determine the ratios does so at every size (`box-sizes`,
`one-size`, `tuple-sizes`). `UAT.Pairs.RatioStable` has the approximate form,
`UAT.Pairs.TuplesRatio` that from sets of size M ≥ 2m, and `UAT.Pairs.RatioFail` the case where pairs fail. For exponential families
`Stats.Pairs.Ratios` proves that this agrees with sufficiency for posteriors.
`UAT.Exchange.Syntactic` and its neighbours have the categorical view: a sufficient
embedder is one through whose pool the answer factorises, and data sets modulo "same
answer whatever is added" are the terminal one (`terminal`). `Stats.NuisanceSettled` uses
this for a nuisance integrated or profiled out, with no minimal statistic to supply: it is
enough that data sets of the training sizes with the same answer keep it when data are
added, if every posterior can be normalised or every profile is positive and finite
(`marginal-small-settled`, `profile-small-settled`). `UAT.Pairs.RatioRestated` proves the
theorems for likelihood ratios again in this language, in fewer lines (`box-sizes′`), and
adds that the ratios are a homomorphism of the pool (`box-factor`) and linear in it
(`linear-ratios`).

For a readable tour of these results, with every theorem linked to its statement
and proof, see the guide [stats/Stats/Guide.lagda.md](stats/Stats/Guide.lagda.md)
(`make html`).
The workflow `.github/workflows/pages.yml` publishes the pages of `make html`
to GitHub Pages on every push to `main`: <https://cspollard.github.io/agda-nn/>
has links to the guide, to every module and to these documents.

`Stats.Pairs.Corollaries` weakens what training has to achieve: sufficiency at
one size M ≥ 2 under one prior is enough, if the prior gives a posterior at
that size and sees every parameter (`one-size-one-prior`). For a minimal family
and a statistic uniformly continuous in the embedding the statistic is then
affine in it, and any two such embedders are
related through it (`same-class`); one is an affine function of the other if its
matrix has a left inverse, so only if it has at most as many outputs as the
statistic. `Stats.Pairs.NetworkCorollaries` has this for the networks above.

`Stats.Pairs.Minimal` proves that the sum of the statistic of an exponential
family is minimal sufficient at every size, if the differences of the natural
parameter span (`corollary-2-if`, the "if" direction of the paper's Corollary 2;
an injective natural parameter is not enough, `identifiable-not-enough`).
`Stats.Pairs.MarginalFamily` has this with a nuisance integrated out, if the
marginal likelihood is an exponential family. The "only if" direction is false
with a nuisance: `Stats.Pairs.ConverseExample` has a model with a minimal
sufficient sum at every size whose marginal likelihood is no exponential family
at any size N ≥ 2, for any statistic (`counterexample`).

`Stats.Pairs.AlmostNull` starts from a head that gives the true posterior for
almost every data set of one size M ≥ 2, as the paper does. If the head is
continuous in the pooled embedding and the data have full support, the embedder
is sufficient at every size (`almost-pairs`). `Stats.Pairs.Perfect` starts from the
training loss itself: if the mean KL divergence from the true posterior to the head's
is 0 over simulated data sets of size M ≥ 2, the head is right for almost every one,
so the same conclusion holds (`perfect-pairs`).
`Stats.Pairs.TheoremOne` is the paper's Theorem 1 for any likelihood, with a nuisance that the head never sees: from a mean excess loss of 0 at one
size and a continuous head, sufficiency at every size and a statistic that is affine in the embedding (`theorem-1`).
The continuity is needed: `Stats.Pairs.MeasurableFail` has a head that is measurable and right almost everywhere on pairs, with an embedder that is not
sufficient on triples (`continuity-needed`). For an exponential family, `Stats.Pairs.UnboundedTheorem` derives the other continuity hypothesis, that of the
log marginal likelihood, from its finiteness near the data, also if the nuisance has no bounds (`theorem-1-unbounded`).
`Stats.Pairs.GaussTheorem` applies it to a Gaussian mean with its precision integrated out (`theorem-1-gauss`): of the model it asks only for unbounded means, a continuous x, and a precision that is
nonnegative, not constant and has an exponential moment, as 1 + E does for an exponential E (`gauss-unbounded-example`).
`Stats.Pairs.AlmostMarginalNull` is `almost-pairs` with a nuisance integrated out that the head never sees
(`almost-marginal-pairs`), if the marginal likelihood is continuous in the sum of the statistic; bounded natural
parameters are enough for that (`bounded-continuous`).

`Stats.Pairs.TrainedPairs` is an approximate form, for any finite log-likelihood.
If some head is within η of the true log-likelihood ratios on every pair, then for
every N one linear head has KL at most (N C η)² from the true posterior, and
data sets of size N with equal pools have close posteriors (`trained-pairs`). C is
explicit: it depends on the number of outputs and on how far the data are from a
box in the image of the embedder. An embedder nearly as good on pairs as any other
is nearly as good at every N (`Stats.Pairs.TrainedOptimal`, `near-optimal`). With
(1 + m)ᵈ outputs the best error is at most L/(1 + m), if the log-likelihood is L-Lipschitz in
d coordinates of the parameters or of the data (`Stats.Pairs.Rates`). Networks reach these
rates too, with no bound on their width (`Stats.Pairs.NetworkRates`). If only the
sums of m embeddings contain a box, the head must be within η on sets of one size
M ≥ 2m, and the bound on the KL is divided by m² (`Stats.Pairs.TuplesTrained`,
`trained-tuples`); `Stats.Pairs.TuplesExample` is the case x ↦ (x, x²). M ≥ m + 1 is
enough if small moves of the sum can be made one datum at a time
(`Stats.Pairs.AnySize`, `trained-any`).

`Stats.Pairs.AverageKL` needs only an average over the simulations. A normalised
surrogate, linear in the pool, whose log-likelihood has mean square error κ on
pairs has a posterior within N κ/2 of the true one, in mean KL, at every N
(`average-bound`). It asks for no box, but the surrogate may exceed the likelihood
by at most a factor e. `Stats.Pairs.AverageFreeKLAffine` has 2 N (1 + I R) κ for
heads of any form (`free-kl`), if the law of the embedding is regular; no law is
shown to be so yet.

`Stats.Pairs.LossTheorem` starts from the training loss. If the loss of a head linear in
the pool is within κ of the least possible on pairs, in the mean over simulations, then the
same head with a corrected intercept has mean KL at most 4 (1 + C²) N κ at every N
(`loss-sizes`). It asks that no parameter makes a datum more than C times as likely
as another does, and that the head is within a factor e of the true posterior on every pair.
`Stats.Pairs.Small` takes a head of any form, for finitely many parameters. If the mean KL
on pairs is at most κ and 64 κ < c η² m, the head is within η of the truth on every pair,
so `trained-pairs` applies (`small-loss`, `small-loss-pairs`). Here c is the least mass of a
true posterior, and around each pair the error moves by at most η/2 on a set of mass m.

`Stats.Pairs.PairsFail` shows that pairs can fail: the embedder (x, eˣ) is
sufficient for a normal law with unknown mean and variance at sizes 1 and 2 and at
no larger size (`sufficient-small`, `not-sufficient`).

`Stats.Pairs.Split` splits the error of a head, for finitely many parameters. The mean KL
divergence from the true posterior to the head's is what the embedder loses plus what the
head loses, so the best head is the posterior given the pool (`split-law`, `best-head`).
That this posterior exists is a hypothesis.

`Stats.Pairs.FinalRates` puts these together, for finitely many parameters. Let the training
loss on pairs be within κ of the least possible with (1 + n)ᵈ outputs, and let the head used at
size N have an excess loss of κ_N. If 64 ((2L/(1 + n))² + κ) < c η² m, its mean KL
divergence from the true posterior is at most (2 N C η)² + κ_N (`grid-final`,
`joined-final`), with C, c, η, m and L as above. That training reaches a given κ is not proved.
These bounds are for models with no nuisance. `Stats.Pairs.Hidden` has one for a nuisance ψ that is shared by the data set and
never shown to a head: with a small loss on θ at size M ≥ 2m, the mean KL divergence from the marginal posterior is at most
(N H ζ)² + κ_N (`hidden-final`). It assumes that the sum of the statistic is minimal at size M in a quantitative sense. Without some such
hypothesis an embedder can be right for θ on up to 2 data and wrong on 3 (`UAT.Pairs.HiddenFail`).
`Stats.Pairs.Nearly` has the same for a likelihood that is only within ε per datum of an exponential family, up to a function of the datum:
the bound is (N (H ζ + ε))² + κ_N (`nearly-hidden-final`), with the minimality asked of the family at 2e + 4Mε, for a width w ≥ 0.
`Stats.Pairs.NearlyExample` meets its hypotheses with ε > 0.
`Upstream.Field.Distance` treats such errors as a distance between log-weights up to a constant. Errors add over data and under composition, and a map that is
monotone and commutes with constants does not increase them: integrating ψ out is one (`marginal-topical`), taking the supremum over ψ another (`sup-topical`).
`Stats.Pairs.DistanceFinal` proves the bound at size N for a nearly exponential family from this (`distance-final`), without the family's own marginal likelihood at size N.
Both bounds also hold for random training: `Stats.Pairs.RandomJoined` and `RandomHiddenFinal` turn bounds on the mean losses over runs into
one that holds but for runs of small mass (`joined-high-probability`, `hidden-high-probability`), and one on the mean (`joined-mean`, `hidden-mean`).
`Stats.Pairs.NetworkFinal` compares the loss with that of networks only (`grid-net-final`).

`Stats.Join` goes from one training size to every size: a head exact at size N
on the joint posterior (of the nuisance too, which PAIRS does not train on) gives sufficiency in every sense at every size, if N is
enough for the model, as it is for all models when equal pools are linked by
exchanges of at most N data. `Stats.JoinExample` shows that no single N
serves all embeddings and models, even with three kinds of data.

## Requirements

- Agda 2.7.0.1, with standard-library 2.3 and agda-categories registered
  in `~/.agda/libraries`. Nothing here imports agda-categories, but
  agda-reals' library file depends on it. The build copies the two
  entries into a project-local `build/libraries` and never modifies
  `~/.agda/libraries`.
- agda-reals, as the pinned submodule `lib/agda-reals`, fetched
  automatically (`git submodule update --init`).
- [agda-build](https://github.com/cspollard/agda-build), as the pinned
  submodule `lib/agda-build`, which `make check` builds once (it needs GHC).
- For `stats/` only: qbs, as the pinned submodule `lib/qbs`. `git submodule
  update --init` is enough for both; do not use `--recursive`, since qbs's own
  submodule agda-reals would be a second copy.
- Python 3, for the check scripts.

To use the library from another one, put `agda-nn` on the `depend` line
of its `.agda-lib`, and register `agda-nn.agda-lib` and the libraries
above. Register agda-reals once, at the commit pinned here.

## Make targets

| Target | What it does |
|---|---|
| `make check` | Type-check everything (`src/AgdaNN/Everything.agda`), one Agda process per module ([agda-build](lib/agda-build/README.md), configured in [agda-build.conf](agda-build.conf)), each capped at 2 GB of heap; modules unchanged since they last checked, and whose imports are unchanged, are skipped. It prints the time of each module checked and lists those over 60 s. It checks out the submodules first. From cold, with agda-reals, it takes about 9 minutes |
| `make check-stats` | Type-check the library `stats/` and the modules of qbs that it imports, one Agda process per module ([scripts/check-each.py](scripts/check-each.py)), skipping what is unchanged. Not part of `make check`, and it keeps its own record, so it checks the modules of `src/` and agda-reals that it imports even after `make check`. From cold it takes about half an hour, much of it for qbs's modules |
| `make goals` | Type-check [stats/Goals.agda](stats/Goals.agda), which proves the main goals from the parts that are still open, and list those parts (none at present). It is the only module that may contain postulates ([docs/STYLE.md](docs/STYLE.md)), and is not part of `make check` or `make check-stats` |
| `make -s live F=FILE [T=SECONDS]` | Type-check one module in an Agda process that stays alive between calls ([scripts/live.py](scripts/live.py)), for the edits in between. The first call loads the imports; in a trial on `Stats.Pairs.Nearly` that took 32 s, and later calls 2 to 11 s. It lists holes and their types, and fails on them. The last word is that of `make check` and `make check-stats`. `make live-stop` ends the process, which also ends after 20 minutes without a call |
| `make html` | Write the site to `build/html/`: a landing page ([docs/index.md](docs/index.md)), the guide ([stats/Stats/Guide.lagda.md](stats/Stats/Guide.lagda.md)) and every module of both libraries as clickable HTML. Needs pandoc (`PANDOC=...`) |
| `make profile` | Type-check this library from scratch with per-module times, for a new baseline; `make check` already times the modules that changed |
| `make layout` | Check what the modules import (only the standard library, `Data.Real.*` and each other; in `stats/` also `QBS.*`), and that `AgdaNN.Everything` has those of `src/` all, and `Stats.Everything`, `Stats.EverythingTraining` and `Stats.EverythingLikelihood` those of `stats/` |
| `make upstream` | Check UPSTREAM.md against `src/Upstream/`: the import rule, every staged lemma listed and every row defined, none already in agda-reals |
| `make style` | No `with`, `rewrite`, `instance`, `postulate` or holes in `src/` and `stats/` (`Goals` may postulate), and `--safe` in every other module; seconds, no Agda |
| `make docs-check` | Links, module names and `make` targets in the documents, then `layout`, `style` and `upstream`; seconds, no Agda |
| `make test-harness` | `layout`, `style`, `docs-check` and the site's links (`make html`) reject what they are there to find, `check-each.py` skips only what is unchanged, and `live.py` calls nothing checked that is not |
| `make clean` | Remove `build/`, `_build/` and the `_build/` inside `stats/` |

Before every commit the checklist in
[docs/STYLE.md](docs/STYLE.md#before-committing) must pass.

## Layout

| Path | Contents |
|---|---|
| `src/UAT/` | The setting (`Base`, `Family`, `Series`), network models (`Net/`), piecewise-linear and polynomial approximation (`PL/`, `Poly/`), and the theorems for ReLU (`ReLU/`), general activations (`Act/`), deep sets (`Set`, `SetD`), graphs (`Graph/`), transformers (`Transformer/`) the PAIRS embedder theorem (`Pairs/`) and pooling in commutative monoids (`Exchange/`). `Base`, `PL/Lattice` and `Poly/Bernstein` re-export definitions that now live in agda-reals |
| `src/Upstream/` | Lemmas staged for agda-reals ([UPSTREAM.md](UPSTREAM.md)), in modules mirroring their targets |
| `src/AgdaNN/Everything.agda` | Imports every module |
| `lib/agda-reals/` | Submodule: constructive reals and abstract real structures |
| `stats/Stats/` | The library `agda-nn-stats` (`stats/agda-nn-stats.agda-lib`): the PAIRS theorem (`Pairs/`), from one training size to all sizes (`Join`, `JoinExample`, with the statements in `JoinStatements`), heads for the parameter of interest alone (`NuisanceHead`, `MaxExample`), and the Cauchy completeness of qbs's signed values (`Complete`) |
| `lib/qbs/` | Submodule for `stats/`: quasi-Borel spaces, measures and statistics |
| `test/`, `scripts/` | The checks behind the make targets |

[docs/STYLE.md](docs/STYLE.md) holds the rules for changes. The license
is [MIT](LICENSE).
