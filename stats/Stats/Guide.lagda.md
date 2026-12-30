<!--
The hidden code below is the module header; pandoc drops the comment, Agda reads it.
```agda
{-# OPTIONS --without-K --safe #-}
open import QBS.Classical using (LEM₁; lemOf)

module Stats.Guide (lem₁ : LEM₁) where
```
-->

# PAIRS in Agda: a guide to the headline results

This page explains the theorems of
[agda-nn](https://github.com/cspollard/agda-nn) about PAIRS (Wehenkel, Kagan,
Heinrich and Pollard, "It Just Takes Two",
[arXiv:2605.07972](https://arxiv.org/abs/2605.07972)). The [Prelude](#prelude) has the
words and symbols you need. The [Headlines](#headlines) state the main results in plain
words. Then each headline has a section with its assumptions, the idea of its proof, the variants and
the Agda code. The page is an Agda file, and it type-checks: every name links to its definition and proof.

## Prelude

**The method.** A network, the **embedder**, maps each observation to `k` numbers. The numbers of all observations in a
data set are added up; this sum is the **pool**. A second network, the **head**, reads the pool and returns a posterior.
PAIRS trains twice: the embedder with a first head on sets of at most 2 observations, then, with the
embedder frozen, a new head on pools of `N` observations. (The paper pools by the mean and passes `N` to the head. At a fixed
`N`, equal means and equal sums are the same thing.)

**The question.** The embedder is **sufficient at size `N`** if any two data sets of `N` observations with equal pools
have the same posterior. Then pooling loses nothing. Training sees small sets only. When is the embedder also
sufficient for large ones?

**Nuisance.** A model may have a parameter `ψ` that is not of interest, shared by the whole data set, such as
a calibration constant. PAIRS never shows `ψ` to a head, in either stage. So both heads learn the posterior of `θ` with `ψ`
integrated out, the **marginal posterior**.

| Symbol | Meaning |
|---|------------------|
| `θ`, `ψ` | The parameters of interest; the nuisance |
| `t⋆` | A statistic of the *model* whose sums are sufficient, such as `(x , x²)` for a normal law. Nobody trains it. |
| `tω` | The trained embedder, with `k` outputs |
| `M`, `N` | The size of the small training sets; the size at which the posterior is wanted |
| `m` | How many embeddings one must add for their sums to fill a box (below). Often `m = 1`. |
| `η`, `κ` | Errors after training: `η` on every training set, `κ` on average |
| KL | The Kullback–Leibler divergence between two posteriors |

**Three conditions** come up again and again.

* **Box.** The sums of `m` embeddings contain a box: a product of intervals, one for each output, however small. So the
  outputs can vary independently of each other. For a smooth embedder `m = 1` needs at least as many data dimensions as outputs.
* **Connected.** One can move from any observation to any other in small steps of the embedding.
* **Minimal.** The posterior at size `M` determines the sum of `t⋆`. This is needed when a nuisance is hidden.

The proofs about posteriors use excluded middle, as an explicit argument of this file. None of the results says that training finds a good embedder.

## Headlines

### 1. Exact at one small size means exact at every size

> If an embedder is sufficient on pairs, it is sufficient on data sets of every size.

*Holds if* the observations are independent given `θ`, the model is an exponential family, the embeddings contain a box and the data are
connected. If only the sums of `m` embeddings contain a box, train on sets of `2 m` in place of pairs.

→ [Details](#headline-1-exact-at-one-size-exact-at-every-size). Agda: [`connected-pairs-theorem`](Stats.Pairs.Theorem.html#connected-pairs-theorem),
[`tuple-pairs`](Stats.Pairs.Tuples.html#tuple-pairs).

### 2. The paper's Theorem 1: also with a hidden nuisance

> If the model has a sufficient statistic `t⋆`, and the embedder and a continuous head reach the least possible loss on sets of one size `M`, then
> the embedder is sufficient for `θ` at every size, and `t⋆` is an affine function of it.

*Holds for* any likelihood, with `ψ` never shown to the head, *if* `M ≥ 2 m`, `t⋆` is minimal at size `M`, the box and connectedness conditions hold, `t⋆` is bounded on the box, and some
continuity and support conditions hold.

→ [Details](#headline-2-the-papers-theorem-1-with-a-nuisance). Agda: [`theorem-1`](Stats.Pairs.TheoremOne.html#theorem-1).

### 3. Nearly exact at one small size means nearly exact at every size

> If a head is within `η` of the true log-likelihood ratios on every pair, then for every `N` a head that reads only the pool has a posterior within
> KL ≤ (2 N C η)² of the true one.

*Holds for* any finite log-likelihood without a nuisance, *if* every observation reaches, in at most `J` steps, a box of embeddings on which the ratios are bounded. The constant `C` is explicit in `J` and `k`. Sets of
size `M ≥ 2 m` do in place of pairs, and so does any `M ≥ m + 1` under one more condition on the box.

→ [Details](#headline-3-nearly-exact-at-one-size-nearly-exact-at-every-size). Agda: [`trained-pairs`](Stats.Pairs.TrainedPairs.html#trained-pairs),
[`trained-tuples`](Stats.Pairs.TuplesTrained.html#trained-tuples), [`trained-any`](Stats.Pairs.AnySize.html#trained-any).

### 4. The two training losses bound the error at size N

> The mean KL divergence from the true posterior to the trained head's, at size `N`, is at most (2 N C η)² + κN. The first term bounds what the embedder loses, the second what
> the head at size `N` loses.

Here `κN` is the excess loss of the head at size `N`, and `η` is any error allowed by the excess loss `κ` on pairs and by the number of outputs: small losses and many outputs make it small.
*Holds for* finitely many values of `θ`, *if* the conditions of headline 3 hold and the errors vary slowly with the data. With a hidden nuisance there is a bound of
the same form, if `t⋆` is minimal in a stronger sense. For random training both hold with high probability and on average, in terms of the mean losses.

→ [Details](#headline-4-from-the-training-losses-to-the-error-at-size-n). Agda: [`grid-final`](Stats.Pairs.FinalRates.html#grid-final),
[`hidden-final`](Stats.Pairs.Hidden.html#hidden-final), [`joined-mean`](Stats.Pairs.RandomJoined.html#joined-mean),
[`hidden-mean`](Stats.Pairs.RandomHiddenFinal.html#hidden-mean).

### 5. The error need not grow with N: the paper's Figure 1

> In a linear-Gaussian model, let `ρ` be the largest share of the statistic's variance that a linear function of the outputs fails to explain. Then at every size `N` the best head's mean KL
> divergence for one coordinate of `θ` is at most −½ log(1 − ρ).

*Holds for* any number of outputs, with no box, and also with a hidden nuisance `ψ` whose scores are uncorrelated with those of `θ`, as for the mean and covariance of a normal law. Then an embedder that has the
statistic for `θ` exactly loses nothing, however badly it describes `ψ`. For imperfect heads there are bounds at every `N` and `M`: the loss of a head trained at `M` and used at `N` can grow like `N/M`; that of a new head at `N` does not grow,
but for the head's own error. No sufficient statistic of fixed size is needed: it is enough that the outputs approximate the scores at every truth. For any real likelihood whose logarithm is within `ε ≤ ½` per datum of a linear function of the outputs, some pooled surrogate has a mean KL divergence of at most `N ε²`, for any prior and every `N`; with a hidden nuisance the same holds for the marginal posterior of `θ`, if the outputs serve the likelihood in `(θ, ψ)`. A head trained at `N` that is within `κ` of the posterior given the pool, in mean KL, is then within `N ε² + κ` of the true posterior of `θ`. The errors of both trainings can also be put into one bound for any real likelihood, any `k`, `M` and `N`, with `ψ` hidden ([below](#one-bound-with-the-errors-of-both-trainings)). That a smooth model behaves like a linear-Gaussian one at large `N` is *not* proved.

→ [Details](#headline-5-an-error-that-does-not-grow-with-n). Agda: [`floor-constant`](UAT.Pairs.FloorVariance.html#floor-constant), [`hidden-share`](UAT.Pairs.FloorVariance.html#hidden-share), [`hidden-free`](UAT.Pairs.FloorVariance.html#hidden-free), [`every-truth`](UAT.Pairs.MisfitShare.html#every-truth), [`uniform-loss`](Stats.Pairs.NearLinear.html#uniform-loss), [`hidden-uniform`](Stats.Pairs.AnyEmbedderHidden.html#hidden-uniform), [`head-loss`](Stats.Pairs.HeadAtN.html#head-loss), [`quality-kl`](Stats.Pairs.QualityKL.html#quality-kl).

### 6. Networks meet the conditions on the embedder

> For data in a box of inputs, the embeddings of a deep network contain a box and the data are connected, if its Jacobian has a right inverse at one input. And for each `N`,
> large enough networks are as close to sufficient as one likes.

*Holds for* smooth activations; there are versions for ReLU and other continuous ones, for suitable biases.

→ [Details](#headline-6-networks). Agda: [`jacobian-pairs`](Stats.Pairs.Network.html#jacobian-pairs),
[`network-posteriors`](Stats.Pairs.Universal.html#network-posteriors).

### 7. The conditions matter

> Without a box, an embedder can be sufficient on pairs and at no larger size. With a head that is only measurable, the paper's Theorem 1 fails. With a hidden nuisance, an
> embedder can be right on sets of 1 and 2 and wrong on 3.

→ [Details](#headline-7-what-cannot-be-dropped). Agda: [`not-sufficient`](Stats.Pairs.PairsFail.html#not-sufficient),
[`continuity-needed`](Stats.Pairs.MeasurableFail.html#continuity-needed), [`HiddenFail`](UAT.Pairs.HiddenFail.html).

**Where to go next.** [What is not proved](#what-is-not-proved) lists the gaps, [Checking this on a simulator](#checking-this-on-a-simulator) what you can test on your own embedder, and
[All results at a glance](#all-results-at-a-glance) every theorem with a link.

## The setting in Agda

Most results below share these assumptions. The theorems on imperfect training allow any finite
log-likelihood in place of an exponential family.

* **Excluded middle** is an argument of this file, `lem₁`, of type
  [`LEM₁`](QBS.Classical.html#LEM₁). It is not a postulate. It is used by
  [qbs](https://github.com/cspollard/qbs), the library of measures and
  statistics. Anyone who uses a result must supply `lem₁`.
* **Numbers** are qbs's signed values [`Sg`](QBS.Analysis.SignedOmega.html),
  its real numbers. A vector `Vec k` has `k` of them.
* **Data** have any type `D`. The statistic `t⋆` is a function `tstar : D → Vec k`
  and the embedder is `tω : D → Vec m`.
* **The model** is an exponential family over a parameter space `Θ`: a natural
  parameter `η` with `k` components and a log-partition `A-stat`. Both are
  finite at every parameter (`finη`, `finA`). The data are independent given
  `θ`.
* **A prior** is any s-finite measure on `Θ`. The **posterior** is the prior
  reweighted by the likelihood and normalised (the density form of Bayes'
  rule). [`SamePosterior`](QBS.Inference.PosteriorContrast.html#SamePosterior)
  compares two posteriors only when both can be normalised; otherwise it asks
  nothing.

```agda
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List)
open import Data.Nat.Base using (ℕ; _≤_; _+_)

open import QBS.Core using (QBS)
open import QBS.Continuous.Sample using (S)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedOrderTotal lem₁ using (_<S_)
```

## Headline 1: exact at one size, exact at every size

For models without a nuisance: `θ` stands for *all* parameters, and the observations are independent given `θ`. One could read `(θ , ψ)`
for `θ`, but then the heads would have to be trained on `ψ` too, and PAIRS does not do that.

### The theorem for pairs

*Theorem:* [`connected-pairs-theorem`](Stats.Pairs.Theorem.html#connected-pairs-theorem); the simplest form is [`pairs-theorem`](Stats.Pairs.Theorem.html#pairs-theorem).

**The question.** An embedder was trained on pairs of observations. Will its pool also
hold everything one needs to know about 50 observations?

**Assumptions.**

* The model is an exponential family, and the observations are independent given `θ`.
* The embedder is exactly sufficient on pairs: if two pairs have equal pools, they have the same posterior, under every prior.
* The embeddings contain a box: a product of intervals, one for each output, however small, each point of which is
  the embedding of some datum. So the outputs can vary independently of each other.
* The data are connected: one can move from any datum to any other in small steps of the embedding.

**Conclusion.** For every `N`, two data sets of `N` observations with equal pools have
the same posterior, under every prior. Pooling loses nothing.

**Why it is true.** A large data set can be changed two observations at a time, keeping their pool.
By assumption no such change affects the posterior. The box and the connectedness make sure that these changes
lead from any data set to any other with the same pool (if need be, after adding the same data to both).

**What it does not say.** It is about the embedder. The head trained on pairs reads pools of
pairs; for `N` observations one still needs a head for size `N`. And no trained network is
exact: for that see [headline 3](#headline-3-nearly-exact-at-one-size-nearly-exact-at-every-size).

### Pairs, in detail

[`SufficientAt`](Stats.Pairs.Theorem.html#SufficientAt) `N` says: for any two
data sets of `N` observations with equal sums of embeddings, the posteriors
agree under **every** prior.

[`pairs-theorem`](Stats.Pairs.Theorem.html#pairs-theorem) says that
`SufficientAt 2` implies `SufficientAt N` for every `N`. It asks that the
embeddings **fill a box**. A **box** is a product of intervals
`[ l i , u i ]`, here with `l i < u i`.
[`FillsBox`](Stats.Pairs.Affine.html#FillsBox) says that every embedding lies
in the box and every point of the box is the embedding of some datum. No
continuity of the statistic is asked.

The image of a trained network is rarely a box. Two weaker hypotheses do.

* The embeddings **contain** a box
  ([`ContainsBox`](Stats.Pairs.Affine.html#ContainsBox)) and the data are
  **connected** ([`ChainConnected`](Stats.Pairs.Affine.html#ChainConnected)):
  for every `n`, any two data are joined by finitely many steps, each moving
  the embedding by at most 1/(n+1). This is
  [`connected-pairs-theorem`](Stats.Pairs.Theorem.html#connected-pairs-theorem).
* The data are the points of a box and the embedder is uniformly continuous
  on it, as for a network on a box of inputs:
  [`box-data-pairs-theorem`](Stats.Pairs.Theorem.html#box-data-pairs-theorem).

```agda
open import Stats.Pairs.Affine lem₁ using (FillsBox; ContainsBox; ChainConnected; ContinuousIn)
open import Stats.Pairs.Theorem lem₁
  using (SufficientAt; Separates; pairs-theorem; connected-pairs-theorem; box-data-pairs-theorem; statistic-affine)
```

**What it says about the statistic.** Call the family **minimal** if
[`Separates`](Stats.Pairs.Theorem.html#Separates) holds: the differences
`η θ₀ − η θ₁` tell any two vectors apart. Then
[`statistic-affine`](Stats.Pairs.Theorem.html#statistic-affine) gives a matrix
`M` and a vector `b` with `t⋆ x ≃ M · tω x + b`
([`Affine`](QBS.Inference.PairsTheorem.html#Affine)). It asks for a filled box,
sufficiency on sets of 2, and a statistic that is uniformly continuous in the
embedding ([`ContinuousIn`](Stats.Pairs.Affine.html#ContinuousIn)). The
sufficiency is needed only under priors with two atoms. The continuity
hypothesis is real. Without it the embedder can drop a coordinate that no
posterior sees, and the statistic is then not a function of the embedding at
all: see [Unseen](Stats.Pairs.Unseen.html).

```agda
open import QBS.Inference.PairsTheorem using (module PairsTheorem)
open PairsTheorem lem₁ using (Affine)
open import Stats.Pairs.Unseen lem₁ using (unseen-discontinuous)
```

### More outputs than data dimensions

A scalar datum `x` with the embedding `(x , x²)` moves on a curve. The image
contains no box in the plane, so the theorems above do not apply. But sums of
two embeddings do fill a region with an interior.
[`tuple-pairs`](Stats.Pairs.Tuples.html#tuple-pairs) says: if the sums of `m`
embeddings contain a box
([`TupleBox`](Stats.Pairs.TupleStatements.html#TupleBox)), `1 ≤ m` and the data
are connected, then sufficiency at one size `M ≥ 2 m` gives every size. So one
trains on sets of `2 m`. [Parabola](Stats.Pairs.Parabola.html) does `(x , x²)`
on `[ −2 , 2 ]`: its image has no box
([`parabola-no-box`](Stats.Pairs.Parabola.html#parabola-no-box)), sums of two
have one, and sets of 4 are enough
([`parabola-theorem`](Stats.Pairs.Parabola.html#parabola-theorem)).

```agda
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox)
open import Stats.Pairs.Tuples lem₁ using (tuple-pairs; network-tuples; network-tuple-pairs)
open import Stats.Pairs.Parabola lem₁ using (parabola; parabola-no-box; parabola-theorem)
```

**One datum more than the box needs.** `M ≥ 2 m` is not needed if the box is *steady*: a small move of the sum can be made by
replacing one datum after the other, without leaving a larger box that the sums fill too
([`Steady`](UAT.Pairs.AnySizeStatements.html#Steady)). Then one size `M ≥ m + 1` gives every size
([`one-more-exact`](UAT.Pairs.AnySizeExact.html#one-more-exact), for the log-likelihood ratios). For `m = 1` every box is steady; for
`m > 1` no example is worked out yet.

### One training size and one prior are enough

Size 2 is not special. For an embedder that is `Regular` (below), sufficiency
at any one size `M ≥ 2` gives every size
([`one-size`](Stats.Pairs.Corollaries.html#one-size)). One prior is enough if
it is **proper** at size `M`: the posterior is defined for all data sets of
that size, and the prior sees every parameter
([`Proper`](Stats.Pairs.CorollaryStatements.html#Proper)). Together this is
[`one-size-one-prior`](Stats.Pairs.Corollaries.html#one-size-one-prior). The
hypotheses on the embedder are packed in
[`Regular`](Stats.Pairs.CorollaryStatements.html#Regular): a box in the image
that every datum is joined to by steps no longer than the box is wide.

[`same-class`](Stats.Pairs.Corollaries.html#same-class) compares two
embedders, each sufficient at its own size `M ≥ 2`. For a minimal family and a
statistic uniformly continuous in each embedding, the statistic is affine in
both. One embedder is then an affine function of the other if its matrix has a
left inverse. That needs at most as many outputs as the statistic has.

```agda
open import Stats.Pairs.CorollaryStatements lem₁ using (Regular; Proper; SufficientUnder; EverySize)
open import Stats.Pairs.Corollaries lem₁ using (one-size; one-size-one-prior; same-class)
```

### Almost every pair is enough

`SufficientAt 2` speaks of all pairs. A trained network is a **head** on top of
the embedder: for each pooled embedding it gives a log-weight on `Θ`. The most
one can hope for is that its posterior is right for almost every pair. That is
enough if the head is continuous in the pooled embedding
([`HeadContinuous`](Stats.Pairs.AlmostStatements.html#HeadContinuous)).

* If the head is right on a dense set of data sets of size `M`, it is right on
  all of them ([`dense-head`](Stats.Pairs.Almost.html#dense-head)). So the
  embedder is sufficient at size `M`, and with `M ≥ 2` and `Regular` at every
  size ([`dense-pairs`](Stats.Pairs.Almost.html#dense-pairs)).
* If the distribution of the data charges every neighbourhood, the complement
  of a null set is dense
  ([`null-dense`](Stats.Pairs.AlmostNull.html#null-dense)). This gives
  [`almost-pairs`](Stats.Pairs.AlmostNull.html#almost-pairs), and
  [`almost-one-prior-pairs`](Stats.Pairs.AlmostNull.html#almost-one-prior-pairs)
  for a head trained under one prior.

With a nuisance the same holds: see [Nuisance parameters](#nuisance-parameters).

**From the loss.** That the head is right almost everywhere need not be assumed. The training loss is,
up to a constant, the mean KL divergence from the true posterior to the head's.
[`perfect-pairs`](Stats.Pairs.Perfect.html#perfect-pairs) says: if this mean is 0 on data sets of one size `M ≥ 2`,
their distribution charges every neighbourhood, the head is continuous and the embedder is `Regular`, then the
embedder is sufficient at every size. Both posteriors must exist at every data set, and the prior must see every
parameter.

* The reason is [`kl-zero`](Stats.Pairs.PerfectGibbs.html#kl-zero): two probability measures whose divergence is 0 are equal.
* [`law-pairs`](Stats.Pairs.PerfectLaw.html#law-pairs) is the same for data drawn from the prior and the likelihood. There the
  divergence is shown to be a measurable function of the data set.
* [`PerfectExample`](Stats.Pairs.PerfectExample.html) meets all the hypotheses, with two parameters and a head and an embedder that
  are chosen exact. It does not show that training finds them.

## Headline 2: the paper's Theorem 1, with a nuisance

*Theorem:* [`theorem-1`](Stats.Pairs.TheoremOne.html#theorem-1); its type is [`TheoremOne`](Stats.Pairs.TheoremOneStatements.html#TheoremOne).
This is the version closest to the paper. It allows a nuisance `ψ`, and any likelihood.

**In one sentence.** If the model *has* a statistic `t⋆` whose sums are sufficient for `θ` at every size, and an embedder
`tω` is trained to zero excess loss on sets of one size `M`, then the sums of `tω` are sufficient for `θ` at every size too,
and `t⋆` is an affine function of `tω`.

**Two functions, not to be confused.**

* `t⋆` belongs to the **model**. The theorem *assumes* that it exists. Nobody trains it or needs to compute it.
* `tω` is the **trained embedder**. The theorem assumes that it does well at size `M` only, and *proves* that it is
  sufficient at every size.

### What the symbols mean

| Symbol | In the code | Meaning |
|-----|-----|--------------------|
| **The model** | | |
| `x` | `D` | One observation; `D` is the type of observations. |
| `θ` | `Θ` | The parameters of interest. |
| `ψ` | `Ψ` | The nuisance: one value shared by the whole data set, never shown to the head. |
| `L x (θ , ψ)` | `L-lik` | The likelihood of one observation. Given `(θ , ψ)`, the observations are independent. |
| `ρ θ` | `ρ` | The law of `ψ` given `θ`. It is fixed, and `ψ` is integrated out with it. |
| `t⋆` | `s` | The model's statistic, with `j` components. |
| **The training** | | |
| `tω` | `tω` | The embedder, with `n` outputs. |
| pool | `sumV` | The sum of the embeddings of a data set. |
| `q` | `q`, `finq` | The head. From the pool it computes a finite log-weight for each `θ`; its posterior is the prior times the exponential of this, normalised. |
| `M` | `M` | The size of the training sets. There is one such size. |
| `π` | `π` | The prior of `θ` used in training. |
| `P` | `P`, `𝒳`, `sets` | The law of the training sets. `𝒳` is the space it lives on, and `sets` turns a point of `𝒳` into `M` observations. |
| `loss` | `loss` | The *excess* loss at one training set: the KL divergence from the exact marginal posterior of `θ` to the head's, under `π`. The usual cross-entropy is this plus a term that does not depend on the network. |
| **The proof** | | |
| `N` | `N` | Any size, in the conclusion. |
| `m` | `m` | How many embeddings one must add for the sums to contain a box. If single embeddings contain a box, `m = 1`. |
| `Near k x y` | `Near` | "`x` and `y` are close, at precision `k`". You choose what close means for your data. |
| `A`, `b` | `W`, `b` | The matrix and the vector in `t⋆ x = A · tω x + b`. |

The **marginal posterior** is the posterior of `θ` with `ψ` integrated out. The **marginal likelihood** of a data set is its
likelihood with `ψ` integrated out; it still depends on `θ`.

*Letters change meaning between theorems.* Here `m` is a number of embeddings and `n` the number of outputs. In
[The setting in Agda](#the-setting-in-agda) and in the code of the theorems on pairs, `m` is the number of outputs. The code calls the
statistic `s` here and `tstar` there.

### What is assumed

**About the model.** These are properties of `t⋆` and the likelihood. Training has no influence on them.

| Assumption | What it is for | Can you check it? |
|------------|-------|-------|
| **`t⋆` is sufficient at every size** ([`MarginalSufficient`](Stats.Pairs.TheoremOneStatements.html#MarginalSufficient)): two data sets of equal size with equal sums of `t⋆` have the same marginal posterior, under every prior of `θ`. | It carries the result from `M` to every `N`. Without it, training at size `M` says nothing about other sizes. | By a calculation on the model, not from samples. |
| **`t⋆` is minimal at `M`** ([`MarginalMinimal`](Stats.Pairs.TheoremOneStatements.html#MarginalMinimal)): conversely, two data sets of size `M` with the same marginal posteriors have equal sums of `t⋆`. | It makes the pool of `tω` determine the sum of `t⋆`. | By a calculation on the model: see [When the statistic is minimal](#when-the-statistic-is-minimal). |
| **The marginal likelihood is continuous** ([`ContinuousMarginal`](Stats.Pairs.TheoremOneStatements.html#ContinuousMarginal)): at each `θ` it is positive and finite for every set of size `M`, and its logarithm is continuous in the data. | It carries "right at almost every data set" to "right at every data set". | For an exponential family it follows from a finiteness condition: see [below](#a-nuisance-without-bounds). |

**About the embedder.**

| Assumption | What it is for | Can you check it? |
|------------|-------|-------|
| **The sums of `m` embeddings contain a box** ([`TupleBox`](Stats.Pairs.TupleStatements.html#TupleBox)), with `m ≥ 1`: every point of some product of intervals, however small, is such a sum. | The outputs can then vary independently of each other. | Yes, for a smooth network: by the rank of a Jacobian ([Checking this on a simulator](#checking-this-on-a-simulator)). |
| **The data are connected** ([`ChainConnected`](Stats.Pairs.Affine.html#ChainConnected)): one can move between any two observations in steps that change the embedding as little as one likes. | It extends what is known on the box to all data. | It holds for a network on a box of inputs. It usually fails if the data have labels or counts. |
| **`t⋆` is bounded on the box** ([`BoundedOnBox`](Stats.Pairs.TheoremOneStatements.html#BoundedOnBox)): on the sets of `m` observations whose sum of embeddings lies in the box, the sum of `t⋆` is bounded. | It excludes wild additive functions, so that `t⋆` is affine in `tω`. | It holds if `t⋆` is bounded on the data. |
| **The embedder is continuous** ([`EmbedderContinuous`](Stats.Pairs.TheoremOneStatements.html#EmbedderContinuous)), for the chosen `Near`. | As for the marginal likelihood. | Yes, from the architecture. |

**About the training.**

| Assumption | What it is for | Can you check it? |
|------------|-------|-------|
| **`M ≥ 2 m`**. | Two groups of `m` observations can then be varied against each other. | Yes: you choose `M`. With `m = 1`, pairs are enough. |
| **The mean excess loss is 0** ([`Law`](Stats.Pairs.TheoremOneStatements.html#Law), [`LossIsKL`](Stats.Pairs.TheoremOneStatements.html#LossIsKL)): the mean is over `P`, at size `M` only. | So the head is right for almost every training set. | No. It is an ideal that no training reaches, and the usual loss does not show the excess. See [headline 4](#headline-4-from-the-training-losses-to-the-error-at-size-n). |
| **The training sets have full support** ([`FullSupport`](Stats.Pairs.TheoremOneStatements.html#FullSupport)): near every data set of size `M` there are others that `P` gives positive probability. | "Almost every" data set is then dense among all of them. | From the simulator. |
| **The prior sees every `θ`** ([`SeesOff`](Stats.Pairs.TheoremOneStatements.html#SeesOff)): `π` leaves out no `θ` at which the head's likelihood and the true one could differ. | The head is then right at every `θ`, not just at most. | From the prior. It holds if every `θ` has positive probability. |
| **The head is continuous in the pool** ([`HeadContinuous`](Stats.Pairs.AlmostStatements.html#HeadContinuous)), at each `θ`. | As for the marginal likelihood. | Yes, from the architecture. |

There is one more condition, on your choice of `Near`: close at a finer precision implies close at a coarser one
([`Decreasing`](Stats.Pairs.TheoremOneStatements.html#Decreasing)). [`Sizes`](Stats.Pairs.TheoremOneStatements.html#Sizes) and [`Continuity`](Stats.Pairs.TheoremOneStatements.html#Continuity) pack several of these assumptions together.

### What is proved

The conclusion, [`Everything`](Stats.Pairs.TheoremOneStatements.html#Everything), has three parts:

1. **`tω` is sufficient at every size `N`**: two data sets of `N` observations with equal pools have the same marginal
   posterior, under every prior of `θ`.
2. **The trained head is right for every data set of size `M`**, not just almost every one, and under every prior of `θ`, not just
   `π` ([`RightAt`](Stats.Pairs.TheoremOneStatements.html#RightAt)).
3. **`t⋆` is affine in `tω`**: `t⋆ x = A · tω x + b` for every observation `x`.

**Why it is true.**

1. A mean excess loss of 0 makes the head right for almost every set of size `M`. By continuity it is right for every one. So `tω`
   is sufficient at `M`.
2. `t⋆` is minimal at `M`, so at that size equal pools of `tω` give equal sums of `t⋆`.
3. The box and the connected data extend this to every size.
4. `t⋆` is sufficient at every size, so `tω` is too. And a bounded function that respects sums in this way is affine.

**What it does not say.**

* That a `t⋆` exists. This is a strong condition on the model.
* That training reaches a loss of 0, or what happens if it does not.
* That the head trained at size `M` can be used at another size. For that one needs a new head.

[`theorem-1-right`](Stats.Pairs.TheoremOne.html#theorem-1-right) is the same theorem for a head that is right for almost every training set, without
mentioning a loss. [`example`](Stats.Pairs.TheoremOneExample.html#example) meets all the assumptions at once in a
small model. There the embedder is the statistic itself, so it shows only that the assumptions do not exclude each other.

### A nuisance without bounds

For an exponential family in `(θ , ψ)` the continuity of the marginal likelihood need not be assumed.
[`theorem-1-unbounded`](Stats.Pairs.UnboundedTheorem.html#theorem-1-unbounded) is the theorem with these conditions in its place:

* **Finite at the corners** ([`CornerCondition`](Stats.Pairs.UnboundedStatements.html#CornerCondition)): take any `θ` and any data set of size `M`, and let `T` be its sum of the statistic. Around `T`
  there is a box, as small as you like, such that the marginal likelihood is finite at its corners. Here the marginal likelihood is seen as a function of `T`.
* **`ρ θ` has positive mass**, as every probability law has.
* **The statistic of the family is continuous** in the data.

The natural parameters may be unbounded in `ψ`. The condition limits how likely extreme values of `ψ` are. For a Gaussian with unknown precision, a law of the precision
with an exponential tail is enough (below). If the natural parameters are bounded in `ψ`, finite marginal likelihoods are enough
([`bounded-corner`](Stats.Pairs.UnboundedMarginal.html#bounded-corner)).

**A Gaussian mean with unknown precision.** [`theorem-1-gauss`](Stats.Pairs.GaussTheorem.html#theorem-1-gauss) is the theorem for data with density
`e^{−τ(x − θ)² − b}`, where `τ` and `b` depend on the nuisance `ψ`, and `ψ` has the same law `ρ` for every `θ`. Here `t⋆ x = (x , x²)`. That `t⋆` is minimal and sufficient, and that
the marginal likelihood is continuous, are now proved. What is assumed of the model is simpler:

* **The means are unbounded** in both directions ([`Unbounded`](Stats.Pairs.GaussNuisanceStatements.html#Unbounded)).
* **`τ ≥ 0`, and `τ` is not almost surely constant** ([`Spread`](Stats.Pairs.GaussNuisanceStatements.html#Spread)). If `τ` were known, `Σ x` would be enough, and `t⋆` not minimal.
* **An exponential tail** ([`ExpMoment`](Stats.Pairs.GaussTheoremStatements.html#ExpMoment)): `∫ e^{cτ − M b} dρ` is finite for some `c > 0`.
* **`x` is continuous** in the data.

The assumptions on the embedder, the head, the training sets and the prior of `θ` stay as they were. In particular the prior must see every `θ`, and now there are infinitely many.
The assumptions on `ρ` can be met with no bound on `τ`: [`gauss-unbounded-example`](Stats.Pairs.GaussTheoremExample.html#gauss-unbounded-example) has `τ = 1 + E`, where `E` has an
exponential law, and `e^{−2b} = τ`, as in the Gaussian density up to a constant factor. It is an example for `ρ` only: it comes with no embedder, head or training.

### How it differs from the paper

| | The paper | Here |
|----|------|------|
| `t⋆` is sufficient | at every size | at every size |
| `t⋆` is minimal | at every size | at `M` only |
| Sizes used in training | 1 and 2 | one size `M ≥ 2 m`; 2 if `m = 1` |
| Range of the embedder | the embeddings of single observations have an interior point | sums of `m` embeddings contain a box |
| Regularity | `t⋆` is continuous and `tω` is a quotient map | `t⋆` is bounded on the box; the data are connected |
| Support | the prior of `(θ , ψ)` and the law of `x` have full support | the training sets have full support; the prior sees every `θ` |
| The head | any measurable function | **continuous in the pool** |
| The marginal likelihood | no continuity is stated | **its logarithm is continuous in the data**; for an exponential family, finite near the data |
| The head in the conclusion | trained again at each `N`, it gives the posterior almost everywhere | the head trained at `M` is right on every set of size `M` |
| The pool | the mean, with `N` given to the head | the sum, at a fixed size |

The two rows in bold ask for more than the paper states, and most others ask for less. So neither theorem contains the other.
The paper too goes from almost every data set to every one by continuity. Here the continuity that this step uses is assumed
openly. It cannot be left out: see [headline 7](#headline-7-what-cannot-be-dropped).

```agda
open import Stats.Pairs.TheoremOneStatements lem₁
  using (TheoremOne; Sizes; Everything; MarginalSufficient; MarginalMinimal; BoundedOnBox; ContinuousMarginal;
         EmbedderContinuous; Decreasing; Continuity; Law; FullSupport; LossIsKL; SeesOff; RightAt)
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox)
open import Stats.Pairs.AlmostStatements lem₁ using (HeadContinuous)
open import Stats.Pairs.TheoremOne lem₁ using (theorem-1; theorem-1-right)
open import Stats.Pairs.TheoremOneExample lem₁ using (example)
open import Stats.Pairs.MeasurableFail using (continuity-needed)
open import Stats.Pairs.UnboundedStatements lem₁ using (CornerCondition)
open import Stats.Pairs.UnboundedTheorem lem₁ using (theorem-1-unbounded)
open import Stats.Pairs.GaussTheorem lem₁ using (theorem-1-gauss)
open import Stats.Pairs.UnboundedMarginal lem₁ using (bounded-corner)
open import Stats.Pairs.MeasurableFailMeasurable using (head-measurable)
```

### Nuisance parameters

A **nuisance** `ψ` is a parameter shared by the whole data set that one does
not care about. The parameters are `(θ , ψ)`. PAIRS does not reveal `ψ` to the
head, neither when the embedder is pretrained on small sets nor when the head is
trained at the final size `N`. A head trained for `θ` alone
learns less than the joint posterior. So the theorems of this section, and not those of headline 1, are the ones about
PAIRS with a nuisance. There are two ways to remove `ψ`. The
**marginal** posterior integrates it out. The **profile** likelihood maximises
over it.

In both cases there is a hypothesis to watch. The statistic `s` must be
**minimal** for what the head learns, at the training size `M`: data sets of
size `M` that give the same answer have equal sums of `s`. Removing `ψ` can
destroy this. It is a hypothesis of the theorems, not something they prove.

For the marginal posterior,
[`marginal-sums`](Stats.Pairs.Marginal.html#marginal-sums) says: if the sums of
`m` embeddings contain a box, the data are connected, `M ≥ 2 m`, `s` is
minimal at `M` and the embedder is sufficient for the marginal posterior at
`M`, then the pool determines the sum of `s` at every size. If `s` is the
statistic of the family, [`marginal-joint`](Stats.Pairs.Marginal.html#marginal-joint)
says the embedder is even sufficient for `(θ , ψ)` at every size. The priors
are a family `μs` that you choose.

**Almost every training set is enough here too.** In practice one can only hope that the head is right for almost every
simulated data set. [`almost-marginal-pairs`](Stats.Pairs.AlmostMarginalNull.html#almost-marginal-pairs) starts from that.

* *Assumptions on training.* For almost every data set of size `M ≥ 2 m`, the head on `θ` alone gives the posterior of `θ`
  with `ψ` integrated out, under each prior on two values of `θ`. The head is continuous in the pool, and the law of the
  simulated data sets charges every neighbourhood.
* *Assumptions on the embedder and the model.* Those of `marginal-joint` on the box, the connected data and the minimal statistic.
  Also, the logarithm of the likelihood with `ψ` integrated out is continuous in the sum of the statistic.
* *Conclusion.* The embedder is sufficient at every size, for `(θ , ψ)` and for `θ`. And the head is right for *every* data set of
  size `M`, under every prior of `θ` ([`almost-marginal`](Stats.Pairs.AlmostMarginalNull.html#almost-marginal)).

The new assumption, continuity, holds if for each `θ` the natural parameter is bounded in `ψ` and the integrated likelihood is
positive and finite ([`bounded-continuous`](Stats.Pairs.AlmostMarginalBounded.html#bounded-continuous)). One prior that sees every
`θ` can replace the priors on two values
([`almost-one-prior-marginal-pairs`](Stats.Pairs.AlmostMarginalNull.html#almost-one-prior-marginal-pairs)).
[AlmostMarginalExample](Stats.Pairs.AlmostMarginalExample.html) meets all hypotheses in a small model with two values each of `θ`
and `ψ`; its embedder is the statistic itself.

[`profile-sums`](Stats.Pairs.Profile.html#profile-sums) and
[`profile-joint`](Stats.Pairs.Profile.html#profile-joint) are the same for the
profile likelihood. No prior occurs.

```agda
open import Stats.Pairs.Marginal lem₁ using (marginal-sums; marginal-joint)
open import Stats.Pairs.Profile lem₁ using (profile-sums; profile-joint)
```

**The minimality can hold: a Gaussian with unknown mean and variance.** Here
the head is about the mean only, and the statistic is `(x , x²)`.

* Variance integrated out:
  [`gauss-minimal`](Stats.Pairs.GaussNuisance.html#gauss-minimal). It asks for
  means unbounded in both directions and one prior `ρ` on the nuisance (the
  priors on the mean are arbitrary) under which the variance is not almost
  surely constant, with a finiteness condition on `ρ` at the size used. If
  the variance is known, `Σx` alone is enough
  ([`gauss-known`](Stats.Pairs.GaussNuisance.html#gauss-known)).
* Variance profiled out:
  [`gauss-profile-minimal`](Stats.Pairs.GaussProfile.html#gauss-profile-minimal),
  at every size. It asks for unbounded means, the Gaussian normalisation of
  the density, and every variance allowed.

All hypotheses, the embedder included, are met together in
[GaussParabola](Stats.Pairs.GaussParabola.html) and
[GaussProfileExample](Stats.Pairs.GaussProfileExample.html). There the embedder
is `(x , x²)` itself, so the conclusion is no news. The point is that the
hypotheses do not exclude each other.

```agda
open import Stats.Pairs.GaussNuisance lem₁ using (gauss-minimal; gauss-known)
open import Stats.Pairs.GaussProfile lem₁ using (gauss-profile-minimal; gauss-profile-sums)
open import Stats.Pairs.GaussParabola lem₁ using () renaming (parabola-example to marginal-example)
```

### When the statistic is minimal

The paper's Corollary 2 says when minimality holds. Its "if" direction is
proved here. Take an exponential family in which the differences
`η θ₀ − η θ₁` **span**: every vector is a finite linear combination of them
([`Spans`](Stats.Pairs.MinimalStatements.html#Spans)). Then
[`corollary-2-if`](Stats.Pairs.Minimal.html#corollary-2-if) says that the sum
of the statistic is sufficient and minimal at every size. Spanning is the same
as the `Separates` used above
([`separates-spans`](Stats.Pairs.Minimal.html#separates-spans)).

The paper asks only that `η` is identifiable, that is, injective. That is not
enough. With `η θ = (φ θ , φ θ)` only the total of the two sums matters, so the
pair of sums is not minimal
([`identifiable-not-enough`](Stats.Pairs.MinimalExample.html#identifiable-not-enough)).
Conversely, spanning is needed whenever the sums contain a box
([`spanning-needed`](Stats.Pairs.Minimal.html#spanning-needed)).
A Gaussian family with unbounded means and two rates spans, with `(x , x²)` as statistic and embedder
([`gauss-parabola-example`](Stats.Pairs.MinimalExample.html#gauss-parabola-example)).

With a nuisance integrated out under a fixed prior, suppose the **marginal**
likelihood of `N` data is `h · exp (η′ θ · Σ s − A′ θ)`, where `h` depends on
the data only and `η′` spans
([`MarginalFamilyAt`](Stats.Pairs.MinimalStatements.html#MarginalFamilyAt)).
Then the sum of `s` is minimal and sufficient for the marginal posterior
([`family-minimal`](Stats.Pairs.MarginalFamily.html#family-minimal),
[`family-sufficient`](Stats.Pairs.MarginalFamily.html#family-sufficient)), so
the hypothesis of the previous section is met. If this holds at every size,
with the same `η′`, an embedder sufficient at one size `M ≥ 2 m` is sufficient
at every size
([`family-every-size`](Stats.Pairs.MarginalFamily.html#family-every-size)).
This is a strong hypothesis. The Gaussian with its variance integrated out is
minimal by another route. The only example of a marginal family so far is a
known variance ([KnownVariance](Stats.Pairs.KnownVariance.html)).

The "only if" direction says that a minimal sum forces an exponential family.
With a nuisance integrated out this is false
([`counterexample`](Stats.Pairs.ConverseExample.html#counterexample)). The data
are Gaussian with mean `θ ψ`, and `ψ` is 1 or 2 with equal weight. The sum of
the data is sufficient and minimal for `θ` at every size, so PAIRS applies. But
for `N ≥ 2` the marginal likelihood is no exponential family, whatever the
statistic ([`no-family`](Stats.Pairs.ConverseFamily.html#no-family)).

```agda
open import Stats.Pairs.MinimalStatements lem₁ using (Spans; MinimalAt; MarginalFamilyAt)
open import Stats.Pairs.Minimal lem₁ using (corollary-2-if; separates-spans; spanning-needed)
open import Stats.Pairs.MinimalExample lem₁ using (identifiable-not-enough)
open import Stats.Pairs.MarginalFamily lem₁ using (family-minimal; family-sufficient; family-every-size)
open import Stats.Pairs.KnownVariance lem₁ using (known-variance-family)
open import Stats.Pairs.ConverseFamily lem₁ using (no-family)
open import Stats.Pairs.ConverseExample lem₁ using (counterexample)
```

## Headline 3: nearly exact at one size, nearly exact at every size

For models without a nuisance.

### The theorem for pairs, in plain words

*Theorem:* [`trained-pairs`](Stats.Pairs.TrainedPairs.html#trained-pairs).

**The question.** The network is a little wrong on pairs. How wrong can the posterior be at size `N`?

**Assumptions.**

* Any model with a finite log-likelihood; no exponential family is needed.
* On **every** pair and for every `θ`, the trained head gives the log-likelihood ratio of `θ` to a
  fixed `θ₀` with an error of at most `η`. (From here on `η` is an error, not the natural parameter.)
* The embeddings contain a box on which the log-likelihood ratios are bounded, and every datum reaches the
  box in at most `J` steps, none longer than the box is wide.

**Conclusion.** There is a head for size `N` that reads only the pool and whose posterior is within

> KL ≤ (2 N C η)², with C = (2k − 1) + J (4k − 1) for an embedder with k outputs,

of the true posterior. This holds for every data set, every `N` and every prior for which the posterior exists.

**How to read it.** Each observation adds an error of at most `2 C η` to the log-likelihood, and `N` of them add up.
The bound is useful only while `2 N C η` is small. For example, with 2 outputs, all data in the box (`J = 0`, so `C = 3`)
and `N = 100`, a KL of at most 0.01 needs `η ≤ 1/6000`. It is a worst case; the real error can be much smaller.

### The bounds in detail

Suppose that some head is
within `η` of the true log-likelihood ratios on every pair, at every parameter
([`TrainedHead`](Stats.Pairs.TrainedStatements.html#TrainedHead)). The
log-likelihood of a datum may be any finite one, not only an exponential
family. As before, the embeddings must contain a box, on which the ratios are
bounded, and every datum must be joined to it, now in at most `J` steps.

* [`trained-pairs`](Stats.Pairs.TrainedPairs.html#trained-pairs) gives one head, a function of `N` and the
  pool, whose posterior is within KL `(N ε)²` of the true one, in both directions,
  for every `N`, data set and prior with positive, finite evidence. Here
  `ε = 2 ((2k − 1) + J (4k − 1)) η` for `k` outputs.
* It also bounds what the embedder loses: two data sets of `N` observations with
  equal pools have true posteriors within KL `(2 N ε)²`.
* [`in-box-pairs`](Stats.Pairs.TrainedPairs.html#in-box-pairs) has the smaller constant for an embedder whose
  image is a box, and [`linear-head`](Stats.Pairs.TrainedHead.html#linear-head) needs no box if the
  log-likelihood is already known to be nearly linear in the embedding.

* [`near-optimal`](Stats.Pairs.TrainedOptimal.html#near-optimal) compares with the best embedder. If some
  embedder describes each datum within `ε`, and the trained one is worse than it
  on pairs by at most `η`, the bounds above hold with `8 ε + η` for `2 η`.
* [`grid-rates`](Stats.Pairs.Rates.html#grid-rates) and [`histogram-rates`](Stats.Pairs.Rates.html#histogram-rates) make
  that `ε` explicit in the number of outputs. Let the log-likelihood be `L`-Lipschitz in `d` coordinates in `[0, 1]`, of the
  parameters or of the data. Then some embedder with `(1 + g)ᵈ` outputs has `ε = L / (1 + g)`. For the data it is a
  histogram. The rate is slow for large `d`, and it is an upper bound only: a trained embedder may need far fewer outputs.
* [`grid-net-rates`](Stats.Pairs.NetworkRates.html#grid-net-rates) and [`hat-net-rates`](Stats.Pairs.NetworkRates.html#hat-net-rates)
  compare only with networks, which reach the same `ε`: with `(1 + g)ᵈ` outputs and any activation that is not a polynomial for
  the parameters, and with `(2 + g)ᵖ` outputs and ReLU for data in `[0, 1]ᵖ`. Their width is not bounded.

For these the head must be within `η` on **every** pair.

**More outputs than data dimensions.** Then the embeddings contain no box, but the
sums of `m` of them may. [`trained-tuples`](Stats.Pairs.TuplesTrained.html#trained-tuples) asks for a head
within `η` on every set of one size `M ≥ 2 m`
([`TrainedAt`](Stats.Pairs.TuplesTrainedStatements.html#TrainedAt)), and for every `m`-tuple of data to be
joined to the box in at most `J` steps. The conclusions are those of `trained-pairs`, with
`ε = 2 ((2k − 1) + J (4k − 1)) η / m`. Data beyond `2 m` do not improve this bound; a larger `m` can.

[`trained-any`](Stats.Pairs.AnySize.html#trained-any) needs only `M ≥ m + 1`, with
`ε = 2 J ((4k − 2) m + 1) η`, where `J` now counts steps between single data. It asks for more of the box
([`Steady`](UAT.Pairs.AnySizeStatements.html#Steady)): a small move of the sum can be made by replacing one datum after
the other, without leaving a larger box that the sums fill too. For `m = 1` this asks for nothing new. It has not been
derived for networks yet. An exact head at one such size is exact at every size
([`one-more-exact`](UAT.Pairs.AnySizeExact.html#one-more-exact)).

[`parabola-trained`](Stats.Pairs.TuplesExample.html#parabola-trained) is the case `x ↦ (x , x²)` on `[ −2 , 2 ]`, from
sets of 4 or more: it applies to every log-likelihood whose ratios are bounded in `x`. There is one `J`
for all of them, but the proof does not give its value in digits.

## Headline 4: from the training losses to the error at size N

First, a small loss gives the error `η` of headline 3. Then the whole chain, from both losses to the posterior at size `N`.

### A small training loss is enough

*Theorem:* [`small-loss-pairs`](Stats.Pairs.Small.html#small-loss-pairs).

**The question.** Training does not control the error on every pair. It makes an average small: the mean, over simulated
pairs, of the KL divergence from the true posterior to the head's. Is that enough?

**Assumptions.** Those of [headline 3](#headline-3-nearly-exact-at-one-size-nearly-exact-at-every-size) on the embedder (box, steps) and some measurability. But instead of an error `η` on every pair:

* `θ` takes finitely many values;
* the mean KL divergence on pairs is at most `κ`;
* at almost every pair, every `θ` has a true posterior probability of at least `c`, and at most `e` times the head's;
* the head's error varies slowly: around every pair there are nearby pairs, of total probability at least `b`, on
  which the error changes by at most `η/2`.

**Conclusion.** If `64 κ < c η² b`, the error is at most `η` on every pair. So the bound of headline 3 applies.

**Why it is true.** If the error were large at one pair, it would be large on all its neighbours, and
then the average could not be small.

### The whole chain in one bound

*Theorem:* [`grid-final`](Stats.Pairs.FinalRates.html#grid-final), and [`grid-net-final`](Stats.Pairs.NetworkFinal.html#grid-net-final) for networks.

**The question.** The embedder is trained on pairs, then a new head is trained at size `N`. How far is the result from the
true posterior, in terms of how well both trainings went and of how many outputs an embedder may have?

**Assumptions.** Those of the last theorem, except that the loss itself is not assumed small. Instead:

* the log-likelihood of one datum changes slowly with `θ`: `θ` has `d` coordinates in `[0, 1]`, and the
  log-likelihood is Lipschitz in them with constant `L`;
* `κ` is the **excess** loss on pairs: the mean KL is at most `κ` above the least that any embedder with `(1 + g)ᵈ` outputs,
  with any head, can reach. (Precisely: above every bound that such an embedder and head can keep to at *all* pairs. This asks less.)
* `κN` is the excess loss at size `N`: how much worse the new head `q` is than the best head on this pool, as a mean KL divergence;
* the best head on the pool, that is, the true posterior given the pool only, exists.

**Conclusion.** Write `p` for the true posterior of the `N` observations. If `64 ((2 L / (1 + g))² + κ) < c η² b`, then

> E KL(p ‖ q) ≤ (2 N C η)² + κN,

with `C` as in headline 3. The mean is over data sets of size `N`.

**How to read it.** There are three sources of error. Too few outputs give `L / (1 + g)`, and imperfect training on pairs
gives `κ`. Together they fix how small `η` can be, and so the first term: what the *embedder* loses. The second term is what the
*head* at size `N` loses. More training of that head removes only the second term.

**What it does not say.** That training reaches any given `κ` or `κN`. How to measure them: the usual
cross-entropy loss also contains an unknown constant. And as in headline 3, the first term is a worst case that grows like `N²`.

### More on small losses

**On average.** Training makes an average small, over parameters from the prior
and data from the simulator. Let the surrogate for one datum be
`q θ x = p θ x · e^(− r θ x)`, a probability density for every `θ`.
[`average-bound`](Stats.Pairs.AverageKL.html#average-bound) says: if `(r θ x₁ + r θ x₂)²` has mean at most `κ`
on simulated pairs and `r ≥ −1`, then at every size `N` the posteriors of `p` and `q`
have mean KL at most `N κ / 2`. There is no box, and `N` replaces `N²`. If `log q` is
linear in the embedding, its posterior depends on the pool only
([`pool-posterior`](Stats.Pairs.AverageData.html#pool-posterior)). The condition `r ≥ −1` says that `q` is nowhere more
than `e` times `p`, and it can fail in the tails.

A head of any form is harder.
[`free-kl`](Stats.Pairs.AverageFreeKLAffine.html#free-kl) compares the likelihood ratios with an affine function
of the embedding, given by a formula. The surrogate built from it has mean KL at
most `2 N (1 + I R) κ`, again if `r ≥ −1` for it. Here `κ` is the head's mean square error on pairs, `I` bounds
the Fisher information of the law of the embedding, and `R` is its Poincaré
constant. These enter through a hypothesis,
[`Regular`](Stats.Pairs.AverageFreeStatements.html#Regular), that is not yet shown to hold for any law.

**From the training loss.** The loss used to train a posterior is, up to a constant,
the mean KL divergence from the true posterior to the head's. Let `κ` bound that mean on
pairs. [`loss-sizes`](Stats.Pairs.LossTheorem.html#loss-sizes) says: for a head linear in the pool, there is a
correction of the intercept, a function of `θ` only, after which the mean KL at every size `N`
is at most `4 (1 + C²) N κ`. The embedder and the slope stay as trained. The hypotheses
([`Loss`](Stats.Pairs.LossStatements.html#Loss)) are strong:

* no parameter makes a datum more than `C` times as likely as another parameter
  does. This fails for a Gaussian mean on the whole line; it can hold when
  data and parameters are bounded;
* the head's posterior density is within a factor `e` of the true one, both ways, at
  every pair and parameter, also at pairs of two equal data;
* the log of the ratio of the two evidences on pairs is given as a finite measurable
  function.

[`pair-kl`](Stats.Pairs.LossKL.html#pair-kl) shows that the loss in this theorem is the KL divergence between the
two posteriors, at almost every pair. The correction depends on the true
likelihood, and the theorem gives no way to estimate it from samples.
[`LossExample`](Stats.Pairs.LossExample.html) meets the hypotheses, in a case where the data say
nothing about `θ` and `κ = 0`.

**For a head of any form.** Let `θ` take finitely many values.
[`small-loss`](Stats.Pairs.Small.html#small-loss) says: if `64 κ < c η² b`, the head is within `η` of the true
log-likelihood ratio on *every* pair. Then
[`small-loss-pairs`](Stats.Pairs.Small.html#small-loss-pairs) gives the bound of `trained-pairs` at every size. The hypotheses
([`SmallLoss`](Stats.Pairs.SmallStatements.html#SmallLoss)):

* at almost every pair, each `θ` has true posterior mass at least `c`, and that mass is at most `e` times the head's;
* around every pair there is a set of pairs of mass at least `b` on which the error moves by at most `η/2`.
  [`modulus-balls`](Stats.Pairs.Small.html#modulus-balls) derives this from a modulus of continuity.

The step from a mean to every point is [`mean-to-uniform`](Stats.Pairs.SmallUniform.html#mean-to-uniform), which is about any
measure and any function. [`SmallExample`](Stats.Pairs.SmallExample.html) meets the hypotheses with a loss that is not 0, but
its head has the same error at all data, so it does not test that step.

### More on the whole chain

**What the embedder loses and what the head loses.** Take finitely many parameters. Let `p` be the true posterior, `r` the
posterior given the pool, and `q` any head.
[`split-law`](Stats.Pairs.Split.html#split-law) says
`E KL(p ‖ q) = E KL(p ‖ r) + E KL(r ‖ q)`, for data sets of any size. The first term does not depend on the head, so no better
training of the head removes it. The second is 0 for `q = r`, so `r` is the best head
([`best-head`](Stats.Pairs.Split.html#best-head)). Nothing need be finite. If the embedder is sufficient, the first term is 0
([`nothing-lost`](Stats.Pairs.Split.html#nothing-lost)); [`loses`](Stats.Pairs.SplitExample.html#loses) is a small example where
it is not. [`head-split`](Stats.Pairs.SplitModel.html#head-split) states it for a head whose weights are not normalised. That `r`
exists is a hypothesis, [`PoolPosterior`](Stats.Pairs.SplitStatements.html#PoolPosterior).

**All of it in one bound.** This is the bound for the whole chain above. Its general form,
[`joined-final`](Stats.Pairs.FinalRates.html#joined-final), compares the training loss with the least that any given number of outputs
allows, if those outputs can describe the log-likelihood of each datum within `ε`: the condition is `64 ((2 ε)² + κ) < c η² b`.
[`grid-final`](Stats.Pairs.FinalRates.html#grid-final) has `ε = L / (1 + g)` with `(1 + g)ᵈ` outputs, for `d` coordinates of the
parameters, and [`histogram-final`](Stats.Pairs.FinalRates.html#histogram-final) the same for the data.
[`grid-net-final`](Stats.Pairs.NetworkFinal.html#grid-net-final) compares the loss with that of networks only, and [`hat-net-final`](Stats.Pairs.NetworkFinal.html#hat-net-final) does so for ReLU networks and data in `[0, 1]ᵖ`. The trained embedder
itself may have any number `k` of outputs, and that `k` is the one in `C`.
[`FinalExample`](Stats.Pairs.FinalExample.html) meets all the hypotheses at every `N`, with a sufficient embedder: there the
first term is far larger than the true error. That training makes `κ` and `κN` small is not proved. Nor can they be read off from the
usual cross-entropy loss, which also contains the unknown entropy of the true posterior; only differences between heads can.

### With a nuisance, or a model that is nearly an exponential family

**With a nuisance that training does not observe.** Let one `ψ` be shared by the whole data set, and let no head see it, neither on small
sets nor at size `N`. [`hidden-final`](Stats.Pairs.Hidden.html#hidden-final) bounds the mean KL divergence from the marginal posterior of `θ` to
the head's by `(N H ζ)² + κN`, for finitely many `θ` and any law of `ψ`. Here `H` bounds the natural parameters, and `ζ = C w / m` is how far
the statistic is from an affine function of the embedder. The new hypothesis is
[`StrongMinimal`](Stats.Pairs.HiddenStatements.html#StrongMinimal): if two data sets of the training size have nearly the same marginal
likelihood ratios of `θ`, their sums of the statistic are within `w`. Some such hypothesis is needed:
[`HiddenFail`](UAT.Pairs.HiddenFail.html) has an embedder that is right for `θ` on up to 2 data and wrong on 3.
[`HiddenExample`](Stats.Pairs.HiddenExample.html) meets all the hypotheses at every `N`, with the statistic as embedder and an exact head.

The proof has three steps, each a theorem of its own:

1. [`set-loss`](Stats.Pairs.HiddenLoss.html#set-loss): a small mean loss on sets of size `M` makes the head right within some `e` on *every* such set, as `small-loss` does for pairs.
2. [`head-near`](Stats.Pairs.HiddenNear.html#head-near): if also `M ≥ 2 m` and `StrongMinimal` holds, the statistic is within `ζ` of an affine function of the embedder.
3. [`near-final`](Stats.Pairs.Hidden.html#near-final): from that alone, the bound `(N H ζ)² + κN` at every `N`. It does not ask how the embedder was trained.

**A model that is only nearly an exponential family.** Let the log-likelihood of each datum be within `ε`, at every `(θ , ψ)`, of that of the
family plus a function of the datum. [`nearly-hidden-final`](Stats.Pairs.Nearly.html#nearly-hidden-final) then gives `(N (H ζ + ε))² + κN`.
Training and the posteriors are those of the true model; `StrongMinimal` is asked of the family, for ratios within `2 e + 4 M ε`, with a width `w ≥ 0`.
[`NearlyExample`](Stats.Pairs.NearlyExample.html) meets all the hypotheses at every `N` with `ε > 0`. It does not show that the loss of its head
is not 0, or that `ψ` or the perturbation changes a posterior.

### How the errors add up

**Errors as a distance.** The steps of these proofs have a common form. Call two log-weights within `d` if they differ by at most `d` after a constant is added to
one of them ([`Near`](Upstream.Field.Distance.html#Near)); the constant does not matter, as posteriors are normalised. These distances add over data, and a map does
not increase them if it is monotone and commutes with adding a constant ([`topical-near`](Upstream.Field.Distance.html#topical-near)). Integrating `ψ` out is such a map
([`marginal-topical`](Stats.Pairs.Distance.html#marginal-topical)), and so is the supremum over `ψ`, where it exists ([`sup-topical`](UAT.Pairs.Metric.html#sup-topical)).
At the end a distance `e` gives a mean KL divergence of at most `e²` ([`kl-loss`](Stats.Pairs.Distance.html#kl-loss)).
[`distance-final`](Stats.Pairs.DistanceFinal.html#distance-final) is the bound at size `N` for a nearly exponential family, proved in this way. It does not need the family's own
marginal likelihood at size `N`. For the profile likelihood only the distance is proved, not a bound on a KL divergence.

### When training is random

**Random training.** Initial weights, simulated data and batches are random, so the losses are too. Suppose that the mean of the training
loss over runs is at most `K₁` (without a nuisance, of its excess over the least loss), that of the excess loss at size `N` at most `K₂`, and that the other hypotheses hold
except for runs of probability `v`. Then the bound for the whole chain, with `τ` in place of `κN`, holds except for runs of probability at most `v + K₁/κ + K₂/τ`:
[`joined-high-probability`](Stats.Pairs.RandomJoined.html#joined-high-probability) without a nuisance, and
[`hidden-high-probability`](Stats.Pairs.RandomHiddenFinal.html#hidden-high-probability) with one that training does not observe.
[`joined-mean`](Stats.Pairs.RandomJoined.html#joined-mean) and [`hidden-mean`](Stats.Pairs.RandomHiddenFinal.html#hidden-mean) bound the mean over runs,
if almost every run meets the hypotheses. No value of `K₁`, `K₂` or `v` is proved for any training method.

**Three errors, with any law.** Call `embedder` the loss at size `M` of the best head for the embedder, `headM` what the head trained at `M` adds to it, and `headN` what the head trained at `N` adds to the best head there. If going from `M` to `N`
multiplies the loss of the head trained at `M` by at most `c`, up to `rest`, then ([`three-errors`](UAT.Pairs.ScalingMeans.html#three-errors))

> `E loss ≤ c (E embedder + E headM) + E headN + E rest`,

and the mean square, so the variance, is at most `4 (c² (E embedder² + E headM²) + E headN² + E rest²)`. Nothing is assumed on the laws of the errors but that these means exist, so measured scaling laws can be put in.

**The mean and the variance over runs.** Near the optimum the KL divergence is a quadratic form `Q` in the error of the run, with a matrix that depends on the model and on `N` but not on the training. Its mean is that of the common error plus that of the spread
([`mean-law`](UAT.Pairs.ScalingQuadratic.html#mean-law)). Its variance is that for a normal law plus terms in the third and fourth moments ([`variance-law`](UAT.Pairs.ScalingQuadratic.html#variance-law)), and the normal part is at most twice the squared mean
([`spread-by-mean`](UAT.Pairs.ScalingSpread.html#spread-by-mean)). What the quadratic form leaves out enters by its mean and mean square ([`remainder-variance`](UAT.Pairs.ScalingMeans.html#remainder-variance)).
If the matrix at size `n` is `V + n Σ βₐ βₐᵀ` with `d` vectors `β`, only those `d` directions pay for a larger `N`, however many parameters the head has ([`capacity`](UAT.Pairs.ScalingSizes.html#capacity)).
That a model has such a matrix is a large-size limit, and is not proved.

## Headline 5: an error that does not grow with N

In the paper's Figure 1 the data are normal in the plane, `θ` is their mean, and their covariance is the hidden nuisance. The embedder has 128 outputs and is trained on sets of at most 2. A new head at each `N` then does well
up to `N = 10⁵`. The theorems of headlines 1 to 4 do not explain this. With 128 outputs and two data dimensions one needs `m ≥ 64` for a box, and the bounds of headlines 3 and 4 grow like `N²`, as
they allow for the worst data set.

### The model

The theorems here are about a **linear-Gaussian** model ([`Model`](UAT.Pairs.FloorStatements.html#Model)), the form that a smooth model is expected to take at large `N`. A datum has scores `T` for `θ` and `U` for `ψ`: how its log-likelihood
changes with each parameter. The posterior is normal, and its precision is that of the prior plus `N` times the covariance of the scores. From the pool one sees only the part of each score that is linear in the outputs `φ`: the
least-squares fit ([`Fitted`](UAT.Pairs.FloorStatements.html#Fitted)). It is the best one ([`fit-best`](UAT.Pairs.Floor.html#fit-best)), and the variance of a score is that of its fit plus that of the rest
([`fit-split`](UAT.Pairs.Floor.html#fit-split)). The outputs may be dependent, and there may be any number of them.

### What is proved

Take one coordinate `⟨c , θ⟩` with posterior variance `v` from the data and `u` from the pool. At **every** `N`:

| Assumption | Conclusion | Theorem |
|------|------|---|
| In every direction of `(θ , ψ)`, at most a share `ρ < 1` of the score's variance is not linear in `φ`. | `(1 − ρ) u ≤ v ≤ u` | [`floor-constant`](UAT.Pairs.FloorVariance.html#floor-constant) |
| The scores of `θ` and `ψ` are uncorrelated. The share is at most `ρ` for `θ`, and at most `ρ′ < 1` for `ψ`. | `(1 − ρ / (1 − ρ′)) u ≤ v ≤ u` | [`hidden-share`](UAT.Pairs.FloorVariance.html#hidden-share) |
| The scores are uncorrelated, and those of `θ` are linear in `φ`. | `v = u`, whatever happens to `ψ` | [`hidden-free`](UAT.Pairs.FloorVariance.html#hidden-free) |

The mean KL divergence from the posterior given the data to that given the pool is `½ log (u / v)` ([`mean-kl`](UAT.Pairs.FloorGap.html#mean-kl)). So it is at most `−½ log (1 − ρ)` in the first case
([`gap-bound`](UAT.Pairs.FloorGap.html#gap-bound)), and `ρ / (1 − ρ′)` replaces `ρ` in the second. In the third it is 0.

**From training at `M` to use at `N`.** The bounds above need the share `ρ`. If only the mean KL `κ` that the embedder loses at the training size `M` is known, then in the same model, with a flat prior on `θ` and for `N ≥ M`, the mean KL at `N` is at most `(N/M) · ½ (exp (2κ) − 1)`,
if `ψ` has a flat prior too or its scores are uncorrelated with those of `θ` ([`carries-free`](UAT.Pairs.SizeTransferLoss.html#carries-free)). Otherwise there is a second term: even an embedder that is perfect at `M` can lose something at `N`, but at most a quarter of what not knowing `ψ` adds to the variance at `M`
([`mismatch-quarter`](UAT.Pairs.SizeTransferLoss.html#mismatch-quarter), [`carries-loss`](UAT.Pairs.SizeTransferLoss.html#carries-loss)). The inequality behind both holds for any prior ([`size-transfer`](UAT.Pairs.SizeTransfer.html#size-transfer)).

**How this explains the figure.** For a normal law the scores of the mean and the covariance are uncorrelated, and the score of the mean is linear in `x`. So it is enough that `x` is a linear function of the 128
outputs; or nearly one, if `ρ` is small beside `1 − ρ′`, that is, if the outputs also describe `ψ` a little.

**Why it is true.** By Pythagoras the fit keeps at least a share `1 − ρ` of the variance of each score, so the pool gives at least `1 − ρ` of the precision that the data give. The factor is the same at every `N`.

**What it does not say.**

* That a smooth model is close to this one at large `N`. This is the Bernstein–von Mises theorem, with an error bound; it is assumed.
* Why training on pairs finds an embedder with a small `ρ`. Training does not enter. Numerically, 40 *untrained* random features already have a tiny `ρ` for `x`, so the figure alone may say little about training.
* Anything about several coordinates of `θ` at once, or about a head that is not the best one (but see the next section, for errors linear in `θ`). By [`split-law`](Stats.Pairs.Split.html#split-law) the head's own loss is added.

### Imperfect heads, at every N and M

Now let the head be imperfect: its log-density is off by `⟨θ , Σ e(xᵢ)⟩`, a function linear in `θ`, for any number of coordinates. The prior precision `P` is at most `π` times the information `I` of one datum.

* **The nuisance.** Take any way to remove `ψ` that commutes with adding a constant and does not see a translation of `ψ`. All of them leave the same likelihood of `θ`, up to a constant, at every `N` ([`eliminate`](UAT.Pairs.GaussianNuisance.html#eliminate)). The supremum is one
  ([`profile-invariant`](UAT.Pairs.GaussianNuisance.html#profile-invariant)), so this covers the profile likelihood. The marginal likelihood should be another; that is not proved here.
* **The divergence** is exactly `½ ⟨e , S e⟩`, for `e` the sum of the errors and `S` the posterior covariance ([`divergence`](UAT.Pairs.GaussianNuisance.html#divergence)).
* **Growth with `N`.** Let `b` be the mean of `e` over data at a given truth, and `V` its covariance. With `limit = ½ E (N ⟨b , I⁻¹ b⟩ + tr (I⁻¹ V))`, the loss lies between `N/(N + π) · limit` and `limit` ([`growth`](UAT.Pairs.GaussianSizes.html#growth)). So an error shared by all
  data costs a loss that grows like `N`, and one that averages out costs a constant.
* **A head trained at `M` and used at `N ≥ M`** has at most `(N/M)² (π + M)/(π + N)` times its loss at `M` ([`reuse`](UAT.Pairs.GaussianSizes.html#reuse)). If it has no bias at any truth, the factor is `(N/M) (π + M)/(π + N)`, at most `1 + π/M` ([`reuse-fair`](UAT.Pairs.GaussianSizes.html#reuse-fair)).
* **A new head at `N`**, as in PAIRS: the mean loss over runs is at most that second factor times the mean loss at `M` of an unbiased head for the embedder, plus the mean of what the new head's own error adds ([`retrained`](UAT.Pairs.GaussianRuns.html#retrained)). The head
  trained at `M` matters only through the embedder.

These heads also satisfy the hypotheses of [`three-errors`](UAT.Pairs.ScalingMeans.html#three-errors), with no rest ([`model-errors`](UAT.Pairs.GaussianRuns.html#model-errors)). The laws of the truth and of the data are arbitrary, so the simulation may be wrong; that enters as a bias.
If `ψ` has a prior of its own and is correlated with `θ`, the score that the head should learn changes with `N` ([`efficient`](UAT.Pairs.GaussianNuisance.html#efficient) is the case without a prior), and a head trained at `M` is biased at `N`. How much is not worked out.

### With no sufficient statistic

Many likelihoods have no sufficient statistic of fixed size; the Cauchy location model is one. Near a truth `t`, what matters about a datum is its **scores** at `t`, and these change with `t`. So one set of outputs `φ` has to approximate a whole family
of scores, as a Barron–Sheu basis approximates a family of densities. The model at each truth is still taken to be linear-Gaussian.

* **One share for all truths.** Suppose that at every truth each combination `z` of the scores is within `ε² ∣z∣²` in mean square of a linear function of `φ` ([`Close`](UAT.Pairs.MisfitStatements.html#Close)), and that one datum has information at least `ι` in every
  direction. Then `ρ = ε²/ι` bounds the share that `φ` misses ([`share`](UAT.Pairs.MisfitShare.html#share)). If `ρ < 1`, then `(1 − ρ) u ≤ v ≤ u` at every truth and every `N` ([`every-truth`](UAT.Pairs.MisfitShare.html#every-truth)), so the mean KL divergence for one coordinate is at most
  `−½ log (1 − ρ)`.
* **Histograms.** If `φ` tells the cell of a datum, and in each cell the scores at `t` stay within `ε` of a centre, then they are `Close` with that `ε²` ([`cells`](UAT.Pairs.MisfitShare.html#cells)).
* **The misfit in the bounds over runs.** Let `m` be what a fixed use of the outputs gets wrong on one datum, whatever the training. Let its mean square be at most `ε²`, the square of its mean at most `β²`, both at every truth, and the inverse
  information at most `κ`. Then its loss is at most `½ κ (N β² + ε²)` ([`misfit-limit`](UAT.Pairs.MisfitRuns.html#misfit-limit)). So a biased misfit costs up to `N ε²`, and one that averages out costs a constant.
* **All the errors together.** With a new head at `N`, for any `s, t ≥ 0` with `s t = 1`, the mean loss over runs is at most `(1 + t) c · E(embedder) + (1 + s) · ½ κ (N β² + ε²) + E(new head)` ([`four-errors`](UAT.Pairs.MisfitRuns.html#four-errors)). Here `embedder` is the loss at
  `M` of an unbiased head, from what training loses beyond the misfit, and `c ≤ 1 + π/M` is the factor above. The misfit is not multiplied by `c`.

For large `N` it therefore matters more that the misfit averages out than that it is small.

**For the real likelihood**, with nothing linear-Gaussian, there is a bound on average over data, for any embedder `φ` with outputs that are measurable. Write the log-likelihood of one datum as `s(θ, x) = a(θ) + b(x) + ⟨w(θ), φ(x)⟩ + e(θ, x)`,
with `|e| ≤ ε` and `2 ε ≤ 1`, and let the prior have mass 1.

* **The bound.** There is a surrogate density whose log is linear in `φ(x)`, such that the KL divergence from the true posterior to the surrogate's has a mean of at most `N E e²`, for every `N` ([`embedder-loss`](Stats.Pairs.NearLinear.html#embedder-loss), for `e²` integrable), and so at most `N ε²`
  ([`uniform-loss`](Stats.Pairs.NearLinear.html#uniform-loss)). The mean is over `θ` from the prior and `N` data from the likelihood. The surrogate's posterior depends on the data only through `N` and the pool ([`pool-only`](Stats.Pairs.NearLinearPool.html#pool-only)).
* **The idea.** Take `e` out of the likelihood and normalise: `q = p e^(−r)` with `r = e + log Z(θ)`. By the chain rule the mean divergence is at most `N E r`, and `log z ≤ z − 1` gives `E r ≤ E e²`, since the first order cancels.
* **Histograms.** If `s` varies by at most `ε` in `x` within each of `k` cells, their indicators give `N ε²` ([`histogram-mean`](Stats.Pairs.AnyEmbedder.html#histogram-mean)). If `s` is `L`-Lipschitz in `d` coordinates in `[0, 1]`, then `(1 + m)ᵈ` cells give `N (L/(1 + m))²`
  ([`grid-mean`](Stats.Pairs.AnyEmbedder.html#grid-mean)), if `2 L ≤ 1 + m`.
* **An embedder trained on pairs.** If some head is within `η` of the log-likelihood ratios on every pair, then under the hypotheses of `trained-pairs` the mean is at most `N C²`, with `C` its error per datum and `2 C ≤ 1` ([`trained-mean`](Stats.Pairs.AnyEmbedder.html#trained-mean)), against `(N C)²` for the worst data set.

**With a hidden nuisance.** Let `ψ` have a prior that may depend on `θ`, and let one `ψ` be shared by the whole data set. If the decomposition above holds with `(θ, ψ)` in place of `θ`, then the marginal posterior of `θ` has the same bound: mean KL at most `N ε²`, for a surrogate that sees only the pool
([`hidden-uniform`](Stats.Pairs.AnyEmbedderHidden.html#hidden-uniform), [`hidden-embedder`](Stats.Pairs.AnyEmbedderHidden.html#hidden-embedder); [`hidden-histogram`](Stats.Pairs.AnyEmbedderHidden.html#hidden-histogram), [`hidden-grid`](Stats.Pairs.AnyEmbedderHidden.html#hidden-grid), [`hidden-trained`](Stats.Pairs.AnyEmbedderHidden.html#hidden-trained)). The reason is that no function of the parameters can increase a KL divergence ([`processing`](Stats.Pairs.Processing.html#processing)), so a mean bound for `(θ, ψ)` is one for `θ`
([`marginal-mean`](Stats.Pairs.AnyEmbedderHidden.html#marginal-mean)). It is enough that the outputs serve `(θ, ψ)`, but not necessary: an embedder that is poor for `ψ` can still be good for `θ`. PAIRS shows `ψ` to no head, and that its training finds such outputs is not proved.

**With a head trained at `N`.** The bounds so far are for a surrogate that we construct. Now take any head that sees only the pool, and let `κ` be the mean KL divergence from the posterior given the pool to the head's. Then the head's mean KL divergence from the true posterior of `θ`, with `ψ` hidden, is at most `N ε² + κ`
([`head-loss`](Stats.Pairs.HeadAtN.html#head-loss); [`head-histogram`](Stats.Pairs.HeadAtN.html#head-histogram), [`head-grid`](Stats.Pairs.HeadAtN.html#head-grid), [`head-trained`](Stats.Pairs.HeadAtN.html#head-trained)). The first term is the embedder's, the second the head's, and `θ` may be in any space. The reason is general: a head loses at most what any other function of the pool loses, plus its own error
([`new-head`](Stats.Pairs.NewHead.html#new-head)). That the posterior given the pool exists is assumed. `κ` cannot be measured directly: it is how far the head's mean log-loss is above the least one for a function of the pool, which is proved for finitely many `θ` (`split-law`).

These bounds still grow with `N`, unlike the one for linear-Gaussian models.

### One bound with the errors of both trainings

Train an embedder with `k` outputs on sets of `M` data, freeze it, and train a new head on sets of `N = B·M` data. The nuisance `ψ` is integrated out and never shown to a network. For any real likelihood and
`θ` in any space, the mean KL divergence from the true marginal posterior of `θ` to the head is at most
([`quality-kl`](Stats.Pairs.QualityKL.html#quality-kl))

    S + ½ (√mismatch + √(2λ (M ε² + e_φ)) + √gap)² + e_N

* **`M ε²`** is what `k` outputs can do: *some* embedder, not the trained one, has the log-likelihood within `ε` per datum of a linear function of its outputs.
* **`e_φ`** is how much worse the trained embedder and its head at `M` are than the best with `k` outputs, and **`e_N`** how much worse the final head is than the best on the frozen embedder.
* **`λ`** is the price of going from `M` to `N`, typically at least about `N/M`. It says how wide the tails of the head at `M` are, which must be no wider than those of a normal law.
* **`mismatch`** compares the ideal estimate of the features of `θ` from all `N` data with the average of the ideal estimates from the blocks of `M`. Each block integrates `ψ` out by itself and uses the prior once.
* **`gap`** compares the average of the head's estimates over the blocks with the estimate that some head at `N` uses, which sees the total pool only. It is 0 if the head's estimate at `M` is affine in the pool.
* **`S`** is the loss of that head at `N` with ideal estimates: slack of the proof, not a loss that must occur.

*Why it holds.* A small KL divergence at `M` forces the head's estimates to be near the ideal ones ([`transport`](UAT.Pairs.Feature.html#transport)). Averages over blocks are no worse. So the frozen pool holds a good
estimate at `N`, some head uses it, and the best head is at least as good.

*Not proved:* that `mismatch`, `gap`, `S` or the errors of training are small.

*An example.* One finite model meets every hypothesis of the abstract form of the theorem at once
([`exists-example`](UAT.Pairs.FeatureExample.html#exists-example)): `θ` and a hidden `ψ` are signs, `M = 1`, `N = 2`, and the embedder drops part of what a datum says about `θ`. So the hypotheses are consistent. The bound is not sharp there: it is 0.86,
the loss is 0.064, and a head that ignores the data loses 0.12. There is no example yet for `quality-kl` itself, with real measures.

*Over training runs* ([`quality-runs`](Stats.Pairs.QualityRuns.html#quality-runs)). Training is random, so the errors differ from run to run. In each run the loss is exactly that of the *best* head on the embedder of that run plus `e_N`, what the trained head loses above it.
The first part is not negative, and the theorem bounds it. So for every `w > 0`, with `Λ` a bound for `λ` in all runs,

    E e_N ≤ E loss ≤ E e_N + E S + ½ (1 + w) E (√mismatch + √gap)² + (1 + 1/w) Λ (M ε² + E e_φ)

and the variances of the loss and of `e_N` bound each other up to a term made of the means and variances of the same errors. Nothing is assumed about their laws: put in your own model, or measured values. If the added terms are small, the loss has nearly the mean and the variance of `e_N`.
The loss is a mean over parameters and data sets, so this says nothing about its spread over data sets in one run.

### Or train everything at size N?

The alternative is to train an embedder with `k` outputs and a head together at size `N`, also with `ψ` hidden. Let `star` be the least loss with *any* embedder, `best` the least on the embedder that PAIRS brings from `M`, and `e_E` what the rival's training loses above `star`.
Then `star ≤ best`: with perfect training the rival is never worse. PAIRS can win only because it is easier to train, and it wins a run **exactly when** ([`rivals`](Stats.Pairs.Rivals.html#rivals))

    (best − star) + e_N < e_E

* *On average* PAIRS wins if `E e_N + budget < star + E e_E`, where the budget is all that the last section adds to `E e_N`. It does not win if `E e_E ≤ E e_N`.
* *The chance that it does not win a run* is at most the variance of the difference of the two losses over `δ²`, if it is better by `δ` on average ([`chance`](UAT.Pairs.Rivals.html#chance)).
* *At a given cost.* Say that errors fall as 1/cost: `x²` and `y²` over the cost of the two stages of PAIRS, `z²` over that of the rival, above floors `f₁` and `f₂` that no compute removes. Then PAIRS at its best split of a budget `C` is better exactly when `(f₁ − f₂) C < z² − (x + y)²` ([`crossing`](UAT.Pairs.Rivals.html#crossing)).
  So if PAIRS has the larger floor it can be better for small budgets only.

The last two hold for any two methods. *Not proved:* how large the errors of training are for real networks; and that PAIRS beats a likelihood of single data that is trained with `ψ` shown and integrated afterwards, which needs a lower bound for that method's loss. We have one for linear-Gaussian models only.

## Headline 6: networks

Here the data are the inputs in a box `[ a , b ]`, the embedder is a deep
network, and the conclusion is
[`PairsBox`](Stats.Pairs.Network.html#PairsBox): a box in the image for which,
for every exponential family and every statistic, sufficiency on sets of 2
gives every size. A point `x₀` strictly inside `[ a , b ]` is needed. Each
theorem has hypotheses on the weights, since with all weights zero a network
is constant.

* [`jacobian-pairs`](Stats.Pairs.Network.html#jacobian-pairs): for the given
  weights and biases, if the activation is uniformly continuous on every
  interval, has slopes at the pre-activations of `x₀`, and the Jacobian at `x₀` has a right inverse.
* [`nonpoly-pairs`](Stats.Pairs.Network.html#nonpoly-pairs): if the activation
  is differentiable and not a polynomial and the product of the weights has a
  right inverse. The biases are chosen by the theorem.
* [`continuous-pairs`](Stats.Pairs.Network.html#continuous-pairs): if the
  activation is only continuous and not constant and every weight matrix has a
  right inverse. Again the biases are chosen.
* ReLU ([`relu-pairs`](Stats.Pairs.ReLU.html#relu-pairs), biases chosen) and
  the logistic function
  ([`logistic-pairs`](Stats.Pairs.Logistic.html#logistic-pairs), any biases),
  with all weight matrices right-invertible.

For more outputs than inputs,
[`network-tuples`](Stats.Pairs.Tuples.html#network-tuples) gives the box in the
sums, from a right inverse of the Jacobians at `m` inputs side by side, and
[`network-tuple-pairs`](Stats.Pairs.Tuples.html#network-tuple-pairs) then
gives every size from one size `M ≥ 2 m`.

```agda
open import Stats.Pairs.Network lem₁ using (PairsBox; jacobian-pairs; nonpoly-pairs; continuous-pairs)
open import Stats.Pairs.ReLU lem₁ using (relu-pairs)
open import Stats.Pairs.Logistic lem₁ using (logistic-pairs)
open import Stats.Pairs.Universal lem₁ using (network-posteriors)
```

**Large networks are nearly sufficient.** The theorems above ask for an
exactly sufficient embedder.
[`network-posteriors`](Stats.Pairs.Universal.html#network-posteriors) does not.
Take a statistic `t⋆` that is uniformly continuous on a box, and an
activation that is uniformly continuous on every interval and not a
polynomial. For every `n` and every hidden depth of at least 1 there is one
network such that, for every family with this statistic whose natural
parameter is bounded by `H` in the sum of absolute values, the posterior from
the pooled outputs of `N` data is within KL `2 N H / (n+1)` of the true one,
in both directions. The prior must give a positive finite evidence. The
bound grows with `N`. Behind it is [`continuous-pooled`](UAT.Pairs.Pooled.html#continuous-pooled): the *mean* of one network's outputs over a data set is within
`1/(n+1)` of the mean of the target, in each component, for data sets of every size at once.

## Headline 7: what cannot be dropped

### The box

**Pairs can fail here.** Take normal data with unknown mean and variance and the
embedder `(x , eˣ)`. The sums over a pair give the pair up to order, so the
embedder is sufficient at sizes 1 and 2
([`sufficient-small`](Stats.Pairs.PairsFail.html#sufficient-small)). But `eˣ = 1 , 5 , 8`
and `eˣ = 2 , 2 , 10` have equal pools and different sums of squares. So it is
sufficient at no size `N ≥ 3`
([`not-sufficient`](Stats.Pairs.PairsFail.html#not-sufficient)). Perfect training on
pairs would not show this.

```agda
open import Stats.Pairs.PairsFail lem₁ using (sufficient-small; not-sufficient; no-box)
```

### The head's continuity

**The head's continuity cannot be dropped.** [`continuity-needed`](Stats.Pairs.MeasurableFail.html#continuity-needed) is a counterexample. The data lie in
`[0, 1]`, `tω x = x` and `t⋆ x = x²`. The law of the data is discrete: it charges countably many points, dense in `[0, 1]`, chosen so that the sum of two of them tells which two they are.
So a head can look up the pair, and be right for almost every single observation and almost every pair. It is measurable
([`head-measurable`](Stats.Pairs.MeasurableFailMeasurable.html#head-measurable)) but not continuous. All other assumptions hold, and also the paper's: `t⋆` is
sufficient and minimal at every size. But `1/4 + 1/4 + 1/4 = 0 + 0 + 3/4`, and these two sets of three have different posteriors. So `tω` is not sufficient at size 3, and
`t⋆` is not affine in `tω`. Such a head is a lookup table; a network with a continuous activation cannot be one. Whether the
assumption can be dropped if the data have a density is open.

### A minimal statistic, if the nuisance is hidden

[`HiddenFail`](UAT.Pairs.HiddenFail.html) has an embedder whose pool gives the exact marginal posterior of `θ` on sets of up to 2 observations, but not on sets of 3. Every number
is an embedding, so the box is there; what is missing is that the posterior on small sets determines the sum of the statistic. So `Minimal`, and
[`StrongMinimal`](Stats.Pairs.HiddenStatements.html#StrongMinimal) in the bound of [headline 4](#headline-4-from-the-training-losses-to-the-error-at-size-n), cannot simply be left out.

### An embedder that fits the model

[`noBasis`](UAT.Pairs.Basis.html#noBasis) says that no `k` functions fixed in advance, such as a histogram, serve every model. For data in `[0, 1]ᵈ` and any such functions there is a
statistic `T`, 1-Lipschitz, such that every head linear in their pool misses the sum of `T` by at least `N t` on some data set of size `N`, for every `N`. Here `t = 1 / (2 g)` where `(1 + g)ᵈ ≥ k + 2`,
so `t` falls only like `k` to the power `−1/d`. An embedder with one output, `T` itself, would be exact.

## More general forms

### Other pools

The pool need not be a sum. Let it be a product in any **commutative monoid**
`M`, such as the maximum. Two data sets with equal pools are **linked** by
exchanges of at most `d` data if one reaches the other by reordering, or by
replacing up to `d` of them by as many others with the same pool.
[`linked-theorem`](UAT.Exchange.Theorem.html#linked-theorem) says: if a
posterior is **congruent** up to size `d` (sets of size up to `d` with the same
posterior keep it when the same data are added to both), the embedder is
sufficient up to size `d`, and data sets of size `n` with equal pools are
linked, then it is sufficient at `n`.

**When exchanges of pairs link everything.** Then sets of size 2 are enough. This holds

* if the embeddings form a submonoid ([`submonoid-linked`](UAT.Exchange.Linked.html#submonoid-linked));
* if the pool is idempotent and the embeddings are closed under it ([`idempotent-linked`](UAT.Exchange.Linked.html#idempotent-linked)), and for
  every maximum on a total order ([`selective-linked`](UAT.Exchange.Linked.html#selective-linked));
* for two such pools side by side, such as two maxima ([`product-linked`](UAT.Exchange.Product.html#product-linked)).

For sums whose embeddings cover a box, with the data joined to it, they are stably linked
([`box-sufficient`](UAT.Exchange.Box.html#box-sufficient)). That is enough if common data can be cancelled, as for independent data.

**Which training sizes are enough?** Call a size `N` enough for an embedder if, for every congruent posterior, being sufficient up to `N` makes it
sufficient at every size. This is so *exactly if* any two data sets of equal size and pool are linked by exchanges of at most `N` data
([`criterion`](UAT.Exchange.SizeCriterion.html#criterion), with versions for posteriors that allow cancelling).

* `N = 1` is enough exactly if the pool determines the embeddings up to order ([`size-one`](UAT.Exchange.SizeCriterion.html#size-one)).
* With finitely many kinds of data some `N` is enough ([`finite-data`](UAT.Exchange.SizeFinite.html#finite-data)).
* With infinitely many there may be none ([`no-size`](UAT.Exchange.SizeExamples.html#no-size)).

A marginal or profile answer is not congruent. But equal sums, or pools, of a
minimal statistic are.
[`one-size-minimal`](UAT.Exchange.Minimal.html#one-size-minimal) asks nothing
of what the head learns: if a statistic `s` is minimal for it and the embedder
sufficient for it at one size `K ≥ d`, the pool of `s` can be cancelled, and
pools are **stably linked** (linked after adding the same data to both), then
the pool of the embedder determines that of `s` at every such size.
[`small-sizes-minimal`](UAT.Exchange.Minimal.html#small-sizes-minimal) drops
cancellation. It asks for minimality and sufficiency at all sizes up to `d`,
and for linked (not only stably linked) pools.
Note that the conclusion is about pools. That `s` is then enough to give the
head's answer is a separate hypothesis.

[NuisanceHead](Stats.NuisanceHead.html) states these for marginal and profile
heads. [MaxExample](Stats.MaxExample.html) meets the hypotheses with the
maximum as the pool.

```agda
open import UAT.Exchange.Theorem using (linked-theorem)
open import UAT.Exchange.Minimal using (one-size-minimal; small-sizes-minimal)
open import Stats.NuisanceHead lem₁ using (marginal-one-size; profile-one-size)
open import Stats.MaxExample lem₁ using (profile-for-embedder; marginal-for-embedder)
```

**Without a minimal statistic.** Finding `s` can be hard. Another hypothesis can
replace it. Call a size [`Settled`](UAT.Exchange.Settled.html#Settled) if any two data sets of that size with the
same answer for `θ` still have the same answer after adding any data to both. With a
nuisance this can fail: the added data may tell more about `ψ`, and so
separate sets that agreed.
[`marginal-small-settled`](Stats.NuisanceSettled.html#marginal-small-settled) says: if all sizes up to `d` are settled, the
embedder gives the marginal posterior at those sizes, and data sets of size `n` with
equal pools are linked, then it gives the marginal posterior at `n`.
[`marginal-one-settled`](Stats.NuisanceSettled.html#marginal-one-settled) needs one size `K ≥ d` only, but asks that added data can
be cancelled. [`profile-small-settled`](Stats.NuisanceSettled.html#profile-small-settled) and
[`profile-one-settled`](Stats.NuisanceSettled.html#profile-one-settled) are the same for the profile.

* Every data set must have a posterior of `θ` that can be normalised, or a profile
  that is positive and finite. Otherwise "same answer" is not transitive.
* A minimal statistic that is sufficient for the answer at every size gives the
  hypothesis ([`from-minimal`](UAT.Exchange.Settled.html#from-minimal)), so this asks no more of the head.
* The conclusion is about `θ`. It does not say that the embedder is sufficient for
  `(θ , ψ)`.
* No example with a nuisance is worked out yet.

```agda
open import UAT.Exchange.Settled using (Settled; from-minimal; cancel-minimal)
open import Stats.NuisanceSettled lem₁
  using (marginal-small-settled; marginal-one-settled; profile-small-settled; profile-one-settled)
```

**From one size to every size.** [`join`](Stats.Join.html#join) combines these.
The likelihoods are positive and independent. A head for all parameters is
exact at one size `N`, under one prior that sees every point. And `N` is large
enough for the embedder: any two data sets of equal size and pool are linked,
after copying each a number of times, by exchanges of at most `N` data. Then
the embedder is sufficient in every sense at every size: equal posteriors and
marginal posteriors under every prior, equal profile likelihood ratios, and a
factorisation of the likelihood. If there is a nuisance, this is not PAIRS: the head here must be trained on `ψ` too. No single `N` serves all embeddings and
models, even with three kinds of data
([`not-enough`](Stats.JoinExample.html#not-enough)).

```agda
open import Stats.Join lem₁ using (join)
open import Stats.JoinExample lem₁ using (not-enough)
```

### Without excluded middle or priors

The theorem on pairs speaks of posteriors, so it needs measures, and qbs builds
those with excluded middle. The argument itself does not.
[RatioStatements](UAT.Pairs.RatioStatements.html) states it for **likelihood
ratios**, over any ordered field, for any type of parameters and any finite
log-likelihood. An embedder is
[`Sufficient`](UAT.Pairs.RatioStatements.html#Sufficient) at `N` if data sets of
size `N` with equal pools have the same log-likelihood ratio between any two
parameters. No prior, measure or exponential family is mentioned.

* [`box-sizes`](UAT.Pairs.Ratio.html#box-sizes): sufficient on pairs gives sufficient at every
  size, if the embeddings contain a box and every datum is joined to it.
  [`one-size`](UAT.Pairs.Ratio.html#one-size) and [`tuple-sizes`](UAT.Pairs.Ratio.html#tuple-sizes) start from one larger size.
* [`trained-pairs`](UAT.Pairs.RatioStable.html#trained-pairs) is the approximate form, and
  [`trained-tuples`](UAT.Pairs.TuplesRatio.html#trained-tuples) starts from sets of size `M ≥ 2 m`.
  Both rest on a fact about functions: if the sums of a function over pairs with equal pools agree within `δ`, and it is bounded on the box, the function is within a multiple
  of `δ` of an affine function of the embedding ([`box-stable`](UAT.Pairs.StableBox.html#box-stable), [`pairs-stable`](UAT.Pairs.StableChain.html#pairs-stable)).
* [`exp-large-sizes`](UAT.Pairs.RatioFail.html#exp-large-sizes) is the case `(x , eˣ)` where pairs fail.
* [`active-sizes`](UAT.Pairs.Active.html#active-sizes): for a ReLU network, biases that keep every unit
  active are enough, if the product of the weights has a right inverse.

For an exponential family the two versions agree at every size:
[`here⇒sufficient`](Stats.Pairs.Ratios.html#here⇒sufficient) and
[`sufficient⇒here`](Stats.Pairs.Ratios.html#sufficient⇒here).

```agda
import UAT.Pairs.Ratio
import UAT.Pairs.RatioStable
import UAT.Pairs.TuplesRatio
import UAT.Pairs.RatioFail
import UAT.Pairs.Active
open import Stats.Pairs.Ratios lem₁ using (here⇒sufficient; sufficient⇒here)
```

### Sufficiency as a factorisation

Data sets, up to order, form the **free commutative monoid** on the data: an
embedder into a commutative monoid extends to them in one way, and that is the
pool ([`free`](UAT.Exchange.Free.html#free)). Let `P` be any answer that ignores the order of the data,
such as a posterior or a profile likelihood ratio.

* An embedder is sufficient at `N` exactly if `P` **factorises** through the image
  of the pool at size `N` ([`factors-iff`](UAT.Exchange.Factor.html#factors-iff)), and the factor is unique.
* Call two data sets equivalent if they have the same size and the same answer
  whatever data are added to both. This is the largest congruence that keeps
  size and answer ([`largest`](UAT.Exchange.Syntactic.html#largest)).
* The data sets modulo this equivalence form a commutative monoid, and it is the
  **terminal** sufficient embedder: the pool, with the size, of every sufficient
  embedder maps to it by exactly one homomorphism
  ([`terminal`](UAT.Exchange.Syntactic.html#terminal)). This is the minimal sufficient statistic, for any
  answer.
* PAIRS says when the relation "same size and pool" is generated by data sets of
  size at most 2 ([`generated`](UAT.Exchange.Generated.html#generated),
  [`factorisation-theorem`](UAT.Exchange.Generated.html#factorisation-theorem)).

[`pairs-factor`](UAT.Pairs.RatioFactor.html#pairs-factor) puts the two sections together, with the likelihood
ratios as the answer. Whether the factor is measurable is open.

**The theorem on pairs in two halves.** For independent data the log-likelihood ratios add up,
so they are a homomorphism from data sets to a group. Then the proof has two parts.

1. *About the embedder only.* If its image contains a box and the data are joined to it, the
   pairs with equal pools **generate** all data sets with equal size and pool, up to
   removing common data ([`box-generates`](UAT.Pairs.RatioRestated.html#box-generates)). This is the hard part.
2. *Algebra.* Two homomorphisms that agree on generators agree. So ratios that are right
   on pairs are right at every size ([`agree-at`](UAT.Exchange.RestatedProofs.html#agree-at)).

Larger training sets change only the size of the generators:
[`box-sizes′`](UAT.Pairs.RatioRestated.html#box-sizes′), [`one-size′`](UAT.Pairs.RatioRestated.html#one-size′) and
[`tuple-sizes′`](UAT.Pairs.RatioRestated.html#tuple-sizes′) have the same two-line proof. There is more to say:

* the ratios are given by exactly one homomorphism from the pools, with the size
  ([`box-factor`](UAT.Pairs.RatioRestated.html#box-factor)), and it is linear if the ratios are bounded on the box
  ([`linear-ratios`](UAT.Pairs.RatioRestated.html#linear-ratios));
* two embedders that are sufficient and minimal have isomorphic images
  ([`same-images`](UAT.Exchange.RestatedProofs.html#same-images));
* pairs fail for `(x , eˣ)` because they do not generate the data sets of any size `N ≥ 3`
  ([`exp-not-linked`](UAT.Pairs.RatioRestated.html#exp-not-linked)).

This does not cover marginal posteriors and profiles, which are not homomorphisms, or approximate
heads, as "nearly equal" is not an equivalence.

```agda
import UAT.Exchange.Free
import UAT.Exchange.Factor
import UAT.Exchange.Syntactic
import UAT.Exchange.Generated
import UAT.Pairs.RatioFactor
import UAT.Exchange.RestatedProofs
import UAT.Pairs.RatioRestated
```

## Using the theorems

### How to use it

Give the family, the statistic, the embedder and its hypotheses as module
parameters. Then apply the theorem. Here `pairs` is what training on pairs
must deliver.

```agda
module Recipe
  {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
  {D : Set} (tstar : D → Vec k) {m : ℕ} (tω : D → Vec m)
  (l u : Vec m) (l<u : ∀ i → l i <S u i) (box : ContainsBox tω l u) (connected : ChainConnected tω)
  (pairs : SufficientAt {Θ} η A-stat finη finA tstar tω 2)
  where

  every-size : ∀ N → SufficientAt {Θ} η A-stat finη finA tstar tω N
  every-size = connected-pairs-theorem {Θ} η A-stat finη finA tstar tω l<u box connected pairs
```

The parabola needs no hypothesis on the family: its embedder is its statistic.
Here is `parabola-theorem` with its type written out.

```agda
parabola-every-size : ∀ {Θ : QBS S} (η : Fin 2 → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
  (N : ℕ) → SufficientAt {Θ} η A-stat finη finA parabola parabola N
parabola-every-size = parabola-theorem
```

And the profiled Gaussian, for the `(x , x²)` example. Equal sums of the
embedder give equal sums of `(x , x²)`
([`SumsDetermine`](Stats.Pairs.MarginalStatements.html#SumsDetermine)) at every
size. Again the content here is only that the hypotheses can all be met.

```agda
open import Stats.Pairs.MarginalStatements lem₁ using (SumsDetermine)
open import Stats.Pairs.GaussNuisanceStatements lem₁ using (powers)
open import Stats.Pairs.GaussProfileExample lem₁ using (value; parabola-example)

profiled : SumsDetermine parabola (λ d → powers (value d))
profiled = parabola-example
```

### Checking this on a simulator

A simulator gives samples and no likelihoods. Some hypotheses can still be
checked on the trained embedder; others cannot.

* **Count dimensions.** Let the data have `p` continuous dimensions, counting
  only those in which their distribution extends. If the embedder has `k ≤ p`
  outputs, pairs can be enough. If `k > p`, train on sets of `M ≥ 2 m` with
  `m p ≥ k`. This is enough for the theorem if the next check passes. It is not
  shown to be necessary, but pairs alone can fail (`not-sufficient`).
* **Check the rank.** Take the Jacobian of `x₁ , … , x_m ↦ tω x₁ + ⋯ + tω x_m`, with
  `m = 1` for pairs. If its rank is `k` at one point, a smooth embedder has a
  box. Look at the singular values: a small one means a small box, so many steps
  `J` and a large constant.
* **Check that the data are connected.** Labels, counts and other discrete
  features split the data into pieces, and the theorems do not cover that.
* **Or use a head linear in the pool.** Then `average-bound` and `loss-sizes`,
  in [headline 4](#headline-4-from-the-training-losses-to-the-error-at-size-n), need no rank and no connectedness.
* **With a nuisance**, remember that the heads see `θ` only, in both stages. The theorems then also need the
  statistic to be minimal for the posterior of `θ` at the training size, which samples do not show. If `ψ` says little about
  `θ` in small sets, compare with an embedder trained on larger ones. (Training a head on `(θ , ψ)` and
  integrating afterwards avoids this hypothesis, but it is another method, not PAIRS.)

What no check gives is the error itself. The loss is the KL divergence plus an
unknown constant, so its size does not tell how far the head is from the true
posterior. Calibration tests at the sizes `N` of interest remain necessary.

## All results at a glance

The main results. The sections above also have lemmas, special cases and examples. "Sufficient" is short for: data sets with equal pools have the same posterior. Each name links to the
statement and its proof.

**Exact theorems**

| What it says | Theorem |
|---|---|
| Sufficient on pairs implies sufficient at every size, if the embeddings fill a box exactly. | [`pairs-theorem`](Stats.Pairs.Theorem.html#pairs-theorem) |
| The same if they only contain a box and the data are connected. This is the form to use for networks. | [`connected-pairs-theorem`](Stats.Pairs.Theorem.html#connected-pairs-theorem) |
| For a minimal family, the sufficient statistic of the model is then a linear function of the embedding, plus a constant, if it varies continuously with the embedding. | [`statistic-affine`](Stats.Pairs.Theorem.html#statistic-affine) |
| Pairs are not special: training at any one size of 2 or more, under one suitable prior, gives every size and every prior. | [`one-size-one-prior`](Stats.Pairs.Corollaries.html#one-size-one-prior) |
| The head need only be right for almost every pair, if it is continuous. | [`almost-pairs`](Stats.Pairs.AlmostNull.html#almost-pairs) |
| If the mean KL divergence on pairs is exactly 0 and the head is continuous, the embedder is sufficient at every size. | [`perfect-pairs`](Stats.Pairs.Perfect.html#perfect-pairs) |
| The same for pairs drawn from the prior and the likelihood. | [`law-pairs`](Stats.Pairs.PerfectLaw.html#law-pairs) |
| Two embedders, each sufficient at its own size, both determine the statistic of a minimal family by an affine function, if it is uniformly continuous in each embedding. | [`same-class`](Stats.Pairs.Corollaries.html#same-class) |
| If the embedder has more outputs than the data have dimensions, train on sets of `2 m` instead of pairs, where sums of `m` embeddings contain a box. | [`tuple-pairs`](Stats.Pairs.Tuples.html#tuple-pairs) |
| Sets of `m + 1` are enough if small moves of the sum can be made one datum at a time. | [`one-more-exact`](UAT.Pairs.AnySizeExact.html#one-more-exact) |
| Without that change pairs can fail: an embedder that is sufficient on pairs and at no size of 3 or more. | [`not-sufficient`](Stats.Pairs.PairsFail.html#not-sufficient) |

**When training is not perfect**

| What it says | Theorem |
|---|---|
| An error of at most `η` on every pair gives a KL of at most `(2 N C η)²` at size `N`. | [`trained-pairs`](Stats.Pairs.TrainedPairs.html#trained-pairs) |
| The same for training on sets of `2 m` or more data. | [`trained-tuples`](Stats.Pairs.TuplesTrained.html#trained-tuples) |
| The same for sets of `m + 1` or more data, if small moves of the sum can be made one datum at a time. | [`trained-any`](Stats.Pairs.AnySize.html#trained-any) |
| If the embedder is almost as good on pairs as the best one, it is almost as good at every size, up to constant factors. | [`near-optimal`](Stats.Pairs.TrainedOptimal.html#near-optimal) |
| How the best possible error falls with the number of outputs, when the log-likelihood is Lipschitz in the parameters, or in the data. | [`grid-rates`](Stats.Pairs.Rates.html#grid-rates), [`histogram-rates`](Stats.Pairs.Rates.html#histogram-rates) |
| The same when only networks are considered. | [`grid-net-rates`](Stats.Pairs.NetworkRates.html#grid-net-rates), [`hat-net-rates`](Stats.Pairs.NetworkRates.html#hat-net-rates) |
| If the mean *square* error on pairs is small, so is the mean KL at size `N`, and it grows like `N`, not `N²`. For surrogates that are densities. | [`average-bound`](Stats.Pairs.AverageKL.html#average-bound) |
| A small mean KL on pairs gives a small mean KL at size `N`, for heads linear in the pool. | [`loss-sizes`](Stats.Pairs.LossTheorem.html#loss-sizes) |
| A small mean square error on pairs, for a head of any form. Conditional: no law of the embedding is shown to meet its hypothesis `Regular`. | [`free-kl`](Stats.Pairs.AverageFreeKLAffine.html#free-kl) |
| A small mean KL on pairs gives the bound of `trained-pairs`, for any head and finitely many parameters. | [`small-loss-pairs`](Stats.Pairs.Small.html#small-loss-pairs) |
| The error at size `N` is what the embedder loses plus what the head loses, and the best head is the posterior given the pool. | [`split-law`](Stats.Pairs.Split.html#split-law), [`best-head`](Stats.Pairs.Split.html#best-head) |
| In a linear-Gaussian model the best head's error does not grow with `N`: it is set by the share of the statistic that is not linear in the outputs. A hidden nuisance costs nothing if the statistic for `θ` is linear in them, and little if it nearly is. | [`floor-constant`](UAT.Pairs.FloorVariance.html#floor-constant), [`hidden-share`](UAT.Pairs.FloorVariance.html#hidden-share), [`hidden-free`](UAT.Pairs.FloorVariance.html#hidden-free) |
| In a linear-Gaussian model, an embedder that loses `κ` in mean KL at size `M` loses at most `(N/M) · ½ (exp (2κ) − 1)` at `N ≥ M`, for a hidden nuisance with a flat prior or uncorrelated scores and a flat prior on `θ`; otherwise with a bounded extra term. One direction of `θ` at a time. | [`carries-free`](UAT.Pairs.SizeTransferLoss.html#carries-free), [`carries-loss`](UAT.Pairs.SizeTransferLoss.html#carries-loss), [`size-transfer`](UAT.Pairs.SizeTransfer.html#size-transfer) |
| In the same model with a flat prior on `θ` and no mismatch of the sizes, the mean KL at `N` is at most `N/M` times that at `M`; with flat priors on `θ` and `ψ` it is the same at every size. For any model, averaged over truths, `D_N ≤ (N/M)(D_M + rem_M) + rem_N`, with the remainders as hypotheses. | [`linear-free`](UAT.Pairs.Smooth.html#linear-free), [`same-loss`](UAT.Pairs.SizeSplit.html#same-loss), [`any-model`](UAT.Pairs.Smooth.html#any-model) |
| For any model, any summary and any number of data, with a hidden nuisance and one coordinate of `θ`: the mean KL from the summary lies between `½ log (u/v) − Ŝ` and `½ log (u/v) + S`, with `v` and `u` the mean square errors from the data and from the summary, and `S`, `Ŝ` the distance from normal posteriors of one width. Hypotheses: the largest entropy of a normal law, Stam's inequality, and the mean KL as a difference of entropies. | [`between`](UAT.Pairs.Sandwich.html#between), [`better`](UAT.Pairs.Sandwich.html#better) |
| For any model with a hidden nuisance and one coordinate of `θ`, and outputs fitted with a head linear in the pool: twice the mean KL at any size `n` is at most `log (P σ²) + log max (1, I (w + n b))`. Only `b` grows with `n`: what the mean output has that is not linear in `θ`, the part that sees `ψ` included. If `b > 0`, a normal head linear in the pool loses more and more as the data become precise. Stam's inequality, the largest entropy and a bound for the information are hypotheses. | [`ceiling`](UAT.Pairs.LinearHead.html#ceiling), [`precision`](UAT.Pairs.LinearHead.html#precision), [`grows`](UAT.Pairs.LinearHead.html#grows) |
| The same with *any* head at `M`, for data with finitely many values: if `u` is the mean square error of its estimate at `M` and `b` that of the estimate's mean given the truth, a head at `N = (1 + n) M` that sees the pool of each block of `M` data has twice the mean KL at most `log (P σ²) + log max (1, I (u + n b))`. A head that sees *one* pool has a bound of this kind if the head at `M` is close to an affine one. If it is only Lipschitz in the average output, its error at `N` is bounded through its error at `M`, up to terms in `1/M` and `1/N`. A small loss at `M` alone is not enough. Hypotheses as in the row above. | [`blocks`](UAT.Pairs.AnyHead.html#blocks), [`pooled`](UAT.Pairs.AnyHead.html#pooled), [`transferred`](UAT.Pairs.SmoothHead.html#transferred) |
| Sharper, for a head of bounded curvature `K` in the average output: of the error at `M` only the *bias* carries over to `N`, the part that averaging over data does not remove, plus terms of order `K/M` and `K/N` in its root, and the noise at `N`. Better than the last bound of the row above if `K` is moderate. | [`sharp`](UAT.Pairs.CurvedHead.html#sharp), [`split`](UAT.Pairs.CurvedHead.html#split) |
| The pieces put together, for one coordinate of `θ`, a hidden nuisance and any head at `M`: the loss at `N = B·M` is at most `S + ½ log (1 + (√mismatch + α √x + √gap)²/v)` plus the error of the head trained at `N`, with `x ≤ v_M (exp (2κ) − 1)` and `κ` the loss at `M`, itself at most what `k` outputs cannot do plus the errors of training at `M`. The mismatch and the gap are quantities of the model and of the embedder, not shown to be small. Hypotheses: the largest entropy, Stam's inequality, and that the ideal estimates are posterior means. | [`main`](UAT.Pairs.Quality.html#main), [`quality`](UAT.Pairs.Quality.html#quality), [`from-loss`](UAT.Pairs.Quality.html#from-loss) |
| The same for *any* head and `θ` in any space, over abstract expectations: the loss at `N` is at most `S + ½ (√mismatch + √(2λ (floor + e_φ)) + √gap)² + e_N`, with `floor` what `k` outputs attain at `M`, and `e_φ`, `e_N` the errors of training. The head at `M` must have tails no wider than those of a normal law. Neither the largest entropy nor Stam's inequality is needed. For real likelihoods with a hidden `ψ` two parts are proved: each block of `M` data has the law of size `M`, and `floor = M ε²` for an embedder within `ε` per datum. The loss is said by the Gibbs variational inequality, `exp (E_P f − k) ≤ E_Q (exp f)` for every `f`, which is proved to be the same as `KL (P ‖ Q) ≤ k`. | [`kl-within`](Stats.Pairs.GibbsWithin.html#kl-within), [`within-kl`](Stats.Pairs.WithinGibbs.html#within-kl), [`floor-at`](Stats.Pairs.QualityFloor.html#floor-at), [`iid`](Stats.Pairs.QualityIid.html#iid), [`quality`](UAT.Pairs.Feature.html#quality), [`transport`](UAT.Pairs.Feature.html#transport), [`regret-normal`](UAT.Pairs.Feature.html#regret-normal) |
| **For any real likelihood with a hidden `ψ`, any `k`, `M` and `N = B·M`**: the mean KL divergence from the true marginal posterior of `θ` to a head trained at `N` on the embedder trained at `M` is at most `S + ½ (√mismatch + √(2λ (M ε² + e_φ)) + √gap)² + e_N`. A finite example meets every hypothesis of the abstract form; there the bound is far from sharp. | [`quality-kl`](Stats.Pairs.QualityKL.html#quality-kl), [`exists-example`](UAT.Pairs.FeatureExample.html#exists-example) |
| **The mean and the variance of that loss over training runs**, whatever their law: the mean is at least that of the final head's own error `e_N`, and above it by at most `E S + ½ (1 + w) E (√mismatch + √gap)² + (1 + 1/w) Λ (M ε² + E e_φ)`; the variances of the loss and of `e_N` bound each other up to a term from the same errors. | [`quality-runs`](Stats.Pairs.QualityRuns.html#quality-runs), [`runs-mean`](UAT.Pairs.Runs.html#runs-mean), [`runs-variance`](UAT.Pairs.Runs.html#runs-variance) |
| **When training end to end at `N` is better**, with `ψ` hidden from both: PAIRS wins a run exactly when `(best − star) + e_N < e_E`; conditions for the means, a bound for the chance that it does not win, and the budget at which the better method changes if errors fall as 1/cost. | [`rivals`](Stats.Pairs.Rivals.html#rivals), [`chance`](UAT.Pairs.Rivals.html#chance), [`crossing`](UAT.Pairs.Rivals.html#crossing), [`lines`](UAT.Pairs.Rivals.html#lines) |
| With no sufficient statistic, in a model that is linear-Gaussian at each truth: outputs that approximate the scores at every truth to `ε²` lose at most `−½ log(1 − ε²/ι)` for one coordinate, at every `N`. Over runs, the misfit is a fourth error, at most `½ κ (N β² + ε²)`. | [`every-truth`](UAT.Pairs.MisfitShare.html#every-truth), [`cells`](UAT.Pairs.MisfitShare.html#cells), [`four-errors`](UAT.Pairs.MisfitRuns.html#four-errors) |
| For any real likelihood and any embedder: if the log-likelihood of a datum is within `ε ≤ ½` of a linear function of the outputs, a pooled surrogate has mean KL at most `N ε²` at every `N`. Histograms, grids and embedders trained on pairs are cases. | [`uniform-loss`](Stats.Pairs.NearLinear.html#uniform-loss), [`embedder-loss`](Stats.Pairs.NearLinear.html#embedder-loss), [`histogram-mean`](Stats.Pairs.AnyEmbedder.html#histogram-mean), [`grid-mean`](Stats.Pairs.AnyEmbedder.html#grid-mean), [`trained-mean`](Stats.Pairs.AnyEmbedder.html#trained-mean) |
| The same for the marginal posterior of `θ` with a hidden nuisance `ψ`, if the log-likelihood is within `ε` at every `(θ, ψ)`. | [`hidden-uniform`](Stats.Pairs.AnyEmbedderHidden.html#hidden-uniform), [`marginal-mean`](Stats.Pairs.AnyEmbedderHidden.html#marginal-mean), [`processing`](Stats.Pairs.Processing.html#processing) |
| A head trained at `N`, with a hidden nuisance and `θ` in any space: if it is within `κ` of the posterior given the pool in mean KL, it is within `N ε² + κ` of the true posterior of `θ`. | [`head-loss`](Stats.Pairs.HeadAtN.html#head-loss), [`new-head`](Stats.Pairs.NewHead.html#new-head) |
| The mean and mean square of the error at size `N`, from those of the embedder, of the head trained at `M` and of the head trained at `N`, whatever their laws. | [`three-errors`](UAT.Pairs.ScalingMeans.html#three-errors) |
| The mean and the variance over runs of a quadratic loss, exactly, for any law of the runs; which directions pay for a larger `N`. | [`mean-law`](UAT.Pairs.ScalingQuadratic.html#mean-law), [`variance-law`](UAT.Pairs.ScalingQuadratic.html#variance-law), [`capacity`](UAT.Pairs.ScalingSizes.html#capacity) |
| In a linear-Gaussian model, with heads off by a function linear in `θ`: the law of the loss for large `N`, with its rate; the price of using a head trained at `M` for sets of `N`; a new head at `N` has a loss that does not grow but for its own error. | [`growth`](UAT.Pairs.GaussianSizes.html#growth), [`reuse`](UAT.Pairs.GaussianSizes.html#reuse), [`retrained`](UAT.Pairs.GaussianRuns.html#retrained) |
| No fixed set of `k` functions of a datum in `[0, 1]ᵈ` serves every model: for some 1-Lipschitz statistic, every head linear in their pool is off by at least a multiple of `N` on some data set of size `N`. | [`noBasis`](UAT.Pairs.Basis.html#noBasis) |
| The whole chain, from the two training losses and the number of outputs to the error at size `N`: `(2 N C η)² + κN`, for finitely many `θ`. | [`joined-final`](Stats.Pairs.FinalRates.html#joined-final), [`grid-final`](Stats.Pairs.FinalRates.html#grid-final), [`grid-net-final`](Stats.Pairs.NetworkFinal.html#grid-net-final) |
| The same with a nuisance that no head sees, if the statistic is strongly minimal: `(N H ζ)² + κN`. | [`hidden-final`](Stats.Pairs.Hidden.html#hidden-final), [`near-final`](Stats.Pairs.Hidden.html#near-final) |
| The same for a likelihood within `ε` per datum of an exponential family: `(N (H ζ + ε))² + κN`. | [`nearly-hidden-final`](Stats.Pairs.Nearly.html#nearly-hidden-final), [`distance-final`](Stats.Pairs.DistanceFinal.html#distance-final) |
| Random training without a nuisance: the whole chain with high probability, and on average over runs, from the mean losses. | [`joined-high-probability`](Stats.Pairs.RandomJoined.html#joined-high-probability), [`joined-mean`](Stats.Pairs.RandomJoined.html#joined-mean) |
| Random training with a hidden nuisance: the same. | [`hidden-high-probability`](Stats.Pairs.RandomHiddenFinal.html#hidden-high-probability), [`hidden-mean`](Stats.Pairs.RandomHiddenFinal.html#hidden-mean) |

**Networks**

| What it says | Theorem |
|---|---|
| A given network meets the box and connectedness hypotheses if its Jacobian has a right inverse at one input. So it has no more outputs than inputs. | [`jacobian-pairs`](Stats.Pairs.Network.html#jacobian-pairs) |
| So does a network with suitable biases, if its activation is differentiable and not a polynomial, or only continuous and not constant (such as ReLU), under conditions on the weights. | [`nonpoly-pairs`](Stats.Pairs.Network.html#nonpoly-pairs), [`continuous-pairs`](Stats.Pairs.Network.html#continuous-pairs), [`relu-pairs`](Stats.Pairs.ReLU.html#relu-pairs) |
| With more outputs than inputs: one training size `M ≥ 2 m` gives every size, if the Jacobians at `m` inputs side by side have a right inverse. | [`network-tuple-pairs`](Stats.Pairs.Tuples.html#network-tuple-pairs) |
| Large enough networks are nearly sufficient: for a fixed `N` and a bounded natural parameter, some network gives posteriors as close to the true ones as one likes. | [`network-posteriors`](Stats.Pairs.Universal.html#network-posteriors) |

**Nuisance parameters**

| What it says | Theorem |
|---|---|
| If the head learns the posterior with the nuisance integrated out, one large enough training size still makes the pool determine the sum of a statistic at every size, if that statistic is minimal for this posterior. | [`marginal-sums`](Stats.Pairs.Marginal.html#marginal-sums) |
| If that statistic is the family's own, the embedder is then sufficient for `(θ , ψ)` at every size; integrated out, or profiled. | [`marginal-joint`](Stats.Pairs.Marginal.html#marginal-joint), [`profile-joint`](Stats.Pairs.Profile.html#profile-joint) |
| For that posterior too, the head need only be right for almost every training set, if it is continuous and the model keeps the nuisance under control. | [`almost-marginal-pairs`](Stats.Pairs.AlmostMarginalNull.html#almost-marginal-pairs) |
| The paper's Theorem 1, for any likelihood with a hidden nuisance: a mean excess loss of 0 at one size and a continuous head make the embedder sufficient at every size, and the statistic is an affine function of it. | [`theorem-1`](Stats.Pairs.TheoremOne.html#theorem-1), [explained above](#headline-2-the-papers-theorem-1-with-a-nuisance) |
| For an exponential family in `(θ , ψ)`, with `ψ` unbounded: a finiteness condition replaces the continuity of the marginal likelihood. | [`theorem-1-unbounded`](Stats.Pairs.UnboundedTheorem.html#theorem-1-unbounded) |
| For a Gaussian mean with unknown precision: of the model it asks only for unbounded means, a continuous `x` and conditions on the law of the precision. | [`theorem-1-gauss`](Stats.Pairs.GaussTheorem.html#theorem-1-gauss) |
| That theorem fails if the head is only measurable. | [`continuity-needed`](Stats.Pairs.MeasurableFail.html#continuity-needed) |
| The same as the first line with the nuisance maximised over (the profile likelihood). | [`profile-sums`](Stats.Pairs.Profile.html#profile-sums) |
| When the statistic is minimal: if the differences of the natural parameter span the whole space. | [`corollary-2-if`](Stats.Pairs.Minimal.html#corollary-2-if) |
| With a nuisance, `(x , x²)` is minimal for a Gaussian mean, with the variance integrated out or profiled. | [`gauss-minimal`](Stats.Pairs.GaussNuisance.html#gauss-minimal), [`gauss-profile-minimal`](Stats.Pairs.GaussProfile.html#gauss-profile-minimal) |
| If the marginal likelihood is itself an exponential family, one training size gives every size. | [`family-every-size`](Stats.Pairs.MarginalFamily.html#family-every-size) |
| It need not be one: with a nuisance integrated out, the "only if" of Corollary 2 is false. | [`counterexample`](Stats.Pairs.ConverseExample.html#counterexample) |

**More general forms**

| What it says | Theorem |
|---|---|
| Pools other than sums, such as the maximum. | [`one-size-minimal`](UAT.Exchange.Minimal.html#one-size-minimal), [`linked-theorem`](UAT.Exchange.Theorem.html#linked-theorem) |
| Which training sizes are enough for a given embedder: exactly those whose exchanges link all data sets with equal pools. For some embedders there is none. | [`criterion`](UAT.Exchange.SizeCriterion.html#criterion), [`no-size`](UAT.Exchange.SizeExamples.html#no-size) |
| A nuisance without a minimal statistic: it is enough that data sets with the same answer keep it when data are added. | [`marginal-small-settled`](Stats.NuisanceSettled.html#marginal-small-settled), [`profile-small-settled`](Stats.NuisanceSettled.html#profile-small-settled) |
| Exact on pairs means exact at every size, for likelihood ratios, with no priors and no excluded middle. | [`box-sizes`](UAT.Pairs.Ratio.html#box-sizes) |
| Every problem has a smallest sufficient embedder, and every other sufficient one maps to it. | [`terminal`](UAT.Exchange.Syntactic.html#terminal) |
| A head that is exact at one large enough size gives posteriors, marginal posteriors, profiles and a factorisation of the likelihood at every size. | [`join`](Stats.Join.html#join) |

## What is not proved

* **"Only if" in Corollary 2 of the paper, for independent data**: that a finite
  minimal pool forces an exponential family. This is a Koopman–Pitman–Darmois
  theorem. (With a nuisance integrated out it is false: see
  [When the statistic is minimal](#when-the-statistic-is-minimal).)
* **From the training loss to the posterior.** `trained-pairs` starts from a head
  that is close on every pair, and `average-bound` from a small mean square error of
  the log-likelihood. `loss-sizes` starts from the training loss, but only for heads
  linear in the pool, under strong hypotheses. `small-loss-pairs` takes any head, but needs finitely many
  parameters, a loss that is small enough, and errors that vary slowly with the data. No example whose error
  varies with the data has been worked out, and nothing is proved for infinitely many parameters.
* **That the posterior given the pool exists**, when the embedder is not sufficient: `split-law` and `head-loss` assume it.
* **A law of the embedding that satisfies `Regular`**, such as a Gaussian. Until
  then `free-kl` is a conditional result.
* **Minimality with a nuisance** is proved only for the Gaussian mean with
  unknown variance, for the maximum example, and where the marginal likelihood
  is an exponential family. For other models you must supply it.
* **How wide a network must be, or better rates for smooth models.** `grid-net-rates` and `hat-net-rates` do not bound the
  width, and nothing is proved on how few outputs could do.
* **Imperfect training with a nuisance, in general.** PAIRS shows `ψ` to neither head. `hidden-final` covers this for finitely many `θ` and a statistic that is
  strongly minimal; that a model is so is proved only for `HiddenExample`. `hidden-uniform` and `head-loss` need no minimal statistic and allow any `θ`, but ask for outputs that
  serve `(θ, ψ)`, and training on `θ` alone is not shown to find them. The bounds of [headline 3](#headline-3-nearly-exact-at-one-size-nearly-exact-at-every-size) are for models with no nuisance, and
  for a nuisance that is profiled out no bound on a KL divergence is proved.
* **An example for `trained-any`** with `m > 1`: that small moves of the sum can be made one datum at a time is not derived for any
  such embedder yet.
* **The paper's Figure 1 for the real model.** [Headline 5](#headline-5-an-error-that-does-not-grow-with-n) explains it for a linear-Gaussian model. That a smooth model is close to such a
  model at large `N`, and why training on pairs leaves a small `ρ`, is not proved.
* **Models with no sufficient statistic of fixed size**, further than [Headline 5](#with-no-sufficient-statistic). For the real model the bounds still grow with `N`: `(N ε)²` for the worst data and `N ε²` on average. The bounds that are constant in `N`
  need the model to be linear-Gaussian at each truth. A head trained at `N` adds its own error `κ`, and nothing here says how small training makes it. With a hidden nuisance `N ε²` needs outputs that serve `(θ, ψ)`, more than should be necessary for `θ`.
* **Scaling laws.** `three-errors` and `variance-law` take the moments of the errors as given. The factor `c` is derived only for the linear-Gaussian model. That the KL divergence of a smooth model is nearly quadratic, its large-`M` and large-`N` limits, and any
  law in the number of simulated sets or the size of the network, are not proved.
* **Training.** Nothing here says that a training procedure finds an embedder
  meeting these hypotheses.

The plan and the record are in
[UAT.md](https://github.com/cspollard/agda-nn/blob/main/UAT.md).
