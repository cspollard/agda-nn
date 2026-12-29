# agda-nn

Theorems about neural networks, proved in [Agda](https://agda.readthedocs.io/):
universal approximation, and the statistics of pooled embeddings. The source is at
[github.com/cspollard/agda-nn](https://github.com/cspollard/agda-nn).

In the pages of the modules every name links to its definition.

## Guides

- [PAIRS in Agda](Stats.Guide.html): the theorems about training on pairs and
  using the embedder on sets of every size, after the paper
  [It Just Takes Two](https://arxiv.org/abs/2605.07972).

## All modules

- [AgdaNN.Everything](AgdaNN.Everything.html): the main library. Universal
  approximation for MLPs, deep sets, graph networks and transformers, and pooling
  in commutative monoids. Where a theorem needs excluded middle, it is a hypothesis
  of that theorem.
- [Stats.Everything](Stats.Everything.html): the statistical library. Posteriors,
  nuisance parameters and PAIRS. It takes excluded middle as an argument.
- [Stats.EverythingTraining](Stats.EverythingTraining.html): the rest of it. How well
  PAIRS approximates, from errors on pairs and from the training loss.
- [Stats.EverythingLikelihood](Stats.EverythingLikelihood.html): the mean loss of any
  embedder for a real likelihood, with a hidden nuisance and with a head trained at N.

## Documents

- [README](https://github.com/cspollard/agda-nn/blob/main/README.md): the main
  theorems by name, and how to build and use the libraries.
- [Plan and record](https://github.com/cspollard/agda-nn/blob/main/UAT.md): what is
  proved, what is planned, hand proofs and literature.
- [Style](https://github.com/cspollard/agda-nn/blob/main/docs/STYLE.md): the rules for
  changes.
- [Upstream lemmas](https://github.com/cspollard/agda-nn/blob/main/UPSTREAM.md): lemmas
  staged for agda-reals.

## Libraries it builds on

- [agda-reals](https://cspollard.github.io/agda-reals/): constructive real numbers.
- [qbs](https://cspollard.github.io/qbs/): quasi-Borel spaces, measures and
  statistics. Only the statistical library uses it.
