{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The loss of an embedder for a real likelihood, on average over data
-- (UAT.md, step B29c): the uses, with uniform-loss of
-- Stats.Pairs.NearLinear in place of their hypothesis.
--
--   histogram-mean  k cells in each of which s varies by at most ε in x: N ε²
--   grid-mean       a grid of mesh h, for s L-Lipschitz in d coordinates: N (L h)²
--   trained-mean    an embedder and head within η on pairs: N C²,
--                   for C = chainEps J (2 η)
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AnyEmbedder (lem₁ : LEM₁) where

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)

open SFinite (lemOf lem₁) using (XW; module C)
open SignedTest lem₁ using (SgT; FinT)

open import Stats.Pairs.Histogram lem₁ using (histogram-loss; grid-loss)
open import Stats.Pairs.HistogramStatements lem₁ using (HistogramLoss; GridLoss)
open import Stats.Pairs.NearLinear lem₁ using (uniform-loss)
open import Stats.Pairs.TrainedMean lem₁ using (trained-loss)
open import Stats.Pairs.TrainedMeanStatements lem₁ using (TrainedLoss)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S Θ D)) (fin : FinT s) where

  histogram-mean : HistogramLoss {Θ} {D} π ν s fin
  histogram-mean = histogram-loss {Θ} {D} π ν s fin (uniform-loss {Θ} {D} π ν s fin)

  grid-mean : GridLoss {Θ} {D} π ν s fin
  grid-mean = grid-loss {Θ} {D} π ν s fin histogram-mean

  trained-mean : TrainedLoss {Θ} {D} π ν s fin
  trained-mean = trained-loss {Θ} {D} π ν s fin (uniform-loss {Θ} {D} π ν s fin)
