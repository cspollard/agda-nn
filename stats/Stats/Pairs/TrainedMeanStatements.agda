{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An embedder trained on pairs, for a real likelihood and on average over
-- data (UAT.md, step B29c), from UniformLoss of
-- Stats.Pairs.NearLinearStatements and separated of Stats.Pairs.TrainedPairs.
--
--   TrainedLoss  if some head is within η of the log-likelihood ratios on every
--                pair, then under the box and chain hypotheses of trained-pairs the
--                mean divergence at size N is at most N C², for C = chainEps J (2 η),
--                against (N C)² for the worst data set
--
-- The outputs of the embedder must be signed tests, that is measurable.
--
-- Statements only.  Proved in Stats.Pairs.AnyEmbedder (trained-mean).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TrainedMeanStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _+S_; _*S_; 1S)
open SFinite (lemOf lem₁) using (XW; module C)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedOrderTotal lem₁ using (_≤S_)

open import Stats.Pairs.NearLinearStatements lem₁ using (values; datum; datum-fin; Proper; LossAtMost)
open import Stats.Pairs.WithTrained lem₁ using (WithTrained)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S Θ D)) (fin : FinT s) where

  TrainedLoss : Set₁
  TrainedLoss = Proper {Θ} {D} π ν s fin → ∀ d′ (φ : Fin (suc d′) → SgT D) (fφ : FinTs φ) →
    WithTrained {Θ = Θ} (datum π ν s fin) (datum-fin π ν s fin) d′ (values {D} φ fφ)
      (λ C → (C +S C) ≤S 1S → LossAtMost {Θ} {D} π ν s fin φ fφ (C *S C))
