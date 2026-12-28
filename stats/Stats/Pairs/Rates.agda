{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- PAIRS is nearly optimal, with a rate in the number of outputs: the
-- statements of Stats.Pairs.RatesStatements.
--
--   rate              if some embedder with k outputs has s Separated within
--                     ε, and tω is NearBest k η, then Rate ε η
--   grid-rates        k = (1 + m)ᵈ, d the dimension of the parameters
--   histogram-rates   k = (1 + m)ᵈ, d the dimension of the data
--
-- Route.  qbs's Inference.Grid gives an embedder with (1 + m)ᵈ outputs and
-- error L h: the log-likelihoods at one parameter in each cell of a grid,
-- or the indicators of the cells of the data, whose pool is a histogram.
-- near-optimal of Stats.Pairs.TrainedOptimal compares tω with it.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Rates (lem₁ : LEM₁) where

open import Data.Nat.Base using (suc)
open import Data.Product.Base using (_,_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.Grid using (module Grid)
open import QBS.Inference.GridStatements using (module GridStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (0S; _+S_; -S_; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT)
open EmbeddingSizeStatements lem₁ using (at)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L′)
open Grid lem₁ using (grid-separated; grid-histogram)
open GridStatements lem₁ using (SeparatedWith)

open import UAT.Pairs.StableStatements F L′ using (Filled)

open import Stats.Pairs.TrainedStatements lem₁ using (Box; tωᴾ)
open import Stats.Pairs.TrainedOptimal lem₁ using (near-optimal)
open import Stats.Pairs.RatesStatements lem₁

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) (θ₀ : QBS.∣_∣ Θ) where

  rate : ∀ {k ε} → SeparatedWith s fin k ε → ∀ d′ (tω : D → Vec (suc d′)) η →
    NearBest s fin θ₀ d′ tω k η → Rate s fin θ₀ d′ tω ε η
  rate {ε = ε} (T , w , fw , a , fa , sep) d′ tω η near =
    near-optimal s fin θ₀ T a w fa fw (λ _ → 0S) ε sep d′ tω η (near T)

  grid-rates : GridRates s fin θ₀
  grid-rates cᵗ fc cube L lip m h mesh = rate (grid-separated s fin θ₀ cᵗ fc cube L lip m h mesh)

histogram-rates : HistogramRates
histogram-rates {D = D} s fin θ₀ c cube L lip m h mesh d′ tω η near l u box =
  rate s fin θ₀ (grid-histogram s fin (point (Box.fill box)) c cube L lip m h mesh) d′ tω η near l u box
  where
  -- a datum, sent to the lower corner of the box
  point : Filled d′ (tωᴾ s fin d′ tω θ₀) (λ x → at s fin x θ₀ +S (-S at s fin x θ₀)) l u → D
  point fill = Filled.section fill l
