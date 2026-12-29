{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Approximate PAIRS for posteriors from training sets of size M ≥ m + 1:
-- the statements.  Proved in Stats.Pairs.AnySize (approximate-any,
-- trained-any).  Stats.Pairs.TuplesTrainedStatements
-- has the notation and asks for M ≥ 2m; UAT.Pairs.AnySizeStatements has the
-- scalar form, and SmallSizesFail for M ≤ m.
--
--   Settingᴾ      a steady box of sums of m embeddings, the same for all
--                 θ, and every datum joined to x₀ in at most J steps
--   TrainedAny    a head within η at size M ≥ m + 1 gives Conclusions with
--                 J ((4k − 2) m + 1) (2η) per datum
--   ApproximateAny the same from the defect η at size M, without the 2
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AnySizeStatements (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ; suc) renaming (_≤_ to _≤ℕ_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (_+S_; signedRing)
open SgLinAlg signedRing using () renaming (Vec to Vecˢ)
open SignedTest lem₁ using (SgT; FinT)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import UAT.Base F L using (Point)
open import UAT.Pairs.AnySizeStatements F L using (Setting; oneMoreEps)

open import Stats.Pairs.TrainedStatements lem₁
open import Stats.Pairs.TuplesTrainedStatements lem₁

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         (d′ : ℕ) (tω : D → Vecˢ (suc d′)) (θ₀ : QBS.∣_∣ Θ) (m′ : ℕ) where

  Settingᴾ : (l u l₀ u₀ : Point) (J : ℕ) → Set (δ ⊔ˡ lsuc 0ℓ)
  Settingᴾ = Setting d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀) θ₀ m′

  ApproximateAny TrainedAny : Set (δ ⊔ˡ lsuc 0ℓ)
  ApproximateAny = ∀ l u l₀ u₀ J → Settingᴾ l u l₀ u₀ J → ∀ M η → suc (suc m′) ≤ℕ M →
    PairsDefectAt s fin d′ tω θ₀ m′ M η → Conclusions s fin d′ tω θ₀ m′ (oneMoreEps d′ m′ J η)
  TrainedAny     = ∀ l u l₀ u₀ J → Settingᴾ l u l₀ u₀ J → ∀ M η → suc (suc m′) ≤ℕ M →
    TrainedAt s fin d′ tω θ₀ m′ M η → Conclusions s fin d′ tω θ₀ m′ (oneMoreEps d′ m′ J (η +S η))
