{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of the PAIRS theorem can be met, for every family with
-- finite parameters and every box: take the data Sgᵏ, and for the
-- statistic and for the embedder the projection to the box,
-- coordinatewise l i ⊔ (u i ⊓ x i).  (UAT.Pairs.Embedder and
-- Stats.Pairs.Theorem take these as hypotheses on trained networks.)
-- An embedder whose image is no box is in Stats.Pairs.Shear.
--
--   sums-sufficient   equal sums of the statistic give equal posteriors
--   clamp-fills, clamp-sufficient   the hypotheses
--   clamp-theorem                   the conclusion
--   clamp-continuous                what statistic-affine asks besides
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Example (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedLattice using (module SignedLattice)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (_≃_; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong; *S-cong)
open SgLinAlg signedRing using (Vec; _≈V_; Σ-cong)
open ExpFamAlg signedRing using (sumV)
open SignedLattice lem₁ using (maxS; minS; maxS-cong)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open PosteriorContrast lem₁ using (SamePosterior; contrast⇒posterior)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (<⇒≤)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈; module _∈[_,_])
open import Data.Real.Abstract.Lattice.Structures using (module IsPseudoOrderedLattice)
open IsPseudoOrderedLattice L using (x≤x⊔y; x⊓y≤x)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; x≤y⇒x⊔y≈y; y≤x⇒x⊓y≈y)

open import Stats.Pairs.Affine lem₁ using (InBox; FillsBox; ContinuousIn)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt; pairs-theorem)

-- Equal sums of a statistic give equal posteriors, at any size.
sums-sufficient : ∀ {Θ : QBS S} {k} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
  {N} (t t′ : Fin N → Vec k) → sumV t ≈V sumV t′ → ∀ μ → SamePosterior {Θ} η A-stat finη finA μ t t′
sums-sufficient {Θ} {k} η A-stat finη finA t t′ equal = contrast⇒posterior {Θ} η A-stat finη finA t t′
  (λ θ₀ θ₁ → +S-cong (Σ-cong k (λ j → *S-cong (equal j) ≃-refl)) (Σ-cong k (λ j → *S-cong (≃-sym (equal j)) ≃-refl)))

module _ {k : ℕ} (l u : Vec k) (l<u : ∀ i → l i <S u i) where

  clamp : Vec k → Vec k
  clamp x i = maxS (l i) (minS (u i) (x i))

  clamp-in : ∀ x → InBox l u (clamp x)
  clamp-in x i = mk∈ (x≤x⊔y (l i) _) (⊔-lub (<⇒≤ (l<u i)) (x⊓y≤x (u i) (x i)))

  clamp-fixes : ∀ y → InBox l u y → ∀ i → clamp y i ≃ y i
  clamp-fixes y y∈ i = ≃-trans (maxS-cong ≃-refl (y≤x⇒x⊓y≈y (_∈[_,_].hi (y∈ i))))
                               (x≤y⇒x⊔y≈y (_∈[_,_].lo (y∈ i)))

  clamp-fills : FillsBox clamp l u
  clamp-fills = record
    { in-box  = clamp-in
    ; section = λ y → y
    ; attains = clamp-fixes
    }

  clamp-continuous : ContinuousIn clamp clamp (λ n → n)
  clamp-continuous n x x′ close = close

  module _ {Θ : QBS S} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) where

    clamp-sufficient : ∀ N → SufficientAt {Θ} η A-stat finη finA clamp clamp N
    clamp-sufficient N xs ys equal = sums-sufficient {Θ} η A-stat finη finA (λ i → clamp (xs i)) (λ i → clamp (ys i)) equal

    -- The theorem applies; its hypotheses hold.
    clamp-theorem : ∀ N → SufficientAt {Θ} η A-stat finη finA clamp clamp N
    clamp-theorem = pairs-theorem {Θ} η A-stat finη finA clamp clamp l<u clamp-fills (clamp-sufficient 2)
