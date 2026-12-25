{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of the PAIRS theorem can be met, for every family with
-- finite parameters and every box: take the data Sgᵏ, and for the
-- statistic and for the embedder the projection to the box,
-- coordinatewise l i ⊔ (u i ⊓ x i).  (UAT.Pairs.Embedder and
-- Stats.Pairs.Theorem take these as hypotheses on trained networks.)
--
--   clamp-fills, clamp-continuous, clamp-sufficient   the hypotheses
--   clamp-theorem                                     the conclusion
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Example (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedLattice using (module SignedLattice)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (signedRing; ≃-refl; ≃-trans; +S-cong; *S-cong)
open SgLinAlg signedRing using (Vec; Σ-cong)
open SignedLattice lem₁ using (maxS; minS; maxS-cong)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open PosteriorContrast lem₁ using (contrast⇒posterior)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (<⇒≤)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈; module _∈[_,_])
open import Data.Real.Abstract.Lattice.Structures using (module IsPseudoOrderedLattice)
open IsPseudoOrderedLattice L using (x≤x⊔y; x⊓y≤x)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; x≤y⇒x⊔y≈y; y≤x⇒x⊓y≈y)

open import Stats.Pairs.Affine lem₁ using (FillsBox; ContinuousIn)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt; pairs-theorem)

module _ {k : ℕ} (l u : Vec k) (l<u : ∀ i → l i <S u i) where

  clamp : Vec k → Vec k
  clamp x i = maxS (l i) (minS (u i) (x i))

  clamp-fills : FillsBox clamp l u
  clamp-fills = record
    { in-box  = λ x i → mk∈ (x≤x⊔y (l i) _) (⊔-lub (<⇒≤ (l<u i)) (x⊓y≤x (u i) (x i)))
    ; section = λ y → y
    ; attains = λ y y∈ i → ≃-trans (maxS-cong ≃-refl (y≤x⇒x⊓y≈y (_∈[_,_].hi (y∈ i))))
                                   (x≤y⇒x⊔y≈y (_∈[_,_].lo (y∈ i)))
    }

  clamp-continuous : ContinuousIn clamp clamp (λ n → n)
  clamp-continuous n x x′ close = close

  module _ {Θ : QBS S} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) where

    -- Equal sums of a statistic give equal posteriors, at any size.
    clamp-sufficient : ∀ N → SufficientAt {Θ} η A-stat finη finA clamp clamp N
    clamp-sufficient N xs ys equal = contrast⇒posterior {Θ} η A-stat finη finA (λ i → clamp (xs i)) (λ i → clamp (ys i))
      (λ θ₀ θ₁ → +S-cong (Σ-cong k (λ j → *S-cong (equal j) ≃-refl))
                         (Σ-cong k (λ j → *S-cong (Bounded.≃-sym (Lebesgue.A (lemOf lem₁)) (equal j)) ≃-refl)))

    -- The theorem applies; its hypotheses hold.
    clamp-theorem : ∀ N → SufficientAt {Θ} η A-stat finη finA clamp clamp N
    clamp-theorem = pairs-theorem {Θ} η A-stat finη finA clamp clamp l<u clamp-fills clamp-continuous (clamp-sufficient 2)
