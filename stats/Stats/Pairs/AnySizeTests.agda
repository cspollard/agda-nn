{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The two steps of Stats.Pairs.AnySize that build tests, with every
-- function a variable.
--
--   point-slopes  if each ratio of a problem is Closeness after its own
--                 intercept and slope, the slopes are finite tests
--   anchored      if each ratio θ is close after
--                 ratio θ x₀ − ⟨ w′ θ , tω x₀ ⟩ and ⟨ w′ θ , tω x ⟩ and w′ θ
--                 is the value of finite tests: Conclusions
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AnySizeTests (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; 1S; signedRing)
open SgLinAlg signedRing using (_·_; Σ-cong) renaming (Vec to Vecˢ)
open SignedTest lem₁ using (SgT; FinT; FinTs; constT; _+T_; -T_; FinT-+T; FinT-negT; FinT-constT)
open ExpFamily lem₁ using (dotT; FinT-dotT)
open ExpFamilyPostAux lem₁ using (atSg-+; atSg-neg; atSg-const; atSg-dot)
open ExpWeight lem₁ using (atSg)
open EmbeddingSizeStatements lem₁ using (at)
open SignedInstance lem₁
  using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; _-_; trans; sym; refl; +-cong; -‿cong; *-cong; *-comm; isCommutativeRing)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)

open import UAT.Base F L using (Point)
open import UAT.Pairs.AnySize F L using (Closeness)

open import Stats.Pairs.Coordinates lem₁ using (Σ-ext)
open import Stats.Pairs.TrainedStatements lem₁
open import Stats.Pairs.TrainedCoefficients lem₁ using (separates)
open import Stats.Pairs.TuplesTrainedStatements lem₁
open import Stats.Pairs.TuplesTrained lem₁ using (conclusions)

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
  (d′ : ℕ) (tω : D → Vecˢ (suc d′)) (θ₀ : QBS.∣_∣ Θ) (l u : Point) (box : Box s fin d′ tω θ₀ l u)
  (ε : Sg) where

  point-slopes :
    (∀ θ → Closeness (suc d′) (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ)
             (interceptAt s fin d′ tω θ₀ l u box θ) (slopeAt s fin d′ tω θ₀ l u box θ) ε) →
    Σ[ w ∈ (Fin (suc d′) → SgT Θ) ] Σ[ fw ∈ FinTs w ]
      (∀ θ j → atSg (w j) (fw j) θ ≃ slopeAt s fin d′ tω θ₀ l u box θ (toℕ j))
  point-slopes close =
    from (separates s fin d′ tω θ₀ l u box ε (λ θ → Closeness.at-datum (close θ)))
    where
    from : Separates s fin d′ tω θ₀ l u box ε →
      Σ[ w ∈ (Fin (suc d′) → SgT Θ) ] Σ[ fw ∈ FinTs w ]
        (∀ θ j → atSg (w j) (fw j) θ ≃ slopeAt s fin d′ tω θ₀ l u box θ (toℕ j))
    from (_ , w , _ , fw , _ , w-at , _) = w , fw , w-at

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
  (d′ : ℕ) (tω : D → Vecˢ (suc d′)) (θ₀ : QBS.∣_∣ Θ) (m′ : ℕ)
  (w′ : QBS.∣_∣ Θ → Point) (ε : Sg) (x₀ : D)
  (close : ∀ θ → Closeness (suc d′) (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ)
     (ratio s fin d′ tω θ₀ θ x₀ - (Σ[< suc d′ ] (λ i → w′ θ i *S tωᴾ s fin d′ tω θ₀ x₀ i)))
     (w′ θ) ε)
  (w : Fin (suc d′) → SgT Θ) (fw : FinTs w)
  (w-at : ∀ θ j → atSg (w j) (fw j) θ ≃ w′ θ (toℕ j)) where

  private
    v₀ : Sg
    v₀ = at s fin x₀ θ₀

    base : SgT Θ
    base = s x₀ +T constT (-S v₀)

    fin-base : FinT base
    fin-base = FinT-+T {f = s x₀} {constT (-S v₀)} (fin x₀) (FinT-constT (-S v₀))

    a : SgT Θ
    a = base +T (-T dotT (suc d′) (tω x₀) w)

    fa : FinT a
    fa = FinT-+T {f = base} { -T dotT (suc d′) (tω x₀) w} fin-base
           (FinT-negT {f = dotT (suc d′) (tω x₀) w} (FinT-dotT (suc d′) (tω x₀) w fw))

    W : QBS.∣_∣ Θ → Vecˢ (suc d′)
    W θ j = atSg (w j) (fw j) θ

    paired : ∀ θ → (tω x₀ · W θ) ≃ (Σ[< suc d′ ] (λ i → w′ θ i *S tωᴾ s fin d′ tω θ₀ x₀ i))
    paired θ = sym (trans (Σ-ext (w′ θ) (tω x₀))
      (Σ-cong (suc d′) (λ j → trans (*-comm (w′ θ (toℕ j)) (tω x₀ j))
                             (*-cong (refl {tω x₀ j}) (sym (w-at θ j))))))

    a-at : ∀ θ → atSg a fa θ ≃
      (ratio s fin d′ tω θ₀ θ x₀ - (Σ[< suc d′ ] (λ i → w′ θ i *S tωᴾ s fin d′ tω θ₀ x₀ i)))
    a-at θ = trans (atSg-+ fin-base (FinT-negT {f = dotT (suc d′) (tω x₀) w} (FinT-dotT (suc d′) (tω x₀) w fw)) θ)
      (+-cong (trans (atSg-+ (fin x₀) (FinT-constT (-S v₀)) θ)
                     (+-cong (refl {at s fin x₀ θ}) (atSg-const {Θ} (-S v₀) θ)))
              (trans (atSg-neg (FinT-dotT (suc d′) (tω x₀) w fw) θ)
                     (-‿cong (trans (atSg-dot (suc d′) (tω x₀) fw θ) (paired θ)))))

  anchored : Conclusions s fin d′ tω θ₀ m′ ε
  anchored = conclusions s fin d′ tω θ₀ m′
    (λ θ → ratio s fin d′ tω θ₀ θ x₀ - (Σ[< suc d′ ] (λ i → w′ θ i *S tωᴾ s fin d′ tω θ₀ x₀ i)))
    w′ ε (λ θ → Closeness.at-datum (close θ)) x₀ a w fa fw a-at w-at
