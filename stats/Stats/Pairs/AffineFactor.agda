{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- If s is affine in T₁ and in T₂, and the matrix of the first has a left
-- inverse R, then T₁ is affine in T₂: solve  s = A₁ T₁ + b₁  for T₁.
-- Over any commutative ring.
------------------------------------------------------------------------

open import Algebra.Bundles using (CommutativeRing)

module Stats.Pairs.AffineFactor {c ℓ} (K : CommutativeRing c ℓ) where

open import Data.Nat.Base using (ℕ)
import Algebra.Properties.Group as GroupProperties

open import QBS.Analysis.SgLinAlg using (module SgLinAlg)

open CommutativeRing K
open SgLinAlg K
open GroupProperties +-group using (//-rightDividesʳ)

module _ {d} {D : Set d} {k m₁ m₂ : ℕ} (s : D → Vec k) (T₁ : D → Vec m₁) (T₂ : D → Vec m₂)
         (A₁ : Mat k m₁) (b₁ : Vec k) (A₂ : Mat k m₂) (b₂ : Vec k)
         (e₁ : ∀ x → s x ≈V A₁ *Mv T₁ x +V b₁) (e₂ : ∀ x → s x ≈V A₂ *Mv T₂ x +V b₂)
         (R : Mat m₁ k) (left : R *M A₁ ≈M idM) where

  private
    shift : Vec k
    shift j = b₂ j + - b₁ j

    solved : ∀ x → A₁ *Mv T₁ x ≈V A₂ *Mv T₂ x +V shift
    solved x j = trans (sym (//-rightDividesʳ (b₁ j) ((A₁ *Mv T₁ x) j)))
      (trans (+-cong (trans (sym (e₁ x j)) (e₂ x j)) refl) (+-assoc _ _ _))

  factor : ∀ x → T₁ x ≈V (R *M A₂) *Mv T₂ x +V R *Mv shift
  factor x i =
    trans (sym (idM-*Mv (T₁ x) i))
    (trans (Σ-cong m₁ (λ l → *-cong (sym (left i l)) refl))
    (trans (*Mv-assoc R A₁ (T₁ x) i)
    (trans (Σ-cong k (λ j → *-cong refl (solved x j)))
    (trans (*Mv-+ R (A₂ *Mv T₂ x) shift i)
    (+-cong (sym (*Mv-assoc R A₂ (T₂ x) i)) refl)))))
