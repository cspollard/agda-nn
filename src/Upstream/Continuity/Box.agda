{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Continuity.Box
-- (UPSTREAM.md).  Same parameters as the target module.
--
--   ucᴮ-resp   in an Archimedean field, a function uniformly continuous
--              on a box takes ≈ values at points of the box that agree
--              (≈) on the first d coordinates
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Continuity.Box
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ) renaming (_<_ to _<ℕ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; Within; mkWithin)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ≈0⇒∣∣≤; ∣∣≤-upper; ∣∣≤-lower)
open import Data.Real.Abstract.Continuity.Box F L using (Point; _∈ᴮ[_,_]; IsUniformlyContinuousᴮ)
open import Upstream.Complete F using (Within-all⇒≈)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

ucᴮ-resp : IsArchimedean → ∀ {d l u f} → IsUniformlyContinuousᴮ d l u f →
           ∀ {x y} → _∈ᴮ[_,_] {d} x l u → _∈ᴮ[_,_] {d} y l u →
           (∀ i → i <ℕ d → x i ≈ y i) → f x ≈ f y
ucᴮ-resp arch {f = f} uc {x} {y} x∈ y∈ e = Within-all⇒≈ arch within
  where
  open IsUniformlyContinuousᴮ uc

  close : ∀ n → ∣ f x - f y ∣ ≤ 1/[1+ n ]
  close n = est n x y x∈ y∈ (λ i i<d →
    ≈0⇒∣∣≤ (trans (+-cong (e i i<d) refl) (-‿inverseʳ (y i))) (0≤1/[1+] (ω n)))

  within : ∀ n → Within 1/[1+ n ] (f x) (f y)
  within n = mkWithin (∣∣≤-lower (close n))
    (≤-respˡ-≈ (solve 2 (λ a b → :- (a :- b) := b :- a) refl (f x) (f y)) (∣∣≤-upper (close n)))
