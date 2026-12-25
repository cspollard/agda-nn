{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Points of UAT (coordinates ℕ → A, of which the first m count) and
-- vectors of qbs (Fin m → A), over qbs's signed values.
--
--   ext, ext-toℕ    a vector as a point, with 0S past its length
--   res, res-ext    a point as a vector: its first m coordinates
--   ≡⇒≃             equal signed values are ≃
--   Σ-fin           agda-reals' Σ[< m ] is qbs's Σ m
--   Σ-ext           the same for a product with an extended vector
--   all-fin         a property of the indices i < m, from Fin m
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Coordinates (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _*S_; 0S; signedRing)
open SignedInstance lem₁ using (isOrderedHeytingField; isPseudoOrderedLattice)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField isOrderedHeytingField using (trans; +-cong; *-cong; +-identityˡ)
  renaming (refl to ≈refl)
open import Data.Real.Abstract.Series.Base isOrderedHeytingField isPseudoOrderedLattice using (Σ[<_]_; Σ-split)
open SgLinAlg signedRing using (Vec; Σ; Σ-cong)

ext : ∀ {m} → Vec m → ℕ → Sg
ext {zero}  v _       = 0S
ext {suc m} v zero    = v zero
ext {suc m} v (suc i) = ext (λ j → v (suc j)) i

res : ∀ {m} → (ℕ → Sg) → Vec m
res y i = y (toℕ i)

ext-toℕ : ∀ {m} (v : Vec m) i → ext v (toℕ i) ≡ v i
ext-toℕ v zero    = refl
ext-toℕ v (suc i) = ext-toℕ (λ j → v (suc j)) i

-- A property of the indices below m may be checked on Fin m.
all-fin : ∀ {m p} (P : ℕ → Set p) → (∀ (i : Fin m) → P (toℕ i)) → ∀ i → i <ℕ m → P i
all-fin P h i i<m = subst P (toℕ-fromℕ< i<m) (h (fromℕ< i<m))

≡⇒≃ : ∀ {x y : Sg} → x ≡ y → x ≃ y
≡⇒≃ refl = ≈refl

Σ-fin : ∀ m (g : ℕ → Sg) → (Σ[< m ] g) ≃ Σ m (λ i → g (toℕ i))
Σ-fin zero    g = ≈refl
Σ-fin (suc m) g = trans (Σ-split g 1 m) (+-cong (+-identityˡ (g 0)) (Σ-fin m (λ i → g (suc i))))

Σ-ext : ∀ {m} (α : ℕ → Sg) (v : Vec m) → (Σ[< m ] (λ i → α i *S ext v i)) ≃ Σ m (λ i → α (toℕ i) *S v i)
Σ-ext {m} α v = trans (Σ-fin m _) (Σ-cong m (λ i → *-cong ≈refl (≡⇒≃ (ext-toℕ v i))))
