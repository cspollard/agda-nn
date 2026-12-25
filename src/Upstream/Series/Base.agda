{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Series.Base (UPSTREAM.md).
-- Same parameters as the target module.
--
--   Σ-weighted≤     Σ ∣ w i ∣ ≤ C and ∣ v i ∣ ≤ t give ∣ Σ w i · v i ∣ ≤ C · t:
--                   the ∞-norm of a row
--   rows-bounded    in an Archimedean field one natural number bounds
--                   Σᵢ<p ∣ M j i ∣ for all rows j < d of a matrix: its
--                   operator norm for the ℓ∞ distance
--   choose<         a value for every i < p, as a sequence
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Series.Base
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Empty using (⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Nat.Properties using (_<?_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣*∣≤)
open import Data.Real.Abstract.Field.Modulus F using (bound-ℕ)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-∣∣≤; Σ-mono<; Σ-*ʳ)
open import Upstream.Continuity.Box F L using (common-ℕ)

Σ-weighted≤ : ∀ m {w v : ℕ → A} {C t} → (Σ[< m ] (λ i → ∣ w i ∣)) ≤ C → 0# ≤ t →
              (∀ i → i ℕ.< m → ∣ v i ∣ ≤ t) → ∣ Σ[< m ] (λ i → w i * v i) ∣ ≤ (C * t)
Σ-weighted≤ m {w} {v} {C} {t} w≤ 0≤t v≤ =
  ≤-trans (Σ-∣∣≤ (λ i → w i * v i) m)
  (≤-trans (Σ-mono< m (λ i i<m → ∣*∣≤ (≤-refl {∣ w i ∣}) (v≤ i i<m)))
  (≤-respˡ-≈ (sym (Σ-*ʳ t (λ i → ∣ w i ∣) m)) (*-mono-≤-nonneg 0≤t w≤)))

rows-bounded : IsArchimedean → ∀ d p (M : ℕ → ℕ → A) →
               Σ[ K ∈ ℕ ] (∀ j → j ℕ.< d → (Σ[< p ] (λ i → ∣ M j i ∣)) ≤ fromℕ K)
rows-bounded arch d p M = common-ℕ d (λ j m≤n h → ≤-trans h (fromℕ-mono-≤ m≤n))
  (λ j _ → bound-ℕ arch (Σ[< p ] (λ i → ∣ M j i ∣)))

choose< : ∀ {q} p {P : ℕ → A → Set q} → (∀ i → i ℕ.< p → Σ[ x ∈ A ] P i x) →
          Σ[ f ∈ (ℕ → A) ] (∀ i → i ℕ.< p → P i (f i))
choose< p {P} h = (λ i → value i (i <? p)) , λ i i<p → holds i (i <? p) i<p
  where
  value : ∀ i → Dec (i ℕ.< p) → A
  value i (yes i<p) = proj₁ (h i i<p)
  value i (no _)    = 0#

  holds : ∀ i (q : Dec (i ℕ.< p)) → i ℕ.< p → P i (value i q)
  holds i (yes i<p) _   = proj₂ (h i i<p)
  holds i (no i≮p)  i<p = ⊥-elim (i≮p i<p)
