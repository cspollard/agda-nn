{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- (a) Lists up to order are the free commutative monoid on a setoid
-- (UAT.Exchange.CategoricalStatements, Free).
--
--   pool-resp   the pool respects permutation up to the equality of X
--   free        the pool is a monoid homomorphism that extends t, and
--               the only one
------------------------------------------------------------------------

module UAT.Exchange.Free where

open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Morphism.Structures
open import Data.List.Base using (List; []; _∷_)
import Data.List.Relation.Binary.Permutation.Setoid as Permutation
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)

import UAT.Exchange.Chains as Chains
open import UAT.Exchange.CategoricalStatements

module _ {c₁ ℓ₁ c₂ ℓ₂} (X : Setoid c₁ ℓ₁) (M : CommutativeMonoid c₂ ℓ₂)
         (t : Func X (CommutativeMonoid.setoid M)) where

  open CommutativeMonoid M renaming (refl to ≈refl; trans to ≈trans; sym to ≈sym)
  open Permutation X using (_↭_; refl; prep; swap; trans)

  private
    pooled = poolₜ X M t

    pool-≋ : ∀ {xs ys} → Pointwise (Setoid._≈_ X) xs ys → pooled xs ≈ pooled ys
    pool-≋ []       = ≈refl
    pool-≋ (e ∷ es) = ∙-cong (Func.cong t e) (pool-≋ es)

  pool-resp : ∀ {xs ys} → xs ↭ ys → pooled xs ≈ pooled ys
  pool-resp (refl es)       = pool-≋ es
  pool-resp (prep e p)      = ∙-cong (Func.cong t e) (pool-resp p)
  pool-resp (swap e₁ e₂ p)  =
    ≈trans (≈sym (assoc _ _ _))
    (≈trans (∙-cong (≈trans (comm _ _) (∙-cong (Func.cong t e₂) (Func.cong t e₁))) (pool-resp p))
            (assoc _ _ _))
  pool-resp (trans p q)     = ≈trans (pool-resp p) (pool-resp q)

  free : Free X M t
  free = (homomorphism , single) , unique
    where
    homomorphism = record
      { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = pool-resp }
        ; homo = Chains.pool-++ M (t ⟨$⟩_)
        }
      ; ε-homo = ≈refl
      }

    single : ∀ x → pooled (x ∷ []) ≈ t ⟨$⟩ x
    single x = identityʳ _

    unique : ∀ h → Extends X M t h → ∀ xs → h xs ≈ pooled xs
    unique h (hom , ext) []       = ε-homo
      where open Algebra.Morphism.Structures.MonoidMorphisms.IsMonoidHomomorphism hom
    unique h (hom , ext) (x ∷ xs) = ≈trans (homo (x ∷ []) xs) (∙-cong (ext x) (unique h (hom , ext) xs))
      where open Algebra.Morphism.Structures.MonoidMorphisms.IsMonoidHomomorphism hom
