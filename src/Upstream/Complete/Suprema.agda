{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Complete (UPSTREAM.md).
-- The lattice L is a parameter more than the target module has.
--
--   HasSuprema      every increasing sequence with an upper bound has a
--                   least one
--   HasSuprema⁺     the same for sequences of non-negative numbers
--   shift-suprema   which is enough: subtract the first term
--   sup⇒complete    then (HasSuprema⁺) the field is Cauchy complete
--
-- For a regular sequence x the numbers x n − 1/(n+1) are at most the limit;
-- the limit is the supremum of their running maxima.  So suprema alone
-- suffice, without infima.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Complete.Suprema
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; proj₁; proj₂; _,_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y)
open import Data.Real.Abstract.Complete F using (1/[1+_]; IsRegular; IsLimit; IsCauchyComplete; mkWithin; module Within)
open import Data.Real.Abstract.Field.Abs F L using (≤⇒0≤-)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; x-y+y≈x)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

HasSuprema : Set (a ⊔ˡ ℓ₃)
HasSuprema = ∀ (z : ℕ → A) → (∀ n → z n ≤ z (suc n)) → ∀ b → (∀ n → z n ≤ b) →
             Σ[ s ∈ A ] (∀ n → z n ≤ s) × (∀ c → (∀ n → z n ≤ c) → s ≤ c)

HasSuprema⁺ : Set (a ⊔ˡ ℓ₃)
HasSuprema⁺ = ∀ (z : ℕ → A) → (∀ n → 0# ≤ z n) → (∀ n → z n ≤ z (suc n)) → ∀ b → (∀ n → z n ≤ b) →
              Σ[ s ∈ A ] (∀ n → z n ≤ s) × (∀ c → (∀ n → z n ≤ c) → s ≤ c)

shift-suprema : HasSuprema⁺ → HasSuprema
shift-suprema sup⁺ z inc b z≤b = proj₁ least + z 0 ,
  (λ n → ≤-respˡ-≈ (x-y+y≈x (z n) (z 0)) (+-mono-≤ (z 0) (proj₁ (proj₂ least) n))) ,
  (λ c z≤c → ≤-respʳ-≈ (x-y+y≈x c (z 0))
    (+-mono-≤ (z 0) (proj₂ (proj₂ least) (c - z 0) (λ n → +-mono-≤ (- z 0) (z≤c n)))))
  where
  from-0 : ∀ n → z 0 ≤ z n
  from-0 zero    = ≤-refl
  from-0 (suc n) = ≤-trans (from-0 n) (inc n)

  least = sup⁺ (λ n → z n - z 0) (λ n → ≤⇒0≤- (from-0 n)) (λ n → +-mono-≤ (- z 0) (inc n))
               (b - z 0) (λ n → +-mono-≤ (- z 0) (z≤b n))

sup⇒complete : HasSuprema⁺ → IsCauchyComplete
sup⇒complete sup⁺ = record { limit = limit }
  where
  module _ (x : ℕ → A) (reg : IsRegular x) where
    below : ℕ → A
    below n = x n - 1/[1+ n ]

    top : ℕ → A
    top zero    = below 0
    top (suc n) = top n ⊔ below (suc n)

    below≤top : ∀ n → below n ≤ top n
    below≤top zero    = ≤-refl
    below≤top (suc n) = y≤x⊔y (top n) (below (suc n))

    below≤ : ∀ n m → below n ≤ (x m + 1/[1+ m ])
    below≤ n m = ≤-respˡ-≈ (solve 3 (λ a b c → (a :- b) :+ (b :- c) := a :- c) refl (x n) (x m) 1/[1+ n ])
      (≤-respʳ-≈ (solve 3 (λ b c e → (c :+ e) :+ (b :- c) := b :+ e) refl (x m) 1/[1+ n ] 1/[1+ m ])
        (+-mono-≤ (x m - 1/[1+ n ]) (Within.upper (reg n m))))

    top≤ : ∀ m n → top n ≤ (x m + 1/[1+ m ])
    top≤ m zero    = below≤ 0 m
    top≤ m (suc n) = ⊔-lub (top≤ m n) (below≤ (suc n) m)

    least = shift-suprema sup⁺ top (λ n → x≤x⊔y (top n) (below (suc n))) (x 0 + 1/[1+ 0 ]) (top≤ 0)

    limit : Σ[ l ∈ A ] IsLimit x l
    limit = proj₁ least , λ n → mkWithin
      (≤-respˡ-≈ (solve 3 (λ a e s → (a :- e) :+ (e :- s) := a :- s) refl (x n) 1/[1+ n ] (proj₁ least))
        (≤-respʳ-≈ (solve 2 (λ e s → s :+ (e :- s) := e) refl 1/[1+ n ] (proj₁ least))
          (+-mono-≤ (1/[1+ n ] - proj₁ least) (≤-trans (below≤top n) (proj₁ (proj₂ least) n)))))
      (≤-respʳ-≈ (solve 2 (λ a e → (a :+ e) :- a := e) refl (x n) 1/[1+ n ])
        (+-mono-≤ (- x n) (proj₂ (proj₂ least) (x n + 1/[1+ n ]) (top≤ n))))
