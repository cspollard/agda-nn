{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- (d) Exchanges of at most d data are the congruence generated in degree
-- ≤ d (UAT.Exchange.CategoricalStatements).
--
--   generated       Linked d is the least equivalence that ignores order,
--                   is closed under ++ and contains the pairs of equal
--                   size ≤ d with equal pools
--   factorisation-theorem
--                   linked-theorem: if LinkedAt d n, that is if that
--                   congruence relates all sets of size n with equal
--                   pools, a P that respects adding data and factorises
--                   through the pool at sizes ≤ d does so at n
------------------------------------------------------------------------

module UAT.Exchange.Generated where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.List.Base using (List; []; _++_)
open import Data.List.Properties using (++-identityʳ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Level using (Level)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
import Relation.Binary.PropositionalEquality.Properties as ≡ₚ
open import Relation.Binary.Structures using (IsEquivalence)

import UAT.Exchange.Base as Base
import UAT.Exchange.Chains as Chains
open import UAT.Exchange.CategoricalStatements
open import UAT.Exchange.Factor using (factors-iff)
open import UAT.Exchange.Theorem using (linked-theorem)

module _ {c₁ c₂ ℓ₂} (M : CommutativeMonoid c₂ ℓ₂) {X : Set c₁} (t : X → CommutativeMonoid.Carrier M) where

  open Base M using (Step; permute; exchange; Linked)
  open Chains M t using (linked-sym; linked-permute; linked-++; linked-exchange)

  linked-closed : ∀ d → Closed M t d (Linked t d)
  linked-closed d = record
    { isEquivalence = record { refl = ε ; sym = linked-sym ; trans = _◅◅_ }
    ; permutation   = linked-permute
    ; joined        = linked-++
    ; pairs         = λ as bs len le e →
        ≡.subst₂ (Linked t d) (++-identityʳ as) (++-identityʳ bs) (linked-exchange as bs [] len le e)
    }

  generated : ∀ d r → GeneratedBy M t d r
  generated d r = linked-closed d , least
    where
    least : (R : Rel (List X) r) → Closed M t d R → ∀ {xs ys} → Linked t d xs ys → R xs ys
    least R closed = along
      where
      open Closed closed
      module E = IsEquivalence isEquivalence

      one : ∀ {xs ys} → Step t d xs ys → R xs ys
      one (permute p)                  = permutation p
      one (exchange as bs zs len le e) = joined (pairs as bs len le e) (E.refl {zs})

      along : ∀ {xs ys} → Linked t d xs ys → R xs ys
      along ε       = E.refl
      along (s ◅ l) = E.trans (one s) (along l)

  factorisation-theorem : ∀ {c₃ ℓ₃} (Y : Setoid c₃ ℓ₃) (P : List X → Setoid.Carrier Y) →
    FactorisationTheorem M t Y P
  factorisation-theorem Y P d reorder cong small n linked =
    proj₁ (iff n) (linked-theorem M t (λ xs ys → P xs Y.≈ P ys) posterior cong
      (λ m m≤d → proj₂ (iff m) (small m m≤d)) n linked)
    where
    module Y = Setoid Y

    iff = factors-iff (≡ₚ.setoid X) M (discrete M t) Y P

    posterior = record
      { isEquiv = record { refl = Y.refl ; sym = Y.sym ; trans = Y.trans }
      ; reorder = reorder
      }
