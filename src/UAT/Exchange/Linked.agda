{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- When exchanges of pairs link any two sets with equal pools.  Each
-- proof has the type of the same name in UAT.Exchange.Statements.
--
--   submonoid-linked   the image of t is a submonoid:
--                      (x , y) → (z , e) with t e ≈ ε, t z ≈ t x ∙ t y
--   idempotent-linked  ∙ idempotent and the image closed under it:
--                      (x , y) → (z , z)
--   selective-linked   ∙ returns one of its arguments, as max does
------------------------------------------------------------------------

module UAT.Exchange.Linked where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.List.Base using (List; []; _∷_; [_]; length; replicate)
open import Data.List.Relation.Binary.Permutation.Propositional using (swap; ↭-refl)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (suc-injective)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Function.Base using (id)
open import Level using (Level)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅◅_)
import Relation.Binary.PropositionalEquality.Core as ≡
open ≡ using (_≡_)

import UAT.Exchange.Base as Base
import UAT.Exchange.Chains as Chains
import UAT.Exchange.Statements as S

private
  variable
    c ℓ x : Level

module _ (M : CommutativeMonoid c ℓ) {X : Set x} (t : X → CommutativeMonoid.Carrier M) where
  open CommutativeMonoid M renaming (ε to 1ᴹ)
  open Base M
  open Chains M t

  private
    1≤2 : 1 ≤ 2
    1≤2 = s≤s z≤n

    2≤2 : 2 ≤ 2
    2≤2 = s≤s (s≤s z≤n)

    -- (x , y) → (z , w), a single exchange of pairs.
    pair : ∀ x y z w rest → (t x ∙ t y) ≈ (t z ∙ t w) → Linked t 2 (x ∷ y ∷ rest) (z ∷ w ∷ rest)
    pair x y z w rest h = linked-exchange (x ∷ y ∷ []) (z ∷ w ∷ []) rest ≡.refl 2≤2
      (trans (∙-congˡ (identityʳ (t y))) (trans h (sym (∙-congˡ (identityʳ (t w))))))

    -- Lists of length zero are trivially linked.
    both-empty : ∀ {d} (xs ys : List X) → length xs ≡ 0 → length ys ≡ 0 → Linked t d xs ys
    both-empty [] [] _ _ = ε

  submonoid-linked : S.SubmonoidLinked M t
  submonoid-linked ((e , te) , closed) zero    xs       ys       lx ly h = both-empty xs ys lx ly
  submonoid-linked ((e , te) , closed) (suc n) (x ∷ xs) (y ∷ ys) lx ly h =
       proj₁ (proj₂ cx)
    ◅◅ linked-≡ (≡.cong (λ k → proj₁ cx ∷ replicate k e) (suc-injective lx))
    ◅◅ linked-one (replicate n e) 1≤2
         (trans (proj₂ (proj₂ cx)) (trans h (sym (proj₂ (proj₂ cy)))))
    ◅◅ linked-≡ (≡.cong (λ k → proj₁ cy ∷ replicate k e) (≡.sym (suc-injective ly)))
    ◅◅ linked-sym (proj₁ (proj₂ cy))
    where
    -- Every list is linked to one element followed by units.
    collapse : ∀ x xs → Σ[ z ∈ X ] (Linked t 2 (x ∷ xs) (z ∷ replicate (length xs) e) × t z ≈ pool t (x ∷ xs))
    collapse x []         = x , ε , sym (identityʳ (t x))
    collapse x (y ∷ rest) =
      z , pair x y w e rest (trans (sym (proj₂ (closed x y))) (sym (trans (∙-congˡ te) (identityʳ _))))
          ◅◅ linked-permute (swap w e ↭-refl)
          ◅◅ linked-++ˡ [ e ] (proj₁ (proj₂ ih))
          ◅◅ linked-permute (swap e z ↭-refl)
        , trans (proj₂ (proj₂ ih)) (trans (∙-congʳ (proj₂ (closed x y))) (assoc _ _ _))
      where
      w  = proj₁ (closed x y)
      ih = collapse w rest
      z  = proj₁ ih

    cx = collapse x xs
    cy = collapse y ys

  idempotent-linked : S.IdempotentLinked M t
  idempotent-linked idem closed zero    xs       ys       lx ly h = both-empty xs ys lx ly
  idempotent-linked idem closed (suc n) (x ∷ xs) (y ∷ ys) lx ly h =
       proj₁ (proj₂ cx)
    ◅◅ linked-≡ (≡.cong (λ k → replicate k (proj₁ cx)) lx)
    ◅◅ linked-replicate (suc n) 1≤2 (trans (proj₂ (proj₂ cx)) (trans h (sym (proj₂ (proj₂ cy)))))
    ◅◅ linked-≡ (≡.cong (λ k → replicate k (proj₁ cy)) (≡.sym ly))
    ◅◅ linked-sym (proj₁ (proj₂ cy))
    where
    -- z ∷ w ∷ … ∷ w → z ∷ z ∷ … ∷ z, one pair at a time.
    absorb : ∀ z w m → (t z ∙ t w) ≈ (t z ∙ t z) → Linked t 2 (z ∷ replicate m w) (z ∷ replicate m z)
    absorb z w zero    k = ε
    absorb z w (suc m) k =
      pair z w z z (replicate m w) k ◅◅ linked-++ˡ [ z ] (absorb z w m k)

    Collapsed : X → List X → Set _
    Collapsed x xs = Σ[ z ∈ X ] (Linked t 2 (x ∷ xs) (replicate (suc (length xs)) z) × t z ≈ pool t (x ∷ xs))

    collapse : ∀ x xs → Collapsed x xs
    collapse x []         = x , ε , sym (identityʳ (t x))
    collapse x (y ∷ rest) =
      z , linked-++ˡ [ x ] (proj₁ (proj₂ ih))
          ◅◅ pair x w z z (replicate (length rest) w) (sym (trans (∙-cong tz tz) (idem _)))
          ◅◅ linked-++ˡ [ z ] (absorb z w (length rest) (trans absorbs (sym (trans (∙-cong tz tz) (idem _)))))
        , trans tz (∙-congˡ (proj₂ (proj₂ ih)))
      where
      ih = collapse y rest
      w  = proj₁ ih
      z  = proj₁ (closed x w)
      tz : t z ≈ (t x ∙ t w)
      tz = proj₂ (closed x w)
      absorbs : (t z ∙ t w) ≈ (t x ∙ t w)
      absorbs = trans (∙-congʳ tz) (trans (assoc _ _ _) (∙-congˡ (idem _)))

    cx = collapse x xs
    cy = collapse y ys

  selective-linked : S.SelectiveLinked M t
  selective-linked sel = idempotent-linked
    (λ m → [ id , id ]′ (sel m m))
    (λ x y → [ (λ h → x , sym h) , (λ h → y , sym h) ]′ (sel (t x) (t y)))
