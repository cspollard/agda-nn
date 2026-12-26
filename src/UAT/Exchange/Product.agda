{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A product of embedders, for example a sum and a maximum together: if
-- the components are each linked at size n by exchanges of size d ≥ 2,
-- so is the pair.  product-linked has type
-- UAT.Exchange.Statements.ProductLinked.
--
-- A chain in the first component is lifted to lists of pairs, keeping
-- the second components in place; a permutation of the first components
-- alone is a chain of swaps (a , u) (b , v) → (b , u) (a , v), which are
-- exchanges of size 2.  Then the same for the second component.
------------------------------------------------------------------------

module UAT.Exchange.Product where

open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Construct.DirectProduct as Direct
open import Data.List.Base using (List; []; _∷_; [_]; _++_; length; map)
open import Data.List.Properties using (∷-injective; length-map; map-++; map-∘; map-id; map-cong)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺)
open import Data.Nat.Base using (ℕ; suc; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
import Data.Product.Base as Product
open import Level using (Level)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
import Relation.Binary.Construct.Closure.ReflexiveTransitive as Star
import Relation.Binary.PropositionalEquality.Core as ≡
open ≡ using (_≡_)

import UAT.Exchange.Base as Base
import UAT.Exchange.Chains as Chains
import UAT.Exchange.Statements as S

private
  variable
    c ℓ c′ ℓ′ x x′ : Level
    A : Set x
    B : Set x′

module _ (M : CommutativeMonoid c ℓ) (M′ : CommutativeMonoid c′ ℓ′) {X : Set x} {X′ : Set x′}
         (t : X → CommutativeMonoid.Carrier M) (t′ : X′ → CommutativeMonoid.Carrier M′) where
  private
    module M = CommutativeMonoid M
    module M′ = CommutativeMonoid M′
    M× = Direct.commutativeMonoid M M′
    module M× = CommutativeMonoid M×
    t× : X × X′ → M×.Carrier
    t× p = t (proj₁ p) , t′ (proj₂ p)

  open Base using (Step; Linked; permute; exchange; pool)
  open Chains M× t× using (linked-++ˡ; linked-exchange)

  -- The pool of a list of pairs is the pair of pools.
  pool₁ : ∀ ps → proj₁ (pool M× t× ps) ≡ pool M t (map proj₁ ps)
  pool₁ []       = ≡.refl
  pool₁ (p ∷ ps) = ≡.cong (t (proj₁ p) M.∙_) (pool₁ ps)

  pool₂ : ∀ ps → proj₂ (pool M× t× ps) ≡ pool M′ t′ (map proj₂ ps)
  pool₂ []       = ≡.refl
  pool₂ (p ∷ ps) = ≡.cong (t′ (proj₂ p) M′.∙_) (pool₂ ps)

  private
    pools : ∀ ps qs → pool M t (map proj₁ ps) M.≈ pool M t (map proj₁ qs) →
            pool M′ t′ (map proj₂ ps) M′.≈ pool M′ t′ (map proj₂ qs) → pool M× t× ps M×.≈ pool M× t× qs
    pools ps qs h h′ =
      ≡.subst₂ M._≈_ (≡.sym (pool₁ ps)) (≡.sym (pool₁ qs)) h ,
      ≡.subst₂ M′._≈_ (≡.sym (pool₂ ps)) (≡.sym (pool₂ qs)) h′

    -- Lifting keeps the second components where they are.
    Lift : ℕ → List (X × X′) → List X → Set _
    Lift d ps as = Σ[ qs ∈ List (X × X′) ]
      (Linked M× t× d ps qs × map proj₁ qs ≡ as × map proj₂ qs ≡ map proj₂ ps)

    split : ∀ (as zs : List X) (ps : List (X × X′)) → map proj₁ ps ≡ as ++ zs →
            Σ[ ps₁ ∈ List (X × X′) ] Σ[ ps₂ ∈ List (X × X′) ]
              (ps ≡ ps₁ ++ ps₂ × map proj₁ ps₁ ≡ as × map proj₁ ps₂ ≡ zs)
    split []       zs ps       e = [] , ps , ≡.refl , ≡.refl , e
    split (a ∷ as) zs (p ∷ ps) e =
      let h , rest = ∷-injective e
          ps₁ , ps₂ , e₀ , e₁ , e₂ = split as zs ps rest
      in p ∷ ps₁ , ps₂ , ≡.cong (p ∷_) e₀ , ≡.cong₂ _∷_ h e₁ , e₂

    -- New first components beside the old second ones.
    pair-up : (bs : List X) (ps : List (X × X′)) → length bs ≡ length ps →
              Σ[ qs ∈ List (X × X′) ] (map proj₁ qs ≡ bs × map proj₂ qs ≡ map proj₂ ps)
    pair-up []       []       e = [] , ≡.refl , ≡.refl
    pair-up (b ∷ bs) (p ∷ ps) e =
      let qs , e₁ , e₂ = pair-up bs ps (ℕP.suc-injective e)
      in (b , proj₂ p) ∷ qs , ≡.cong (b ∷_) e₁ , ≡.cong (proj₂ p ∷_) e₂

  module _ {d : ℕ} (2≤d : 2 ≤ d) where

    private
      lift-↭ : ∀ {as bs} → as ↭ bs → ∀ ps → map proj₁ ps ≡ as → Lift d ps bs
      lift-↭ refl ps e = ps , ε , e , ≡.refl
      lift-↭ (prep a r) (p ∷ ps) e =
        let h , rest = ∷-injective e
            qs , l , e₁ , e₂ = lift-↭ r ps rest
        in p ∷ qs , linked-++ˡ [ p ] l , ≡.cong₂ _∷_ h e₁ , ≡.cong (proj₂ p ∷_) e₂
      lift-↭ (swap a b r) ((a₀ , u) ∷ (b₀ , v) ∷ ps) e =
        let h , rest  = ∷-injective e
            h′ , rest′ = ∷-injective rest
            qs , l , e₁ , e₂ = lift-↭ r ps rest′
        in (b₀ , u) ∷ (a₀ , v) ∷ qs
         , linked-++ˡ ((a₀ , u) ∷ (b₀ , v) ∷ []) l
           ◅◅ linked-exchange ((a₀ , u) ∷ (b₀ , v) ∷ []) ((b₀ , u) ∷ (a₀ , v) ∷ []) qs ≡.refl 2≤d
                (pools ((a₀ , u) ∷ (b₀ , v) ∷ []) ((b₀ , u) ∷ (a₀ , v) ∷ [])
                   (M.trans (M.sym (M.assoc _ _ _)) (M.trans (M.∙-congʳ (M.comm _ _)) (M.assoc _ _ _)))
                   M′.refl)
         , ≡.cong₂ _∷_ h′ (≡.cong₂ _∷_ h e₁)
         , ≡.cong (λ w → u ∷ v ∷ w) e₂
      lift-↭ (trans r r′) ps e =
        let qs , l , e₁ , e₂ = lift-↭ r ps e
            qs′ , l′ , e₁′ , e₂′ = lift-↭ r′ qs e₁
        in qs′ , l ◅◅ l′ , e₁′ , ≡.trans e₂′ e₂

      lift-step : ∀ {as bs} → Step M t d as bs → ∀ ps → map proj₁ ps ≡ as → Lift d ps bs
      lift-step (permute r) ps e = lift-↭ r ps e
      lift-step (exchange as bs zs len le h) ps e =
        let ps₁ , ps₂ , e₀ , e₁ , e₂ = split as zs ps e
            size : length as ≡ length ps₁
            size = ≡.trans (≡.cong length (≡.sym e₁)) (length-map proj₁ ps₁)
            qs , f₁ , f₂ = pair-up bs ps₁ (≡.trans (≡.sym len) size)
        in qs ++ ps₂
         , ≡.subst (λ w → Linked M× t× d w (qs ++ ps₂)) (≡.sym e₀)
             (linked-exchange ps₁ qs ps₂
                (≡.trans (≡.sym size) (≡.trans len (≡.trans (≡.cong length (≡.sym f₁)) (length-map proj₁ qs))))
                (≡.subst (_≤ d) size le)
                (pools ps₁ qs
                   (≡.subst₂ (λ v w → pool M t v M.≈ pool M t w) (≡.sym e₁) (≡.sym f₁) h)
                   (≡.subst (λ w → pool M′ t′ (map proj₂ ps₁) M′.≈ pool M′ t′ w) (≡.sym f₂) M′.refl)))
         , ≡.trans (map-++ proj₁ qs ps₂) (≡.cong₂ _++_ f₁ e₂)
         , ≡.trans (map-++ proj₂ qs ps₂)
             (≡.trans (≡.cong (_++ map proj₂ ps₂) f₂)
               (≡.trans (≡.sym (map-++ proj₂ ps₁ ps₂)) (≡.cong (map proj₂) (≡.sym e₀))))

    lift : ∀ {as bs} → Linked M t d as bs → ∀ ps → map proj₁ ps ≡ as → Lift d ps bs
    lift ε       ps e = ps , ε , e , ≡.refl
    lift (s ◅ r) ps e =
      let qs , l , e₁ , e₂ = lift-step s ps e
          qs′ , l′ , e₁′ , e₂′ = lift r qs e₁
      in qs′ , l ◅◅ l′ , e₁′ , ≡.trans e₂′ e₂

------------------------------------------------------------------------
-- Swapping the two components

private
  map-₁-swap : (ps : List (A × B)) → map proj₁ (map Product.swap ps) ≡ map proj₂ ps
  map-₁-swap []       = ≡.refl
  map-₁-swap (p ∷ ps) = ≡.cong (proj₂ p ∷_) (map-₁-swap ps)

  map-₂-swap : (ps : List (A × B)) → map proj₂ (map Product.swap ps) ≡ map proj₁ ps
  map-₂-swap []       = ≡.refl
  map-₂-swap (p ∷ ps) = ≡.cong (proj₁ p ∷_) (map-₂-swap ps)

  swap-swap : (ps : List (A × B)) → map Product.swap (map Product.swap ps) ≡ ps
  swap-swap []       = ≡.refl
  swap-swap (p ∷ ps) = ≡.cong (p ∷_) (swap-swap ps)

  unzip-injective : (ps qs : List (A × B)) → map proj₁ ps ≡ map proj₁ qs → map proj₂ ps ≡ map proj₂ qs → ps ≡ qs
  unzip-injective []             []             _ _ = ≡.refl
  unzip-injective ((a , u) ∷ ps) ((b , v) ∷ qs) e e′ =
    let h , r = ∷-injective e
        h′ , r′ = ∷-injective e′
    in ≡.cong₂ _∷_ (≡.cong₂ _,_ h h′) (unzip-injective ps qs r r′)

module _ (M : CommutativeMonoid c ℓ) (M′ : CommutativeMonoid c′ ℓ′) {X : Set x} {X′ : Set x′}
         (t : X → CommutativeMonoid.Carrier M) (t′ : X′ → CommutativeMonoid.Carrier M′) where
  private
    module M = CommutativeMonoid M
    module M′ = CommutativeMonoid M′

  open Base using (Step; Linked; permute; exchange; pool)

  private
    t× : X × X′ → M.Carrier × M′.Carrier
    t× p = t (proj₁ p) , t′ (proj₂ p)

    t×′ : X′ × X → M′.Carrier × M.Carrier
    t×′ p = t′ (proj₁ p) , t (proj₂ p)

    M× = Direct.commutativeMonoid M M′
    M×′ = Direct.commutativeMonoid M′ M

    pool-swap : ∀ ps → pool M× t× (map Product.swap ps) ≡ Product.swap (pool M×′ t×′ ps)
    pool-swap []       = ≡.refl
    pool-swap (p ∷ ps) = ≡.cong (CommutativeMonoid._∙_ M× (t× (Product.swap p))) (pool-swap ps)

    step-swap : ∀ {d ps qs} → Step M×′ t×′ d ps qs → Step M× t× d (map Product.swap ps) (map Product.swap qs)
    step-swap (permute r) = permute (map⁺ Product.swap r)
    step-swap {d} (exchange as bs zs len le h) =
      ≡.subst₂ (Step M× t× d) (≡.sym (map-++ Product.swap as zs)) (≡.sym (map-++ Product.swap bs zs))
        (exchange (map Product.swap as) (map Product.swap bs) (map Product.swap zs)
          (≡.trans (length-map Product.swap as) (≡.trans len (≡.sym (length-map Product.swap bs))))
          (≡.subst (_≤ d) (≡.sym (length-map Product.swap as)) le)
          (≡.subst₂ (CommutativeMonoid._≈_ M×) (≡.sym (pool-swap as)) (≡.sym (pool-swap bs))
                    (proj₂ h , proj₁ h)))

  product-linked : S.ProductLinked M M′ t t′
  product-linked {d} {n} 2≤d linked linked′ xs ys lx ly h =
    let size = λ (zs : List (X × X′)) (lz : length zs ≡ n) → ≡.trans (length-map proj₁ zs) lz
        size′ = λ (zs : List (X × X′)) (lz : length zs ≡ n) → ≡.trans (length-map proj₂ zs) lz
        qs , l , e₁ , e₂ =
          lift M M′ t t′ 2≤d
            (linked (map proj₁ xs) (map proj₁ ys) (size xs lx) (size ys ly)
              (≡.subst₂ M._≈_ (pool₁ M M′ t t′ xs) (pool₁ M M′ t t′ ys) (proj₁ h)))
            xs ≡.refl
        rs , l′ , f₁ , f₂ =
          lift M′ M t′ t 2≤d
            (linked′ (map proj₂ xs) (map proj₂ ys) (size′ xs lx) (size′ ys ly)
              (≡.subst₂ M′._≈_ (pool₂ M M′ t t′ xs) (pool₂ M M′ t t′ ys) (proj₂ h)))
            (map Product.swap qs) (≡.trans (map-₁-swap qs) e₂)
        last : map Product.swap rs ≡ ys
        last = unzip-injective (map Product.swap rs) ys
          (≡.trans (map-₁-swap rs) (≡.trans f₂ (≡.trans (map-₂-swap qs) e₁)))
          (≡.trans (map-₂-swap rs) f₁)
    in l ◅◅ ≡.subst₂ (Linked M× t× d) (swap-swap qs) last (Star.gmap (map Product.swap) step-swap l′)
