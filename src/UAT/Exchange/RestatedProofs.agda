{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Proofs of UAT.Exchange.Restated: each has the type of the same name
-- there.
--
--   agree-at, factor, factor-linked, factor-only
--                      Theorem 1 and its form for any degree and size, as
--                      a factorisation through the image of the pool
--   linked-generates   linking is generation up to cancellation
--   same-images        sufficient and minimal embedders agree
--
-- The algebra is one lemma: a homomorphism that agrees on the exchanges
-- agrees on linked sets (invariant, UAT.Exchange.Theorem).
------------------------------------------------------------------------

module UAT.Exchange.RestatedProofs where

open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.Definitions using (LeftCancellative)
open import Algebra.Morphism.Structures using (module MonoidMorphisms)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; length)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Properties using (≤-trans)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

import UAT.Exchange.Base as Base
open import UAT.Exchange.CategoricalStatements
open import UAT.Exchange.Chains using (pool-++)
open import UAT.Exchange.Generated using (generated)
open import UAT.Exchange.Restated
open import UAT.Exchange.Syntactic using (sufficient-iff)
open import UAT.Exchange.Theorem using (invariant; smaller-sizes)

-- The pool of (1 , t) is the size and the pool of t.
sized-pool : ∀ {c₁ ℓ₁ c₂ ℓ₂} (X : Setoid c₁ ℓ₁) (M : CommutativeMonoid c₂ ℓ₂)
             (t : Func X (CommutativeMonoid.setoid M)) (xs : List (Setoid.Carrier X)) →
             proj₁ (poolₜ X (Sizes×M X M t) (sized X M t) xs) ≡ length xs ×
             CommutativeMonoid._≈_ M (proj₂ (poolₜ X (Sizes×M X M t) (sized X M t) xs)) (poolₜ X M t xs)
sized-pool X M t []       = ≡.refl , CommutativeMonoid.refl M
sized-pool X M t (x ∷ xs) =
  ≡.cong suc (proj₁ (sized-pool X M t xs)) , CommutativeMonoid.∙-congˡ M (proj₂ (sized-pool X M t xs))

module _ {c₁ ℓ₁ c₂ ℓ₂} (X : Setoid c₁ ℓ₁) (M : CommutativeMonoid c₂ ℓ₂)
         (t : Func X (CommutativeMonoid.setoid M)) where

  private
    module M = CommutativeMonoid M

  same⇒ : ∀ xs ys → SamePool X (Sizes×M X M t) (sized X M t) xs ys →
          length xs ≡ length ys × poolₜ X M t xs M.≈ poolₜ X M t ys
  same⇒ xs ys (n , e) =
    ≡.trans (≡.sym (proj₁ (sized-pool X M t xs))) (≡.trans n (proj₁ (sized-pool X M t ys))) ,
    M.trans (M.sym (proj₂ (sized-pool X M t xs))) (M.trans e (proj₂ (sized-pool X M t ys)))

  ⇒same : ∀ xs ys → length xs ≡ length ys → poolₜ X M t xs M.≈ poolₜ X M t ys →
          SamePool X (Sizes×M X M t) (sized X M t) xs ys
  ⇒same xs ys n e =
    ≡.trans (proj₁ (sized-pool X M t xs)) (≡.trans n (≡.sym (proj₁ (sized-pool X M t ys)))) ,
    M.trans (proj₂ (sized-pool X M t xs)) (M.trans e (M.sym (proj₂ (sized-pool X M t ys))))

------------------------------------------------------------------------
-- Theorem 1

module _ {c₁ ℓ₁ c₂ ℓ₂ c₃ ℓ₃} (X : Setoid c₁ ℓ₁)
         (M : CommutativeMonoid c₂ ℓ₂) (t : Func X (CommutativeMonoid.setoid M))
         (G : CommutativeMonoid c₃ ℓ₃) (l : Func X (CommutativeMonoid.setoid G)) where

  private
    module M = CommutativeMonoid M
    module G = CommutativeMonoid G
    Data = List (Setoid.Carrier X)
    L = poolₜ X G l

    L-++ : ∀ xs ys → L (xs ++ ys) G.≈ (L xs G.∙ L ys)
    L-++ = pool-++ G (l ⟨$⟩_)

    -- A homomorphism that commutes is the pool of l.
    is-pool : ∀ h → IsFactor X M t G l h → ∀ xs → h xs G.≈ L xs
    is-pool h (hom , ext) []       = MonoidMorphisms.IsMonoidHomomorphism.ε-homo hom
    is-pool h (hom , ext) (x ∷ xs) =
      G.trans (MonoidMorphisms.IsMonoidHomomorphism.homo hom [ x ] xs) (G.∙-cong (ext x) (is-pool h (hom , ext) xs))

    -- So the factor is the pool of l, if that respects "same size, same pool".
    pool-factor : (∀ xs ys → length xs ≡ length ys → poolₜ X M t xs M.≈ poolₜ X M t ys → L xs G.≈ L ys) →
                  UniqueFactor X M t G l
    pool-factor respects = L , (homomorphism , λ x → G.identityʳ _) , is-pool
      where
      cong : ∀ {xs ys} → SamePool X (Sizes×M X M t) (sized X M t) xs ys → L xs G.≈ L ys
      cong {xs} {ys} e = respects xs ys (proj₁ (same⇒ X M t xs ys e)) (proj₂ (same⇒ X M t xs ys e))

      homomorphism = record
        { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = λ {xs} {ys} → cong {xs} {ys} } ; homo = L-++ }
        ; ε-homo = G.refl
        }

  agree-at : AgreeAt X M t G l
  agree-at cancel {d} {K} d≤K linked agree xs ys lx ly e =
    drop xs ys (proj₁ st) (G.trans (G.sym (L-++ xs _))
      (G.trans (invariant M (t ⟨$⟩_) G (l ⟨$⟩_) small (proj₂ st)) (L-++ ys _)))
    where
    st = linked xs ys lx ly e

    drop : ∀ as bs zs → (L as G.∙ L zs) G.≈ (L bs G.∙ L zs) → L as G.≈ L bs
    drop as bs zs h = cancel (L zs) (L as) (L bs) (G.trans (G.comm _ _) (G.trans h (G.comm _ _)))

    -- The exchanges have at most d ≤ K data: add copies of one datum.
    small : ∀ as bs → length as ≡ length bs → length as Data.Nat.Base.≤ d →
            Base.pool M (t ⟨$⟩_) as M.≈ Base.pool M (t ⟨$⟩_) bs → L as G.≈ L bs
    small []       []      _  _  _ = G.refl
    small []       (_ ∷ _) () _  _
    small (x ∷ as) bs      n  le h =
      smaller-sizes M (t ⟨$⟩_) (SamePool X G l) x
        (λ us vs zs _ q → drop us vs zs (G.trans (G.sym (L-++ us zs)) (G.trans q (L-++ vs zs))))
        (≤-trans le d≤K) agree (x ∷ as) bs ≡.refl (≡.sym n) h

  factor : Factor X M t G l
  factor cancel d≤K linked agree = pool-factor λ xs ys n e →
    agree-at cancel d≤K (linked (length xs)) agree xs ys ≡.refl (≡.sym n) e

  factor-linked : FactorLinked X M t G l
  factor-linked linked agree = pool-factor λ xs ys n e →
    invariant M (t ⟨$⟩_) G (l ⟨$⟩_) (λ as bs len le h → agree (length as) le as bs ≡.refl (≡.sym len) h)
      (linked (length xs) xs ys ≡.refl (≡.sym n) e)

  factor-only : FactorOnly X M t G l
  factor-only h commutes n xs ys lx ly e =
    G.trans (G.sym (is-pool h commutes xs))
      (G.trans (MonoidMorphisms.IsMonoidHomomorphism.⟦⟧-cong (proj₁ commutes) {xs} {ys}
                  (⇒same X M t xs ys (≡.trans lx (≡.sym ly)) e))
               (is-pool h commutes ys))

------------------------------------------------------------------------
-- Generation

linked-generates : ∀ {c₂ ℓ₂ x} (M : CommutativeMonoid c₂ ℓ₂) {X : Set x}
                   (t : X → CommutativeMonoid.Carrier M) r → LinkedGenerates M t r
linked-generates M t r d linked R closed cancel xs ys n e =
  cancel (proj₁ st) (proj₂ (generated M t d r) R closed (proj₂ st))
  where st = linked (length xs) xs ys ≡.refl (≡.sym n) e

------------------------------------------------------------------------
-- Sufficient and minimal embedders

module _ {c₁ ℓ₁ c₃ ℓ₃ c₂ ℓ₂ c₄ ℓ₄} (X : Setoid c₁ ℓ₁) (Y : Setoid c₃ ℓ₃)
         (P : Func (CommutativeMonoid.setoid (FX X)) Y)
         (M₁ : CommutativeMonoid c₂ ℓ₂) (t₁ : Func X (CommutativeMonoid.setoid M₁))
         (M₂ : CommutativeMonoid c₄ ℓ₄) (t₂ : Func X (CommutativeMonoid.setoid M₂)) where

  same-images : SameImages X Y P M₁ t₁ M₂ t₂
  same-images suff₁ min₁ suff₂ min₂ = isomorphism , unique
    where
    module M₂′ = CommutativeMonoid (Sizes×M X M₂ t₂)

    to : ∀ {xs ys} → SamePool X (Sizes×M X M₁ t₁) (sized X M₁ t₁) xs ys →
         SamePool X (Sizes×M X M₂ t₂) (sized X M₂ t₂) xs ys
    to {xs} {ys} e = let n , h = same⇒ X M₁ t₁ xs ys e
      in min₂ xs ys (proj₁ (sufficient-iff X Y P M₁ t₁) suff₁ xs ys n h)

    from : ∀ {xs ys} → SamePool X (Sizes×M X M₂ t₂) (sized X M₂ t₂) xs ys →
           SamePool X (Sizes×M X M₁ t₁) (sized X M₁ t₁) xs ys
    from {xs} {ys} e = let n , h = same⇒ X M₂ t₂ xs ys e
      in min₁ xs ys (proj₁ (sufficient-iff X Y P M₂ t₂) suff₂ xs ys n h)

    isomorphism = record
      { isMonoidMonomorphism = record
        { isMonoidHomomorphism = record
          { isMagmaHomomorphism = record
            { isRelHomomorphism = record { cong = λ {xs} {ys} → to {xs} {ys} } ; homo = λ _ _ → M₂′.refl }
          ; ε-homo = M₂′.refl
          }
        ; injective = λ {xs} {ys} → from {xs} {ys}
        }
      ; surjective = λ ys → ys , λ {xs} → to {xs} {ys}
      }

    unique : ∀ h → _ → _ → ∀ xs → SamePool X (Sizes×M X M₂ t₂) (sized X M₂ t₂) (h xs) xs
    unique h hom ext []       = MonoidMorphisms.IsMonoidHomomorphism.ε-homo hom
    unique h hom ext (x ∷ xs) =
      M₂′.trans (MonoidMorphisms.IsMonoidHomomorphism.homo hom [ x ] xs)
        (M₂′.trans (pool-++ (Sizes×M X M₂ t₂) (sized X M₂ t₂ ⟨$⟩_) (h [ x ]) (h xs))
          (M₂′.∙-cong (M₂′.trans (ext x) (M₂′.identityʳ _)) (unique h hom ext xs)))
