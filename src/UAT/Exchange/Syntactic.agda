{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- (c) The syntactic congruence of a function P of data sets
-- (UAT.Exchange.CategoricalStatements).
--
--   syntactic-congruence   ≈ₛ is an equivalence and a congruence for ++,
--                          contains permutation, and is inside "same
--                          size, same P"
--   largest                it is the largest congruence there
--   quotient-monoid        F X/≈ₛ is a commutative monoid
--   sufficient-iff         t is sufficient at every size if and only if
--                          equal size and pool give ≈ₛ
--   unit-sufficient        x ↦ [ x ] is sufficient
--   image-monoid           data sets, equal when their pools are
--   terminal, terminal-only   from the image of the pool of (1 , t) there
--                          is exactly one homomorphism to F X/≈ₛ that
--                          commutes with the embedders, if t is
--                          sufficient, and one only then
------------------------------------------------------------------------

module UAT.Exchange.Syntactic where

open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Morphism.Structures
open import Data.List.Base using (List; []; _∷_; [_]; _++_; length)
open import Data.List.Properties using (++-identityʳ; length-++)
import Data.List.Properties as ListP
import Data.List.Relation.Binary.Permutation.Setoid as Permutation
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PermutationProperties
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

import UAT.Exchange.Base as Base
import UAT.Exchange.Chains as Chains
open import UAT.Exchange.CategoricalStatements

module _ {c₁ ℓ₁ c₃ ℓ₃} (X : Setoid c₁ ℓ₁) (Y : Setoid c₃ ℓ₃)
         (P : Func (CommutativeMonoid.setoid (FX X)) Y) where

  private
    module Y = Setoid Y
    open Permutation X using (_↭_; ↭-refl; ↭-trans; ↭-reflexive)
    open PermutationProperties X using (++⁺ʳ; ++-assoc; ++-comm; ++-identityˡ; shifts; xs↭ys⇒|xs|≡|ys|)
    Data = List (Setoid.Carrier X)

    _≋_ = _≈ₛ_ X Y P
    infix 4 _≋_

    P-↭ : ∀ {xs ys} → xs ↭ ys → SameP X Y P xs ys
    P-↭ = Func.cong P

  from-↭ : ∀ {xs ys} → xs ↭ ys → xs ≋ ys
  from-↭ p = xs↭ys⇒|xs|≡|ys| p , λ zs → P-↭ (++⁺ʳ zs p)

  contained : ∀ {xs ys} → xs ≋ ys → SameSizeP X Y P xs ys
  contained {xs} {ys} (len , same) =
    len , Y.trans (P-↭ (↭-reflexive (≡.sym (++-identityʳ xs))))
            (Y.trans (same []) (P-↭ (↭-reflexive (++-identityʳ ys))))

  private
    ≋-refl : ∀ {xs} → xs ≋ xs
    ≋-refl = ≡.refl , λ _ → Y.refl

    ≋-sym : ∀ {xs ys} → xs ≋ ys → ys ≋ xs
    ≋-sym (len , same) = ≡.sym len , λ zs → Y.sym (same zs)

    ≋-trans : ∀ {xs ys zs} → xs ≋ ys → ys ≋ zs → xs ≋ zs
    ≋-trans (l , s) (l′ , s′) = ≡.trans l l′ , λ ws → Y.trans (s ws) (s′ ws)

    ≋-++ : ∀ {xs ys us vs} → xs ≋ ys → us ≋ vs → (xs ++ us) ≋ (ys ++ vs)
    ≋-++ {xs} {ys} {us} {vs} (l , s) (l′ , s′) =
      ≡.trans (length-++ xs) (≡.trans (≡.cong₂ _+_ l l′) (≡.sym (length-++ ys))) , λ zs →
        Y.trans (P-↭ (++-assoc xs us zs))
        (Y.trans (s (us ++ zs))
        (Y.trans (P-↭ (shifts ys us))
        (Y.trans (s′ (ys ++ zs))
        (Y.trans (P-↭ (shifts vs ys))
                 (P-↭ (↭-reflexive (≡.sym (ListP.++-assoc ys vs zs))))))))

  syntactic-congruence : SyntacticCongruence X Y P
  syntactic-congruence =
    record { refl = ≋-refl ; sym = ≋-sym ; trans = ≋-trans } , ≋-++ , from-↭ , contained

  largest : ∀ r → Largest X Y P r
  largest r R inside add xy = proj₁ (inside xy) , λ zs → proj₂ (inside (add zs xy))

  quotient-monoid : Quotient X Y P
  quotient-monoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record
          { isEquivalence = record { refl = ≋-refl ; sym = ≋-sym ; trans = ≋-trans }
          ; ∙-cong = ≋-++
          }
        ; assoc = λ xs ys zs → from-↭ (++-assoc xs ys zs)
        }
      ; identity = (λ xs → ≋-refl) , (λ xs → from-↭ (↭-reflexive (++-identityʳ xs)))
      }
    ; comm = λ xs ys → from-↭ (++-comm xs ys)
    }

  private
    -- The pool of the embedder x ↦ [ x ] is the data set itself.
    pool-unit : ∀ (xs : Data) → Base.pool (quotient X Y P quotient-monoid) [_] xs ≡ xs
    pool-unit []       = ≡.refl
    pool-unit (x ∷ xs) = ≡.cong (x ∷_) (pool-unit xs)

  unit-sufficient : UnitSufficient X Y P quotient-monoid
  unit-sufficient n xs ys _ _ e = proj₂ (contained (≡.subst₂ _≋_ (pool-unit xs) (pool-unit ys) e))

  module _ {c₂ ℓ₂} (M : CommutativeMonoid c₂ ℓ₂) (t : Func X (CommutativeMonoid.setoid M)) where

    private
      module M = CommutativeMonoid M
      pooled = poolₜ X M t

    sufficient-iff : SufficientIff X Y P M t
    sufficient-iff = to , from
      where
      to : Sufficient X Y P M t → PoolsGive X Y P M t
      to suff xs ys len e = len , λ zs →
        suff (length (xs ++ zs)) (xs ++ zs) (ys ++ zs) ≡.refl
          (≡.trans (length-++ ys) (≡.trans (≡.cong (_+ length zs) (≡.sym len)) (≡.sym (length-++ xs))))
          (M.trans (Chains.pool-++ M (t ⟨$⟩_) xs zs)
            (M.trans (M.∙-congʳ e) (M.sym (Chains.pool-++ M (t ⟨$⟩_) ys zs))))

      from : PoolsGive X Y P M t → Sufficient X Y P M t
      from gives n xs ys lx ly e = proj₂ (contained (gives xs ys (≡.trans lx (≡.sym ly)) e))

------------------------------------------------------------------------
-- The image of a pool

module _ {c₁ ℓ₁ c₂ ℓ₂} (X : Setoid c₁ ℓ₁) (N : CommutativeMonoid c₂ ℓ₂)
         (s : Func X (CommutativeMonoid.setoid N)) where

  private
    module N = CommutativeMonoid N

    hom : ∀ xs ys → poolₜ X N s (xs ++ ys) N.≈ (poolₜ X N s xs N.∙ poolₜ X N s ys)
    hom = Chains.pool-++ N (s ⟨$⟩_)

  image-monoid : ImageMonoid X N s
  image-monoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record
          { isEquivalence = record { refl = N.refl ; sym = N.sym ; trans = N.trans }
          ; ∙-cong = λ {xs} {ys} {us} {vs} p q →
              N.trans (hom xs us) (N.trans (N.∙-cong p q) (N.sym (hom ys vs)))
          }
        ; assoc = λ xs ys zs → N.reflexive (≡.cong (poolₜ X N s) (ListP.++-assoc xs ys zs))
        }
      ; identity = (λ _ → N.refl) , (λ xs → N.reflexive (≡.cong (poolₜ X N s) (++-identityʳ xs)))
      }
    ; comm = λ xs ys → N.trans (hom xs ys) (N.trans (N.comm _ _) (N.sym (hom ys xs)))
    }

------------------------------------------------------------------------
-- Terminality

module _ {c₁ ℓ₁ c₂ ℓ₂} (X : Setoid c₁ ℓ₁) (M : CommutativeMonoid c₂ ℓ₂)
         (t : Func X (CommutativeMonoid.setoid M)) where

  private
    module M = CommutativeMonoid M
    pooled = poolₜ X M t
    both = poolₜ X (Sizes×M X M t) (sized X M t)
    Data = List (Setoid.Carrier X)

    -- The pool of (1 , t) is the size and the pool.
    size : ∀ xs → proj₁ (both xs) ≡ length xs
    size []       = ≡.refl
    size (x ∷ xs) = ≡.cong suc (size xs)

    value : ∀ xs → proj₂ (both xs) M.≈ pooled xs
    value []       = M.refl
    value (x ∷ xs) = M.∙-congˡ (value xs)

  module _ {c₃ ℓ₃} (Y : Setoid c₃ ℓ₃) (P : Func (CommutativeMonoid.setoid (FX X)) Y)
           (q : Quotient X Y P) (i : ImageMonoid X (Sizes×M X M t) (sized X M t)) where

    private
      _≋_ = _≈ₛ_ X Y P
      infix 4 _≋_
      module Q = CommutativeMonoid (quotient X Y P q)

      -- A commuting homomorphism is the identity up to ≈ₛ.
      is-identity : ∀ h → Commutes X M t Y P q i h → ∀ xs → h xs ≋ xs
      is-identity h (hom , ext) []       = Algebra.Morphism.Structures.MonoidMorphisms.IsMonoidHomomorphism.ε-homo hom
      is-identity h (hom , ext) (x ∷ xs) =
        Q.trans (Algebra.Morphism.Structures.MonoidMorphisms.IsMonoidHomomorphism.homo hom [ x ] xs)
                (Q.∙-cong (ext x) (is-identity h (hom , ext) xs))

    terminal : Terminal X M t Y P q i
    terminal suff = (λ xs → xs) , (homomorphism , λ x → Q.refl) , λ h′ commutes → is-identity h′ commutes
      where
      cong : ∀ {xs ys} → SamePool X (Sizes×M X M t) (sized X M t) xs ys → xs ≋ ys
      cong {xs} {ys} (e₁ , e₂) =
        proj₁ (sufficient-iff X Y P M t) suff xs ys
          (≡.trans (≡.sym (size xs)) (≡.trans e₁ (size ys)))
          (M.trans (M.sym (value xs)) (M.trans e₂ (value ys)))

      homomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = cong }
          ; homo = λ _ _ → Q.refl
          }
        ; ε-homo = Q.refl
        }

    terminal-only : TerminalOnly X M t Y P q i
    terminal-only h (hom , ext) n xs ys lx ly e =
      proj₂ (contained X Y P
        (Q.trans (Q.sym (is-identity h (hom , ext) xs))
        (Q.trans (Algebra.Morphism.Structures.MonoidMorphisms.IsMonoidHomomorphism.⟦⟧-cong hom {xs} {ys} same)
                 (is-identity h (hom , ext) ys))))
      where
      same : SamePool X (Sizes×M X M t) (sized X M t) xs ys
      same = ≡.trans (size xs) (≡.trans lx (≡.trans (≡.sym ly) (≡.sym (size ys)))) ,
             M.trans (value xs) (M.trans e (M.sym (value ys)))
