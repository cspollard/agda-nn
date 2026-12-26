{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Pooled embeddings with values in any commutative monoid, and when
-- sufficiency on small sets gives sufficiency on sets of every size.
--
-- X is a type of data, a data set is a list, t : X → M the embedder and
--   pool xs        the product of the embeddings of xs
-- A posterior enters only through the relation xs ~ ys, "xs and ys give
-- the same posterior", used for sets of equal size.
--
--   IsPosterior    ~ is an equivalence and ignores the order of the data
--   Congruent d    sets of size ≤ d that give the same posterior still do
--                  so with more data added
--   Cancellative   data common to both sets can be removed
--   SufficientAt n equal pools of n data give the same posterior
--   SufficientUpTo d   the same for every size ≤ d (the paper trains at ≤ 2)
--
--   Step d         reorder, or exchange at most d data for as many others
--                  with the same pool
--   Linked d       joined by finitely many such steps
--   LinkedAt d n   any two sets of size n with equal pools are linked
--   StablyLinkedAt d n   they are, once the same data are added to both
--
-- The theorem (UAT.Exchange.Theorem): Congruent d, SufficientUpTo d and
-- LinkedAt d n give SufficientAt n.  LinkedAt speaks of t and M only.
------------------------------------------------------------------------

open import Algebra.Bundles using (CommutativeMonoid)

module UAT.Exchange.Base {c ℓ} (M : CommutativeMonoid c ℓ) where

open import Data.List.Base using (List; []; _∷_; _++_; length; foldr)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ-syntax)
open import Level using (_⊔_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Relation.Binary.Structures using (IsEquivalence)

open CommutativeMonoid M

module _ {x} {X : Set x} where

  ----------------------------------------------------------------------
  -- Posteriors, seen as a relation between data sets

  record IsPosterior {r} (_~_ : Rel (List X) r) : Set (x ⊔ r) where
    field
      isEquiv : IsEquivalence _~_
      reorder : ∀ {xs ys} → xs ↭ ys → xs ~ ys

  Congruent : ∀ {r} → Rel (List X) r → ℕ → Set (x ⊔ r)
  Congruent _~_ d = ∀ as bs zs → length as ≡ length bs → length as ≤ d → as ~ bs → (as ++ zs) ~ (bs ++ zs)

  Cancellative : ∀ {r} → Rel (List X) r → Set (x ⊔ r)
  Cancellative _~_ = ∀ as bs zs → length as ≡ length bs → (as ++ zs) ~ (bs ++ zs) → as ~ bs

  module _ (t : X → Carrier) where

    pool : List X → Carrier
    pool = foldr (λ x m → t x ∙ m) ε

    SufficientAt : ∀ {r} → Rel (List X) r → ℕ → Set (x ⊔ ℓ ⊔ r)
    SufficientAt _~_ n = ∀ xs ys → length xs ≡ n → length ys ≡ n → pool xs ≈ pool ys → xs ~ ys

    SufficientUpTo : ∀ {r} → Rel (List X) r → ℕ → Set (x ⊔ ℓ ⊔ r)
    SufficientUpTo _~_ d = ∀ n → n ≤ d → SufficientAt _~_ n

    --------------------------------------------------------------------
    -- Exchanges

    data Step (d : ℕ) : Rel (List X) (x ⊔ ℓ) where
      permute  : ∀ {xs ys} → xs ↭ ys → Step d xs ys
      exchange : ∀ as bs zs → length as ≡ length bs → length as ≤ d → pool as ≈ pool bs →
                 Step d (as ++ zs) (bs ++ zs)

    Linked : ℕ → Rel (List X) (x ⊔ ℓ)
    Linked d = Star (Step d)

    LinkedAt : ℕ → ℕ → Set (x ⊔ ℓ)
    LinkedAt d n = ∀ xs ys → length xs ≡ n → length ys ≡ n → pool xs ≈ pool ys → Linked d xs ys

    StablyLinkedAt : ℕ → ℕ → Set (x ⊔ ℓ)
    StablyLinkedAt d n = ∀ xs ys → length xs ≡ n → length ys ≡ n → pool xs ≈ pool ys →
      Σ[ zs ∈ List X ] Linked d (xs ++ zs) (ys ++ zs)
