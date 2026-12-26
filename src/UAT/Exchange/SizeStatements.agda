{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Which training sizes are enough?  Statements, as types; the proofs
-- are in UAT.Exchange.Size*.  Definitions: UAT.Exchange.Base.
--
-- The embedder t : X → M is trained to be sufficient on sets of size at
-- most N.  Is it sufficient on sets of every size?  The answer depends
-- on t, M and N, through the exchanges of at most N data, and on what is
-- known of the posterior:
--
--   Any         an equivalence that respects adding data
--   Cancelling  common data can also be removed (independent data)
--   Rooted      and if k ≥ 1 copies of xs and of ys agree, so do xs and
--               ys (independent data with positive likelihoods)
--
--   Criterion       N is enough for every such posterior if and only if
--                   sets with equal pools are Linked, StablyLinked or
--                   RootLinked by exchanges of at most N data
--   OneSize         for Cancelling posteriors, training at the single
--                   size N does as well as at all sizes ≤ N
--   SizeOne         N = 1 is enough if and only if the pool determines
--                   the embeddings of the data, up to order
--   FiniteData      with finitely many kinds of data some N is enough
--   NoUniversalSize no N is enough for every embedder, even with three
--                   kinds of data
--   NoSize          for some embedder of infinitely many, no N is enough
------------------------------------------------------------------------

module UAT.Exchange.SizeStatements where

open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.Definitions using (LeftCancellative)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _++_; length; map)
import Data.List.Relation.Binary.Permutation.Setoid as SetoidPermutation
open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
open import Data.Nat.Properties using (+-0-commutativeMonoid)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Level using (Level; _⊔_; Setω) renaming (suc to lsuc)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Relation.Nullary.Decidable.Core using (Dec)
open import Relation.Nullary.Negation.Core using (¬_)

import UAT.Exchange.Base as Base
import UAT.Exchange.Statements as S

private
  variable
    c ℓ x r θ : Level

infix 1 _⇔_
_⇔_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
A ⇔ B = (A → B) × (B → A)

-- k copies of a data set
copies : {X : Set x} → ℕ → List X → List X
copies zero    xs = []
copies (suc k) xs = xs ++ copies k xs

module _ (M : CommutativeMonoid c ℓ) {X : Set x} where
  open CommutativeMonoid M
  open Base M

  ----------------------------------------------------------------------
  -- Posteriors

  RootClosed : Rel (List X) r → Set (x ⊔ r)
  RootClosed _~_ = ∀ k xs ys → length xs ≡ length ys → copies (suc k) xs ~ copies (suc k) ys → xs ~ ys

  Any Cancelling Rooted : Rel (List X) r → Set (x ⊔ r)
  Any _~_        = IsPosterior _~_ × (∀ d → Congruent _~_ d)
  Cancelling _~_ = Any _~_ × Cancellative _~_
  Rooted _~_     = Cancelling _~_ × RootClosed _~_

  module _ (t : X → Carrier) where

    --------------------------------------------------------------------
    -- Links

    StablyLinked RootLinked : ℕ → Rel (List X) (x ⊔ ℓ)
    StablyLinked d xs ys = Σ[ zs ∈ List X ] Linked t d (xs ++ zs) (ys ++ zs)
    RootLinked d xs ys   = Σ[ k ∈ ℕ ] StablyLinked d (copies (suc k) xs) (copies (suc k) ys)

    -- any two sets of equal size with equal pools are related
    Everywhere : Rel (List X) r → Set (x ⊔ ℓ ⊔ r)
    Everywhere _≋_ = ∀ xs ys → length xs ≡ length ys → pool t xs ≈ pool t ys → xs ≋ ys

    --------------------------------------------------------------------
    -- When is N enough?

    Enough : (∀ {r} → Rel (List X) r → Set (x ⊔ r)) → ℕ → ∀ r → Set (x ⊔ ℓ ⊔ lsuc r)
    Enough Class N r = (_~_ : Rel (List X) r) → Class _~_ → SufficientUpTo t _~_ N → ∀ n → SufficientAt t _~_ n

    -- for posteriors in any universe
    LinkedEnough StablyLinkedEnough RootLinkedEnough : Setω
    LinkedEnough       = ∀ N → Everywhere (Linked t N) → ∀ {r} → Enough Any N r
    StablyLinkedEnough = ∀ N → Everywhere (StablyLinked N) → ∀ {r} → Enough Cancelling N r
    RootLinkedEnough   = ∀ N → Everywhere (RootLinked N) → ∀ {r} → Enough Rooted N r

    Criterion : Set _
    Criterion = ∀ N →
      (Enough Any N (x ⊔ ℓ)        ⇔ Everywhere (Linked t N)) ×
      (Enough Cancelling N (x ⊔ ℓ) ⇔ Everywhere (StablyLinked N)) ×
      (Enough Rooted N (x ⊔ ℓ)     ⇔ Everywhere (RootLinked N))

    LargerSize : Set _
    LargerSize = ∀ {N N′} → N ≤ N′ → Everywhere (RootLinked N) → Everywhere (RootLinked N′)

    OneSize : Rel (List X) r → Set _
    OneSize _~_ = X → Cancelling _~_ → ∀ N → SufficientAt t _~_ N → SufficientUpTo t _~_ N

    SizeOne : Set _
    SizeOne = Everywhere (Linked t 1) ⇔ Everywhere (λ xs ys → map t xs ↭ map t ys)
      where open SetoidPermutation setoid using (_↭_)

------------------------------------------------------------------------
-- Independent data with likelihoods in a cancellative monoid where
-- roots are unique, such as the positive reals

module _ (K : CommutativeMonoid c ℓ) {X : Set x} {Θ : Set θ} (L : Θ → X → CommutativeMonoid.Carrier K) where
  open CommutativeMonoid K

  power : ℕ → Carrier → Carrier
  power zero    a = ε
  power (suc k) a = a ∙ power k a

  IndependentRooted : Set _
  IndependentRooted = LeftCancellative _≈_ _∙_ → (∀ k a b → power (suc k) a ≈ power (suc k) b → a ≈ b) →
    Rooted K (S.SameLikelihood K L)

------------------------------------------------------------------------
-- Finitely many kinds of data (excluded middle at the level of M's
-- equality is a hypothesis)

FiniteData : (M : CommutativeMonoid c ℓ) → Set _
FiniteData {ℓ = ℓ} M = ((P : Set ℓ) → Dec P) → ∀ k (t : Fin k → CommutativeMonoid.Carrier M) →
  Σ[ N ∈ ℕ ] Everywhere M t (Base.Linked M t N)

------------------------------------------------------------------------
-- No size is enough for all

-- the sum of t determines the sum of s for sets of size ≤ N, and fails to at size N + 1
FailsAfter : {X : Set x} → (X → ℕ) → (X → ℕ) → ℕ → Set x
FailsAfter {X = X} t s N =
  (∀ (xs ys : List X) → length xs ≡ length ys → length xs ≤ N → sum t xs ≡ sum t ys → sum s xs ≡ sum s ys) ×
  (Σ[ xs ∈ List X ] Σ[ ys ∈ List X ] length xs ≡ suc N × length ys ≡ suc N × sum t xs ≡ sum t ys × ¬ sum s xs ≡ sum s ys)
  where
  sum : (X → ℕ) → List X → ℕ
  sum = Base.pool +-0-commutativeMonoid

NoUniversalSize : Set
NoUniversalSize = ∀ N → Σ[ t ∈ (Fin 3 → ℕ) ] Σ[ s ∈ (Fin 3 → ℕ) ] FailsAfter t s N

NoSize : Set
NoSize = Σ[ t ∈ (ℕ → ℕ) ] ∀ N → 1 ≤ N → Σ[ s ∈ (ℕ → ℕ) ] FailsAfter t s N
