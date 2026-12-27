{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The main PAIRS theorems restated categorically, the statements
-- (UAT.md, "B20g").  Each theorem splits into generation (which data
-- sets generate "same size and pool"; about the embedder t only) and
-- algebra (homomorphisms that agree on generators agree everywhere).
-- Proofs: UAT.Exchange.RestatedProofs.
--
-- X is a setoid of data, t : X → M the embedder, and l : X → G the
-- quantity wanted, pooled in G.  Data sets are lists.  The image of the
-- pool of (1 , t) is the data sets, equal when they have the same size
-- and t-pool, under ++.
--
--   UniqueFactor     there is exactly one monoid homomorphism h from the
--                    image of (1 , t) to G with h [ x ] = l x
--   Agree K          sets of K data with equal t-pools have equal l-pools
--   AgreeAt          (1) if G is cancellative, sets of size n are stably
--                    linked in degree d and Agree K for one K ≥ d, then
--                    Agree n
--   Factor           (1, 3) so, if that holds at every n, UniqueFactor
--   FactorLinked     the same with no cancellation: sets are linked (not
--                    only stably) and Agree at every size ≤ d
--   FactorOnly       conversely, a factor gives Agree at every size
--   LinkedGenerates  (2) stably linked at every size says that the pairs
--                    (the sets of size ≤ d with equal pools) generate
--                    "same size and pool" up to cancellation: every
--                    cancellative relation closed under ++ and order that
--                    contains them contains it
--   SameImages       (4) two embedders that are each sufficient for P and
--                    minimal (they separate no more than ≈ₛ does) have the
--                    same image of data sets: the identity of data sets
--                    is an isomorphism of the two images, and the only
--                    homomorphism between them that commutes
--
-- (5), linearity, and (6), where pairs fail, need reals:
-- UAT.Pairs.RatioRestated.  (7), a nuisance, is UAT.Exchange.Settled.
------------------------------------------------------------------------

module UAT.Exchange.Restated where

open import Algebra.Bundles using (CommutativeMonoid; RawMonoid)
open import Algebra.Definitions using (LeftCancellative)
open import Algebra.Morphism.Structures using (module MonoidMorphisms)
open import Data.List.Base using (List; []; [_]; _++_; length)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Level using (_⊔_; suc)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

import UAT.Exchange.Base as Base
open import UAT.Exchange.CategoricalStatements

-- The image of the pool, without the proof that it is a monoid.
rawImage : ∀ {c₁ ℓ₁ c₂ ℓ₂} (X : Setoid c₁ ℓ₁) (M : CommutativeMonoid c₂ ℓ₂)
           (t : Func X (CommutativeMonoid.setoid M)) → RawMonoid c₁ ℓ₂
rawImage X M t = record { _≈_ = SamePool X M t ; _∙_ = _++_ ; ε = [] }

module _ {c₁ ℓ₁ c₂ ℓ₂ c₃ ℓ₃} (X : Setoid c₁ ℓ₁)
         (M : CommutativeMonoid c₂ ℓ₂) (t : Func X (CommutativeMonoid.setoid M))
         (G : CommutativeMonoid c₃ ℓ₃) (l : Func X (CommutativeMonoid.setoid G)) where

  private
    module G = CommutativeMonoid G
  open Base M using (LinkedAt; StablyLinkedAt; SufficientAt)

  IsFactor : (List (Setoid.Carrier X) → G.Carrier) → Set (c₁ ⊔ ℓ₂ ⊔ ℓ₃)
  IsFactor h =
    MonoidMorphisms.IsMonoidHomomorphism (rawImage X (Sizes×M X M t) (sized X M t)) G.rawMonoid h ×
    (∀ x → h [ x ] G.≈ l ⟨$⟩ x)

  UniqueFactor : Set (c₁ ⊔ ℓ₂ ⊔ c₃ ⊔ ℓ₃)
  UniqueFactor = Σ[ h ∈ (List (Setoid.Carrier X) → G.Carrier) ]
    (IsFactor h × (∀ h′ → IsFactor h′ → ∀ xs → h′ xs G.≈ h xs))

  Agree : ℕ → Set (c₁ ⊔ ℓ₂ ⊔ ℓ₃)
  Agree = SufficientAt (t ⟨$⟩_) (SamePool X G l)

  AgreeAt : Set (c₁ ⊔ ℓ₂ ⊔ c₃ ⊔ ℓ₃)
  AgreeAt = LeftCancellative G._≈_ G._∙_ → ∀ {d K n} → d ≤ K → StablyLinkedAt (t ⟨$⟩_) d n → Agree K → Agree n

  Factor : Set (c₁ ⊔ ℓ₂ ⊔ c₃ ⊔ ℓ₃)
  Factor = LeftCancellative G._≈_ G._∙_ → ∀ {d K} → d ≤ K →
    (∀ n → StablyLinkedAt (t ⟨$⟩_) d n) → Agree K → UniqueFactor

  FactorLinked : Set (c₁ ⊔ ℓ₂ ⊔ c₃ ⊔ ℓ₃)
  FactorLinked = ∀ {d} → (∀ n → LinkedAt (t ⟨$⟩_) d n) → (∀ k → k ≤ d → Agree k) → UniqueFactor

  FactorOnly : Set (c₁ ⊔ ℓ₂ ⊔ c₃ ⊔ ℓ₃)
  FactorOnly = ∀ h → IsFactor h → ∀ n → Agree n

module _ {c₂ ℓ₂ x} (M : CommutativeMonoid c₂ ℓ₂) {X : Set x} (t : X → CommutativeMonoid.Carrier M) where

  private
    module M = CommutativeMonoid M
  open Base M using (pool; StablyLinkedAt)

  Generates : ∀ d r → Set (x ⊔ ℓ₂ ⊔ suc r)
  Generates d r = (R : Rel (List X) r) → Closed M t d R →
    (∀ {xs ys} zs → R (xs ++ zs) (ys ++ zs) → R xs ys) →
    ∀ xs ys → length xs ≡ length ys → pool t xs M.≈ pool t ys → R xs ys

  LinkedGenerates : ∀ r → Set (x ⊔ ℓ₂ ⊔ suc r)
  LinkedGenerates r = ∀ d → (∀ n → StablyLinkedAt t d n) → Generates d r

module _ {c₁ ℓ₁ c₃ ℓ₃} (X : Setoid c₁ ℓ₁) (Y : Setoid c₃ ℓ₃)
         (P : Func (CommutativeMonoid.setoid (FX X)) Y) where

  module _ {c₂ ℓ₂} (M : CommutativeMonoid c₂ ℓ₂) (t : Func X (CommutativeMonoid.setoid M)) where

    Minimal : Set (c₁ ⊔ ℓ₂ ⊔ ℓ₃)
    Minimal = ∀ xs ys → _≈ₛ_ X Y P xs ys → SamePool X (Sizes×M X M t) (sized X M t) xs ys

  module _ {c₂ ℓ₂ c₄ ℓ₄} (M₁ : CommutativeMonoid c₂ ℓ₂) (t₁ : Func X (CommutativeMonoid.setoid M₁))
           (M₂ : CommutativeMonoid c₄ ℓ₄) (t₂ : Func X (CommutativeMonoid.setoid M₂)) where

    private
      image₁ = rawImage X (Sizes×M X M₁ t₁) (sized X M₁ t₁)
      image₂ = rawImage X (Sizes×M X M₂ t₂) (sized X M₂ t₂)

    SameImages : Set (c₁ ⊔ ℓ₂ ⊔ ℓ₄ ⊔ ℓ₃)
    SameImages = Sufficient X Y P M₁ t₁ → Minimal M₁ t₁ → Sufficient X Y P M₂ t₂ → Minimal M₂ t₂ →
      MonoidMorphisms.IsMonoidIsomorphism image₁ image₂ (λ xs → xs) ×
      (∀ h → MonoidMorphisms.IsMonoidHomomorphism image₁ image₂ h →
             (∀ x → SamePool X (Sizes×M X M₂ t₂) (sized X M₂ t₂) (h [ x ]) [ x ]) →
             ∀ xs → SamePool X (Sizes×M X M₂ t₂) (sized X M₂ t₂) (h xs) xs)
