{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The statements about exchanges, as types; the proofs are in the other
-- modules of UAT.Exchange.  Definitions: UAT.Exchange.Base.
------------------------------------------------------------------------

module UAT.Exchange.Statements where

open import Algebra.Bundles using (CommutativeMonoid; AbelianGroup)
import Algebra.Construct.DirectProduct as Direct
open import Algebra.Definitions using (LeftCancellative)
open import Data.List.Base using (List; length; map)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Level using (Level; _⊔_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

import UAT.Exchange.Base as Base

private
  variable
    c ℓ c′ ℓ′ x x′ r θ : Level

module _ (M : CommutativeMonoid c ℓ) {X : Set x} (t : X → CommutativeMonoid.Carrier M) where
  open CommutativeMonoid M
  open Base M

  ----------------------------------------------------------------------
  -- The theorem, for any posterior

  module _ (_~_ : Rel (List X) r) where

    -- Theorem 0.
    LinkedTheorem : Set _
    LinkedTheorem = ∀ {d} → IsPosterior _~_ → Congruent _~_ d → SufficientUpTo t _~_ d →
      ∀ n → LinkedAt t d n → SufficientAt t _~_ n

    StablyLinkedTheorem : Set _
    StablyLinkedTheorem = ∀ {d} → IsPosterior _~_ → Congruent _~_ d → Cancellative _~_ → SufficientUpTo t _~_ d →
      ∀ n → StablyLinkedAt t d n → SufficientAt t _~_ n

    -- Smaller sizes, by adding copies of one datum.
    SmallerSizes : Set _
    SmallerSizes = X → Cancellative _~_ → ∀ {m n} → m ≤ n → SufficientAt t _~_ n → SufficientAt t _~_ m

  -- Sharpness: "linked" is itself a posterior that is congruent and for
  -- which t is sufficient up to d, but at n only if LinkedAt d n.
  Sharp : Set _
  Sharp = ∀ d → IsPosterior (Linked t d) × (∀ k → Congruent (Linked t d) k) × SufficientUpTo t (Linked t d) d ×
    (∀ n → SufficientAt t (Linked t d) n → LinkedAt t d n)

  ----------------------------------------------------------------------
  -- When pairs link everything

  ClosedImage HasUnit Submonoid : Set _
  ClosedImage = ∀ x y → Σ[ z ∈ X ] t z ≈ t x ∙ t y
  HasUnit     = Σ[ z ∈ X ] t z ≈ ε
  Submonoid   = HasUnit × ClosedImage

  SubmonoidLinked : Set _
  SubmonoidLinked = Submonoid → ∀ n → LinkedAt t 2 n

  IdempotentLinked : Set _
  IdempotentLinked = (∀ m → m ∙ m ≈ m) → ClosedImage → ∀ n → LinkedAt t 2 n

  -- For example the maximum on a total order: no condition on the image.
  SelectiveLinked : Set _
  SelectiveLinked = (∀ m m′ → (m ∙ m′ ≈ m) ⊎ (m ∙ m′ ≈ m′)) → ∀ n → LinkedAt t 2 n

  -- An invariant of the small exchanges that separates two sets shows
  -- that they are not linked.
  Invariant : (N : CommutativeMonoid c′ ℓ′) (s : X → CommutativeMonoid.Carrier N) → Set _
  Invariant N s = ∀ {d} → (∀ as bs → length as ≡ length bs → length as ≤ d → pool t as ≈ pool t bs → s-pool as ≈ₙ s-pool bs) →
    ∀ {xs ys} → Linked t d xs ys → s-pool xs ≈ₙ s-pool ys
    where
    open CommutativeMonoid N using () renaming (_≈_ to _≈ₙ_)
    s-pool = Base.pool N s

  ----------------------------------------------------------------------
  -- A minimal sufficient statistic, assumption (M) of the paper

  module _ (N : CommutativeMonoid c′ ℓ′) (s : X → CommutativeMonoid.Carrier N) (_~_ : Rel (List X) r) where
    private
      module N = CommutativeMonoid N
      s-pool = Base.pool N s

    record MinimalSufficient : Set (x ⊔ ℓ′ ⊔ r) where
      field
        sufficient : ∀ xs ys → length xs ≡ length ys → s-pool xs N.≈ s-pool ys → xs ~ ys
        minimal    : ∀ xs ys → length xs ≡ length ys → xs ~ ys → s-pool xs N.≈ s-pool ys

    MinimalCongruent : Set _
    MinimalCongruent = MinimalSufficient → (∀ d → Congruent _~_ d) ×
      (LeftCancellative N._≈_ N._∙_ → Cancellative _~_)

    -- The pooled statistic is a function of the pooled embedding.
    MinimalFactors : Set _
    MinimalFactors = ∀ {d} → IsPosterior _~_ → MinimalSufficient → SufficientUpTo t _~_ d → ∀ n → LinkedAt t d n →
      ∀ xs ys → length xs ≡ n → length ys ≡ n → pool t xs ≈ pool t ys → s-pool xs N.≈ s-pool ys

  -- The general form of "affine": the statistic is a homomorphism of the
  -- embedding, times a constant.
  module _ (G : AbelianGroup c′ ℓ′) (s : X → AbelianGroup.Carrier G) where
    private
      module G = AbelianGroup G
      s-pool = Base.pool G.commutativeMonoid s

    PairFactor : Set _
    PairFactor = ∀ x y x′ y′ → t x ∙ t y ≈ t x′ ∙ t y′ → (s x G.∙ s y) G.≈ (s x′ G.∙ s y′)

    record IsAffine : Set (c ⊔ ℓ ⊔ x ⊔ c′ ⊔ ℓ′) where
      field
        φ      : X → G.Carrier          -- a function of t, by φ-cong
        b      : G.Carrier
        φ-cong : ∀ {x y} → t x ≈ t y → φ x G.≈ φ y
        φ-unit : ∀ {z} → t z ≈ ε → φ z G.≈ G.ε
        φ-hom  : ∀ {x y z} → t z ≈ t x ∙ t y → φ z G.≈ (φ x G.∙ φ y)
        affine : ∀ x → s x G.≈ (φ x G.∙ b)
        pooled : ∀ xs {z} → t z ≈ pool t xs →
                 s-pool xs G.≈ (φ z G.∙ Base.pool G.commutativeMonoid (λ _ → b) xs)

    AffineStatistic : Set _
    AffineStatistic = Submonoid → PairFactor → IsAffine

------------------------------------------------------------------------
-- Independent data: equal likelihood ratios (Fisher–Neyman), with no
-- statistic assumed

module _ (K : CommutativeMonoid c ℓ) {X : Set x} {Θ : Set θ} (L : Θ → X → CommutativeMonoid.Carrier K) where
  open CommutativeMonoid K
  open Base K

  SameLikelihood : Rel (List X) (ℓ ⊔ θ)
  SameLikelihood xs ys = ∀ θ₀ θ₁ → pool (L θ₀) xs ∙ pool (L θ₁) ys ≈ pool (L θ₁) xs ∙ pool (L θ₀) ys

  IndependentData : Set _
  IndependentData = LeftCancellative _≈_ _∙_ →
    IsPosterior SameLikelihood × (∀ d → Congruent SameLikelihood d) × Cancellative SameLikelihood

------------------------------------------------------------------------
-- Changing the data without changing the embeddings, and products

module _ (M : CommutativeMonoid c ℓ) {X : Set x} {X′ : Set x′}
         (t : X → CommutativeMonoid.Carrier M) (t′ : X′ → CommutativeMonoid.Carrier M) where
  open CommutativeMonoid M
  open Base M

  SameImage : Set _
  SameImage = (f : X → X′) (g : X′ → X) → (∀ x → t′ (f x) ≈ t x) → (∀ x′ → t (g x′) ≈ t′ x′) →
    ∀ {d n} → 1 ≤ d → LinkedAt t′ d n → LinkedAt t d n

module _ (M : CommutativeMonoid c ℓ) (M′ : CommutativeMonoid c′ ℓ′) {X : Set x} {X′ : Set x′}
         (t : X → CommutativeMonoid.Carrier M) (t′ : X′ → CommutativeMonoid.Carrier M′) where

  ProductLinked : Set _
  ProductLinked = ∀ {d n} → 2 ≤ d → Base.LinkedAt M t d n → Base.LinkedAt M′ t′ d n →
    Base.LinkedAt (Direct.commutativeMonoid M M′) {X = X × X′} (λ p → t (proj₁ p) , t′ (proj₂ p)) d n
