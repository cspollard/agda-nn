{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Approximate PAIRS, the statements: a stability version of Cauchy's
-- equation (UAT.md, "Approximation quality under PAIRS training",
-- steps B2 to B4).
--
-- D is a type of data with no structure, tω : D → Aᵈ the embedder and
-- f : D → A a scalar function (later a difference of two
-- log-likelihoods).
--
--   Defect N δ      sets of size N with equal pools have sums of f
--                   within δ of each other
--   NearlyAffine ε  f is within ε of a + ⟨w, tω x⟩
--
--   DefectMultiple  Defect (n · M) δ bounds n times the defect at M
--   AffineDefect    NearlyAffine ε gives Defect N (N · 2ε)
--   SegmentStable   on a segment, if the error vanishes at two data at
--                   the ends and is bounded, it is at most the pair
--                   defect δ
--   BoxStable       if the embeddings fill a box of dimension d, then
--                   on it f is within (2d − 1) δ of intercept + ⟨slope, tω⟩
--   JoinedStable    after J steps of a chain to the box, within
--                   ((2d − 1) + J (4d − 1)) δ
--   UniformStable   the same bound for all data when J is uniform
--   PairsStable     so the defect at every size N is at most 2NE
--
-- intercept and slope are explicit: they are built from the values of f
-- at d + 1 data sent to the lower corner of the box and its neighbours.
-- So they are measurable in a parameter when f is.
--
-- The proofs are in UAT.Pairs.StableDefect, StableInterval, StableBox
-- and StableChain.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.StableStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; suc) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Nat.Properties using (_≟_; _<?_)
open import Data.Product.Base using (Σ-syntax; proj₂)
open import Function.Bundles using (module Equivalence)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Field.Properties F using (x<y⇔0<y-x; 0<⇒#0; _⁻¹[_])
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Pairs.Connected F L using (JoinedToBox)

------------------------------------------------------------------------
-- Points that differ from a given one in one coordinate

choose : ∀ {p} {P : Set p} → Dec P → A → A → A
choose (yes _) s t = s
choose (no _)  s t = t

-- y with the coordinate i replaced by v.
put : Point → ℕ → A → Point
put y i v j = choose (i ≟ j) v (y j)

-- The number of steps of a chain.
steps : ∀ {i r} {I : Set i} {R : Rel I r} {x y : I} → Star R x y → ℕ
steps ε       = 0
steps (_ ◅ c) = suc (steps c)

------------------------------------------------------------------------
-- Defects

module _ {e} {D : Set e} (d : ℕ) (tω : D → Point) where

  -- Two pairs of data with equal pools.
  EqualPairs : (x₁ x₂ y₁ y₂ : D) → Set ℓ
  EqualPairs x₁ x₂ y₁ y₂ = ∀ i → i <ℕ d → (tω x₁ i + tω x₂ i) ≈ (tω y₁ i + tω y₂ i)

  -- The defect on pairs, stated pair by pair.
  PairDefect : (D → A) → A → Set (ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
  PairDefect g δ = ∀ x₁ x₂ y₁ y₂ → EqualPairs x₁ x₂ y₁ y₂ →
                   ∣ (g x₁ + g x₂) - (g y₁ + g y₂) ∣ ≤ δ

  module _ (f : D → A) where

    Defect : ℕ → A → Set (ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
    Defect N δ = ∀ (xs ys : ℕ → D) →
      (∀ i → i <ℕ d → (Σ[< N ] (λ n → tω (xs n) i)) ≈ (Σ[< N ] (λ n → tω (ys n) i))) →
      ∣ (Σ[< N ] (λ n → f (xs n))) - (Σ[< N ] (λ n → f (ys n))) ∣ ≤ δ

    -- The error of the affine function a + ⟨ w , tω x ⟩.
    residual : A → Point → D → A
    residual a w x = f x - (a + (Σ[< d ] (λ i → w i * tω x i)))

    NearlyAffineOn : ∀ {p} → (D → Set p) → A → A → Point → Set (ℓ₃ ⊔ˡ e ⊔ˡ p)
    NearlyAffineOn P η a w = ∀ x → P x → ∣ residual a w x ∣ ≤ η

    NearlyAffine : A → Set (a ⊔ˡ ℓ₃ ⊔ˡ e)
    NearlyAffine η = Σ[ a ∈ A ] Σ[ w ∈ Point ] (∀ x → ∣ residual a w x ∣ ≤ η)

    -- B2
    DefectMultiple : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
    DefectMultiple = ∀ n M δ → Defect (n ℕ.* M) δ → ∀ (xs ys : ℕ → D) →
      (∀ i → i <ℕ d → (Σ[< M ] (λ m → tω (xs m) i)) ≈ (Σ[< M ] (λ m → tω (ys m) i))) →
      (fromℕ n * ∣ (Σ[< M ] (λ m → f (xs m))) - (Σ[< M ] (λ m → f (ys m))) ∣) ≤ δ

    AffineDefect : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
    AffineDefect = ∀ η → NearlyAffine η → ∀ N → Defect N (fromℕ N * (η + η))

------------------------------------------------------------------------
-- B3: a segment.  s is the coordinate along it, P says which data lie
-- on it, and g is the error.

record Segment {e p} {D : Set e} (s g : D → A) (P : D → Set p) (l u δ : A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ p) where
  field
    within  : ∀ x → P x → s x ∈[ l , u ]
    -- Every point of the segment has a datum.
    section : A → D
    on      : ∀ v → v ∈[ l , u ] → P (section v)
    attains : ∀ v → v ∈[ l , u ] → s (section v) ≈ v
    -- Data at the two ends, where g vanishes.
    x₀ x₁   : D
    P-x₀    : P x₀
    P-x₁    : P x₁
    s-x₀    : s x₀ ≈ l
    s-x₁    : s x₁ ≈ u
    g-x₀    : g x₀ ≈ 0#
    g-x₁    : g x₁ ≈ 0#
    pairs   : ∀ y₁ y₂ z₁ z₂ → P y₁ → P y₂ → P z₁ → P z₂ → (s y₁ + s y₂) ≈ (s z₁ + s z₂) →
              ∣ (g y₁ + g y₂) - (g z₁ + g z₂) ∣ ≤ δ

SegmentStable : ∀ e p → Set _
SegmentStable e p = IsArchimedean → ∀ {D : Set e} {s g : D → A} {P : D → Set p} {l u δ B} →
  Segment s g P l u δ → (∀ x → P x → ∣ g x ∣ ≤ B) → ∀ x → P x → ∣ g x ∣ ≤ δ

------------------------------------------------------------------------
-- B4: a box of dimension 1 + d′

module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Point) (f : D → A) where

  private
    d : ℕ
    d = suc d′

  -- Every point of the box is an embedding.
  record Filled (l u : Point) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e) where
    field
      section : Point → D
      attains : ∀ y → _∈ᴮ[_,_] {d} y l u → ∀ i → i <ℕ d → tω (section y) i ≈ y i

  InBox : (l u : Point) → D → Set ℓ₃
  InBox l u x = _∈ᴮ[_,_] {d} (tω x) l u

  module _ (l u : Point) (l<u : ∀ i → i <ℕ d → l i < u i) (fill : Filled l u) where

    open Filled fill

    -- A datum at the lower corner, and one at its neighbour along i.
    corner : D
    corner = section l

    neighbour : ℕ → D
    neighbour i = section (put l i (u i))

    width#0 : ∀ i → i <ℕ d → (u i - l i) # 0#
    width#0 i i<d = 0<⇒#0 (Equivalence.to x<y⇔0<y-x (l<u i i<d))

    slope-at : ∀ i → Dec (i <ℕ d) → A
    slope-at i (yes i<d) = (f (neighbour i) - f corner) * ((u i - l i) ⁻¹[ width#0 i i<d ])
    slope-at i (no _)    = 0#

    slope : Point
    slope i = slope-at i (i <? d)

    intercept : A
    intercept = f corner - (Σ[< d ] (λ i → slope i * l i))

    boxBound : A → A
    boxBound δ = fromℕ (2 ℕ.* d′ ℕ.+ 1) * δ

    -- B4, on the data sent into the box.
    BoxStable : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
    BoxStable = IsArchimedean → ∀ δ → Defect d tω f 2 δ → ∀ B → (∀ x → InBox l u x → ∣ f x ∣ ≤ B) →
      NearlyAffineOn d tω f (InBox l u) (boxBound δ) intercept slope

    -- The constant after n steps of a chain: (2d − 1) + n (4d − 1).
    chainCount : ℕ → ℕ
    chainCount n = (2 ℕ.* d′ ℕ.+ 1) ℕ.+ n ℕ.* (4 ℕ.* d′ ℕ.+ 3)

    chainBound : ℕ → A → A
    chainBound n δ = fromℕ (chainCount n) * δ

    JoinedStable : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
    JoinedStable = IsArchimedean → ∀ δ → Defect d tω f 2 δ → ∀ B → (∀ x → InBox l u x → ∣ f x ∣ ≤ B) →
      (joined : JoinedToBox d tω l u) → ∀ x →
      ∣ residual d tω f intercept slope x ∣ ≤ chainBound (steps (proj₂ (proj₂ (joined x)))) δ

    -- With at most J steps from every datum, f is nearly affine on all.
    UniformStable : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
    UniformStable = IsArchimedean → ∀ δ → Defect d tω f 2 δ → ∀ B → (∀ x → InBox l u x → ∣ f x ∣ ≤ B) →
      (joined : JoinedToBox d tω l u) → ∀ J → (∀ x → steps (proj₂ (proj₂ (joined x))) ≤ℕ J) →
      ∀ x → ∣ residual d tω f intercept slope x ∣ ≤ chainBound J δ

    PairsStable : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
    PairsStable = IsArchimedean → ∀ δ → Defect d tω f 2 δ → ∀ B → (∀ x → InBox l u x → ∣ f x ∣ ≤ B) →
      (joined : JoinedToBox d tω l u) → ∀ J → (∀ x → steps (proj₂ (proj₂ (joined x))) ≤ℕ J) →
      ∀ N → Defect d tω f N (fromℕ N * (chainBound J δ + chainBound J δ))
