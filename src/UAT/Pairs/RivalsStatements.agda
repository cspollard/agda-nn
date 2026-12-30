{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- When is a rival better than PAIRS?  (UAT.md, B32 d, h, i and j; goal 3): the parts over
-- abstract scalars.  Stats.Pairs.RivalsStatements has the goal for real likelihoods.
--
-- E is the mean over runs of both methods, l₁ and l₂ their losses.  All errors, costs and
-- rates are parameters: nothing is assumed about how training errors fall with compute.
--
--   EndToEnd    a method that trains the embedder and the head together at N has the loss
--               star + eE, star the best with any embedder; PAIRS has best + eN,
--               star ≤ best.  So PAIRS wins a run EXACTLY when (best − star) + eN < eE
--   MeanOrder   on average: PAIRS is better if E eN + budget < star + E eE; the rival is no
--               worse if E eE ≤ E eN
--   Chance      if l₂ is worse by at least δ on average, the chance that l₁ is no better in
--               a run is at most Var (l₂ − l₁) / δ².  χ is the indicator of that event
--   Apart       Var (l₂ − l₁) = Var l₁ + Var l₂ for independent runs
--   Budget      errors x²/c₁ and y²/c₂ of two stages, with a cost c₁ + c₂ = C in all: never
--               below (x + y)²/C, and equal to it if c₁ : c₂ = x : y (BestSplit)
--   Crossing    with floors f₁ and f₂ that no compute removes, PAIRS at its best split is
--               better than a rival with the error z²/C EXACTLY when
--               (f₁ − f₂) C < z² − (x + y)²
--   Lines       u + n κ < a + n b exactly when u − a < n (b − κ).  With n = N it compares
--               losses that grow with the size of the sets, with n the number of data
--               sets the cost of integrating ψ for each of them (B32j)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.RivalsStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Product.Base using (_×_)
open import Data.Sum.Base using (_⊎_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F

open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.FeatureStatements F L using (sq; Square; Products)

private
  variable
    v : Level

Exactly : ∀ {p q} → Set p → Set q → Set (p ⊔ˡ q)
Exactly P Q = (P → Q) × (Q → P)

------------------------------------------------------------------------
-- One run

-- an excess is not negative
Remains : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
Remains = ∀ l star eE → star ≤ l → l ≈ (star + eE) → 0# ≤ eE

EndToEnd : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
EndToEnd = ∀ l₁ best eN l₂ star eE → l₁ ≈ (best + eN) → l₂ ≈ (star + eE) →
  Exactly (l₁ < l₂) (((best - star) + eN) < eE)

------------------------------------------------------------------------
-- Over runs

module _ {Ω : Set v} (E : Expectation Ω) where

  open Expectation E

  -- the two conclusions, for given methods
  MeansOrdered : (l₁ eN l₂ : Ω → A) (star : A) (eE : Ω → A) (budget : A) → Set ℓ₃
  MeansOrdered l₁ eN l₂ star eE budget =
    ((mean eN + budget) < (star + mean eE) → mean l₁ < mean l₂) ×
    (mean eE ≤ mean eN → mean l₂ ≤ mean l₁)

  ChanceBound : (l₁ l₂ : Ω → A) → Set (a ⊔ˡ v ⊔ˡ ℓ₃)
  ChanceBound l₁ l₂ = ∀ δ → 0# ≤ δ → δ ≤ (mean l₂ - mean l₁) →
    ∀ χ → Ok χ → (∀ r → (χ r ≤ 0#) ⊎ ((χ r ≤ 1#) × (l₂ r ≤ l₁ r))) →
    (sq δ * mean χ) ≤ var (λ r → l₂ r - l₁ r)

  MeanOrder : Set (a ⊔ˡ v ⊔ˡ ℓ ⊔ˡ ℓ₃)
  MeanOrder = ∀ (l₁ best eN l₂ : Ω → A) star (eE : Ω → A) budget → Ok l₁ → Ok eN → Ok eE →
    (∀ r → l₁ r ≈ (best r + eN r)) → (∀ r → l₂ r ≈ (star + eE r)) → (∀ r → star ≤ best r) →
    mean l₁ ≤ (mean eN + budget) → MeansOrdered l₁ eN l₂ star eE budget

  Chance Apart : Set _
  Chance = Products E → ∀ l₁ l₂ → Square E l₁ → Square E l₂ → ChanceBound l₁ l₂
  Apart = Products E → ∀ l₁ l₂ → Square E l₁ → Square E l₂ →
    mean (λ r → l₁ r * l₂ r) ≈ (mean l₁ * mean l₂) → var (λ r → l₂ r - l₁ r) ≈ (var l₁ + var l₂)

------------------------------------------------------------------------
-- Costs.  i is the inverse of a cost c

Inverse : A → A → Set _
Inverse c i = (0# < c) × ((c * i) ≈ 1#)

Lines : Set (a ⊔ˡ ℓ₃)
BestSplit Budget Crossing : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
Budget    = ∀ x y c₁ c₂ i₁ i₂ i → Inverse c₁ i₁ → Inverse c₂ i₂ → Inverse (c₁ + c₂) i →
  (sq (x + y) * i) ≤ ((sq x * i₁) + (sq y * i₂))
BestSplit = ∀ x y c₁ c₂ i₁ i₂ i → Inverse c₁ i₁ → Inverse c₂ i₂ → Inverse (c₁ + c₂) i → (c₁ * y) ≈ (c₂ * x) →
  ((sq x * i₁) + (sq y * i₂)) ≈ (sq (x + y) * i)
Crossing  = ∀ f₁ f₂ x y z c i → Inverse c i →
  Exactly ((f₁ + (sq (x + y) * i)) < (f₂ + (sq z * i))) (((f₁ - f₂) * c) < (sq z - sq (x + y)))
Lines     = ∀ u κ a b n → Exactly ((u + (n * κ)) < (a + (n * b))) ((u - a) < (n * (b - κ)))
