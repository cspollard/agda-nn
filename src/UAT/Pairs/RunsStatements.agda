{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The mean and the variance of the loss over training runs (UAT.md, B31e and f; goal 2):
-- the statements over abstract scalars.  Stats.Pairs.QualityRunsStatements has the goal.
--
-- A run r trains an embedder at M and a head at N.  Its loss at N is, exactly,
--     loss r = best r + eN r,
-- best r the loss of the best head on the embedder of run r, eN r what the trained head
-- loses above it.  So 0 ≤ best r, and the theorem for one run bounds it from above:
--     best r ≤ S r + ½ (1 + w) G r + (1 + w′) Λ (floor + eφ r),   w w′ = 1,
-- with G r = (√mismatch + √gap)², Λ the width of the tails and eφ the error of the
-- training at M.  Every run may have any law; only means and variances enter.
--
--   PerRun        that bound, from the one with roots
--   Terms         the numbers of the runs, with the roots p, q and g and the weights w, w′;
--                 mis and gap are the mismatch and the gap in run r
--   FromTerms     Terms and the bound with roots for each run give Runs
--   budget        the mean of the right side
--   spread        a bound for its mean square, from the means and variances of the parts
--   MeanBounds    E eN ≤ E loss ≤ E eN + budget
--   VarBounds     Var loss and Var eN are the same up to spread, in both directions:
--                 Var loss ≤ (1 + t) Var eN + (1 + s) spread for all s t = 1, and conversely
--
-- So the mean and the variance are those of the head's own error when the budget is
-- small, and the bounds say how small.
--
-- NOT claimed: a lower bound for best r but 0; anything about the spread over data sets
-- in one run (B31g), as a loss is a mean over θ and the data already.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.RunsStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Product.Base using (_×_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.FeatureStatements F L using (sq; ½; Square; Products)

private
  variable
    v : Level

-- x = floor + eφ.  p, q and g are the roots of the mismatch, of 2 Λ x and of the gap
PerRun : Set _
PerRun = ∀ loss best eN S p q g Λ x w w′ → 0# ≤ w → 0# ≤ w′ → (w * w′) ≈ 1# →
  loss ≈ (best + eN) → loss ≤ ((S + (½ * sq ((p + q) + g))) + eN) → sq q ≈ (Λ * (x + x)) →
  best ≤ (S + (((½ * (1# + w)) * sq (p + g)) + (((1# + w′) * Λ) * x)))

module _ {Ω : Set v} (E : Expectation Ω) where

  open Expectation E

  -- the training errors and the terms of one run, and what does not depend on the run
  module _ (loss best eN eφ S G : Ω → A) (floor Λ w w′ : A) where

    record Runs : Set (a ⊔ˡ v ⊔ˡ ℓ ⊔ˡ ℓ₃) where
      field
        split   : ∀ r → loss r ≈ (best r + eN r)
        nonneg  : ∀ r → 0# ≤ best r
        bounded : ∀ r → best r ≤ (S r + (((½ * (1# + w)) * G r) + (((1# + w′) * Λ) * (floor + eφ r))))
        square-loss : Square E loss
        square-eN   : Square E eN
        square-eφ   : Square E eφ
        square-S    : Square E S
        square-G    : Square E G

    -- G = (√mismatch + √gap)²
    record Terms (mis gap : Ω → A) (p : A) (q g : Ω → A) : Set (a ⊔ˡ v ⊔ˡ ℓ ⊔ˡ ℓ₃) where
      field
        split    : ∀ r → loss r ≈ (best r + eN r)
        0≤p      : 0# ≤ p
        0≤q      : ∀ r → 0# ≤ q r
        0≤g      : ∀ r → 0# ≤ g r
        mismatch : ∀ r → mis r ≤ sq p
        root     : ∀ r → sq (q r) ≈ (Λ * ((floor + eφ r) + (floor + eφ r)))
        gap≤     : ∀ r → gap r ≤ sq (g r)
        is-G     : ∀ r → G r ≈ sq (p + g r)
        0≤w      : 0# ≤ w
        0≤w′     : 0# ≤ w′
        weights  : (w * w′) ≈ 1#
        square-loss : Square E loss
        square-eN   : Square E eN
        square-eφ   : Square E eφ
        square-S    : Square E S
        square-G    : Square E G

    budget spread : A
    budget = mean S + (((½ * (1# + w)) * mean G) + (((1# + w′) * Λ) * (floor + mean eφ)))
    spread = fromℕ 3 * ((mean (λ r → sq (S r)) + (sq (½ * (1# + w)) * mean (λ r → sq (G r)))) +
                        (sq ((1# + w′) * Λ) * (sq (floor + mean eφ) + var eφ)))

    MeanBounds VarBounds : Set _
    MeanBounds = (mean eN ≤ mean loss) × (mean loss ≤ (mean eN + budget))
    VarBounds  = ∀ s t → 0# ≤ s → 0# ≤ t → (s * t) ≈ 1# →
      (var loss ≤ (((1# + t) * var eN) + ((1# + s) * spread))) ×
      (var eN ≤ (((1# + t) * var loss) + ((1# + s) * spread)))

    SquareBest : Set _
    SquareBest = mean (λ r → sq (best r)) ≤ spread

  FromTerms RunsMean RunsSquare RunsVariance : Set _
  FromTerms    = ∀ loss best eN eφ S G floor Λ w w′ mis gap p q g →
    Terms loss best eN eφ S G floor Λ w w′ mis gap p q g → (∀ r → 0# ≤ best r) →
    (∀ r → loss r ≤ ((S r + (½ * sq ((p + q r) + g r))) + eN r)) → Runs loss best eN eφ S G floor Λ w w′
  RunsMean     = ∀ loss best eN eφ S G floor Λ w w′ → Products E →
    Runs loss best eN eφ S G floor Λ w w′ → MeanBounds loss best eN eφ S G floor Λ w w′
  RunsSquare   = ∀ loss best eN eφ S G floor Λ w w′ → Products E →
    Runs loss best eN eφ S G floor Λ w w′ → SquareBest loss best eN eφ S G floor Λ w w′
  RunsVariance = ∀ loss best eN eφ S G floor Λ w w′ → Products E →
    Runs loss best eN eφ S G floor Λ w w′ → VarBounds loss best eN eφ S G floor Λ w w′
