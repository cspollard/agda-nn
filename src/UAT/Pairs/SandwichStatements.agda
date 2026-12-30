{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The mean KL divergence lies between two bounds, at every number of data
-- and for any smooth model with a hidden nuisance: the statements
-- (UAT.md, B31h-2a, and the projection of step 4).
--
-- ω is a draw of the truth and the data.  h ω is the entropy of the
-- posterior of θ (one coordinate, ψ integrated out), less ½ log (2πe).
-- X is the posterior given the data, Z the one given a summary of them.
--
--   Posterior   h with its two inputs: exp (2h) ≤ spread, the mean square
--               deviation (a normal law has the largest entropy), and
--               exp (− 2h) ≤ info, the Fisher information in θ (Stam)
--   loss        E h Z − E h X: the mean KL divergence, as Z is a function of
--               the data
--   Upper       exp (2 loss)   ≤ E info X · E spread Z
--   Lower       exp (− 2 loss) ≤ E info Z · E spread X
--   Excess S P  2 S = log (E info · E spread): how far P is from normal laws of
--               one width.  ExcessNonneg: 0 ≤ S
--   Between     with 2 g = log (E spread Z / E spread X):
--               g − S Z ≤ loss ≤ g + S X
--   Better      so one summary is better than another, each with a further
--               error e of its head, if (g₁ + S X) + e₁ < (g₂ − S Z₂) + e₂
--   Efficient   E s² ≤ E (a − Σ Kⱼ bⱼ)² for any K, if E s a = E s² and E s bⱼ = 0.
--               With s the marginal score, a and b those in θ and ψ of the
--               joint posterior: E info X is at most the efficient information
--
-- The two inputs and the formula for the loss are hypotheses here, and so are
-- the two equations in Efficient (the marginal score is the mean of a − Σ Kⱼ bⱼ
-- over ψ).  NOT claimed: that S is small.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.SandwichStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.FloorStatements F L using (Gap)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SmoothStatements F L using (Exp)

private
  variable
    w : Level

module _ (exp : Op₁ A) {Ω : Set w} (E : Expectation Ω) where

  open Expectation E

  record Posterior : Set (a ⊔ˡ w ⊔ˡ ℓ₃) where
    field
      h spread info : Ω → A
      ok-h      : Ok h
      ok-spread : Ok spread
      ok-info   : Ok info
      widest    : ∀ ω → exp (h ω + h ω) ≤ spread ω
      sharpest  : ∀ ω → exp (- (h ω + h ω)) ≤ info ω

  open Posterior

  loss : Posterior → Posterior → A
  loss X Z = mean (h Z) - mean (h X)

  Excess : A → Posterior → Set ℓ
  Excess S P = exp (S + S) ≈ (mean (info P) * mean (spread P))

  Upper Lower ExcessNonneg Between Better : Set _
  Upper = Exp exp → ∀ X Z → exp (loss X Z + loss X Z) ≤ (mean (info X) * mean (spread Z))
  Lower = Exp exp → ∀ X Z → exp (- (loss X Z + loss X Z)) ≤ (mean (info Z) * mean (spread X))
  ExcessNonneg = Exp exp → ∀ S P → Excess S P → 0# ≤ S
  Between = Exp exp → ∀ X Z g S Ŝ → Gap exp g (mean (spread X)) (mean (spread Z)) → Excess S X → Excess Ŝ Z →
    ((g - Ŝ) ≤ loss X Z) × (loss X Z ≤ (g + S))
  Better = Exp exp → ∀ X Z₁ Z₂ g₁ g₂ S S₁ S₂ →
    Gap exp g₁ (mean (spread X)) (mean (spread Z₁)) → Gap exp g₂ (mean (spread X)) (mean (spread Z₂)) →
    Excess S X → Excess S₁ Z₁ → Excess S₂ Z₂ →
    ∀ e₁ e₂ → ((g₁ + S) + e₁) < ((g₂ - S₂) + e₂) → (loss X Z₁ + e₁) < (loss X Z₂ + e₂)

module _ {Ω : Set w} (E : Expectation Ω) (n : ℕ) (s a′ : Ω → A) (b : Fin n → Ω → A) where

  open Expectation E

  Efficient : Set _
  Efficient = ∀ (K : Fin n → A) → let r = λ ω → a′ ω - total n (λ j → K j * b j ω) in
    Ok (λ ω → s ω * s ω) → Ok (λ ω → s ω * a′ ω) → (∀ j → Ok (λ ω → s ω * b j ω)) → Ok (λ ω → r ω * r ω) →
    mean (λ ω → s ω * a′ ω) ≈ mean (λ ω → s ω * s ω) → (∀ j → mean (λ ω → s ω * b j ω) ≈ 0#) →
    mean (λ ω → s ω * s ω) ≤ mean (λ ω → r ω * r ω)
