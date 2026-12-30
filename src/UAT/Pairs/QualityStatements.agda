{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The quality of PAIRS at size N after training at size M, for any smooth
-- model with a hidden nuisance and any head at M: the assembled theorem, in
-- statements (UAT.md, B31c, "The assembled theorem").
--
-- ω is a truth (θ, ψ).  law ω is the law of one BLOCK of M data; a data set of
-- size N is B blocks.  Everything is averaged over truths and data (joint).
--
--   Ideal       centre is the posterior mean of θ given the data at one size: its
--               error is orthogonal to every function of the data, and its mean
--               square, v, is the mean spread of the posterior
--   Pythagoras  so any estimate g has error v + E (g − centre)²
--   Excess      if κ is the loss at size M of a normal head with mean q, then
--               x = E (q − centre)² ≤ v (exp (2κ) − 1).  For a head that is not normal
--               let κ be its loss plus what its log-loss lacks of ½ log (2πe error)
--   Averaged    over B blocks the mean square of an average of f is
--               x / B + (1 − 1/B) d, d the part that all blocks of a truth share.
--               So at most x
--   mismatch    how far a · (average of the IDEAL estimates of the blocks) + c is, in
--               mean square, from the ideal estimate at N.  The model's alone: no
--               training enters
--   gap         how far g, the head's estimate at N, is from
--               a · (average of the TRAINED estimates of the blocks) + c.  This is what
--               one pool of N data loses against B pools; 0 if the head at M is
--               affine in the average output
--   Quality     exp (2 D) ≤ J (v + (√mismatch + a √(x / B + (1 − 1/B) d) + √gap)²), J the
--               information and v the mean spread at size N (with weights r, p in
--               place of the roots)
--   FromLoss    the same with v_M (exp (2κ) − 1) in place of x / B + (1 − 1/B) d: only the
--               loss at M is needed
--   Main        with 2S = log (J v), how far the true posterior at N is from normal,
--                 2 loss N ≤ 2S + y + 2 e_N   if   (…)² ≤ y v,
--               and κ ≤ floor + e_φ + e_M: what k outputs cannot do at size M, and
--               the errors of training the embedder and the head at M.  e_N is the error
--               of the head trained at N, against the normal head with mean g
--
-- If the mismatch and the gap are 0 and training is perfect, only S is left.
-- g is any function of the data here; for PAIRS it is one of the pool.
-- NOT claimed: that the gap is small (it is what an embedder loses that encodes
-- each block), nor a value of floor (Stats.Pairs.HeadAtN: M ε²).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.QualityStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Product.Base using (_×_; _,_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.SandwichStatements F L using (Posterior; Excess)
open import UAT.Pairs.PowerLaw F L using (power; sum)
open import UAT.Pairs.Joint F L using (Weighted; joint)

private
  sq : A → A
  sq x = x * x

  variable
    w₁ : Level

record Weights (r r′ : A) : Set (ℓ ⊔ˡ ℓ₃) where
  field
    0≤r     : 0# ≤ r
    0≤r′    : 0# ≤ r′
    inverse : (r * r′) ≈ 1#

module _ (exp : Op₁ A) {Ω : Set w₁} (Π : Expectation Ω) (θ : Ω → A) where

  ----------------------------------------------------------------------
  -- One size

  module _ {K : ℕ} (law : Ω → Law K) (okw : Weighted Π law) (X : Posterior exp (joint Π law okw)) where

    private
      module E = Expectation (joint Π law okw)

    -- a function of the data
    data-only : (Fin K → A) → Ω × Fin K → A
    data-only f (_ , z) = f z

    v J : A
    v = E.mean (Posterior.spread X)
    J = E.mean (Posterior.info X)

    error : (Fin K → A) → A
    error g = E.mean (λ (ω , z) → sq (g z - θ ω))

    from : (Fin K → A) → (Fin K → A) → A
    from f g = E.mean (λ (ω , z) → sq (f z - g z))

    record Ideal (centre : Fin K → A) : Set (a ⊔ˡ w₁ ⊔ˡ ℓ) where
      field
        ok-θ       : E.Ok (λ (ω , z) → θ ω)
        ok-θθ      : E.Ok (λ (ω , z) → sq (θ ω))
        orthogonal : ∀ (g : Fin K → A) → E.mean (λ (ω , z) → g z * (centre z - θ ω)) ≈ 0#
        spreads    : error centre ≈ v

    -- the loss D is at most, or κ at least, that of a normal law with mean square error u
    AtMost AtLeast : A → A → Set _
    AtMost D u = let e = D + E.mean (Posterior.h X) in exp (e + e) ≤ u
    AtLeast κ u = let e = κ + E.mean (Posterior.h X) in u ≤ exp (e + e)

    Pythagoras : Set _
    Pythagoras = ∀ centre → Ideal centre → ∀ g → error g ≈ (v + from g centre)

    ExcessM : Set _
    ExcessM = Exp exp → ∀ centre → Ideal centre → ∀ q κ → AtLeast κ (error q) →
      from q centre ≤ (v * (exp (κ + κ) - 1#))

  ----------------------------------------------------------------------
  -- Blocks

  module _ {K : ℕ} (law : Ω → Law K) (okw : Weighted Π law) (B : ℕ) (t : A)
    (okwB : Weighted Π (λ ω → power (law ω) B)) where

    private
      module Π′ = Expectation Π
      module E₁ = Expectation (joint Π law okw)
      module Eᴮ = Expectation (joint Π (λ ω → power (law ω) B) okwB)

    -- the average over the blocks; sum does not use the law
    average : (Fin K → A) → Ω → Fin (K ^ B) → A
    average f ω z = t * sum (law ω) f B z

    shared : (Fin K → A) → A
    shared f = Π′.mean (λ ω → sq (Law.mean (law ω) f))

    ok-shared : (Fin K → A) → Set _
    ok-shared f = Π′.Ok (λ ω → sq (Law.mean (law ω) f))

    blocks : (Fin K → A) → A
    blocks f = (t * E₁.mean (λ (ω , z) → sq (f z))) + ((1# - t) * shared f)

    Averaged : Set _
    Averaged = (t * fromℕ B) ≈ 1# → 0# ≤ t → t ≤ 1# → ∀ f → ok-shared f →
      (Eᴮ.mean (λ (ω , z) → sq (average f ω z)) ≈ blocks f) × (blocks f ≤ E₁.mean (λ (ω , z) → sq (f z)))

    ------------------------------------------------------------------
    -- From M to N

    module _ (X₁ : Posterior exp (joint Π law okw)) (Xᴮ : Posterior exp (joint Π (λ ω → power (law ω) B) okwB))
      (centre₁ : Fin K → A) (centreᴮ : Fin (K ^ B) → A) (q : Fin K → A) (g : Fin (K ^ B) → A) (α c : A) where

      private
        lawᴮ : Ω → Law (K ^ B)
        lawᴮ ω = power (law ω) B

      v₁ vᴮ Jᴮ mismatch gap : A
      v₁ = v law okw X₁
      vᴮ = v lawᴮ okwB Xᴮ
      Jᴮ = J lawᴮ okwB Xᴮ
      mismatch = Eᴮ.mean (λ (ω , z) → sq (((α * average centre₁ ω z) + c) - centreᴮ z))
      gap      = Eᴮ.mean (λ (ω , z) → sq (g z - ((α * average q ω z) + c)))

      -- how far q is from the ideal estimate, one block
      off : Fin K → A
      off z = q z - centre₁ z

      -- (√mismatch + α √x + √gap)², with weights in place of the roots
      excess : A → A → A → A → A → A
      excess r r′ p p′ x = ((1# + r) * mismatch) + ((1# + r′) * (((1# + p) * (sq α * x)) + ((1# + p′) * gap)))

      record Setting : Set (a ⊔ˡ w₁ ⊔ˡ ℓ ⊔ˡ ℓ₃) where
        field
          size      : (t * fromℕ B) ≈ 1#
          0≤t       : 0# ≤ t
          t≤1       : t ≤ 1#
          ideal₁    : Ideal law okw X₁ centre₁
          idealᴮ    : Ideal lawᴮ okwB Xᴮ centreᴮ
          ok-common : ok-shared off

      Quality FromLoss Main : Set _
      Quality = Exp exp → Setting → ∀ r r′ → Weights r r′ → ∀ p p′ → Weights p p′ →
        ∀ D → AtMost lawᴮ okwB Xᴮ D (error lawᴮ okwB Xᴮ g) →
        exp (D + D) ≤ (Jᴮ * (vᴮ + excess r r′ p p′ (blocks off)))
      FromLoss = Exp exp → Setting → ∀ r r′ → Weights r r′ → ∀ p p′ → Weights p p′ →
        ∀ D → AtMost lawᴮ okwB Xᴮ D (error lawᴮ okwB Xᴮ g) →
        ∀ κ → AtLeast law okw X₁ κ (error law okw X₁ q) →
        exp (D + D) ≤ (Jᴮ * (vᴮ + excess r r′ p p′ (v₁ * (exp (κ + κ) - 1#))))
      Main = Exp exp → Setting → ∀ r r′ → Weights r r′ → ∀ p p′ → Weights p p′ →
        ∀ D → AtMost lawᴮ okwB Xᴮ D (error lawᴮ okwB Xᴮ g) →
        ∀ κ → AtLeast law okw X₁ κ (error law okw X₁ q) →
        ∀ floor eφ eM eN lossN → κ ≤ ((floor + eφ) + eM) → lossN ≤ (D + eN) →
        ∀ S → Excess exp (joint Π lawᴮ okwB) S Xᴮ →
        let κ′ = (floor + eφ) + eM in
        ∀ y → excess r r′ p p′ (v₁ * (exp (κ′ + κ′) - 1#)) ≤ (y * vᴮ) →
        (lossN + lossN) ≤ (((S + S) + y) + (eN + eN))
