{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An embedder used at any size n with a head that is linear in the pool,
-- for any model with a hidden nuisance: the statements (UAT.md, B31h-2f).
--
-- ω is a truth (θ, ψ), drawn from the prior; θ has one coordinate, centred.
-- f is one linear combination of the embedder's outputs, for example the one
-- fitted at size M, scaled so that E m θ = E θ².
--
--   m, noise    the mean and the variance of f of one datum at the truth ω
--   σ²          E θ², the variance of the prior
--   b           E (m − θ)²: what is not linear in θ, and what m sees of ψ
--   w           E noise
--   T t         b + t w, for t = 1/n: the mean square error of the mean of f
--               over n data
--   risk t s    the mean square error of s times that mean
--
--   Drawn       for a finite law of one datum, risk is the error over n draws
--   Precision   the least risk u over s has 1/u = 1/σ² + 1/(T t), exactly: the
--               shrinkage by the prior costs nothing when s is fitted again at n
--   AtSize      exp (2 D) (σ² + T t) ≤ (P + n I) σ² T t, for the loss D of a head
--               that is at least as good as the normal law with the best mean
--               s · f and the best width.  P + n I is a bound for the information
--               in θ of the posterior (Efficient in SandwichStatements)
--   Ceiling     so exp (2 D) ≤ P σ² C if 1 ≤ C and I (w + n b) ≤ C: only b
--               pays for a larger n.  With b = 0 one C does for every n
--   FromSize    if C holds at M, then C + G at N if (N − M) I b ≤ G
--   Grows       the converse: with the best s and width, σ² b ≤ exp (2 D) v (σ² + b),
--               v the error of the best estimate from the data: as v falls
--               to 0 for large n, D grows without a bound if b > 0
--   Bias        what b is made of: if m is within δ in mean square of the mean mg of
--               some other estimate, b ≤ (1 + r) E (mg − θ)² + (1 + r′) δ, r r′ = 1
--
-- The head at n may be any head, if it is at least as good.  It is f that
-- comes from a fit that is linear in the pool.  NOT claimed: a bound for b
-- from the loss of a head at size M that is not linear in the pool.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.LinearHeadStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.SandwichStatements F L using (Posterior)

private
  sq : A → A
  sq x = x * x

  variable
    w₁ w₂ : Level

------------------------------------------------------------------------
-- The sum of f over n draws

module _ {R : ℕ} (law : Law R) (f : Fin R → A) where

  open Law law

  -- the mean of G of the sum
  drawn : ℕ → (A → A) → A
  drawn zero    G = G 0#
  drawn (suc n) G = mean (λ r → drawn n (λ y → G (f r + y)))

  Drawn : Set _
  Drawn = ∀ n t s c → (t * fromℕ n) ≈ 1# →
    drawn n (λ y → sq ((s * (t * y)) - c)) ≈ (sq ((s * mean f) - c) + ((s * s) * (t * var f)))

------------------------------------------------------------------------
-- One statistic at every size

module _ {Ω : Set w₁} (Π : Expectation Ω) where

  open Expectation Π

  record Statistic : Set (a ⊔ˡ w₁ ⊔ˡ ℓ ⊔ˡ ℓ₃) where
    field
      θ m noise : Ω → A
      ok-θθ     : Ok (λ ω → θ ω * θ ω)
      ok-mθ     : Ok (λ ω → m ω * θ ω)
      ok-mm     : Ok (λ ω → m ω * m ω)
      ok-noise  : Ok noise
      0≤noise   : ∀ ω → 0# ≤ noise ω
      scaled    : mean (λ ω → m ω * θ ω) ≈ mean (λ ω → θ ω * θ ω)

    σ² b w : A
    σ² = mean (λ ω → θ ω * θ ω)
    b  = mean (λ ω → sq (m ω - θ ω))
    w  = mean noise

    T : A → A
    T t = b + (t * w)

    risk : A → A → A
    risk t s = mean (λ ω → sq ((s * m ω) - θ ω) + ((s * s) * (t * noise ω)))

  module _ (S : Statistic) where

    open Statistic S

    Precision Bias : Set _
    Precision = ∀ t s u → 0# < (σ² + T t) → (s * (σ² + T t)) ≈ σ² → (u * (σ² + T t)) ≈ (σ² * T t) →
      (risk t s ≈ u) × (∀ s′ → u ≤ risk t s′)
    Bias = ∀ (mg : Ω → A) δ → Ok (λ ω → sq (mg ω - θ ω)) → Ok (λ ω → sq (m ω - mg ω)) → mean (λ ω → sq (m ω - mg ω)) ≤ δ →
      ∀ r r′ → 0# ≤ r → 0# ≤ r′ → (r * r′) ≈ 1# →
      b ≤ (((1# + r) * mean (λ ω → sq (mg ω - θ ω))) + ((1# + r′) * δ))

    -- X is the posterior of θ given n data
    module _ (exp : Op₁ A) {Δ : Set w₂} (E : Expectation Δ) (X : Posterior exp E) where

      private
        module X′ = Posterior X
        entropy v J : A
        entropy = Expectation.mean E X′.h
        v = Expectation.mean E X′.spread
        J = Expectation.mean E X′.info

      -- D is the mean KL divergence to a head whose mean log-loss is that of a
      -- normal law with mean square error u, ½ log (2πe u), or less
      AtMost Exactly : A → A → Set _
      AtMost D u  = exp ((D + entropy) + (D + entropy)) ≤ u
      Exactly D u = exp ((D + entropy) + (D + entropy)) ≈ u

      AtSize Ceiling FromSize Grows : Set _
      AtSize = Exp exp → ∀ n t s P I D → (t * fromℕ n) ≈ 1# → 0# ≤ t → 0# < σ² → (s * (σ² + T t)) ≈ σ² →
        J ≤ (P + (fromℕ n * I)) → AtMost D (risk t s) →
        (exp (D + D) * (σ² + T t)) ≤ ((P + (fromℕ n * I)) * (σ² * T t))
      Ceiling = Exp exp → ∀ n t s P I D → (t * fromℕ n) ≈ 1# → 0# ≤ t → 0# < σ² → (s * (σ² + T t)) ≈ σ² →
        J ≤ (P + (fromℕ n * I)) → AtMost D (risk t s) →
        1# ≤ (P * σ²) → ∀ C → 1# ≤ C → (I * (w + (fromℕ n * b))) ≤ C → exp (D + D) ≤ ((P * σ²) * C)
      FromSize = Exp exp → ∀ M N t s P I D → (t * fromℕ N) ≈ 1# → 0# ≤ t → 0# < σ² → (s * (σ² + T t)) ≈ σ² →
        J ≤ (P + (fromℕ N * I)) → AtMost D (risk t s) → 1# ≤ (P * σ²) →
        ∀ C G → 1# ≤ C → 0# ≤ G → (I * (w + (fromℕ M * b))) ≤ C → ((fromℕ N - fromℕ M) * (I * b)) ≤ G →
        exp (D + D) ≤ ((P * σ²) * (C + G))
      Grows = Exp exp → ∀ t s D → 0# ≤ t → 0# < σ² → (s * (σ² + T t)) ≈ σ² → Exactly D (risk t s) →
        (σ² * b) ≤ ((exp (D + D) * v) * (σ² + b))
