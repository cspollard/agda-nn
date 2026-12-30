{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- From size M to size N with ONE pool and any head that is smooth in the
-- average output, for any model with a hidden nuisance: the statements
-- (UAT.md, B31h-2g).
--
-- ω is a truth (θ, ψ), law ω a finite law of one datum, φ an embedder with k
-- outputs.  The head is h of the AVERAGE of the outputs over the data, so the
-- same h applies at every size.
--
--   Lipschitz   (h x − h y)² ≤ Λ Σⱼ (xⱼ − yⱼ)²
--   error n     E (h (average of n data) − θ)²
--   limit       E (h (E [φ | ω]) − θ)², the error with infinitely many data
--   V           E Σⱼ var φⱼ
--   Settles     for one truth, the output of h is within Λ V(ω) / n of its limit
--   Forward     error N ≤ (1 + r) limit + (1 + 1/r) Λ V / N
--   Backward    limit ≤ (1 + r) error M + (1 + 1/r) Λ V / M
--   Reused      so a head at N as good as a normal law with mean h and the
--               best fixed width has
--               exp (2 D) ≤ i ((1 + r) limit + (1 + 1/r) Λ V / N), where i bounds
--               the information of the posterior.  With i = P + N I only limit
--               pays for a larger N
--   Transferred the same from the error at size M alone
--
-- h need not be affine, and the head at N sees one pool.  NOT claimed: a bound
-- for Λ.  A head that decodes the data from the pool has a small error at M and
-- a huge Λ, and may fail at N (build/scratch/any_head.py).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.SmoothHeadStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _^_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.SandwichStatements F L using (Posterior)
open import UAT.Pairs.PowerLaw F L using (power; sum)

private
  sq : A → A
  sq x = x * x

  variable
    w₁ w₂ : Level

module _ {Ω : Set w₁} (Π : Expectation Ω) (θ : Ω → A) {R : ℕ} (law : Ω → Law R)
  (k : ℕ) (φ : Fin k → Fin R → A) (h : (Fin k → A) → A) where

  open Expectation Π

  Lipschitz : A → Set _
  Lipschitz Λ = ∀ x y → sq (h x - h y) ≤ (Λ * total k (λ j → sq (x j - y j)))

  centre : Ω → Fin k → A
  centre ω j = Law.mean (law ω) (φ j)

  -- the average output over n data, t = 1/n
  average : ∀ n → A → Ω → Fin (R ^ n) → Fin k → A
  average n t ω z j = t * sum (law ω) (φ j) n z

  spread : Ω → A
  spread ω = total k (λ j → Law.var (law ω) (φ j))

  miss : ∀ n → A → Ω → A
  miss n t ω = Law.mean (power (law ω) n) (λ z → sq (h (average n t ω z) - θ ω))

  error : ∀ n → A → A
  error n t = mean (miss n t)

  limit V : A
  limit = mean (λ ω → sq (h (centre ω) - θ ω))
  V = mean spread

  record Regular (Λ : A) : Set (a ⊔ˡ w₁ ⊔ˡ ℓ₃) where
    field
      lipschitz : Lipschitz Λ
      0≤Λ       : 0# ≤ Λ
      ok-spread : Ok spread
      ok-limit  : Ok (λ ω → sq (h (centre ω) - θ ω))
      ok-miss   : ∀ n t → Ok (miss n t)

  Size : ℕ → A → Set _
  Size n t = (t * fromℕ n) ≈ 1#

  -- r′ = 1/r
  record Weights (r r′ : A) : Set (ℓ ⊔ˡ ℓ₃) where
    field
      0≤r     : 0# ≤ r
      0≤r′    : 0# ≤ r′
      inverse : (r * r′) ≈ 1#

  Settles Forward Backward : A → Set _
  Settles Λ = Regular Λ → ∀ n t → Size n t → ∀ ω →
    Law.mean (power (law ω) n) (λ z → sq (h (average n t ω z) - h (centre ω))) ≤ (Λ * (t * spread ω))
  Forward Λ = Regular Λ → ∀ n t → Size n t → ∀ r r′ → Weights r r′ →
    error n t ≤ (((1# + r) * limit) + ((1# + r′) * (Λ * (t * V))))
  Backward Λ = Regular Λ → ∀ n t → Size n t → ∀ r r′ → Weights r r′ →
    limit ≤ (((1# + r) * error n t) + ((1# + r′) * (Λ * (t * V))))

  module _ (exp : Op₁ A) {Δ : Set w₂} (E : Expectation Δ) (X : Posterior exp E) where

    private
      entropy J : A
      entropy = Expectation.mean E (Posterior.h X)
      J = Expectation.mean E (Posterior.info X)

    -- D is the mean KL divergence to a head whose mean log-loss is at most
    -- ½ log (2πe u)
    AtMost : A → A → Set _
    AtMost D u = exp ((D + entropy) + (D + entropy)) ≤ u

    Reused Transferred : A → Set _
    Reused Λ = Exp exp → Regular Λ → ∀ N tN → Size N tN → ∀ r r′ → Weights r r′ → ∀ i D → J ≤ i → AtMost D (error N tN) →
      exp (D + D) ≤ (i * (((1# + r) * limit) + ((1# + r′) * (Λ * (tN * V)))))
    Transferred Λ = Exp exp → Regular Λ → ∀ M tM N tN → Size M tM → Size N tN → ∀ r r′ → Weights r r′ → ∀ i D → J ≤ i → AtMost D (error N tN) →
      exp (D + D) ≤ (i * (((1# + r) * (((1# + r) * error M tM) + ((1# + r′) * (Λ * (tM * V))))) + ((1# + r′) * (Λ * (tN * V)))))
