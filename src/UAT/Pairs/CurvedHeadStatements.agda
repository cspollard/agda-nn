{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- From size M to size N with one pool and a head of bounded curvature: the
-- statements (UAT.md, B31h-2g′).  A sharper form of SmoothHeadStatements,
-- whose setting and names it uses.
--
--   Curved      at each truth ω, h is within K Σⱼ (xⱼ − cⱼ)² of its tangent at the
--               centre c = E [φ | ω], with slopes slope ω
--   settled     E [h (average of n data) | ω]
--   bias n      E (settled − θ)², the part of the error at n that an average over
--               data does not remove
--   W           E (Σⱼ var φⱼ)²
--   Shift       |settled − h c| ≤ K V(ω) / n: the noise is averaged out, and only
--               the curvature moves the mean
--   Split       bias n ≤ error n ≤ bias n + Λ V / n
--   ToLimit     limit ≤ (1 + r) bias M + (1 + 1/r) K² W / M²
--   FromLimit   error N ≤ (1 + r) limit + (1 + 1/r) K² W / N² + Λ V / N
--   Sharp       so exp (2 D) ≤ i u, with i a bound for the information and
--               u = (1 + r) ((1 + p) bias M + (1 + 1/p) K² W / M²)
--                   + (1 + 1/r) K² W / N² + Λ V / N, for any r, p > 0.  The best
--               weights give (√(bias M) + K √W / M + K √W / N)² + Λ V / N
--
-- Against Transferred of SmoothHeadStatements: the noise at M, Λ V / M, is gone,
-- and what is left of size M is of order 1/M²; the noise at N has the factor 1.
-- NOT claimed: a bound for K or Λ.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.CurvedHeadStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.SandwichStatements F L using (Posterior)
open import UAT.Pairs.PowerLaw F L using (power)
open import UAT.Pairs.SmoothHeadStatements F L
  using (centre; average; spread; error; limit; V; Regular; Size; Weights; AtMost)

private
  sq : A → A
  sq x = x * x

  variable
    w₁ w₂ : Level

module _ {Ω : Set w₁} (Π : Expectation Ω) (θ : Ω → A) {R : ℕ} (law : Ω → Law R)
  (k : ℕ) (φ : Fin k → Fin R → A) (h : (Fin k → A) → A) where

  open Expectation Π

  private
    c : Ω → Fin k → A
    c = centre Π θ law k φ h

    lim v : A
    lim = limit Π θ law k φ h
    v = V Π θ law k φ h

    err : ℕ → A → A
    err = error Π θ law k φ h

  settled : ∀ n → A → Ω → A
  settled n t ω = Law.mean (power (law ω) n) (λ z → h (average Π θ law k φ h n t ω z))

  bias : ∀ n → A → A
  bias n t = mean (λ ω → sq (settled n t ω - θ ω))

  W : A
  W = mean (λ ω → sq (spread Π θ law k φ h ω))

  record Curved (K : A) : Set (a ⊔ˡ w₁ ⊔ˡ ℓ₃) where
    field
      slope   : Ω → Fin k → A
      tangent : ∀ ω x → ∣ (h x - h (c ω)) - total k (λ j → slope ω j * (x j - c ω j)) ∣ ≤
        (K * total k (λ j → sq (x j - c ω j)))
      0≤K     : 0# ≤ K
      ok-W    : Ok (λ ω → sq (spread Π θ law k φ h ω))
      ok-bias : ∀ n t → Ok (λ ω → sq (settled n t ω - θ ω))

  Shift : A → Set _
  Shift K = Curved K → ∀ n t → Size Π θ law k φ h n t → ∀ ω →
    ∣ settled n t ω - h (c ω) ∣ ≤ (K * (t * spread Π θ law k φ h ω))

  -- the price of the curvature at size 1/t
  bend : A → A → A
  bend K t = sq (K * t) * W

  Split ToLimit FromLimit : A → A → Set _
  Split Λ K = Regular Π θ law k φ h Λ → Curved K → ∀ n t → Size Π θ law k φ h n t →
    (bias n t ≤ err n t) × (err n t ≤ (bias n t + (Λ * (t * v))))
  ToLimit Λ K = Regular Π θ law k φ h Λ → Curved K → ∀ n t → Size Π θ law k φ h n t →
    ∀ r r′ → Weights Π θ law k φ h r r′ →
    lim ≤ (((1# + r) * bias n t) + ((1# + r′) * bend K t))
  FromLimit Λ K = Regular Π θ law k φ h Λ → Curved K → ∀ n t → Size Π θ law k φ h n t →
    ∀ r r′ → Weights Π θ law k φ h r r′ →
    err n t ≤ ((((1# + r) * lim) + ((1# + r′) * bend K t)) + (Λ * (t * v)))

  module _ (exp : Op₁ A) {Δ : Set w₂} (E : Expectation Δ) (X : Posterior exp E) where

    Sharp : A → A → Set _
    Sharp Λ K = Exp exp → Regular Π θ law k φ h Λ → Curved K →
      ∀ M tM N tN → Size Π θ law k φ h M tM → Size Π θ law k φ h N tN →
      ∀ r r′ → Weights Π θ law k φ h r r′ → ∀ p p′ → Weights Π θ law k φ h p p′ →
      ∀ i D → Expectation.mean E (Posterior.info X) ≤ i → AtMost Π θ law k φ h exp E X D (err N tN) →
      exp (D + D) ≤ (i * ((((1# + r) * (((1# + p) * bias M tM) + ((1# + p′) * bend K tM))) + ((1# + r′) * bend K tN)) +
        (Λ * (tN * v))))
