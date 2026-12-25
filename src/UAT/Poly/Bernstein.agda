{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bernstein polynomials (UAT.md, phase 4, step 1), with the rate given
-- by the modulus.
--
--   b n k y        the Bernstein basis, by de Casteljau's recursion
--                    b (n+1) k = (1 − y)·b n k + y·b n (k − 1)
--                  so no binomial coefficients appear
--   S n g y        Σₖ≤ₙ g k · b n k y, and S-step, the recursion every
--                  moment follows from
--   moments        S n 1 = 1, S n k = n·y, S n k² = (n² − n)·y² + n·y,
--                  and the variance S n (k·h − y)² = h·y·(1 − y) for
--                  n·h = 1
--
-- On the box [0, 1]ᵈ, the basis is the product Bᵈ d n x v = Πᵢ b n vᵢ xᵢ,
-- summed over the vertices by UAT.PL.Lattice's Σᵛ:
--
--   ΣB             Σᵥ Bᵈ v = 1
--   ΣBD            Σᵥ Bᵈ v · Dist x (v·h) = Var x = Σᵢ h·xᵢ(1 − xᵢ) ≤ d·h
--   term-bound     ∣ f x − f y ∣ ≤ ε + 2M·W²·Dist x y, for ε from closeness
--                  at δ, W·δ = 1, and ∣ f ∣ ≤ M: a ¬¬ split on whether x
--                  and y are δ-close (then ε) or some coordinate is
--                  far (then W²·Dist ≥ 1), so no sum is split
--   bern-bound     ∣ f x − Bern f x ∣ ≤ ε + 2M·W²·d·h, the sum of term-bound
--                  against the basis
--   bounded        a uniformly continuous f on [0, 1]ᵈ is bounded (a chain
--                  from 0 to z in 1 + ω 0 steps); the bound depends on ω
--                  and f 0 only, the proof on the estimate Est d f ω
--   bernstein′     the degree m + 1 from ω (n ⊗ 1), the bound and d; the
--                  error bound given Est d f ω
--   bernstein      every uniformly continuous f on [0, 1]ᵈ is within
--                  1/[1+ n ] of Bern of degree m + 1
--
-- On a general box Πᵢ [lᵢ, uᵢ], with K = K′ + 1 ≥ uᵢ − lᵢ (spread):
--
--   stretch        y ↦ (l + K·y) ⊓ u, from [0, 1]ᵈ into the box (given l ≤ u)
--   shrink         x ↦ (x − l)/K, from the box into [0, 1]ᵈ
--   Bernᴮ          Bern of f ∘ stretch at shrink x, a polynomial in x
--   bernstein-box  every uniformly continuous f on the box is within
--                  1/[1+ n ] of Bernᴮ.  No l ≤ u is assumed: each x of the
--                  box gives it, and the degree does not depend on it
--
-- All of this is agda-reals' Data.Real.Abstract.Approximation.Bernstein,
-- which was moved there from this module; it is re-exported here
-- under the same names.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Poly.Bernstein
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Real.Abstract.Approximation.Bernstein F L public
