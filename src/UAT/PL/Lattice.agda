{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Piecewise-linear interpolation on a grid over a box (UAT.md, phase 3,
-- step 2): the Freudenthal hat functions, their partition of unity and
-- the interpolation error.
--
-- Vertices are families v : ℕ → ℕ; Σᵛ d K sums over the vertices with
-- v i < K for i < d, one coordinate at a time (Σᵛ).
--
-- Cuts.  Given grid points T i k for each coordinate i, vertex v picks
-- the cell [T i (v i), T i (v i + 1)) of every coordinate, and
--
--   cut d T v a b = length of [a, b) ∩ ⋂ᵢ<d [T i (v i), T i (v i + 1))
--                 = (hi − lo) ⊔ 0,  lo = a ⊔ maxᵢ T i (v i),
--                                   hi = b ⊓ minᵢ T i (v i + 1)
--
-- Σᵛ-cut: when every coordinate's grid is monotone and covers [a, b],
-- the cuts split the length of [a, b).  By induction on d: the first
-- coordinate's cell shrinks [a, b), the induction hypothesis adds up
-- the remaining coordinates, and the first coordinate's cells add up
-- by telescoping (Series.Base.Σ-cut-length).  No sorting of
-- coordinates is needed.
--
-- Hats.  On the grid t i k = l i + k·h (h = 1/[1+ M ], s = 1 + M) take
-- T i k = t i k − x i and [a, b) = [0, h):
--
--   hat v x = s · cut d T v 0 h
--           = s · ((h ⊓ minᵢ (t i (v i + 1) − x i)) − (0 ⊔ maxᵢ (t i (v i) − x i))) ⊔ 0
--
-- which is the Freudenthal (Kuhn) hat at vertex v: with τ ranging over
-- [0, h), hat v x is s times the length of the τ for which x + τ·(1,…,1)
-- lies in the cube at v.  Hence
--
--   hat-nonneg  0 ≤ hat v x
--   pt∈         the clamped vertex pt v lies in the box (if the box has a point)
--   Σᵛ-hat      Σᵥ hat v x = 1 on the box, when the grid reaches past u
--   hat-near    0 < cut ⇒ x is within h of the vertex (in each coordinate)
--   bound       ∣ F − Σᵥ hat v x · val v ∣ ≤ ε, when ∣ F − val v ∣ ≤ ε for
--               every v whose clamped vertex t v ⊓ u is within h of x
--
-- As in UAT.PL.Interval, the vertices are clamped into the box (pt) so
-- that the target can be sampled there.  The split "hat v x = 0 or
-- hat v x > 0" is made under a double negation, inside a ≤ goal.
--
-- All of this is agda-reals' Data.Real.Abstract.Approximation.Grid,
-- which was moved there from this module; it is re-exported here
-- under the same names.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.PL.Lattice
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Real.Abstract.Approximation.Grid F L public
