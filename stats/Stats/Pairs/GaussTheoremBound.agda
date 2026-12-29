{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound on the exponent for Stats.Pairs.GaussTheoremExample, for any
-- signed values l = log t: with h = 1/2 and m = M,
--
--   t/4 + m l/2 ≤ K M + p/2     for t = 1 + p,
--
-- where K M = 1/2 + m M.  From 1 + s ≤ e^{s} at s = l − 2M and at s = 2M
-- (UAT.Pairs.GaussCornerArithmetic.exp-bound).  It is apart from the
-- integrals as one module for both needs more than the heap allows.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussTheoremBound (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)

open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpWeightLower using (module ExpWeightLower)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; ι; ι-*; finite; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open OmegaSemiring A using (0-least)
open SubSemiring finite using (Is-0; Is-1; Is-*)
open ExpFamAlg signedRing using (scaleA)
open ExpWeight lem₁ using (expW; expW-fin; expW-+)
open ExpWeightLower lem₁ using (1+≤expW; expW-inverse)
open SignedField lem₁ using (ι-cong)
open SignedOrderTotal lem₁ using (_≤S_)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; fromℕ-+)

open import Stats.Pairs.GaussIntegral lem₁ using (ι≤)
open import Stats.Pairs.GaussWeight lem₁ using (e)
open import UAT.Pairs.GaussCornerArithmetic F L using (exp-bound)

private
  module R = CommutativeRing signedRing

  fromS : ∀ {x y : Sg} → x ≤S y → x ≤F y
  fromS h lt = lt h

mm Λ : ℕ → Sg
mm M = scaleA M 1S
Λ M = fromℕ (M +ℕ M)

K : Sg → ℕ → Sg
K h M = h +S ((h *S mm M) *S Λ M)

private
  scale-ℕ : ∀ k → scaleA k 1S ≃ fromℕ k
  scale-ℕ zero    = ≃-refl
  scale-ℕ (suc k) = R.+-cong (R.refl {1S}) (scale-ℕ k)

abstract
  exponent-≤ : ∀ (h t l p : Sg) M → 0S ≤F h → (h +S h) ≃ 1S → 0S ≤F t → ι (expW-fin l) ≃ t → t ≃ (1S +S p) →
    (((h *S h) *S t) +S (-S (mm M *S ((-S h) *S l)))) ≤F (K h M +S (h *S p))
  exponent-≤ h t l p M 0≤h hh 0≤t el t≈ =
    exp-bound (mm M) (e (-S Λ M)) (e (Λ M)) t l (Λ M) h p
      (≤F-respʳ (R.sym (scale-ℕ M)) (0≤fromℕ M)) 0≤t nonneg 0≤h hh
      (≃-trans (R.+-cong (scale-ℕ M) (scale-ℕ M)) (≃-sym (fromℕ-+ M M)))
      (fromS (1+≤expW (Λ M))) inverse log≤ t≈
    where
    nonneg : 0S ≤F e (-S Λ M)
    nonneg = fromS (ι≤ Is-0 (expW-fin (-S Λ M)) 0-least)

    inverse : (e (Λ M) *S e (-S Λ M)) ≃ 1S
    inverse = ≃-trans (≃-sym (ι-* (expW-fin (Λ M)) (expW-fin (-S Λ M))))
      (ι-cong (Is-* (expW-fin (Λ M)) (expW-fin (-S Λ M))) Is-1 (expW-inverse (Λ M)))

    log≤ : (1S +S (l +S (-S Λ M))) ≤F (t *S e (-S Λ M))
    log≤ = ≤F-respʳ product (fromS (1+≤expW (l +S (-S Λ M))))
      where
      product : e (l +S (-S Λ M)) ≃ (t *S e (-S Λ M))
      product = ≃-trans (ι-cong (expW-fin (l +S (-S Λ M))) (Is-* (expW-fin l) (expW-fin (-S Λ M)))
          (expW-+ l (-S Λ M)))
        (≃-trans (ι-* (expW-fin l) (expW-fin (-S Λ M))) (R.*-cong el (R.refl {e (-S Λ M)})))
