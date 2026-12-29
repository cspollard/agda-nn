{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- From two posterior variances to a KL divergence: the proofs of MeanKL
-- and GapBound of UAT.Pairs.FloorStatements.
--
--   mean-kl     t − m′ = (t − m) + (m − m′), the two parts uncorrelated,
--               so the mean of (m − m′)² is u − v
--   gap-bound   e^{−2g} u = v ≥ (1 − ρ) u, and u > 0 cancels
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.FloorGap
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Field.Properties F using (*-mono-<-pos)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.FloorStatements F L
open import UAT.Pairs.Floor F L using (mean-cong; mean-+; mean-const; energy-+)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; :-_; _:=_)

mean-kl : (exp : Op₁ A) → MeanKL exp
mean-kl exp law t m m′ g v u _ varv varu uncorrelated = trans
  (mean-cong law (λ r → solve 4 (λ c v e u → (c :+ (v :+ e)) :+ (:- u) := (c :+ (:- u)) :+ (v :+ e)) refl
    (u * (g + g)) v (e r * e r) u))
  (trans (mean-+ law _ _) (trans (+-cong (mean-const law _)
      (trans (mean-+ law _ _) (+-cong (mean-const law v) refl)))
    (trans (+-cong refl (sym u≈)) (solve 2 (λ c u → (c :+ (:- u)) :+ u := c) refl (u * (g + g)) u))))
  where
  open Law law using (mean)
  d e : _
  d r = t r - m r
  e r = m r - m′ r
  u≈ : u ≈ (v + mean (λ r → e r * e r))
  u≈ = trans (sym varu) (trans
    (mean-cong law (λ r → *-cong (chain r) (chain r)))
    (trans (energy-+ law d e) (+-cong varv (trans
      (+-cong refl (trans (+-cong uncorrelated uncorrelated) (+-identityˡ 0#))) (+-identityʳ _)))))
    where
    chain : ∀ r → (t r - m′ r) ≈ (d r + e r)
    chain r = solve 3 (λ t m n → t :+ (:- n) := (t :+ (:- m)) :+ (m :+ (:- n))) refl (t r) (m r) (m′ r)

gap-bound : (exp : Op₁ A) → GapBound exp
gap-bound exp g v u ρ positive inverse 0<v gap floor below =
  floor (<-respˡ-≈ back (*-mono-<-pos 0<u below))
  where
  s : A
  s = g + g
  0<u : 0# < u
  0<u = <-respʳ-≈ gap (*-pos (positive s) 0<v)
  back : (exp (- s) * u) ≈ v
  back = trans (*-cong refl (sym gap)) (trans (sym (*-assoc _ _ _))
    (trans (*-cong (trans (*-comm _ _) (inverse s)) refl) (*-identityˡ v)))
