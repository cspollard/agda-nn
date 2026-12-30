{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- UAT.Pairs.Sandwich applies, so that nothing there is vacuous.
--
--   normal, equality  posteriors whose entropy is the same for all data, as in a
--                     linear-Gaussian model with normal priors: both inputs are
--                     equalities, the excess is 0, and the two bounds meet, so
--                     the loss is g
--   score-example     on four points, a = s + t and b = t for two independent
--                     signs s and t: s is what is left of the score a in θ when
--                     that in ψ is projected out, and 1 = E s² ≤ E (a − b)²
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.SandwichExample
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Level using (Level; lift)
open import Data.Unit.Base using (tt)

open IsOrderedHeytingField F hiding (zero)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.FloorStatements F L using (Gap)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (finite-law)
open import UAT.Pairs.SizeTransferExample F L using (example-law; sign₁; sign₂)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.SandwichStatements F L
open import UAT.Pairs.Sandwich F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  variable
    w : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; con; _:+_; _:*_; :-_; _:=_)

module _ (exp : Op₁ A) (X : Exp exp) {Ω : Set w} (E : Expectation Ω) where

  open Expectation E
  open Exp X

  normal : A → Posterior exp E
  normal x = record
    { h = λ _ → x
    ; spread = λ _ → exp (x + x)
    ; info = λ _ → exp (- (x + x))
    ; ok-h = ok-const _
    ; ok-spread = ok-const _
    ; ok-info = ok-const _
    ; widest = λ _ → ≤-refl
    ; sharpest = λ _ → ≤-refl
    }

  no-excess : ∀ x → Excess exp E 0# (normal x)
  no-excess x = trans (exp-cong (trans (+-identityˡ 0#) (sym (-‿inverseˡ (x + x)))))
    (trans (exp-+ _ _) (sym (*-cong (mean-const _) (mean-const _))))

  gap : ∀ x z → Gap exp (z - x) (mean (λ _ → exp (x + x))) (mean (λ _ → exp (z + z)))
  gap x z = trans (*-cong refl (mean-const _)) (trans (sym (exp-+ _ _))
    (trans (exp-cong (solve 2 (λ x z → ((z :+ (:- x)) :+ (z :+ (:- x))) :+ (x :+ x) := z :+ z) refl x z))
      (sym (mean-const _))))

  -- the two bounds meet
  equality : ∀ x z → loss exp E (normal x) (normal z) ≈ (z - x)
  equality x z = ≤-antisym (≤-respʳ-≈ (+-identityʳ _) (proj₂ both))
    (≤-respˡ-≈ (trans (+-cong refl (trans (sym (+-identityˡ _)) (-‿inverseʳ 0#))) (+-identityʳ _)) (proj₁ both))
    where
    both = between exp E X (normal x) (normal z) (z - x) 0# 0# (gap x z) (no-excess x) (no-excess z)

private
  E₄ : Expectation (Fin 4)
  E₄ = proj₁ (finite-law 4 example-law)

  score : Fin 4 → A
  score r = sign₁ r + sign₂ r

score-example : let open Expectation E₄; r = λ ω → score ω - ((1# * sign₂ ω) + 0#) in
  mean (λ ω → sign₁ ω * sign₁ ω) ≤ mean (λ ω → r ω * r ω)
score-example = efficient E₄ 1 sign₁ score (λ _ → sign₂) (λ _ → 1#) (lift tt) (lift tt) (λ _ → lift tt) (lift tt)
  (solve 1 (λ w → (w :* (o :* (o :+ o))) :+ ((w :* (o :* (o :+ n))) :+ ((w :* (n :* (n :+ o))) :+ ((w :* (n :* (n :+ n))) :+ con (+ 0))))
     := (w :* (o :* o)) :+ ((w :* (o :* o)) :+ ((w :* (n :* n)) :+ ((w :* (n :* n)) :+ con (+ 0))))) refl _)
  (λ _ → solve 1 (λ w → (w :* (o :* o)) :+ ((w :* (o :* n)) :+ ((w :* (n :* o)) :+ ((w :* (n :* n)) :+ con (+ 0)))) := con (+ 0)) refl _)
  where
  o = con (+ 1)
  n = :- con (+ 1)
