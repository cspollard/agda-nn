{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The logistic function has a derivative on every interval, and it
-- vanishes nowhere: for UAT.Pairs, where the slopes of the activation have to
-- be apart from 0.
--
--   logistic′ x          exp (− x) · logistic x · logistic x
--   logistic-derivative  Differentiable logistic logistic′, by the quotient rule
--   logistic′-#0         logistic′ x # 0 for every x (it is positive)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module UAT.Act.LogisticSmooth
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (N : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)

open IsOrderedHeytingField F
open IsNaturalExp N
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative; mk∈; module _∈[_,_])
open import Data.Real.Abstract.Derivative.BoundFree F L using (derivative-/′; derivative-∘′)
open import Data.Real.Abstract.Derivative.Exp F L using (exp-derivative)
open import Data.Real.Abstract.Derivative.Rules F L
  using (derivative-const; derivative-id; derivative-neg; derivative-+)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos)
open import Data.Real.Abstract.Field.Abs F L using (x≤∣x∣)
open import Data.Real.Abstract.Field.Modulus F using (1/[1+]≤1)
open import Data.Real.Abstract.Field.Properties F using (0<⇒#0; 0<*0<; x≤x+y; -‿anti-≤; -‿anti-<)

open import UAT.Act.Continuity F L using (Differentiable)
open import UAT.Act.Logistic F L N using (logistic; logistic-D; 0<logistic)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

logistic′ : Op₁ A
logistic′ x = exp (- x) * (logistic x * logistic x)

logistic′-#0 : ∀ x → logistic′ x # 0#
logistic′-#0 x = 0<⇒#0 (0<*0< (exp-pos (- x)) (0<*0< (0<logistic x) (0<logistic x)))

logistic-derivative : IsArchimedean → Differentiable logistic logistic′
logistic-derivative arch {l} {u} l<u = derivative-/′ arch l<u 0 above
  (λ x _ → trans (*-comm (logistic x) _) (logistic-D x)) (λ x _ → spec x)
  (derivative-const 1#) (derivative-+ (derivative-const 1#) flipped)
  where
  above : ∀ x → _ → 1/[1+ 0 ] ≤ _
  above x _ = ≤-trans (1/[1+]≤1 0) (≤-trans (x≤x+y (<⇒≤ (exp-pos (- x)))) (x≤∣x∣ (1# + exp (- x))))

  flipped : IsDerivative l u (λ x → exp (- x)) (λ x → exp (- x) * (- 1#))
  flipped = derivative-∘′ arch l<u (-‿anti-< l<u) (λ x x∈ → mk∈ (-‿anti-≤ (_∈[_,_].hi x∈)) (-‿anti-≤ (_∈[_,_].lo x∈)))
    (derivative-neg derivative-id) (exp-derivative N arch (- u) (- l))

  -- logistic′ · D² = exp (− x), as D · logistic = 1.
  spec : ∀ x → (logistic′ x * ((1# + exp (- x)) * (1# + exp (- x))))
             ≈ ((0# * (1# + exp (- x))) - (1# * (0# + (exp (- x) * (- 1#)))))
  spec x =
    trans (solve 3 (λ e s d → (e :* (s :* s)) :* (d :* d) := e :* ((d :* s) :* (d :* s))) refl
                   (exp (- x)) (logistic x) (1# + exp (- x)))
    (trans (*-cong refl (*-cong (logistic-D x) (logistic-D x)))
           (solve 2 (λ e d → e :* (con (+ 1) :* con (+ 1))
                             := con (+ 0) :* d :- con (+ 1) :* (con (+ 0) :+ e :* (:- con (+ 1)))) refl
                  (exp (- x)) (1# + exp (- x))))
