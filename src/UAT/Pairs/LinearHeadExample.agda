{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- UAT.Pairs.LinearHead applies to a model whose hidden nuisance leaks into the
-- output, so that nothing there is vacuous.
--
-- The truths are four points, θ and ψ two independent signs; the output of one
-- datum has mean m = θ + ψ and variance 1.  So σ² = 1, b = 1 (all of it from
-- ψ) and w = 1.  At n = 1 the best scale is s = i₃ = ⅓, and
--
--   precise     the least mean square error is 2 i₃: 1/u = 1 + 1/(1 + 1)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.LinearHeadExample
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; proj₁)
open import Level using (lift)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Complete F using (1/[1+]-inverse)
open import Data.Real.Abstract.Field.Properties F using (0<+0≤)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (finite-law)
open import UAT.Pairs.SizeTransferExample F L using (example-law; sign₁; sign₂; i₃)
open import UAT.Pairs.LinearHeadStatements F L
open import UAT.Pairs.LinearHead F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; con; _:+_; _:*_; :-_; _:=_)

private
  Π : Expectation (Fin 4)
  Π = proj₁ (finite-law 4 example-law)

  open Expectation Π using (mean)

  -- a function with the values p, q, r, s, and a value v of the weighted sum
  four-values : ∀ (f : Fin 4 → A) {v} → (f zero + (f (suc zero) + (f (suc (suc zero)) + f (suc (suc (suc zero)))))) ≈
    ((v + v) + (v + v)) → mean f ≈ v
  four-values f {v} e = trans (solve 5 (λ w p q r s → w :* p :+ (w :* q :+ (w :* r :+ (w :* s :+ con (+ 0)))) := w :* (p :+ (q :+ (r :+ s))))
      refl w₀ (f zero) (f (suc zero)) (f (suc (suc zero))) (f (suc (suc (suc zero)))))
    (trans (*-cong refl e) (trans (solve 2 (λ w v → w :* ((v :+ v) :+ (v :+ v)) := (w :+ (w :+ (w :+ (w :+ con (+ 0))))) :* v) refl w₀ v)
      (trans (*-cong (Law.one example-law) refl) (*-identityˡ v))))
    where
    w₀ : A
    w₀ = Law.weight example-law zero

leaky : Statistic Π
leaky = record
  { θ = sign₁
  ; m = λ ω → sign₁ ω + sign₂ ω
  ; noise = λ _ → 1#
  ; ok-θθ = lift _
  ; ok-mθ = lift _
  ; ok-mm = lift _
  ; ok-noise = lift _
  ; 0≤noise = λ _ → <⇒≤ 0<1
  ; scaled = trans (four-values (λ ω → (sign₁ ω + sign₂ ω) * sign₁ ω)
      (solve 0 (((o :+ o) :* o) :+ (((o :+ n) :* o) :+ (((n :+ o) :* n) :+ ((n :+ n) :* n))) := (o :+ o) :+ (o :+ o)) refl)) (sym σ≈1)
  }
  where
  o = con (+ 1)
  n = :- con (+ 1)
  σ≈1 : mean (λ ω → sign₁ ω * sign₁ ω) ≈ 1#
  σ≈1 = four-values (λ ω → sign₁ ω * sign₁ ω) (solve 0 ((o :* o) :+ ((o :* o) :+ ((n :* n) :+ (n :* n))) := (o :+ o) :+ (o :+ o)) refl)

open Statistic leaky

variance : σ² ≈ 1#
variance = four-values (λ ω → sign₁ ω * sign₁ ω) (solve 0 ((o :* o) :+ ((o :* o) :+ ((n :* n) :+ (n :* n))) := (o :+ o) :+ (o :+ o)) refl)
  where
  o = con (+ 1)
  n = :- con (+ 1)

-- what the output sees of ψ
leak : b ≈ 1#
leak = four-values (λ ω → ((sign₁ ω + sign₂ ω) - sign₁ ω) * ((sign₁ ω + sign₂ ω) - sign₁ ω))
  (solve 0 (sq′ ((o :+ o) :+ n) :+ (sq′ ((o :+ n) :+ n) :+ (sq′ ((n :+ o) :+ (:- n)) :+ sq′ ((n :+ n) :+ (:- n)))) := (o :+ o) :+ (o :+ o)) refl)
  where
  o = con (+ 1)
  n = :- con (+ 1)
  sq′ = λ x → x :* x

spread : w ≈ 1#
spread = four-values (λ _ → 1#) (solve 1 (λ o → o :+ (o :+ (o :+ o)) := (o :+ o) :+ (o :+ o)) refl 1#)

private
  total₃ : (σ² + T 1#) ≈ ((1# + 1#) + 1#)
  total₃ = trans (+-cong variance (+-cong leak (trans (*-identityˡ w) spread))) (sym (+-assoc 1# 1# 1#))

  third : (i₃ * (σ² + T 1#)) ≈ 1#
  third = trans (*-cong refl (trans total₃ (trans (+-assoc 1# 1# 1#) (+-cong refl (+-cong refl (sym (+-identityʳ 1#)))))))
    (trans (*-comm _ _) (1/[1+]-inverse 2))

precise : (risk 1# i₃ ≈ (i₃ + i₃)) × (∀ s → (i₃ + i₃) ≤ risk 1# s)
precise = precision Π leaky 1# i₃ (i₃ + i₃)
  (<-respʳ-≈ (sym total₃) (0<+0≤ (0<+0≤ 0<1 (<⇒≤ 0<1)) (<⇒≤ 0<1)))
  (trans third (sym variance))
  (trans (distribʳ _ i₃ i₃) (trans (+-cong third third)
    (sym (trans (*-cong variance (+-cong leak (trans (*-identityˡ w) spread))) (*-identityˡ _)))))
