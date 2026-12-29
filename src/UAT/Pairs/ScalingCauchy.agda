{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Cauchy–Schwarz for a form that is not negative, with no division or
-- root, for UAT.Pairs.ScalingSpread.
--
--   twice-half      ½ x + ½ x = x
--   form-cauchy     (form H x y)² ≤ form H x x · form H y y
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.ScalingCauchy
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; suc)
open import Level using (Level)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤;
  *-mono-≤-nonneg; *-mono-<-pos; square-nonneg; <0⇒0<-; 0<+0<)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Vector; Matrix; Symmetric; Nonnegative; form; trace; _⊗_)
open import UAT.Pairs.Floor F L using (0≤+; 0≤*; total-cong; total-+; total-*ˡ; total-zero)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; ≤-addʳ; total-*ʳ; total-swap; total-*-total;
  sum₂; sum₂-cong; sum₂-+; sum₂-*ˡ; sum₂-total)
open import UAT.Pairs.ScalingStatements F L
open import UAT.Pairs.ScalingMeans F L using (module Means)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  ½ : A
  ½ = 1/[1+ 1 ]

  sq : A → A
  sq x = x * x

  variable
    w : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- A half

half+half : (½ + ½) ≈ 1#
half+half = trans (sym (+-cong (*-identityˡ ½) (trans (+-cong (*-identityˡ ½) (zeroˡ ½)) (+-identityʳ ½))))
  (trans (sym (trans (distribʳ ½ 1# (1# + 0#)) (+-cong refl (distribʳ ½ 1# 0#)))) (1/[1+]-inverse 1))

0≤½ : 0# ≤ ½
0≤½ = <⇒≤ (0<1/[1+] 1)

twice-half : ∀ x → ((½ * x) + (½ * x)) ≈ x
twice-half x = trans (sym (distribʳ x ½ ½)) (trans (*-cong half+half refl) (*-identityˡ x))

------------------------------------------------------------------------
-- Cauchy–Schwarz

module _ (n : ℕ) (H : Matrix n) where

  private
    comb : A → A → Vector n → Vector n → Vector n
    comb α β x y i = (α * x i) + (β * y i)

    form-comb : ∀ α β x y → form n H (comb α β x y) (comb α β x y) ≈
      (((α * α) * form n H x x) + (((α * β) * (form n H x y + form n H y x)) + ((β * β) * form n H y y)))
    form-comb α β x y = trans (sum₂-cong n (λ i j → term α β (x i) (y i) (H i j) (x j) (y j)))
      (trans (sum₂-+ n _ _) (+-cong (sum₂-*ˡ n _ _) (trans (sum₂-+ n _ _)
        (+-cong (trans (sum₂-*ˡ n _ _) (*-cong refl (sum₂-+ n _ _))) (sum₂-*ˡ n _ _)))))
      where
      term : ∀ α β xi yi h xj yj → ((((α * xi) + (β * yi)) * h) * ((α * xj) + (β * yj))) ≈
        (((α * α) * ((xi * h) * xj)) + (((α * β) * (((xi * h) * yj) + ((yi * h) * xj))) +
          ((β * β) * ((yi * h) * yj))))
      term = solve 7 (λ α β xi yi h xj yj → (((α :* xi) :+ (β :* yi)) :* h) :* ((α :* xj) :+ (β :* yj)) :=
        ((α :* α) :* ((xi :* h) :* xj)) :+ (((α :* β) :* (((xi :* h) :* yj) :+ ((yi :* h) :* xj))) :+
          ((β :* β) :* ((yi :* h) :* yj)))) refl

  form-sym : Symmetric n H → ∀ x y → form n H y x ≈ form n H x y
  form-sym Hs x y = trans (total-swap n n (λ i j → (y i * H i j) * x j))
    (sum₂-cong n (λ j i → trans (*-cong (*-cong refl (Hs i j)) refl) (swap (y i) (H j i) (x j))))
    where
    swap : ∀ y h x → ((y * h) * x) ≈ ((x * h) * y)
    swap = solve 3 (λ y h x → (y :* h) :* x := (x :* h) :* y) refl

  private
    discriminant : ∀ u v m → 0# ≤ u → 0# ≤ v →
      (∀ α β → 0# ≤ (((α * α) * u) + (((α * β) * (m + m)) + ((β * β) * v)))) → (m * m) ≤ (u * v)
    discriminant u v m 0≤u 0≤v q lt = v-zero (λ 0<v → no v 0<v (value₁ u v m) (q v (- m)))
      where
      D : A
      D = (u * v) - (m * m)
      D<0 : D < 0#
      D<0 = <-respʳ-≈ (-‿inverseʳ (m * m)) (+-mono-< (- (m * m)) lt)
      no : ∀ k → 0# < k → ∀ {z} → z ≈ (k * D) → 0# ≤ z → ⊥
      no k 0<k eq 0≤z = 0≤z (<-respˡ-≈ (trans (*-comm D k) (sym eq)) (<-respʳ-≈ (zeroˡ k)
        (*-mono-<-pos 0<k D<0)))
      value₁ : ∀ u v m → (((v * v) * u) + (((v * (- m)) * (m + m)) + (((- m) * (- m)) * v))) ≈
        (v * ((u * v) - (m * m)))
      value₁ = solve 3 (λ u v m → ((v :* v) :* u) :+ (((v :* (:- m)) :* (m :+ m)) :+ (((:- m) :* (:- m)) :* v))
        := v :* ((u :* v) :+ (:- (m :* m)))) refl
      v-zero : ((0# < v) → ⊥) → ⊥
      v-zero v≯0 = u-zero (λ 0<u → no u 0<u (value₃ u v m) (q (- m) u))
        where
        value₃ : ∀ u v m → ((((- m) * (- m)) * u) + ((((- m) * u) * (m + m)) + ((u * u) * v))) ≈
          (u * ((u * v) - (m * m)))
        value₃ = solve 3 (λ u v m → (((:- m) :* (:- m)) :* u) :+ ((((:- m) :* u) :* (m :+ m)) :+ ((u :* u) :* v))
          := u :* ((u :* v) :+ (:- (m :* m)))) refl
        u-zero : ((0# < u) → ⊥) → ⊥
        u-zero u≯0 = q 1# (- m) (<-respˡ-≈ (sym value) neg)
          where
          u≈0 : u ≈ 0#
          u≈0 = ≤-antisym u≯0 0≤u
          v≈0 : v ≈ 0#
          v≈0 = ≤-antisym v≯0 0≤v
          D≈ : D ≈ (- (m * m))
          D≈ = trans (+-cong (trans (*-cong u≈0 refl) (zeroˡ v)) refl) (+-identityˡ _)
          0<mm : 0# < (m * m)
          0<mm = <-respʳ-≈ (trans (-‿cong D≈) (-‿involutive (m * m))) (<0⇒0<- D<0)
            where open import Algebra.Properties.Ring (CommutativeRing.ring CR) using (-‿involutive)
          shape : ∀ u v m one → (((one * one) * u) + (((one * (- m)) * (m + m)) + (((- m) * (- m)) * v))) ≈
            (((one * one) * u) + ((- ((one * (m * m)) + (one * (m * m)))) + ((m * m) * v)))
          shape = solve 4 (λ u v m o → ((o :* o) :* u) :+ (((o :* (:- m)) :* (m :+ m)) :+ (((:- m) :* (:- m)) :* v))
            := ((o :* o) :* u) :+ ((:- ((o :* (m :* m)) :+ (o :* (m :* m)))) :+ ((m :* m) :* v))) refl
          value : (((1# * 1#) * u) + (((1# * (- m)) * (m + m)) + (((- m) * (- m)) * v))) ≈
            (- ((m * m) + (m * m)))
          value = trans (shape u v m 1#) (trans (+-cong (trans (*-cong refl u≈0) (zeroʳ _))
            (+-cong (-‿cong (+-cong (*-identityˡ _) (*-identityˡ _))) (trans (*-cong refl v≈0) (zeroʳ _))))
            (trans (+-identityˡ _) (+-identityʳ _)))
          neg : (- ((m * m) + (m * m))) < 0#
          neg = <-respˡ-≈ (+-identityˡ _) (<-respʳ-≈ (-‿inverseʳ ((m * m) + (m * m)))
            (+-mono-< (- ((m * m) + (m * m))) (0<+0< 0<mm 0<mm)))

  form-cauchy : Symmetric n H → Nonnegative n H → ∀ x y →
    (form n H x y * form n H x y) ≤ (form n H x x * form n H y y)
  form-cauchy Hs H⪰0 x y = discriminant _ _ _ (H⪰0 x) (H⪰0 y) (λ α β →
    ≤-respʳ-≈ (trans (form-comb α β x y) (+-cong refl (+-cong (*-cong refl (+-cong refl (form-sym Hs x y))) refl)))
      (H⪰0 (comb α β x y)))

