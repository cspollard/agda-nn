{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Arithmetic for the bound at size N of a nearly exponential family with
-- a hidden nuisance (stats/Stats/Pairs/Nearly*; UAT.md, B25a), over an
-- abstract ordered field, so that nothing is computed at the signed
-- values of qbs.
--
--   tupleEps-nonneg   the error of the statistic is nonnegative for a
--                     nonnegative width
--   choose            for any γ with 0 < γ ≤ 1 there are ε > 0 and e > 0
--                     that meet all the numerical conditions of the
--                     example at pairs (M = 2), where D = Mε:
--                       e = 1/2 and ε = γ / 64
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module UAT.Pairs.NearlyArithmetic
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ; +-mono-<ˡ; *-mono-≤-nonneg; *-mono-<-pos)
open import Data.Real.Abstract.Field.Abs F L using (0≤*0≤)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+])
open import Data.Real.Abstract.Inverse.Approx F L using (half; 0≤half; half+half; half-split)
import Data.Real.Abstract.Solver.Ring
open import UAT.Pairs.SmallStatements F L E using (sixtyfour)
open import UAT.Pairs.TuplesStable F L using (tupleEps)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_; con)

abstract
  tupleEps-nonneg : ∀ d′ m′ J w → 0# ≤ w → 0# ≤ tupleEps d′ m′ J w
  tupleEps-nonneg d′ m′ J w 0≤w = 0≤*0≤ (0≤*0≤ (0≤fromℕ ((2 *ℕ d′ +ℕ 1) +ℕ J *ℕ (4 *ℕ d′ +ℕ 3))) 0≤w) (<⇒≤ (0<1/[1+] m′))

private
  2# : A
  2# = 1# + 1#

  two* : ∀ x → (2# * x) ≈ (x + x)
  two* x = trans (distribʳ x 1# 1#) (+-cong (*-identityˡ x) (*-identityˡ x))

module _ (γ : A) (0<γ : 0# < γ) (γ≤1 : γ ≤ 1#) where

  -- γ / 2ⁿ
  private
    p : ℕ → A
    p zero    = γ
    p (suc n) = half * p n

    abstract
      0<half : 0# < half
      0<half = 0<1/[1+] 1

      0<p : ∀ n → 0# < p n
      0<p zero    = 0<γ
      0<p (suc n) = *-pos 0<half (0<p n)

      double : ∀ n → (p (suc n) + p (suc n)) ≈ p n
      double n = half-split (p n)

      down : ∀ n → p (suc n) ≤ p n
      down n = ≤-respˡ-≈ (+-identityʳ _)
        (≤-respʳ-≈ (double n) (+-mono-≤ˡ (p (suc n)) (<⇒≤ (0<p (suc n)))))

      p≤γ : ∀ n → p n ≤ γ
      p≤γ zero    = ≤-refl
      p≤γ (suc n) = ≤-trans (down n) (p≤γ n)

      half≤1 : half ≤ 1#
      half≤1 = ≤-respˡ-≈ (+-identityʳ _) (≤-respʳ-≈ half+half (+-mono-≤ˡ half 0≤half))

      half-times : ∀ x → x ≤ 1# → (half * x) ≤ half
      half-times x x≤1 = ≤-respˡ-≈ (*-comm x half) (≤-respʳ-≈ (*-identityˡ half) (*-mono-≤-nonneg 0≤half x≤1))

  abstract
    choose : Σ[ ε ∈ A ] Σ[ e ∈ A ] let D = ε + (ε + 0#) in
      ((0# < ε) × (0# < e) × ((D + D) ≤ 1#) ×
       ((((D + D) + (D + D)) + ((D + D) + (D + D))) ≤ e) × ((e + (D + D)) ≤ 1#) ×
       ((sixtyfour * (D * D)) < (γ * ((e * e) * 1#))))
    choose = p 6 , half , 0<p 6 , 0<half ,
      ≤-respˡ-≈ (sym DD) (≤-trans (p≤γ 4) γ≤1) ,
      ≤-respˡ-≈ (sym eight) (half-times (p 1) (≤-trans (p≤γ 1) γ≤1)) ,
      ≤-respʳ-≈ half+half (≤-respˡ-≈ (+-congˡ (sym DD))
        (+-mono-≤ˡ half (half-times (p 3) (≤-trans (p≤γ 3) γ≤1)))) ,
      <-respˡ-≈ (sym left) (<-respʳ-≈ (sym right) square<)
      where
      D : A
      D = p 6 + (p 6 + 0#)

      D≈ : D ≈ p 5
      D≈ = trans (+-congˡ (+-identityʳ _)) (double 5)

      DD : (D + D) ≈ p 4
      DD = trans (+-cong D≈ D≈) (double 4)

      eight : (((D + D) + (D + D)) + ((D + D) + (D + D))) ≈ p 2
      eight = trans (+-cong (trans (+-cong DD DD) (double 3)) (trans (+-cong DD DD) (double 3))) (double 2)

      twice : ∀ n → (2# * p (suc n)) ≈ p n
      twice n = trans (two* (p (suc n))) (double n)

      -- 64 D² = (8 D)²
      left : (sixtyfour * (D * D)) ≈ (p 2 * p 2)
      left = trans (solve 1 (λ x →
          let t = con 1ℤ :+ con 1ℤ
          in ((t :+ t) :* ((t :+ t) :* (t :+ t))) :* (x :* x) := (t :* (t :* (t :* x))) :* (t :* (t :* (t :* x))))
          refl D)
        (*-cong eightD eightD)
        where
        open import Data.Integer.Base using (1ℤ)
        eightD : (2# * (2# * (2# * D))) ≈ p 2
        eightD = trans (*-congˡ (*-congˡ (trans (*-congˡ D≈) (twice 4))))
          (trans (*-congˡ (twice 3)) (twice 2))

      right : (γ * ((half * half) * 1#)) ≈ p 2
      right = solve 2 (λ g h → g :* ((h :* h) :* con 1ℤ) := h :* (h :* g)) refl γ half
        where open import Data.Integer.Base using (1ℤ)

      half<1 : half < 1#
      half<1 = <-respˡ-≈ (+-identityʳ _) (<-respʳ-≈ half+half (+-mono-<ˡ half (0<1/[1+] 1)))

      z<1 : p 2 < 1#
      z<1 = ≤-<-trans (half-times (p 1) (≤-trans (p≤γ 1) γ≤1)) half<1

      square< : (p 2 * p 2) < p 2
      square< = <-respʳ-≈ (*-identityˡ _) (*-mono-<-pos (0<p 2) z<1)
