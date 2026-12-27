{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The ring identities of Stats.Pairs.Loss*, and inequalities over an
-- ordered Heyting field with an exponential.  Everything is over
-- variables, so that no signed number is ever unfolded.
--
--   square-nonneg  0 ≤ x²
--   square-diff    (a − b)² ≤ 2 a² + 2 b²
--   exp-square     t² + 4 ≤ 4 (e^{−t} + t) for t ≤ 1, given a half h
------------------------------------------------------------------------

module Stats.Pairs.LossAlg where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Algebra.Core using (Op₁; Op₂)
open import Data.Integer.Base using (+_)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField; module IsOrderedHeytingField)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; module IsNaturalExp)
import Data.Real.Abstract.Field.Properties
import Data.Real.Abstract.Exp.Properties

module Ring {c ℓ} (K : CommutativeRing c ℓ) where

  open CommutativeRing K
  open import Data.Real.Abstract.Solver.Ring K

  square-sum : ∀ a b → (a + - b) * (a + - b) + (a + b) * (a + b) ≈ (a * a + a * a) + (b * b + b * b)
  square-sum = solve 2 (λ a b → (a :+ (:- b)) :* (a :+ (:- b)) :+ (a :+ b) :* (a :+ b)
                               := (a :* a :+ a :* a) :+ (b :* b :+ b :* b)) refl

  zero-times : ∀ x → 0# * x ≈ 0#
  zero-times = solve 1 (λ x → con (+ 0) :* x := con (+ 0)) refl

  neg-square : ∀ x → (- x) * (- x) ≈ x * x
  neg-square = solve 1 (λ x → (:- x) :* (:- x) := x :* x) refl

  neg-double : ∀ h t → - (h * t) + - (h * t) ≈ - ((h + h) * t)
  neg-double = solve 2 (λ h t → (:- (h :* t)) :+ (:- (h :* t)) := :- ((h :+ h) :* t)) refl

  split-h : ∀ h t o → h * t + h * (o + - t) ≈ h * o
  split-h = solve 3 (λ h t o → h :* t :+ h :* (o :+ (:- t)) := h :* o) refl

  expand : ∀ h t o → ((o + o) + (o + o)) * ((o + - (h * t)) * (o + - (h * t)) + t)
             ≈ o * (((h + h) * (h + h)) * (t * t))
               + ((o + o) + (o + o)) * ((o * o) + (t + - ((h + h) * (o * t))))
  expand = solve 3 (λ h t o → ((o :+ o) :+ (o :+ o)) :* ((o :+ (:- (h :* t))) :* (o :+ (:- (h :* t))) :+ t)
                     := o :* (((h :+ h) :* (h :+ h)) :* (t :* t))
                        :+ ((o :+ o) :+ (o :+ o)) :* ((o :* o) :+ (t :+ (:- ((h :+ h) :* (o :* t)))))) refl

  one-shift : ∀ m o → m ≈ o + (m + - o)
  one-shift = solve 2 (λ m o → m := o :+ (m :+ (:- o))) refl

  one-factor : ∀ k o e → k * (o + e) ≈ k * e + k * o
  one-factor = solve 3 (λ k o e → k :* (o :+ e) := k :* e :+ k :* o) refl

  shift-centre : ∀ a z m → (a + - z) + - m ≈ a + - (z + m)
  shift-centre = solve 3 (λ a z m → (a :+ (:- z)) :+ (:- m) := a :+ (:- (z :+ m))) refl

  one-shift-pair : ∀ a b g → (a + - b) + (a + - b) ≈ ((a + a) + g) + - ((b + b) + g)
  one-shift-pair = solve 3 (λ a b g → (a :+ (:- b)) :+ (a :+ (:- b)) := ((a :+ a) :+ g) :+ (:- ((b :+ b) :+ g))) refl

  residual : ∀ a s e → a + - ((a + - s) + e) ≈ s + - e
  residual = solve 3 (λ a s e → a :+ (:- ((a :+ (:- s)) :+ e)) := s :+ (:- e)) refl

  minus-zero : ∀ s → s + - 0# ≈ s
  minus-zero = solve 1 (λ s → s :+ (:- con (+ 0)) := s) refl

  -- λ at θ′ is (λ at θ) − (h₁ + h₂ at θ) + (h₁ + h₂ at θ′), where h = r − z
  second : ∀ a₁ a₂ b₁ b₂ z₁ z₂ g →
    (b₁ + b₂) + g ≈ (((a₁ + a₂) + g) + - ((a₁ + - z₁) + (a₂ + - z₂))) + ((b₁ + - z₁) + (b₂ + - z₂))
  second = solve 7 (λ a₁ a₂ b₁ b₂ z₁ z₂ g →
    (b₁ :+ b₂) :+ g
    := (((a₁ :+ a₂) :+ g) :+ (:- ((a₁ :+ (:- z₁)) :+ (a₂ :+ (:- z₂))))) :+ ((b₁ :+ (:- z₁)) :+ (b₂ :+ (:- z₂)))) refl

  neg-sum : ∀ u z m → m ≈ - u → - (u + z) ≈ m + - z
  neg-sum u z m h = trans (solve 2 (λ u z → :- (u :+ z) := (:- u) :+ (:- z)) refl u z) (+-cong (sym h) refl)

  neg-shift : ∀ u z r s m → u ≈ r + - s → m ≈ - r → - (u + z) ≈ m + (s + - z)
  neg-shift u z r s m h k = trans (-‿cong (+-cong h refl))
    (trans (solve 3 (λ r s z → :- ((r :+ (:- s)) :+ z) := (:- r) :+ (s :+ (:- z))) refl r s z) (+-cong (sym k) refl))

  regroup-linear : ∀ a b t s z → ((a + b) + t) + (s + - z) ≈ ((a + - z) + (b + s)) + t
  regroup-linear = solve 5 (λ a b t s z → ((a :+ b) :+ t) :+ (s :+ (:- z)) := ((a :+ (:- z)) :+ (b :+ s)) :+ t) refl

module Semiring {c ℓ} (K : CommutativeSemiring c ℓ) where

  open CommutativeSemiring K
  open import Algebra.Solver.Ring.NaturalCoefficients.Default K

  swap-+ : ∀ x a y b → (x + a) + (y + b) ≈ (x + y) + (a + b)
  swap-+ = solve 4 (λ x a y b → (x :+ a) :+ (y :+ b) := (x :+ y) :+ (a :+ b)) refl

  prod-val : ∀ x a y b → (x + a) * (y + b) + a * b ≈ x * y + ((x + a) * b + a * (y + b))
  prod-val = solve 4 (λ x a y b → (x :+ a) :* (y :+ b) :+ a :* b := x :* y :+ ((x :+ a) :* b :+ a :* (y :+ b))) refl

  -- the two sides of the pointwise identity of pair-sq
  mixed : ∀ a₁ a₂ b₁ b₂ q →
    ((a₁ * b₁ + a₂ * b₂) + (a₁ * b₁ + a₂ * b₂)) + (q + ((a₁ * b₂ + b₁ * a₂) + (a₁ * b₂ + b₁ * a₂)))
    ≈ q + ((a₁ + a₂) * (b₁ + b₂) + (b₁ + b₂) * (a₁ + a₂))
  mixed = solve 5 (λ a₁ a₂ b₁ b₂ q →
    ((a₁ :* b₁ :+ a₂ :* b₂) :+ (a₁ :* b₁ :+ a₂ :* b₂)) :+ (q :+ ((a₁ :* b₂ :+ b₁ :* a₂) :+ (a₁ :* b₂ :+ b₁ :* a₂)))
    := q :+ ((a₁ :+ a₂) :* (b₁ :+ b₂) :+ (b₁ :+ b₂) :* (a₁ :+ a₂))) refl

  squares : ∀ a₁ a₂ b₁ b₂ →
    (a₁ + a₂) * (a₁ + a₂) + (b₁ + b₂) * (b₁ + b₂)
    ≈ ((a₁ * a₁ + b₁ * b₁) + (a₂ * a₂ + b₂ * b₂)) + ((a₁ * a₂ + b₁ * b₂) + (a₁ * a₂ + b₁ * b₂))
  squares = solve 4 (λ a₁ a₂ b₁ b₂ → (a₁ :+ a₂) :* (a₁ :+ a₂) :+ (b₁ :+ b₂) :* (b₁ :+ b₂)
    := ((a₁ :* a₁ :+ b₁ :* b₁) :+ (a₂ :* a₂ :+ b₂ :* b₂)) :+ ((a₁ :* a₂ :+ b₁ :* b₂) :+ (a₁ :* a₂ :+ b₁ :* b₂))) refl

  regroup : ∀ a₁ a₂ b₁ b₂ s₁ s₂ cr →
    (s₁ + (a₁ * b₁ + b₁ * a₁)) + (s₂ + (a₂ * b₂ + b₂ * a₂)) + cr
    ≈ ((a₁ * b₁ + a₂ * b₂) + (a₁ * b₁ + a₂ * b₂)) + ((s₁ + s₂) + cr)
  regroup = solve 7 (λ a₁ a₂ b₁ b₂ s₁ s₂ cr →
    (s₁ :+ (a₁ :* b₁ :+ b₁ :* a₁)) :+ (s₂ :+ (a₂ :* b₂ :+ b₂ :* a₂)) :+ cr
    := ((a₁ :* b₁ :+ a₂ :* b₂) :+ (a₁ :* b₁ :+ a₂ :* b₂)) :+ ((s₁ :+ s₂) :+ cr)) refl

module Square
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

  open IsOrderedHeytingField F
  open IsNaturalExp E using (exp-cong; exp-+; 1+≤exp; isExp)
  open Data.Real.Abstract.Field.Properties F
    using (*-mono-≤-nonneg; +-mono-≤ˡ; +-mono-≤; +-mono-≤-≤; -‿anti-≤; -‿involutive)
  open Data.Real.Abstract.Exp.Properties isExp using (exp-pos)

  private
    CR : CommutativeRing a ℓ
    CR = record { isCommutativeRing = isCommutativeRing }
    module R = Ring CR

  -- the order is total enough for this: 0 ≤ x or x ≤ 0
  square-nonneg : ∀ x → 0# ≤ x → 0# ≤ (x * x)
  square-nonneg x h = ≤-respˡ-≈ (R.zero-times x) (*-mono-≤-nonneg h h)

  square-nonpos : ∀ x → x ≤ 0# → 0# ≤ (x * x)
  square-nonpos x h = ≤-respʳ-≈ (R.neg-square x) (square-nonneg (- x) flip)
    where
    flip : 0# ≤ (- x)
    flip = ≤-respˡ-≈ (-‿inverseʳ x) (≤-respʳ-≈ (+-identityˡ (- x)) (+-mono-≤ (- x) h))

  square-diff : ∀ x y → 0# ≤ ((x + y) * (x + y)) →
    ((x + (- y)) * (x + (- y))) ≤ (((x * x) + (x * x)) + ((y * y) + (y * y)))
  square-diff x y s = ≤-respˡ-≈ (+-identityʳ _)
    (≤-respʳ-≈ (R.square-sum x y) (+-mono-≤ˡ ((x + (- y)) * (x + (- y))) s))

  halve-≤ : ∀ x y → (x + x) ≤ (y + y) → x ≤ y
  halve-≤ x y h y<x = h (<-trans (+-mono-< y y<x) (<-respˡ-≈ (+-comm y x) (+-mono-< x y<x)))

  -- |a − b| ≤ 1 if |2 a + g| ≤ 1 and |2 b + g| ≤ 1
  close : ∀ a b g → ((a + a) + g) ≤ 1# → (- 1#) ≤ ((b + b) + g) → (a + (- b)) ≤ 1#
  close a b g up low = halve-≤ (a + (- b)) 1#
    (≤-respˡ-≈ (sym (R.one-shift-pair a b g))
      (≤-respʳ-≈ (+-cong (refl {1#}) (-‿involutive 1#)) (+-mono-≤-≤ up (-‿anti-≤ low))))

  module Half (h : A) (h+h : (h + h) ≈ 1#) (0≤h : 0# ≤ h) (h≤1 : h ≤ 1#) where

    four : A
    four = (1# + 1#) + (1# + 1#)

    module _ (t : A) (high : t ≤ 1#) where

      private
        u v w : A
        u = - (h * t)
        v = 1# + u
        w = h * t

        u+u : (u + u) ≈ (- t)
        u+u = trans (R.neg-double h t) (-‿cong (trans (*-cong h+h (refl {t})) (*-identityˡ t)))

        w≤1 : w ≤ 1#
        w≤1 = ≤-trans upper h≤1
          where
          d : A
          d = 1# + (- t)
          0≤d : 0# ≤ d
          0≤d = ≤-respˡ-≈ (-‿inverseʳ t) (+-mono-≤ (- t) high)
          0≤hd : 0# ≤ (h * d)
          0≤hd = ≤-respˡ-≈ (R.zero-times d) (*-mono-≤-nonneg 0≤d 0≤h)
          upper : w ≤ h
          upper = ≤-respˡ-≈ (+-identityʳ w) (≤-respʳ-≈ (trans (R.split-h h t 1#) (*-identityʳ h)) (+-mono-≤ˡ w 0≤hd))

        0≤v : 0# ≤ v
        0≤v = ≤-respˡ-≈ (-‿inverseʳ w) (+-mono-≤ (- w) w≤1)

        bound : (v * v) ≤ exp (- t)
        bound = ≤-respʳ-≈ (trans (sym (exp-+ u u)) (exp-cong u+u)) (≤-trans (*-mono-≤-nonneg 0≤v (1+≤exp u)) mono)
          where
          mono : (exp u * v) ≤ (exp u * exp u)
          mono = ≤-respˡ-≈ (*-comm v (exp u)) (*-mono-≤-nonneg (<⇒≤ (exp-pos u)) (1+≤exp u))

        0≤four : 0# ≤ four
        0≤four = ≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤-≤ two two)
          where
          two : 0# ≤ (1# + 1#)
          two = ≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤-≤ (<⇒≤ 0<1) (<⇒≤ 0<1))

        times-four : (four * ((v * v) + t)) ≤ (four * (exp (- t) + t))
        times-four = ≤-respˡ-≈ (*-comm ((v * v) + t) four) (≤-respʳ-≈ (*-comm (exp (- t) + t) four)
          (*-mono-≤-nonneg 0≤four (+-mono-≤ t bound)))

        -- 4 (v² + t) = t² + 4
        identity : (four * ((v * v) + t)) ≈ ((t * t) + four)
        identity = trans (R.expand h t 1#) (+-cong lead rest)
          where
          one² : (1# * 1#) ≈ 1#
          one² = *-identityˡ 1#

          lead : (1# * (((h + h) * (h + h)) * (t * t))) ≈ (t * t)
          lead = trans (*-identityˡ _) (trans (*-cong (trans (*-cong h+h h+h) one²) (refl {t * t})) (*-identityˡ (t * t)))

          rest : (four * ((1# * 1#) + (t + (- ((h + h) * (1# * t)))))) ≈ four
          rest = trans (*-cong (refl {four}) (trans
              (+-cong one² (+-cong (refl {t}) (-‿cong (trans (*-cong h+h (*-identityˡ t)) (*-identityˡ t)))))
              (trans (+-cong (refl {1#}) (-‿inverseʳ t)) (+-identityʳ 1#))))
            (*-identityʳ four)

      exp-square : ((t * t) + four) ≤ (four * (exp (- t) + t))
      exp-square = ≤-respˡ-≈ identity times-four
