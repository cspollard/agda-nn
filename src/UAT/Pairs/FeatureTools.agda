{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The general tools of UAT.Pairs.FeatureExampleStatements, for any laws:
--
--   jensen  E exp f ≥ exp (E f), from the tangent line at E f
--   change  exp l at least the density of U by V: V loses at most E l more
--   tails   mean 0 and ∣Z∣ ≤ c: tails of variance 4 c²
--
-- For tails let y = d Z and w = d² c².  Always y ≤ y² + ¼ ≤ w + ¼.  If
-- w ≤ ¼ then y ≤ ½ and exp y ≤ 1 + y + 2 y², whose mean is at most 1 + 2 w;
-- if ¼ ≤ w then y ≤ 2 w at every point.  ≤ is a negation, so the two cases
-- need no decision.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.FeatureTools
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; *-mono-≤-nonneg; *-mono-<-pos; square-nonneg)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.Floor F L using (0≤+)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.Sandwich F L using (module Exponential)
open import UAT.Pairs.FeatureStatements F L using (sq; ½; Within)
open import UAT.Pairs.FeatureExampleStatements F L using (Change; Jensen; Tails)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; con; _:+_; _:*_; :-_; _:=_)

private
  0≤½ : 0# ≤ ½
  0≤½ = <⇒≤ (0<1/[1+] 1)

  halves : (½ + ½) ≈ 1#
  halves = trans (solve 1 (λ h → h :+ h := (con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* h) refl ½) (1/[1+]-inverse 1)

  -- y − x ≥ 0 gives x ≤ y
  from-gap : ∀ {x y g} → 0# ≤ g → (x + g) ≈ y → x ≤ y
  from-gap {x} 0≤g e = ≤-respˡ-≈ (+-identityʳ x) (≤-respʳ-≈ e (+-mono-≤-≤ ≤-refl 0≤g))

  0≤* : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x * y)
  0≤* {x} {y} 0≤x 0≤y = ≤-respˡ-≈ (zeroˡ y) (*-mono-≤-nonneg 0≤y 0≤x)

  diff : ∀ {x y} → x ≤ y → 0# ≤ (y + (- x))
  diff {x} le = ≤-respˡ-≈ (-‿inverseʳ x) (+-mono-≤-≤ le ≤-refl)

------------------------------------------------------------------------
-- Jensen and the change of law

module _ (exp : Op₁ A) {Ω : Set} where

  jensen : Jensen exp {Ω}
  jensen ex P ok f okf _ = ≤-respˡ-≈ (exp-cong (sym flat)) (≤-respˡ-≈ value (mean-mono (ok _) (ok _) below))
    where
    open Exp ex
    open Exponential ex
    open Expectation P
    m : A
    m = mean f
    flat : (m - 0#) ≈ m
    flat = trans (+-cong refl (trans (sym (+-identityˡ _)) (-‿inverseʳ 0#))) (+-identityʳ m)
    below : ∀ z → (exp m * (f z + (1# - m))) ≤ exp (f z)
    below z = ≤-respˡ-≈ (*-cong refl (solve 3 (λ o m y → o :+ (y :+ (:- m)) := y :+ (o :+ (:- m))) refl 1# m (f z))) (tangent m (f z))
    value : mean (λ z → exp m * (f z + (1# - m))) ≈ exp m
    value = trans (mean-* (exp m) (ok _)) (trans (*-cong refl (trans (mean-+ okf (ok-const _))
      (trans (+-cong refl (mean-const _)) (solve 2 (λ o m → m :+ (o :+ (:- m)) := o) refl 1# m)))) (*-identityʳ _))

  change : Change exp {Ω}
  change ex P U V l okp oku density k within f _ okv =
    ≤-trans (≤-respˡ-≈ (exp-cong shifted) (within g (okp g) (oku _))) (density f)
    where
    open Exp ex
    open Expectation P
    g : Ω → A
    g z = f z - l z
    split : mean f ≈ (mean g + mean l)
    split = trans (≤-antisym
        (mean-mono (okp _) (okp _) (λ z → ≤-reflexive (sym (back z))))
        (mean-mono (okp _) (okp _) (λ z → ≤-reflexive (back z))))
      (mean-+ (okp g) (okp l))
      where
      back : ∀ z → (g z + l z) ≈ f z
      back z = solve 2 (λ x y → (x :+ (:- y)) :+ y := x) refl (f z) (l z)
    shifted : (mean g - k) ≈ (mean f - (k + mean l))
    shifted = sym (trans (+-cong split refl) (trans (+-cong refl (sym (-‿+-comm k (mean l))))
      (solve 3 (λ g x y → (g :+ x) :+ (y :+ (:- x)) := g :+ y) refl (mean g) (mean l) (- k))))
      where
      -‿+-comm : ∀ x y → ((- x) + (- y)) ≈ (- (x + y))
      -‿+-comm x y = solve 2 (λ x y → (:- x) :+ (:- y) := :- (x :+ y)) refl x y

  ----------------------------------------------------------------------
  -- Tails

  tails : Tails exp {Ω}
  tails ex V ok Z c 0≤c below above′ centred d =
    ≤-respˡ-≈ (sym value) (≤-respʳ-≈ (trans (*-comm _ _) (inverse c₂)) (*-monoˡ (0≤exp (- c₂)) bound))
    where
    open Exp ex
    open Exponential ex
    open Expectation V
    w q c₂ : A
    w = sq (d * c)
    q = ½ * ½
    c₂ = (½ * (fromℕ 4 * sq c)) * sq d

    c₂≈ : c₂ ≈ (w + w)
    c₂≈ = trans (solve 3 (λ h c d → let o = con (+ 1); z = con (+ 0); two = o :+ (o :+ z); w = (d :* c) :* (d :* c) in
        (h :* ((o :+ (o :+ (o :+ (o :+ z)))) :* (c :* c))) :* (d :* d) := (two :* h) :* (w :+ w)) refl ½ c d)
      (trans (*-cong (1/[1+]-inverse 1) refl) (*-identityˡ _))

    y² : ∀ z → sq (d * Z z) ≤ w
    y² z = from-gap (0≤* (square-nonneg d) (0≤* (diff (below z)) (diff (above′ z))))
      (solve 3 (λ d c x → (d :* x) :* (d :* x) :+ (d :* d) :* ((c :+ (:- x)) :* (x :+ (:- (:- c)))) := (d :* c) :* (d :* c)) refl d c (Z z))

    y≤ : ∀ z → (d * Z z) ≤ (w + q)
    y≤ z = ≤-trans (from-gap (square-nonneg ((d * Z z) - ½)) square) (+-mono-≤-≤ (y² z) ≤-refl)
      where
      y : A
      y = d * Z z
      square : (y + sq (y - ½)) ≈ (sq y + q)
      square = trans (solve 2 (λ y h → y :+ (y :+ (:- h)) :* (y :+ (:- h)) := (y :* y :+ h :* h) :+ (y :+ (:- (y :* (h :+ h))))) refl y ½)
        (trans (+-cong refl (trans (+-cong refl (-‿cong (trans (*-cong refl halves) (*-identityʳ y)))) (-‿inverseʳ y))) (+-identityʳ _))

    bound : mean (λ z → exp (d * Z z)) ≤ exp c₂
    -- exceeds : exp c₂ < the mean; then not q < w, so w ≤ q, which is impossible
    bound exceeds = small (λ q<w → large (<⇒≤ q<w) exceeds) exceeds
      where
      large : q ≤ w → mean (λ z → exp (d * Z z)) ≤ exp c₂
      large le = ≤-respʳ-≈ (mean-const (exp c₂)) (mean-mono (ok _) (ok _) (λ z →
        exp-mono (≤-respʳ-≈ (sym c₂≈) (≤-trans (y≤ z) (+-mono-≤-≤ ≤-refl le)))))
        where
        exp-mono : ∀ {x y} → x ≤ y → exp x ≤ exp y
        exp-mono {x} {y} x≤y = ≤-trans (≤-respˡ-≈ (*-identityʳ _) (*-monoˡ (0≤exp x)
          (≤-trans (from-gap (diff x≤y) refl) (above (y - x))))) (≤-reflexive (shift x y))
      small : w ≤ q → mean (λ z → exp (d * Z z)) ≤ exp c₂
      small le = ≤-trans (mean-mono (ok _) (ok _) point)
        (≤-respˡ-≈ (sym value′) (≤-respʳ-≈ (exp-cong (sym c₂≈)) (above (w + w))))
        where
        point : ∀ z → exp (d * Z z) ≤ ((d * Z z) + (1# + (w + w)))
        point z = ≤-trans quadratic (from-gap (+-0≤ (diff (y² z))) sum)
          where
          y P m : A
          y = d * Z z
          P = (1# + y) + (sq y + sq y)
          m = 1# + (- y)
          +-0≤ : ∀ {x} → 0# ≤ x → 0# ≤ (x + x)
          +-0≤ p = 0≤+ p p
          sum : (P + ((w + (- sq y)) + (w + (- sq y)))) ≈ (y + (1# + (w + w)))
          sum = solve 3 (λ o y w → ((o :+ y) :+ (y :* y :+ y :* y)) :+ ((w :+ (:- (y :* y))) :+ (w :+ (:- (y :* y))))
                  := y :+ (o :+ (w :+ w))) refl 1# y w
          y≤½ : y ≤ ½
          y≤½ = ≤-trans (y≤ z) (≤-respʳ-≈ (trans (sym (distribˡ ½ ½ ½)) (trans (*-cong refl halves) (*-identityʳ ½)))
                  (+-mono-≤-≤ le ≤-refl))
          0<m : 0# < m
          0<m = <-≤-trans (0<1/[1+] 1) (from-gap (diff y≤½)
            (trans (solve 2 (λ h y → h :+ (h :+ (:- y)) := (h :+ h) :+ (:- y)) refl ½ y) (+-cong halves refl)))
          -- (1 + y + 2y²)(1 − y) = 1 + y² (1 − 2y)
          product : (1# + (sq y * ((½ - y) + (½ - y)))) ≈ (P * m)
          product = trans (+-cong refl (*-cong refl (trans (solve 2 (λ h y → (h :+ (:- y)) :+ (h :+ (:- y)) := (h :+ h) :+ (:- (y :+ y))) refl ½ y)
              (+-cong halves refl))))
            (sym expand)
            where
            expand : (P * m) ≈ (1# + (sq y * (1# + (- (y + y)))))
            expand = solve 1 (λ y → let o = con (+ 1) in
              ((o :+ y) :+ (y :* y :+ y :* y)) :* (o :+ (:- y)) := o :+ (y :* y) :* (o :+ (:- (y :+ y)))) refl y
          quadratic : exp y ≤ P
          quadratic P<e = one (*-mono-<-pos 0<m P<e)
            where
            one : (exp y * m) ≤ (P * m)
            one = ≤-trans (≤-respʳ-≈ (inverse y) (*-monoˡ (0≤exp y) (above (- y))))
              (from-gap (0≤* (square-nonneg y) (+-0≤ (diff y≤½))) product)
        value′ : mean (λ z → (d * Z z) + (1# + (w + w))) ≈ (1# + (w + w))
        value′ = trans (mean-+ (ok _) (ok-const _)) (trans (+-cong
          (trans (mean-* d (ok _)) (trans (*-cong refl centred) (zeroʳ d))) (mean-const _)) (+-identityˡ _))

    value : mean (λ z → exp ((d * Z z) - c₂)) ≈ (exp (- c₂) * mean (λ z → exp (d * Z z)))
    value = trans (≤-antisym
        (mean-mono (ok _) (ok _) (λ z → ≤-reflexive (point z)))
        (mean-mono (ok _) (ok _) (λ z → ≤-reflexive (sym (point z)))))
      (mean-* (exp (- c₂)) (ok _))
      where
      point : ∀ z → exp ((d * Z z) - c₂) ≈ (exp (- c₂) * exp (d * Z z))
      point z = trans (exp-+ _ _) (*-comm _ _)
