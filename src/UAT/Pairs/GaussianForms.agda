{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forms, for UAT.Pairs.GaussianSizes and UAT.Pairs.GaussianRuns.
--
--   form-…       bilinearity, in the vectors and in the matrix
--   inverse-≥0   the inverse of a nonnegative form is nonnegative
--   compare      if s B ≤ u A as forms then s A⁻¹ ≤ u B⁻¹, by
--                0 ≤ B (u y − s x, u y − s x) with x = A⁻¹ e, y = B⁻¹ e
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.GaussianForms
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; *-mono-<-pos)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L
  using (Vector; Matrix; Symmetric; Nonnegative; Inverse; form; apply)
open import UAT.Pairs.Floor F L using (total-cong; total-+; total-*ˡ; total-zero)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; total-swap)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- Order

cancel-≤ : ∀ {c x y} → 0# < c → (c * x) ≤ (c * y) → x ≤ y
cancel-≤ {c} {x} {y} 0<c h y<x =
  h (<-respˡ-≈ (*-comm y c) (<-respʳ-≈ (*-comm x c) (*-mono-<-pos 0<c y<x)))

------------------------------------------------------------------------
-- Forms

module _ (k : ℕ) where

  dot : Vector k → Vector k → A
  dot x y = total k (λ i → x i * y i)

  dot-comm : ∀ x y → dot x y ≈ dot y x
  dot-comm x y = total-cong k (λ i → *-comm (x i) (y i))

  form-apply : ∀ H x y → form k H x y ≈ dot x (apply k H y)
  form-apply H x y = total-cong k (λ i → trans (total-cong k (λ j → *-assoc (x i) (H i j) (y j)))
    (total-*ˡ k (x i) (λ j → H i j * y j)))

  form-cong : ∀ H {x x′ y y′} → (∀ i → x i ≈ x′ i) → (∀ i → y i ≈ y′ i) →
    form k H x y ≈ form k H x′ y′
  form-cong H h h′ = total-cong k (λ i → total-cong k (λ j → *-cong (*-cong (h i) refl) (h′ j)))

  private
    total₂-+ : ∀ {f g h : Fin k → Fin k → A} → (∀ i j → f i j ≈ (g i j + h i j)) →
      total k (λ i → total k (f i)) ≈ (total k (λ i → total k (g i)) + total k (λ i → total k (h i)))
    total₂-+ e = trans (total-cong k (λ i → trans (total-cong k (e i)) (total-+ k _ _))) (total-+ k _ _)

    total₂-* : ∀ c {f g : Fin k → Fin k → A} → (∀ i j → f i j ≈ (c * g i j)) →
      total k (λ i → total k (f i)) ≈ (c * total k (λ i → total k (g i)))
    total₂-* c e = trans (total-cong k (λ i → trans (total-cong k (e i)) (total-*ˡ k c _)))
      (total-*ˡ k c _)

  form-+ˡ : ∀ H x x′ y → form k H (λ i → x i + x′ i) y ≈ (form k H x y + form k H x′ y)
  form-+ˡ H x x′ y = total₂-+ (λ i j → step (x i) (x′ i) (H i j) (y j))
    where
    step : ∀ p q h r → (((p + q) * h) * r) ≈ (((p * h) * r) + ((q * h) * r))
    step = solve 4 (λ p q h r → ((p :+ q) :* h) :* r := ((p :* h) :* r) :+ ((q :* h) :* r)) refl

  form-+ʳ : ∀ H x y y′ → form k H x (λ i → y i + y′ i) ≈ (form k H x y + form k H x y′)
  form-+ʳ H x y y′ = total₂-+ (λ i j → distribˡ (x i * H i j) (y j) (y′ j))

  form-*ˡ : ∀ H c x y → form k H (λ i → c * x i) y ≈ (c * form k H x y)
  form-*ˡ H c x y = total₂-* c (λ i j → step c (x i) (H i j) (y j))
    where
    step : ∀ c p h r → (((c * p) * h) * r) ≈ (c * ((p * h) * r))
    step = solve 4 (λ c p h r → ((c :* p) :* h) :* r := c :* ((p :* h) :* r)) refl

  form-*ʳ : ∀ H c x y → form k H x (λ i → c * y i) ≈ (c * form k H x y)
  form-*ʳ H c x y = total₂-* c (λ i j → step c (x i * H i j) (y j))
    where
    step : ∀ c p r → (p * (c * r)) ≈ (c * (p * r))
    step = solve 3 (λ c p r → p :* (c :* r) := c :* (p :* r)) refl

  form-zeroˡ : ∀ H {x} y → (∀ i → x i ≈ 0#) → form k H x y ≈ 0#
  form-zeroˡ H y h = total-zero k (λ i → total-zero k (λ j →
    trans (*-cong (trans (*-cong (h i) refl) (zeroˡ _)) refl) (zeroˡ _)))

  form-zeroʳ : ∀ H x {y} → (∀ i → y i ≈ 0#) → form k H x y ≈ 0#
  form-zeroʳ H x h = total-zero k (λ i → total-zero k (λ j → trans (*-cong refl (h j)) (zeroʳ _)))

  form-sum : ∀ P n I x y → form k (λ i j → P i j + (n * I i j)) x y ≈
    (form k P x y + (n * form k I x y))
  form-sum P n I x y = trans (total₂-+ (λ i j → step (x i) (P i j) n (I i j) (y j)))
    (+-cong refl (total₂-* n (λ i j → refl)))
    where
    step : ∀ p q n h r → ((p * (q + (n * h))) * r) ≈ (((p * q) * r) + (n * ((p * h) * r)))
    step = solve 5 (λ p q n h r → (p :* (q :+ (n :* h))) :* r :=
      ((p :* q) :* r) :+ (n :* ((p :* h) :* r))) refl

  form-symmetric : ∀ H → Symmetric k H → ∀ x y → form k H x y ≈ form k H y x
  form-symmetric H Hs x y = trans (total-swap k k (λ i j → (x i * H i j) * y j))
    (total-cong k (λ j → total-cong k (λ i →
      trans (*-cong (*-cong refl (Hs i j)) refl) (step (x i) (H j i) (y j)))))
    where
    step : ∀ p h r → ((p * h) * r) ≈ ((r * h) * p)
    step = solve 3 (λ p h r → (p :* h) :* r := (r :* h) :* p) refl

  ----------------------------------------------------------------------
  -- Inverses

  -- x = S e: what each form of x with x, and of x with B y = e, comes to
  solves : ∀ H S → Inverse k H S → ∀ x e → form k H x (apply k S e) ≈ dot x e
  solves H S inv x e = trans (form-apply H x (apply k S e)) (total-cong k (λ i → *-cong refl (inv e i)))

  form-inverse : ∀ S e → form k S e e ≈ dot (apply k S e) e
  form-inverse S e = trans (form-apply S e e) (dot-comm e (apply k S e))

  inverse-≥0 : ∀ H S → Nonnegative k H → Inverse k H S → ∀ e → 0# ≤ form k S e e
  inverse-≥0 H S pos inv e = ≤-respʳ-≈ (trans (solves H S inv (apply k S e) e)
    (sym (form-inverse S e))) (pos (apply k S e))

  private
    collect : ∀ u s r t b → (((u * (u * r)) + (u * ((- s) * t))) +
        (((- s) * (u * t)) + ((- s) * ((- s) * b)))) ≈
      (((u * (u * r)) + (- ((u * (s * t)) + (u * (s * t))))) + (s * (s * b)))
    collect = solve 5 (λ u s r t b → (((u :* (u :* r)) :+ (u :* ((:- s) :* t))) :+
        (((:- s) :* (u :* t)) :+ ((:- s) :* ((:- s) :* b)))) :=
      (((u :* (u :* r)) :+ (:- ((u :* (s :* t)) :+ (u :* (s :* t))))) :+ (s :* (s :* b)))) refl

    finish : ∀ u s r t → (((u * (u * r)) + (- ((u * (s * t)) + (u * (s * t))))) + (s * (u * t))) ≈
      (u * ((u * r) + (- (s * t))))
    finish = solve 4 (λ u s r t → ((u :* (u :* r)) :+ (:- ((u :* (s :* t)) :+ (u :* (s :* t))))) :+ (s :* (u :* t)) :=
      u :* ((u :* r) :+ (:- (s :* t)))) refl

    back : ∀ x y → ((x + (- y)) + y) ≈ x
    back = solve 2 (λ x y → (x :+ (:- y)) :+ y := x) refl

  compare : ∀ H S B R → Symmetric k B → Nonnegative k B → Inverse k H S → Inverse k B R →
    ∀ s u → 0# ≤ s → 0# < u → (∀ x → (s * form k B x x) ≤ (u * form k H x x)) →
    ∀ e → (s * form k S e e) ≤ (u * form k R e e)
  compare H S B R Bs Bpos invH invB s u 0≤s 0<u le e =
    ≤-respˡ-≈ (+-identityˡ _) (≤-respʳ-≈ (back _ _) (+-mono-≤ (s * t) 0≤d))
    where
    x y z : Vector k
    x = apply k S e
    y = apply k R e
    z i = (u * y i) + ((- s) * x i)
    t r b : A
    t = form k S e e
    r = form k R e e
    b = form k B x x
    yy : form k B y y ≈ r
    yy = trans (solves B R invB y e) (sym (form-inverse R e))
    xy : form k B x y ≈ t
    xy = trans (solves B R invB x e) (sym (form-inverse S e))
    yx : form k B y x ≈ t
    yx = trans (form-symmetric B Bs y x) xy
    xx : form k H x x ≈ t
    xx = trans (solves H S invH x e) (sym (form-inverse S e))
    scaled : ∀ c d v w {m} → form k B v w ≈ m →
      form k B (λ i → c * v i) (λ i → d * w i) ≈ (c * (d * m))
    scaled c d v w h = trans (form-*ˡ B c v _) (*-cong refl (trans (form-*ʳ B d v w) (*-cong refl h)))
    zz : form k B z z ≈ (((u * (u * r)) + (- ((u * (s * t)) + (u * (s * t))))) + (s * (s * b)))
    zz = trans (form-+ˡ B (λ i → u * y i) (λ i → (- s) * x i) z)
      (trans (+-cong
        (trans (form-+ʳ B (λ i → u * y i) (λ i → u * y i) (λ i → (- s) * x i))
          (+-cong (scaled u u y y yy) (scaled u (- s) y x yx)))
        (trans (form-+ʳ B (λ i → (- s) * x i) (λ i → u * y i) (λ i → (- s) * x i))
          (+-cong (scaled (- s) u x y xy) (scaled (- s) (- s) x x refl))))
        (collect u s r t b))
    small : (s * (s * b)) ≤ (s * (u * t))
    small = *-monoˡ 0≤s (≤-respʳ-≈ (*-cong refl xx) (le x))
    0≤u·d : 0# ≤ (u * ((u * r) + (- (s * t))))
    0≤u·d = ≤-trans (≤-respʳ-≈ zz (Bpos z))
      (≤-respʳ-≈ (finish u s r t) (+-mono-≤ˡ _ small))
    0≤d : 0# ≤ ((u * r) + (- (s * t)))
    0≤d = cancel-≤ 0<u (≤-respˡ-≈ (sym (zeroʳ u)) 0≤u·d)
