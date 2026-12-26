{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The arithmetic of Stats.Pairs.GaussNuisance, at the signed values.  It
-- is about the quadratic
--
--   quad n a q θ = nθ² − 2aθ + q
--
-- which for n data with sum a and sum of squares q is Σ (xᵢ − θ)².
--
--   quad-zero, quad-step   so it is, one datum at a time
--   exponent      the exponent of the likelihood is −(quad · τ) − n b
--   affine-signs  if a < a′, the difference of two quadratics with the same
--                 n takes both signs
--   shift         if a = a′, it is the constant q − q′
--   grows         if n > 0, quad goes above any of its values
--   clash         x₀ > y₀ > 0 and y₁ > x₁ > 0 exclude x₀ x₁ = y₀ y₁
--   rearrange, rearrange-gap   (g − g′)(h − h′) ≥ 0, and ≥ a product of
--                 gaps
--   anti, anti<   e^{−t d} falls in t, through the exponent
--   and a few ring identities for the exponents
--
-- Route: all over an abstract ordered field (the ring solver at signed
-- values is too slow, as in Stats.Pairs.Parabola), then at qbs's signed
-- values, where ≤ of the field is ¬ <, which is stable.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussArithmetic (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Core using (Op₁; Op₂)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

private
  module Arithmetic
    {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
    {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
    (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
    (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

    open IsOrderedHeytingField F
    open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y)
    open import Data.Real.Abstract.Field.Properties F

    private
      CR : CommutativeRing a ℓ
      CR = record { isCommutativeRing = isCommutativeRing }

    open import Data.Real.Abstract.Solver.Ring CR

    quad : A → A → A → A → A
    quad n a q θ = (((n * θ) * θ) + (- ((a + a) * θ))) + q

    quad-zero : ∀ θ → quad 0# 0# 0# θ ≈ 0#
    quad-zero θ = solve 1 (λ t → ((con (+ 0) :* t) :* t :+ (:- ((con (+ 0) :+ con (+ 0)) :* t))) :+ con (+ 0)
                                 := con (+ 0)) refl θ

    private
      step≈ : ∀ n a q x θ → (((x + (- θ)) * (x + (- θ))) + quad n a q θ) ≈ quad (1# + n) (x + a) ((x * x) + q) θ
      step≈ = solve 5 (λ n a q x t →
        (x :+ (:- t)) :* (x :+ (:- t)) :+ (((n :* t) :* t :+ (:- ((a :+ a) :* t))) :+ q)
        := (((con (+ 1) :+ n) :* t) :* t :+ (:- (((x :+ a) :+ (x :+ a)) :* t))) :+ (x :* x :+ q)) refl

    quad-step : ∀ n a q x θ → 0# ≤ quad n a q θ → 0# ≤ quad (1# + n) (x + a) ((x * x) + q) θ
    quad-step n a q x θ h = ≤-respʳ-≈ (step≈ n a q x θ) (0≤+0≤ (square-nonneg (x + (- θ))) h)

    exponent : ∀ n a q θ τ b →
      (((a * ((θ * τ) + (θ * τ))) + ((q * (- τ)) + 0#)) + (- (n * (((θ * θ) * τ) + b))))
      ≈ ((- (quad n a q θ * τ)) + (- (n * b)))
    exponent = solve 6 (λ n a q t u b →
      (a :* (t :* u :+ t :* u) :+ (q :* (:- u) :+ con (+ 0))) :+ (:- (n :* ((t :* t) :* u :+ b)))
      := (:- ((((n :* t) :* t :+ (:- ((a :+ a) :* t))) :+ q) :* u)) :+ (:- (n :* b))) refl

    -- the difference of two quadratics is c θ − e
    private
      diff : ∀ n a q a′ q′ θ →
        (quad n a q θ + (- quad n a′ q′ θ)) ≈ ((((a′ - a) + (a′ - a)) * θ) - (q′ - q))
      diff = solve 6 (λ n a q a′ q′ t →
        (((n :* t) :* t :+ (:- ((a :+ a) :* t))) :+ q) :+ (:- (((n :* t) :* t :+ (:- ((a′ :+ a′) :* t))) :+ q′))
        := (((a′ :- a) :+ (a′ :- a)) :* t) :- (q′ :- q)) refl

      from-diff< : ∀ {x y} → (x + (- y)) < 0# → x < y
      from-diff< {x} {y} h = <-respˡ-≈ (x-y+y≈x x y) (<-respʳ-≈ (+-identityˡ y) (+-mono-< y h))

      from-diff> : ∀ {x y} → 0# < (x + (- y)) → y < x
      from-diff> {x} {y} h = <-respˡ-≈ (+-identityˡ y) (<-respʳ-≈ (x-y+y≈x x y) (+-mono-< y h))

    affine-signs : ∀ n a q a′ q′ → a < a′ →
      Σ[ r ∈ A ] (∀ θ → θ < r → quad n a q θ < quad n a′ q′ θ) × (∀ θ → r < θ → quad n a′ q′ θ < quad n a q θ)
    affine-signs n a q a′ q′ a<a′ = r , below , above
      where
      c e r : A
      c = (a′ - a) + (a′ - a)
      e = q′ - q
      0<c : 0# < c
      0<c = 0<+0< (Equivalence.to x<y⇔0<y-x a<a′) (Equivalence.to x<y⇔0<y-x a<a′)
      c#0 : c # 0#
      c#0 = 0<⇒#0 0<c
      r = e * (c ⁻¹[ c#0 ])
      rc : (r * c) ≈ e
      rc = trans (*-assoc e _ c) (trans (*-cong refl (⁻¹-inverseˡ c#0)) (*-identityʳ e))

      below : ∀ θ → θ < r → quad n a q θ < quad n a′ q′ θ
      below θ θ<r = from-diff< (<-respˡ-≈ (sym (diff n a q a′ q′ θ)) h)
        where
        cθ<e : (c * θ) < e
        cθ<e = <-respˡ-≈ (*-comm θ c) (<-respʳ-≈ rc (*-mono-<-pos 0<c θ<r))
        h : ((c * θ) - e) < 0#
        h = <-respʳ-≈ (-‿inverseʳ e) (+-mono-< (- e) cθ<e)

      above : ∀ θ → r < θ → quad n a′ q′ θ < quad n a q θ
      above θ r<θ = from-diff> (<-respʳ-≈ (sym (diff n a q a′ q′ θ)) h)
        where
        e<cθ : e < (c * θ)
        e<cθ = <-respˡ-≈ rc (<-respʳ-≈ (*-comm θ c) (*-mono-<-pos 0<c r<θ))
        h : 0# < ((c * θ) - e)
        h = <-respˡ-≈ (-‿inverseʳ e) (+-mono-< (- e) e<cθ)

    shift : ∀ n a q a′ q′ θ → a ≈ a′ → quad n a q θ ≈ (quad n a′ q′ θ + (q - q′))
    shift n a q a′ q′ θ e = trans
      (solve 4 (λ n a q t → ((n :* t) :* t :+ (:- ((a :+ a) :* t))) :+ q
                            := ((n :* t) :* t :+ (:- ((a :+ a) :* t))) :+ q) refl n a q θ)
      (trans (+-cong (+-cong refl (-‿cong (*-cong (+-cong e e) refl))) refl)
        (solve 5 (λ n a q q′ t → ((n :* t) :* t :+ (:- ((a :+ a) :* t))) :+ q
                                 := (((n :* t) :* t :+ (:- ((a :+ a) :* t))) :+ q′) :+ (q :- q′)) refl n a′ q q′ θ))

    one-pos : ∀ {m} → 0# ≤ m → 0# < (1# + m)
    one-pos h = 0<+0≤ 0<1 h

    one-nonneg : ∀ {m} → 0# ≤ m → 0# ≤ (1# + m)
    one-nonneg h = 0≤+0≤ (<⇒≤ 0<1) h

    grows : ∀ n a q → 0# < n → ∀ θ₀ → Σ[ r ∈ A ] (∀ θ → r < θ → quad n a q θ₀ < quad n a q θ)
    grows n a q 0<n θ₀ = r , up
      where
      n#0 : n # 0#
      n#0 = 0<⇒#0 0<n
      s r : A
      s = (a + a) * (n ⁻¹[ n#0 ])
      r = θ₀ ⊔ (s - θ₀)
      sn : (s * n) ≈ (a + a)
      sn = trans (*-assoc _ _ n) (trans (*-cong refl (⁻¹-inverseˡ n#0)) (*-identityʳ _))

      up : ∀ θ → r < θ → quad n a q θ₀ < quad n a q θ
      up θ r<θ = from-diff> (<-respʳ-≈ (sym factor) (*-pos 0<d 0<e))
        where
        d e : A
        d = θ - θ₀
        e = (n * (θ + θ₀)) - (a + a)
        factor : (quad n a q θ + (- quad n a q θ₀)) ≈ (d * e)
        factor = solve 5 (λ n a q t t₀ →
          (((n :* t) :* t :+ (:- ((a :+ a) :* t))) :+ q) :+ (:- (((n :* t₀) :* t₀ :+ (:- ((a :+ a) :* t₀))) :+ q))
          := (t :- t₀) :* ((n :* (t :+ t₀)) :- (a :+ a))) refl n a q θ θ₀
        0<d : 0# < d
        0<d = Equivalence.to x<y⇔0<y-x (≤-<-trans (x≤x⊔y θ₀ (s - θ₀)) r<θ)
        s<θ+θ₀ : s < (θ + θ₀)
        s<θ+θ₀ = <-respˡ-≈ (x-y+y≈x s θ₀) (+-mono-< θ₀ (≤-<-trans (y≤x⊔y θ₀ (s - θ₀)) r<θ))
        aa<n : (a + a) < (n * (θ + θ₀))
        aa<n = <-respˡ-≈ sn (<-respʳ-≈ (*-comm _ n) (*-mono-<-pos 0<n s<θ+θ₀))
        0<e : 0# < e
        0<e = Equivalence.to x<y⇔0<y-x aa<n

    clash : ∀ {x₀ y₀ x₁ y₁} → y₀ < x₀ → x₁ < y₁ → 0# < y₀ → 0# < x₁ → (x₀ * y₁) ≈ (y₀ * x₁) → ⊥
    clash {x₀} {y₀} {x₁} {y₁} h₀ h₁ 0<y₀ 0<x₁ e = irrefl (sym e) (<-trans first second)
      where
      first : (y₀ * x₁) < (x₀ * x₁)
      first = *-mono-<-pos 0<x₁ h₀
      second : (x₀ * x₁) < (x₀ * y₁)
      second = <-respˡ-≈ (*-comm x₁ x₀) (<-respʳ-≈ (*-comm y₁ x₀) (*-mono-<-pos (<-trans 0<y₀ h₀) h₁))

    private
      expand : ∀ g g′ h h′ → (((g * h′) + (g′ * h)) + ((g - g′) * (h - h′))) ≈ ((g * h) + (g′ * h′))
      expand = solve 4 (λ g g′ h h′ → (g :* h′ :+ g′ :* h) :+ (g :- g′) :* (h :- h′) := g :* h :+ g′ :* h′) refl

      diff≥0 : ∀ {x y} → x ≤ y → 0# ≤ (y - x)
      diff≥0 {x} {y} h = ≤-respˡ-≈ (-‿inverseʳ x) (+-mono-≤ (- x) h)

    rearrange : ∀ g g′ h h′ → g′ ≤ g → h′ ≤ h → ((g * h′) + (g′ * h)) ≤ ((g * h) + (g′ * h′))
    rearrange g g′ h h′ hg hh = ≤-respʳ-≈ (expand g g′ h h′) (x≤x+y
      (≤-respˡ-≈ (zeroˡ _) (*-mono-≤-nonneg (diff≥0 hh) (diff≥0 hg))))

    gap : A → A → A → A → A
    gap gs gt hs ht = (gs - gt) * (hs - ht)

    gap-pos : ∀ gs gt hs ht → gt < gs → ht < hs → 0# < gap gs gt hs ht
    gap-pos gs gt hs ht h k = *-pos (Equivalence.to x<y⇔0<y-x h) (Equivalence.to x<y⇔0<y-x k)

    rearrange-gap : ∀ g g′ h h′ gs gt hs ht → gs ≤ g → g′ ≤ gt → hs ≤ h → h′ ≤ ht → gt ≤ gs → ht ≤ hs →
      (((g * h′) + (g′ * h)) + gap gs gt hs ht) ≤ ((g * h) + (g′ * h′))
    rearrange-gap g g′ h h′ gs gt hs ht a b c d e f = ≤-respʳ-≈ (expand g g′ h h′) (+-mono-≤ˡ _ prod)
      where
      wider : ∀ {x x′ y y′} → y ≤ x → x′ ≤ y′ → (y - y′) ≤ (x - x′)
      wider {x} {x′} {y} {y′} p q = +-mono-≤-≤ p (-‿anti-≤ q)
      prod : gap gs gt hs ht ≤ ((g - g′) * (h - h′))
      prod = ≤-trans (*-mono-≤-nonneg (diff≥0 f) (wider a b))
        (≤-respˡ-≈ (*-comm _ _) (≤-respʳ-≈ (*-comm _ _)
          (*-mono-≤-nonneg (≤-trans (diff≥0 e) (wider a b)) (wider c d))))

    anti : ∀ {t₁ t₂ d} → t₁ ≤ t₂ → 0# ≤ d → (- (t₂ * d)) ≤ (- (t₁ * d))
    anti h k = -‿anti-≤ (*-mono-≤-nonneg k h)

    anti< : ∀ {t₁ t₂ d} → t₁ < t₂ → 0# < d → (- (t₂ * d)) < (- (t₁ * d))
    anti< h k = -‿anti-< (*-mono-<-pos k h)

    nonpos : ∀ {s t} → 0# ≤ s → 0# ≤ t → (- (s * t)) ≤ 0#
    nonpos {s} {t} h k = ≤-respʳ-≈ (solve 0 (:- con (+ 0) := con (+ 0)) refl)
      (-‿anti-≤ (≤-respˡ-≈ (zeroˡ t) (*-mono-≤-nonneg k h)))

    positive-diff : ∀ {x y} → x < y → 0# < (y + (- x))
    positive-diff h = Equivalence.to x<y⇔0<y-x h

    add-diff : ∀ x y → (x + (y + (- x))) ≈ y
    add-diff = solve 2 (λ x y → x :+ (y :+ (:- x)) := y) refl

    neg-split : ∀ x y t → (- ((x + y) * t)) ≈ ((- (x * t)) + (- (y * t)))
    neg-split = solve 3 (λ x y t → :- ((x :+ y) :* t) := (:- (x :* t)) :+ (:- (y :* t))) refl

    neg-more : ∀ n b → (- ((1# + n) * b)) ≈ ((- b) + (- (n * b)))
    neg-more n b = solve 2 (λ n b → :- ((con (+ 1) :+ n) :* b) := (:- b) :+ (:- (n :* b))) refl n b

    neg-none : ∀ b → (- (0# * b)) ≈ 0#
    neg-none b = solve 1 (λ b → :- (con (+ 0) :* b) := con (+ 0)) refl b

------------------------------------------------------------------------
-- At the signed values

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S)
open SignedOrderTotal lem₁ using (_<S_; _≤S_; ≤S-stable; ≤S⇒≯S)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

private
  module Ar = Arithmetic F L

  to≤ : ∀ {x y} → (y <S x → ⊥) → x ≤S y
  to≤ h = ≤S-stable h

  from≤ : ∀ {x y} → x ≤S y → y <S x → ⊥
  from≤ h = ≤S⇒≯S h

quad : Sg → Sg → Sg → Sg → Sg
quad n a q θ = (((n *S θ) *S θ) +S (-S ((a +S a) *S θ))) +S q

quad-zero : ∀ θ → quad 0S 0S 0S θ ≃ 0S
quad-zero θ = Ar.quad-zero θ

quad-step : ∀ n a q x θ → 0S ≤S quad n a q θ → 0S ≤S quad (1S +S n) (x +S a) ((x *S x) +S q) θ
quad-step n a q x θ h = to≤ (Ar.quad-step n a q x θ (from≤ h))

exponent : ∀ n a q θ τ b →
  (((a *S ((θ *S τ) +S (θ *S τ))) +S ((q *S (-S τ)) +S 0S)) +S (-S (n *S (((θ *S θ) *S τ) +S b))))
  ≃ ((-S (quad n a q θ *S τ)) +S (-S (n *S b)))
exponent n a q θ τ b = Ar.exponent n a q θ τ b

affine-signs : ∀ n a q a′ q′ → a <S a′ →
  Σ[ r ∈ Sg ] (∀ θ → θ <S r → quad n a q θ <S quad n a′ q′ θ) × (∀ θ → r <S θ → quad n a′ q′ θ <S quad n a q θ)
affine-signs n a q a′ q′ h = Ar.affine-signs n a q a′ q′ h

shift : ∀ n a q a′ q′ θ → a ≃ a′ → quad n a q θ ≃ (quad n a′ q′ θ +S (q +S -S q′))
shift n a q a′ q′ θ h = Ar.shift n a q a′ q′ θ h

one-pos : ∀ {m} → 0S ≤S m → 0S <S (1S +S m)
one-pos h = Ar.one-pos (from≤ h)

one-nonneg : ∀ {m} → 0S ≤S m → 0S ≤S (1S +S m)
one-nonneg h = to≤ (Ar.one-nonneg (from≤ h))

grows : ∀ n a q → 0S <S n → ∀ θ₀ → Σ[ r ∈ Sg ] (∀ θ → r <S θ → quad n a q θ₀ <S quad n a q θ)
grows n a q h θ₀ = Ar.grows n a q h θ₀

clash : ∀ {x₀ y₀ x₁ y₁} → y₀ <S x₀ → x₁ <S y₁ → 0S <S y₀ → 0S <S x₁ → (x₀ *S y₁) ≃ (y₀ *S x₁) → ⊥
clash {x₀} {y₀} {x₁} {y₁} = Ar.clash {x₀} {y₀} {x₁} {y₁}

rearrange : ∀ g g′ h h′ → g′ ≤S g → h′ ≤S h → ((g *S h′) +S (g′ *S h)) ≤S ((g *S h) +S (g′ *S h′))
rearrange g g′ h h′ p q = to≤ (Ar.rearrange g g′ h h′ (from≤ p) (from≤ q))

gap : Sg → Sg → Sg → Sg → Sg
gap gs gt hs ht = (gs +S -S gt) *S (hs +S -S ht)

gap-pos : ∀ gs gt hs ht → gt <S gs → ht <S hs → 0S <S gap gs gt hs ht
gap-pos gs gt hs ht p q = Ar.gap-pos gs gt hs ht p q

rearrange-gap : ∀ g g′ h h′ gs gt hs ht → gs ≤S g → g′ ≤S gt → hs ≤S h → h′ ≤S ht → gt ≤S gs → ht ≤S hs →
  (((g *S h′) +S (g′ *S h)) +S gap gs gt hs ht) ≤S ((g *S h) +S (g′ *S h′))
rearrange-gap g g′ h h′ gs gt hs ht a b c d e f =
  to≤ (Ar.rearrange-gap g g′ h h′ gs gt hs ht (from≤ a) (from≤ b) (from≤ c) (from≤ d) (from≤ e) (from≤ f))

anti : ∀ {t₁ t₂ d} → t₁ ≤S t₂ → 0S ≤S d → (-S (t₂ *S d)) ≤S (-S (t₁ *S d))
anti {t₁} {t₂} {d} h k = to≤ (Ar.anti {t₁} {t₂} {d} (from≤ h) (from≤ k))

anti< : ∀ {t₁ t₂ d} → t₁ <S t₂ → 0S <S d → (-S (t₂ *S d)) <S (-S (t₁ *S d))
anti< {t₁} {t₂} {d} = Ar.anti< {t₁} {t₂} {d}

nonpos : ∀ {s t} → 0S ≤S s → 0S ≤S t → (-S (s *S t)) ≤S 0S
nonpos {s} {t} h k = to≤ (Ar.nonpos {s} {t} (from≤ h) (from≤ k))

positive-diff : ∀ {x y} → x <S y → 0S <S (y +S -S x)
positive-diff {x} {y} = Ar.positive-diff {x} {y}

add-diff : ∀ x y → (x +S (y +S -S x)) ≃ y
add-diff x y = Ar.add-diff x y

neg-split : ∀ x y t → (-S ((x +S y) *S t)) ≃ ((-S (x *S t)) +S (-S (y *S t)))
neg-split x y t = Ar.neg-split x y t

neg-more : ∀ n b → (-S ((1S +S n) *S b)) ≃ ((-S b) +S (-S (n *S b)))
neg-more n b = Ar.neg-more n b

neg-none : ∀ b → (-S (0S *S b)) ≃ 0S
neg-none b = Ar.neg-none b
