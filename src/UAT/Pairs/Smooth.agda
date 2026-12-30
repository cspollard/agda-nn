{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- From size m to size N for any model: the proofs of
-- UAT.Pairs.SmoothStatements.
--
--   bernoulli    exp (r x) lies above its tangent at x, and 1 above the
--                tangent of exp at x, taken at 0
--   linear-free  CarriesFree, read with 1 + x for exp, gives
--                exp 2g ≤ 1 + (N/m) (exp 2κ − 1) with exp itself; then
--                Bernoulli, and exp reflects the order
--   linear-loss  the same from Carries
--   any-model    the bound at each truth, averaged
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Smooth
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; *-mono-≤-nonneg;
  *-mono-<-pos; 0<+0≤; 0<⇒#0; 0<⇒0<⁻¹; _⁻¹[_]; ⁻¹-inverse)
open import Function.Bundles using (module Equivalence)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.FloorStatements F L
open import UAT.Pairs.Floor F L
open import UAT.Pairs.SizeTransferStatements F L
open import UAT.Pairs.SizeTransferForms F L
open import UAT.Pairs.SizeTransfer F L
open import UAT.Pairs.SizeTransferLoss F L
open import UAT.Pairs.SmoothStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

private
  0≤1 : 0# ≤ 1#
  0≤1 = <⇒≤ 0<1

  *-cancel : ∀ {x y c} → 0# < c → (x * c) ≤ (y * c) → x ≤ y
  *-cancel 0<c h y<x = h (*-mono-<-pos 0<c y<x)

  -- g + g ≤ h + h gives g ≤ h
  halve : ∀ {g h} → (g + g) ≤ (h + h) → g ≤ h
  halve {g} {h} le h<g = le (<-trans (+-mono-< h h<g) (<-respˡ-≈ (+-comm h g) (<-respʳ-≈ refl (+-mono-< g h<g))))

  -- the facts about exp
  module Exponential {exp : Op₁ A} (E : Exp exp) where

    open Exp E

    exp0 : exp 0# ≈ 1#
    exp0 = trans (sym (*-identityʳ e)) (trans (*-cong refl (sym (⁻¹-inverse e#0)))
      (trans (sym (*-assoc e e i)) (trans (*-cong (sym idem) refl) (⁻¹-inverse e#0))))
      where
      e : A
      e = exp 0#
      0<e : 0# < e
      0<e = <-≤-trans 0<1 (≤-respˡ-≈ (+-identityʳ 1#) (above 0#))
      e#0 = 0<⇒#0 0<e
      i = e ⁻¹[ e#0 ]
      idem : e ≈ (e * e)
      idem = trans (exp-cong (sym (+-identityˡ 0#))) (exp-+ 0# 0#)

    1≤exp : ∀ {x} → 0# ≤ x → 1# ≤ exp x
    1≤exp {x} 0≤x = ≤-trans (≤-respˡ-≈ (+-identityʳ 1#) (+-mono-≤ˡ 1# 0≤x)) (above x)

    0≤exp : ∀ {x} → 0# ≤ x → 0# ≤ exp x
    0≤exp 0≤x = ≤-trans 0≤1 (1≤exp 0≤x)

    -- exp lies above its tangent at a point x ≥ 0
    tangent : ∀ {x y d} → 0# ≤ x → (x + d) ≈ y → (exp x * (1# + d)) ≤ exp y
    tangent {x} {y} {d} 0≤x e = ≤-respʳ-≈ (trans (sym (exp-+ x d)) (exp-cong e))
      (*-monoˡ (0≤exp 0≤x) (above d))

    -- and reflects the order on the values ≥ 0
    reflects : ∀ {x y} → 0# ≤ y → exp x ≤ exp y → x ≤ y
    reflects {x} {y} 0≤y le y<x = le (<-≤-trans lt (tangent 0≤y (solve 2 (λ y x → y :+ (x :+ (:- y)) := x) refl y x)))
      where
      d : A
      d = x - y
      0<d : 0# < d
      0<d = Equivalence.to y<x⇔0<x-y y<x
      0<p : 0# < (exp y * d)
      0<p = *-pos (<-≤-trans 0<1 (1≤exp 0≤y)) 0<d
      lt : exp y < (exp y * (1# + d))
      lt = <-respʳ-≈ (sym (trans (distribˡ (exp y) 1# d) (+-cong (*-identityʳ _) refl)))
        (<-respˡ-≈ (+-identityˡ _) (<-respʳ-≈ (+-comm _ _) (+-mono-< (exp y) 0<p)))

bernoulli : ∀ exp → Bernoulli exp
bernoulli exp E r x 1≤r 0≤x = ≤-respˡ-≈ lhs (≤-respʳ-≈ rhs (+-mono-≤ˡ 1# (+-mono-≤ˡ (- r) sum)))
  where
  open Exp E
  open Exponential E
  e y : A
  e = exp x
  y = r * x
  first : (e * (1# + (y - x))) ≤ exp y
  first = tangent 0≤x (solve 2 (λ x y → x :+ (y :+ (:- x)) := y) refl x y)
  second : (e * (1# + (- x))) ≤ 1#
  second = ≤-respʳ-≈ exp0 (tangent 0≤x (-‿inverseʳ x))
  sum : ((e * (1# + (y - x))) + ((r - 1#) * (e * (1# + (- x))))) ≤ (exp y + ((r - 1#) * 1#))
  sum = +-mono-≤-≤ first (*-monoˡ (0≤- 1≤r) second)
  lhs : (1# + ((- r) + ((e * (1# + (y - x))) + ((r - 1#) * (e * (1# + (- x))))))) ≈ (1# + (r * (e - 1#)))
  lhs = +-cong refl (solve 4 (λ r x e o → (:- r) :+ (e :* (o :+ (r :* x :+ (:- x))) :+ (r :+ (:- o)) :* (e :* (o :+ (:- x))))
      := (:- r) :+ (e :* (o :+ (r :* x :+ (:- x))) :+ (r :+ (:- o)) :* (e :* (o :+ (:- x))))) refl r x e 1#
    ⟨≈⟩ +-cong refl inner′ ⟨≈⟩ solve 3 (λ r e o → (:- r) :+ e :* r := r :* e :+ (:- r)) refl r e 1#
    ⟨≈⟩ sym (trans (distribˡ r e (- 1#)) (+-cong refl (trans (sym (-‿distribʳ-* r 1#)) (-‿cong (*-identityʳ r))))))
    where
    open import Algebra.Properties.Ring (CommutativeRing.ring CR) using (-‿distribˡ-*; -‿distribʳ-*; -‿involutive)
    infixr 2 _⟨≈⟩_
    _⟨≈⟩_ : ∀ {a b c} → a ≈ b → b ≈ c → a ≈ c
    _⟨≈⟩_ = trans
    -- the tangents add up to r e
    inner′ : ((e * (1# + (y - x))) + ((r - 1#) * (e * (1# + (- x))))) ≈ (e * r)
    inner′ = trans (+-cong refl (trans (sym (*-assoc _ _ _)) (trans (*-cong (*-comm _ _) refl) (*-assoc _ _ _))))
      (trans (sym (distribˡ e _ _)) (*-cong refl key))
      where
      key : ((1# + (y - x)) + ((r - 1#) * (1# + (- x)))) ≈ r
      key = trans (+-cong refl (trans (distribˡ (r - 1#) 1# (- x)) (+-cong (*-identityʳ _)
          (trans (distribʳ (- x) r (- 1#)) (+-cong (sym (-‿distribʳ-* r x))
            (trans (-1* _) (-‿involutive x)))))))
        (solve 4 (λ o r x y → (o :+ (r :* x :+ (:- x))) :+ ((r :+ (:- o)) :+ ((:- (r :* x)) :+ x)) := r)
          refl 1# r x y)
  rhs : (1# + ((- r) + (exp y + ((r - 1#) * 1#)))) ≈ exp y
  rhs = trans (+-cong refl (+-cong refl (+-cong refl (*-identityʳ _))))
    (solve 3 (λ o r v → o :+ ((:- r) :+ (v :+ (r :+ (:- o)))) := v) refl 1# r (exp y))

------------------------------------------------------------------------
-- Any model

private
  ratio≥1 : ∀ {λ′ ratio} → λ′ ≤ 1# → 0# ≤ ratio → (ratio * λ′) ≈ 1# → 1# ≤ ratio
  ratio≥1 {λ′} {ratio} λ≤1 0≤r rλ = ≤-respˡ-≈ rλ (≤-respʳ-≈ (*-identityʳ ratio) (*-monoˡ 0≤r λ≤1))

module _ (exp : Op₁ A) {R : ℕ} (law : Law R) (k n : ℕ) {l : ℕ} (φ : Fin l → Fin R → A) (M : Model law k n φ) where

  open Model M
  open Setting law k n φ M hiding (module Sizes)

  private
    0≤two : ∀ {κ} → 0# ≤ κ → 0# ≤ (κ + κ)
    0≤two h = 0≤+ h h

  linear-free : LinearFree exp law k n φ M
  linear-free E flat other m N λ′ ratio sh 0≤ratio rλ c κ g S′ =
    halve (≤-respʳ-≈ (distribˡ ratio κ κ) (reflects (0≤* 0≤ratio (0≤two 0≤κ)) both))
    where
    open Exp E
    open Exponential E
    open Sizes S′
    half two η G K : A
    two = 1# + 1#
    half = two ⁻¹[ 0<⇒#0 (0<+0≤ 0<1 0≤1) ]
    η = exp (κ + κ) - 1#
    G = (exp (g + g) - 1#) * half
    K = η * half

    0≤η : 0# ≤ η
    0≤η = 0≤- (1≤exp (0≤two 0≤κ))

    double : ∀ x → ((x * half) + (x * half)) ≈ x
    double x = trans (sym (distribˡ x half half)) (trans (*-cong refl (trans
        (+-cong (sym (*-identityˡ half)) (sym (*-identityˡ half)))
        (trans (sym (distribʳ half 1# 1#)) (⁻¹-inverse (0<⇒#0 (0<+0≤ 0<1 0≤1))))))
      (*-identityʳ x))

    back : ∀ x → (1# + (x - 1#)) ≈ x
    back x = solve 2 (λ o x → o :+ (x :+ (:- o)) := x) refl 1# x

    0≤half : 0# ≤ half
    0≤half = <⇒≤ (0<⇒0<⁻¹ (0<+0≤ 0<1 0≤1) (0<⇒#0 (0<+0≤ 0<1 0≤1)))

    gap′ : ∀ z v u → (exp z * v) ≈ u → ((1# + (((exp z - 1#) * half) + ((exp z - 1#) * half))) * v) ≈ u
    gap′ z v u h = trans (*-cong (trans (+-cong refl (double _)) (back _)) refl) h

    free : (((1# + (G + G)) - 1#) + 0#) ≤ (ratio * ((1# + (K + K)) - 1#))
    free = ≤-respˡ-≈ (sym (trans (+-identityʳ _) (cancel (G + G))))
      (≤-respʳ-≈ refl (≤-respˡ-≈ refl (carries-free law k n φ M (λ t → 1# + t) (λ _ → ≤-refl) flat other
        m N λ′ ratio sh 0≤ratio rλ c vm um vN uN Vm Um VN UN K G (0≤* 0≤η 0≤half) 0<v
        (gap′ (κ + κ) vm um gapm) (gap′ (g + g) vN uN gapN))))
      where
      cancel : ∀ x → ((1# + x) - 1#) ≈ x
      cancel x = solve 2 (λ o x → (o :+ x) :+ (:- o) := x) refl 1# x

    -- exp 2g ≤ 1 + (N/m) (exp 2κ − 1)
    step : exp (g + g) ≤ (1# + (ratio * η))
    step = ≤-respˡ-≈ (back _) (+-mono-≤ˡ 1# (≤-respˡ-≈ lhs (≤-respʳ-≈ rhs free)))
      where
      cancel : ∀ x → ((1# + x) - 1#) ≈ x
      cancel x = solve 2 (λ o x → (o :+ x) :+ (:- o) := x) refl 1# x
      lhs : (((1# + (G + G)) - 1#) + 0#) ≈ (exp (g + g) - 1#)
      lhs = trans (+-identityʳ _) (trans (cancel _) (double _))
      rhs : (ratio * ((1# + (K + K)) - 1#)) ≈ (ratio * η)
      rhs = *-cong refl (trans (cancel _) (double _))

    both : exp (g + g) ≤ exp (ratio * (κ + κ))
    both = ≤-trans step (≤-trans (+-mono-≤ˡ 1# (≤-refl {ratio * η}))
      (bernoulli exp E ratio (κ + κ) (ratio≥1 (Share.λ≤1 sh) 0≤ratio rλ) (0≤two 0≤κ)))

  linear-loss : LinearLoss exp law k n φ M
  linear-loss E flat m N λ′ ratio sh 0≤ratio rλ c κ g S′ free known fvar kvar q 0≤q costs s s′ 0≤s 0≤s′ ss′ =
    ≤-respʳ-≈ target (reflects (0≤+ (0≤* 0≤r′ (0≤two 0≤κ)) 0≤X) bound)
    where
    open Exp E
    open Exponential E
    open Sizes S′
    η X r′ : A
    η = exp (κ + κ) - 1#
    X = ratio * ((1# + s) * q)
    r′ = ratio * (1# + s′)

    0≤η : 0# ≤ η
    0≤η = 0≤- (1≤exp (0≤two 0≤κ))
    0≤1+ : ∀ {x} → 0# ≤ x → 0# ≤ (1# + x)
    0≤1+ h = 0≤+ 0≤1 h
    0≤X : 0# ≤ X
    0≤X = 0≤* 0≤ratio (0≤* (0≤1+ 0≤s) 0≤q)
    1≤r′ : 1# ≤ r′
    1≤r′ = ≤-trans (ratio≥1 (Share.λ≤1 sh) 0≤ratio rλ)
      (≤-respˡ-≈ (*-identityʳ ratio) (*-monoˡ 0≤ratio
        (≤-respˡ-≈ (+-identityʳ 1#) (+-mono-≤ˡ 1# 0≤s′))))
    0≤r′ : 0# ≤ r′
    0≤r′ = ≤-trans 0≤1 1≤r′

    pool≤ : um ≤ ((1# + η) * vm)
    pool≤ = ≤-reflexive (trans (sym gapm) (*-cong (solve 2 (λ e o → e := o :+ (e :+ (:- o))) refl
      (exp (κ + κ)) 1#) refl))

    exists = reused-exists m N λ′ sh c vm Vm

    carried : uN ≤ ((1# + (ratio * (((1# + s) * q) + ((1# + s′) * η)))) * vN)
    carried = carries law k n φ M flat m N λ′ ratio sh 0≤ratio rλ c vm um vN uN (proj₁ exists) free known
      Vm Um VN UN (proj₂ exists) fvar kvar q η 0≤q 0≤η (costs free known fvar kvar) pool≤ s s′ 0≤s 0≤s′ ss′

    step : exp (g + g) ≤ (1# + (ratio * (((1# + s) * q) + ((1# + s′) * η))))
    step = *-cancel 0<v (≤-respˡ-≈ (sym gapN) carried)

    Ex : A
    Ex = exp (r′ * (κ + κ))
    1≤Ex : 1# ≤ Ex
    1≤Ex = 1≤exp (0≤* 0≤r′ (0≤two 0≤κ))

    bound : exp (g + g) ≤ exp ((r′ * (κ + κ)) + X)
    bound = ≤-trans step (≤-respˡ-≈ (sym regroup) (≤-trans
      (+-mono-≤-≤ (bernoulli exp E r′ (κ + κ) 1≤r′ (0≤two 0≤κ)) X≤)
      (≤-respˡ-≈ (trans (distribˡ Ex 1# X) (+-cong (*-identityʳ _) refl))
        (≤-respʳ-≈ (sym (exp-+ _ _)) (*-monoˡ (≤-trans 0≤1 1≤Ex) (above X))))))
      where
      regroup : (1# + (ratio * (((1# + s) * q) + ((1# + s′) * η)))) ≈ ((1# + (r′ * η)) + X)
      regroup = trans (+-cong refl (trans (distribˡ ratio _ _) (+-cong refl (sym (*-assoc _ _ _)))))
        (solve 3 (λ o x y → o :+ (x :+ y) := (o :+ y) :+ x) refl 1# X (r′ * η))
      X≤ : X ≤ (Ex * X)
      X≤ = ≤-respˡ-≈ (*-identityˡ X) (≤-respˡ-≈ (*-comm X 1#) (≤-respʳ-≈ (*-comm X Ex)
        (*-monoˡ 0≤X 1≤Ex)))

    target : ((r′ * (κ + κ)) + X) ≈ (ratio * (((1# + s) * q) + ((1# + s′) * (κ + κ))))
    target = trans (+-comm _ _) (trans (+-cong refl (*-assoc _ _ _)) (sym (distribˡ ratio _ _)))

------------------------------------------------------------------------
-- Averaged over the truths

private
  mean-mono : ∀ {Q} (truth : Law Q) {f g : Fin Q → A} → (∀ t → f t ≤ g t) → Law.mean truth f ≤ Law.mean truth g
  mean-mono truth {f} {g} h = ≤-by (mean-nonneg truth (λ t → 0≤- (h t)))
    (trans (sym (mean-+ truth f (λ t → g t - f t)))
      (mean-cong truth (λ t → solve 2 (λ f g → f :+ (g :+ (:- f)) := g) refl (f t) (g t))))

module _ (exp : Op₁ A) {Q R : ℕ} (truth : Law Q) (law : Fin Q → Law R) (k n : ℕ) {l : ℕ} (φ : Fin l → Fin R → A)
         (M : ∀ t → Model (law t) k n φ) where

  open Law truth using (mean)

  any-model : AnyModel exp truth law k n φ M
  any-model E flat other m N λ′ ratio sh 0≤ratio rλ c κ g sizes Dm DN remm remN hκ hD =
    ≤-trans hD (+-mono-≤-≤ (≤-trans (≤-respʳ-≈ (mean-*ˡ truth ratio κ) (mean-mono truth (λ t →
        linear-free exp (law t) k n φ (M t) E (flat t) (other t) m N λ′ ratio sh 0≤ratio rλ (c t) (κ t) (g t) (sizes t))))
      (*-monoˡ 0≤ratio hκ)) ≤-refl)

  any-model-loss : AnyModelLoss exp truth law k n φ M
  any-model-loss E flat m N λ′ ratio sh 0≤ratio rλ c κ g sizes free known q hf hk 0≤q costs s s′ 0≤s 0≤s′ ss′
    Dm DN remm remN hκ hD =
    ≤-trans (+-mono-≤-≤ hD hD) (≤-respˡ-≈ (solve 2 (λ g r → (g :+ g) :+ (r :+ r) := (g :+ r) :+ (g :+ r)) refl (mean g) remN)
      (+-mono-≤-≤ means ≤-refl))
    where
    0≤1+ : ∀ {x} → 0# ≤ x → 0# ≤ (1# + x)
    0≤1+ h = 0≤+ 0≤1 h
    f h : Fin Q → A
    f t = (1# + s) * q t
    h t = (1# + s′) * (κ t + κ t)
    avg : mean (λ t → ratio * (f t + h t)) ≈ (ratio * (((1# + s) * mean q) + ((1# + s′) * (mean κ + mean κ))))
    avg = trans (mean-*ˡ truth ratio _) (*-cong refl (trans (mean-+ truth f h) (+-cong (mean-*ˡ truth _ q)
      (trans (mean-*ˡ truth _ _) (*-cong refl (mean-+ truth κ κ))))))
    means : (mean g + mean g) ≤ (ratio * (((1# + s) * mean q) + ((1# + s′) * ((Dm + remm) + (Dm + remm)))))
    means = ≤-trans (≤-respˡ-≈ (mean-+ truth g g) (≤-respʳ-≈ avg (mean-mono truth (λ t →
        linear-loss exp (law t) k n φ (M t) E (flat t) m N λ′ ratio sh 0≤ratio rλ (c t) (κ t) (g t) (sizes t)
          (free t) (known t) (hf t) (hk t) (q t) (0≤q t) (costs t) s s′ 0≤s 0≤s′ ss′))))
      (*-monoˡ 0≤ratio (+-mono-≤-≤ ≤-refl (*-monoˡ (0≤1+ 0≤s′) (+-mono-≤-≤ hκ hκ))))
