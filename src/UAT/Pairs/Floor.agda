{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Linear fits in mean square: the proofs of FitSplit and FitBest of
-- UAT.Pairs.FloorStatements.
--
--   total-…, mean-…   finite sums and means are linear
--   energy-comb       the energy of c f + d g
--   Linear, Orth      a linear function of φ, and a function orthogonal to
--                     every output of φ; both are closed under linear
--                     combinations, and they are orthogonal to each other
--   split, best       Pythagoras, so no linear function of φ is closer
--   fit-linear,       along x T̂ is linear in φ, and along x T − along x T̂
--   residual-orth     is orthogonal to φ
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Floor
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Function.Base using (_∘_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤-≤; square-nonneg; *-mono-≤-nonneg)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.FloorStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)
open import Algebra.Properties.Ring (CommutativeRing.ring CR) using (-‿distribˡ-*)

------------------------------------------------------------------------
-- Order

0≤+ : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x + y)
0≤+ h k = ≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤-≤ h k)

0≤* : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x * y)
0≤* {x} {y} h k = ≤-respˡ-≈ (zeroˡ y) (*-mono-≤-nonneg k h)

-1* : ∀ x → ((- 1#) * x) ≈ (- x)
-1* x = trans (sym (-‿distribˡ-* 1# x)) (-‿cong (*-identityˡ x))

------------------------------------------------------------------------
-- Finite sums

total-cong : ∀ n {f g : Fin n → A} → (∀ i → f i ≈ g i) → total n f ≈ total n g
total-cong zero    h = refl
total-cong (suc n) h = +-cong (h zero) (total-cong n (h ∘ suc))

total-+ : ∀ n (f g : Fin n → A) → total n (λ i → f i + g i) ≈ (total n f + total n g)
total-+ zero    f g = sym (+-identityˡ 0#)
total-+ (suc n) f g = trans (+-cong refl (total-+ n (f ∘ suc) (g ∘ suc)))
  (solve 4 (λ x y s t → (x :+ y) :+ (s :+ t) := (x :+ s) :+ (y :+ t)) refl
    (f zero) (g zero) (total n (f ∘ suc)) (total n (g ∘ suc)))

total-*ˡ : ∀ n c (f : Fin n → A) → total n (λ i → c * f i) ≈ (c * total n f)
total-*ˡ zero    c f = sym (zeroʳ c)
total-*ˡ (suc n) c f = trans (+-cong refl (total-*ˡ n c (f ∘ suc))) (sym (distribˡ c _ _))

total-zero : ∀ n {f : Fin n → A} → (∀ i → f i ≈ 0#) → total n f ≈ 0#
total-zero zero    h = refl
total-zero (suc n) h = trans (+-cong (h zero) (total-zero n (h ∘ suc))) (+-identityˡ 0#)

total-nonneg : ∀ n {f : Fin n → A} → (∀ i → 0# ≤ f i) → 0# ≤ total n f
total-nonneg zero    h = ≤-refl
total-nonneg (suc n) h = 0≤+ (h zero) (total-nonneg n (h ∘ suc))

------------------------------------------------------------------------
-- Means

module _ {R : ℕ} (law : Law R) where

  open Law law using (weight; positive; one; mean)

  mean-cong : ∀ {f g} → (∀ r → f r ≈ g r) → mean f ≈ mean g
  mean-cong h = total-cong R (λ r → *-cong refl (h r))

  mean-+ : ∀ f g → mean (λ r → f r + g r) ≈ (mean f + mean g)
  mean-+ f g = trans (total-cong R (λ r → distribˡ (weight r) (f r) (g r))) (total-+ R _ _)

  mean-*ˡ : ∀ c f → mean (λ r → c * f r) ≈ (c * mean f)
  mean-*ˡ c f = trans
    (total-cong R (λ r → solve 3 (λ w c x → w :* (c :* x) := c :* (w :* x)) refl (weight r) c (f r)))
    (total-*ˡ R c _)

  mean-zero : ∀ {f} → (∀ r → f r ≈ 0#) → mean f ≈ 0#
  mean-zero h = total-zero R (λ r → trans (*-cong refl (h r)) (zeroʳ _))

  mean-nonneg : ∀ {f} → (∀ r → 0# ≤ f r) → 0# ≤ mean f
  mean-nonneg h = total-nonneg R (λ r → 0≤* (positive r) (h r))

  mean-const : ∀ c → mean (λ _ → c) ≈ c
  mean-const c = trans (total-cong R (λ r → *-comm (weight r) c))
    (trans (total-*ˡ R c weight) (trans (*-cong refl one) (*-identityʳ c)))

  mean-total : ∀ k (f : Fin k → Fin R → A) → mean (λ r → total k (λ i → f i r)) ≈ total k (λ i → mean (f i))
  mean-total zero    f = mean-zero (λ _ → refl)
  mean-total (suc k) f = trans (mean-+ (f zero) _) (+-cong refl (mean-total k (f ∘ suc)))

------------------------------------------------------------------------
-- Inner products

  inner : (Fin R → A) → (Fin R → A) → A
  inner f g = mean (λ r → f r * g r)

  energy-cong : ∀ {f g} → (∀ r → f r ≈ g r) → energy law f ≈ energy law g
  energy-cong h = mean-cong (λ r → *-cong (h r) (h r))

  energy-nonneg : ∀ f → 0# ≤ energy law f
  energy-nonneg f = mean-nonneg (λ r → square-nonneg (f r))

  energy-comb : ∀ c d f g → energy law (λ r → (c * f r) + (d * g r)) ≈
    (((c * c) * energy law f) + (((d * d) * energy law g) + (((c * d) * inner f g) + ((c * d) * inner f g))))
  energy-comb c d f g = trans
    (mean-cong (λ r → solve 4 (λ c d x y → (c :* x :+ d :* y) :* (c :* x :+ d :* y) :=
       (c :* c) :* (x :* x) :+ ((d :* d) :* (y :* y) :+ ((c :* d) :* (x :* y) :+ (c :* d) :* (x :* y))))
       refl c d (f r) (g r)))
    (trans (mean-+ _ _) (+-cong (mean-*ˡ _ _) (trans (mean-+ _ _)
      (+-cong (mean-*ˡ _ _) (trans (mean-+ _ _) (+-cong (mean-*ˡ _ _) (mean-*ˡ _ _)))))))

  energy-+ : ∀ f g → energy law (λ r → f r + g r) ≈
    (energy law f + (energy law g + (inner f g + inner f g)))
  energy-+ f g = trans (mean-cong (λ r → solve 2 (λ x y → (x :+ y) :* (x :+ y) :=
      x :* x :+ (y :* y :+ (x :* y :+ x :* y))) refl (f r) (g r)))
    (trans (mean-+ _ _) (+-cong refl (trans (mean-+ _ _) (+-cong refl (mean-+ _ _)))))

------------------------------------------------------------------------
-- Linear functions of φ, and functions orthogonal to φ

  module _ {l : ℕ} (φ : Fin l → Fin R → A) where

    Linear : (Fin R → A) → Set (a ⊔ˡ ℓ)
    Linear f = Σ[ w ∈ (Fin l → A) ] (∀ r → f r ≈ along law w φ r)

    Orth : (Fin R → A) → Set ℓ
    Orth e = ∀ j → inner (φ j) e ≈ 0#

    linear-resp : ∀ {f g} → (∀ r → g r ≈ f r) → Linear f → Linear g
    linear-resp e (w , h) = w , λ r → trans (e r) (h r)

    linear-zero : Linear (λ _ → 0#)
    linear-zero = (λ _ → 0#) , λ r → sym (total-zero l (λ j → zeroˡ _))

    linear-+ : ∀ {f g} → Linear f → Linear g → Linear (λ r → f r + g r)
    linear-+ (v , h) (w , k) = (λ j → v j + w j) , λ r → trans (+-cong (h r) (k r))
      (trans (sym (total-+ l _ _)) (total-cong l (λ j → sym (distribʳ (φ j r) (v j) (w j)))))

    linear-* : ∀ c {f} → Linear f → Linear (λ r → c * f r)
    linear-* c (w , h) = (λ j → c * w j) , λ r → trans (*-cong refl (h r))
      (trans (sym (total-*ˡ l c _)) (total-cong l (λ j → sym (*-assoc c (w j) (φ j r)))))

    linear-total : ∀ k {f : Fin k → Fin R → A} → (∀ i → Linear (f i)) → Linear (λ r → total k (λ i → f i r))
    linear-total zero    h = linear-zero
    linear-total (suc k) h = linear-+ (h zero) (linear-total k (h ∘ suc))

    orth-resp : ∀ {e e′} → (∀ r → e′ r ≈ e r) → Orth e → Orth e′
    orth-resp h o j = trans (mean-cong (λ r → *-cong refl (h r))) (o j)

    orth-+ : ∀ {e e′} → Orth e → Orth e′ → Orth (λ r → e r + e′ r)
    orth-+ o o′ j = trans (mean-cong (λ r → distribˡ (φ j r) _ _))
      (trans (mean-+ _ _) (trans (+-cong (o j) (o′ j)) (+-identityˡ 0#)))

    orth-* : ∀ c {e} → Orth e → Orth (λ r → c * e r)
    orth-* c {e} o j = trans
      (mean-cong (λ r → solve 3 (λ x c y → x :* (c :* y) := c :* (x :* y)) refl (φ j r) c (e r)))
      (trans (mean-*ˡ c _) (trans (*-cong refl (o j)) (zeroʳ c)))

    orth-total : ∀ k {e : Fin k → Fin R → A} → (∀ i → Orth (e i)) → Orth (λ r → total k (λ i → e i r))
    orth-total zero    h j = mean-zero (λ r → zeroʳ (φ j r))
    orth-total (suc k) h = orth-+ (h zero) (orth-total k (h ∘ suc))

    linear⊥orth : ∀ {f e} → Linear f → Orth e → inner f e ≈ 0#
    linear⊥orth {f} {e} (w , h) o = trans (mean-cong (λ r → trans (*-cong (h r) refl)
        (trans (*-comm _ _) (trans (sym (total-*ˡ l (e r) _)) (total-cong l (λ j →
          solve 3 (λ e w p → e :* (w :* p) := w :* (p :* e)) refl (e r) (w j) (φ j r)))))))
      (trans (mean-total l _) (total-zero l (λ j → trans (mean-*ˡ (w j) _) (trans (*-cong refl (o j)) (zeroʳ _)))))

    split : ∀ {f g : Fin R → A} → Linear f → Orth (λ r → g r - f r) →
      energy law g ≈ (energy law f + energy law (λ r → g r - f r))
    split {f} {g} lin o = trans
      (energy-cong (λ r → solve 2 (λ x y → y := x :+ (y :+ (:- x))) refl (f r) (g r)))
      (trans (energy-+ _ _) (+-cong refl (trans
        (+-cong refl (trans (+-cong (linear⊥orth lin o) (linear⊥orth lin o)) (+-identityˡ 0#)))
        (+-identityʳ _))))

    best : ∀ {f g h : Fin R → A} → Linear f → Orth (λ r → g r - f r) → Linear h →
      energy law (λ r → g r - f r) ≤ energy law (λ r → g r - h r)
    best {f} {g} {h} lin o lin′ = ≤-respʳ-≈ (sym eq)
      (≤-respˡ-≈ (+-identityˡ _) (+-mono-≤-≤ (energy-nonneg (λ r → f r + ((- 1#) * h r))) ≤-refl))
      where
      same : ∀ r → ((g r - h r) - (f r + ((- 1#) * h r))) ≈ (g r - f r)
      same r = trans (+-cong refl (-‿cong (+-cong refl (-1* (h r))))) (solve 3 (λ x y z →
        (y :+ (:- z)) :+ (:- (x :+ (:- z))) := y :+ (:- x)) refl (f r) (g r) (h r))
      eq : energy law (λ r → g r - h r) ≈
        (energy law (λ r → f r + ((- 1#) * h r)) + energy law (λ r → g r - f r))
      eq = trans (split (linear-+ lin (linear-* (- 1#) lin′)) (orth-resp same o))
        (+-cong refl (energy-cong same))

------------------------------------------------------------------------
-- A fit

    module _ {k} {T T̂ : Fin k → Fin R → A} (fit : Fitted law φ T T̂) where

      open Fitted fit renaming (weight to coefficient)

      fit-linear : ∀ x → Linear (along law x T̂)
      fit-linear x = linear-total k (λ i → linear-* (x i) (coefficient i , linear i))

      residual-orth : ∀ x → Orth (λ r → along law x T r - along law x T̂ r)
      residual-orth x = orth-resp same (orth-total k (λ i → orth-* (x i) (normal i)))
        where
        same : ∀ r → (along law x T r - along law x T̂ r) ≈ total k (λ i → x i * (T i r - T̂ i r))
        same r = trans (+-cong refl (sym (-1* _))) (trans (+-cong refl (sym (total-*ˡ k (- 1#) _)))
          (trans (sym (total-+ k _ _)) (total-cong k (λ i → trans (+-cong refl (-1* _))
            (solve 3 (λ x s t → x :* s :+ (:- (x :* t)) := x :* (s :+ (:- t))) refl (x i) (T i r) (T̂ i r))))))

------------------------------------------------------------------------
-- The statements

fit-split : ∀ {R} (law : Law R) {l} (φ : Fin l → Fin R → A) → FitSplit law φ
fit-split law φ T T̂ fit x = split law φ {f = along law x T̂} {g = along law x T} (fit-linear law φ fit x) (residual-orth law φ fit x)

fit-best : ∀ {R} (law : Law R) {l} (φ : Fin l → Fin R → A) → FitBest law φ
fit-best law φ T T̂ fit x w =
  best law φ {f = along law x T̂} {g = along law x T} {h = along law w φ} (fit-linear law φ fit x) (residual-orth law φ fit x) (w , λ _ → refl)
