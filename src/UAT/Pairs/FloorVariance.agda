{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Posterior variances at every size: the proofs of FloorConstant,
-- HiddenFree and HiddenShare of UAT.Pairs.FloorStatements.
--
--   pos-energy    0 < ⟨f , g⟩ → 0 < energy of g: Cauchy–Schwarz without
--                 roots, as far as it is needed
--   scaled        the value of a quadratic form's variance at a multiple
--                 of a point
--   sharper       if s Q ≤ Q′ at a point, then s times the value for Q′
--                 there is below the variance for Q; 0 < s
--
-- HiddenShare compares full (x , 0) with pooled (x , y).  With s′ = 1 − ρ′
-- the factor s′ − ρ may have either sign, and the order does not decide
-- which; it is enough that variances are not negative.  The inequality for
-- the energies has no root either: ρ′ times its difference is a sum of
-- terms that are not negative, and where it would be negative, ρ′ > 0.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.FloorVariance
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤;
  *-mono-≤-nonneg; square-nonneg; 0≤+0<; 0<+0≤; 0<*0<; 0<*⇒0<ʳ; 0<*⇒0<ˡ; 0<+⇒0<⊎0<; 0<⇒#0;
  0<⇒0<⁻¹; _⁻¹[_]; ⁻¹-inverse; *-mono-<-pos; <0⇒0<-; -‿anti-≤)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law; Matrix; form)
open import UAT.Pairs.FloorStatements F L
open import UAT.Pairs.Floor F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)
open import Algebra.Properties.Ring (CommutativeRing.ring CR) using (-‿distribˡ-*)

------------------------------------------------------------------------
-- Order

private
  *-monoˡ : ∀ {x y c} → 0# ≤ c → x ≤ y → (c * x) ≤ (c * y)
  *-monoˡ {x} {y} {c} 0≤c h = ≤-respˡ-≈ (*-comm x c) (≤-respʳ-≈ (*-comm y c) (*-mono-≤-nonneg 0≤c h))

  ≤-by : ∀ {x y d} → 0# ≤ d → (x + d) ≈ y → x ≤ y
  ≤-by {x} h e = ≤-respˡ-≈ (+-identityʳ x) (≤-respʳ-≈ e (+-mono-≤ˡ x h))

  -- y − x
  0≤- : ∀ {x y} → x ≤ y → 0# ≤ (y - x)
  0≤- {x} h = ≤-respˡ-≈ (-‿inverseʳ x) (+-mono-≤ (- x) h)

  -0#+ : ∀ x → (x - 0#) ≈ x
  -0#+ x = trans (+-cong refl -0≈) (+-identityʳ x)
    where
    -0≈ : (- 0#) ≈ 0#
    -0≈ = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)

------------------------------------------------------------------------
-- Cauchy–Schwarz without roots

module _ {R : ℕ} (law : Law R) where

  private
    energy-scale : ∀ c f → energy law (λ r → c * f r) ≈ ((c * c) * energy law f)
    energy-scale c f = trans (mean-cong law (λ r → solve 2 (λ c y → (c :* y) :* (c :* y) := (c :* c) :* (y :* y))
      refl c (f r))) (mean-*ˡ law (c * c) (λ r → f r * f r))

    inner-scale : ∀ c f g → inner law g (λ r → c * f r) ≈ (c * inner law f g)
    inner-scale c f g = trans (mean-cong law (λ r → solve 3 (λ x c y → x :* (c :* y) := c :* (y :* x))
      refl (g r) c (f r))) (mean-*ˡ law c (λ r → f r * g r))

    completed : ∀ f g t → inner law f g ≈ (t * (1# + energy law f)) →
      (energy law (λ r → g r + ((- t) * f r)) + ((t * t) * ((1# + 1#) + energy law f))) ≈ energy law g
    completed f g t tk≈m = trans (+-cong (trans (energy-+ law g (λ r → (- t) * f r))
          (+-cong refl (+-cong (energy-scale (- t) f) (+-cong cross cross)))) refl)
        (solve 4 (λ one G e t →
           (G :+ (((:- t) :* (:- t)) :* e :+ ((:- t) :* (t :* (one :+ e)) :+ (:- t) :* (t :* (one :+ e)))))
           :+ (t :* t) :* ((one :+ one) :+ e) := G) refl 1# (energy law g) (energy law f) t)
      where
      cross : inner law g (λ r → (- t) * f r) ≈ ((- t) * (t * (1# + energy law f)))
      cross = trans (inner-scale (- t) f g) (*-cong refl tk≈m)

    positive : ∀ f g t → 0# < t → inner law f g ≈ (t * (1# + energy law f)) → 0# < energy law g
    positive f g t 0<t tk≈m = <-respʳ-≈ (completed f g t tk≈m)
      (0≤+0< (energy-nonneg law (λ r → g r + ((- t) * f r)))
        (*-pos (*-pos 0<t 0<t) (0<+0≤ (0<+0≤ 0<1 (<⇒≤ 0<1)) (energy-nonneg law f))))

  pos-energy : ∀ f g → 0# < inner law f g → 0# < energy law g
  pos-energy f g 0<m = positive f g t (*-pos 0<m (0<⇒0<⁻¹ 0<k (0<⇒#0 0<k))) (sym tk≈m)
    where
    k i t : A
    k = 1# + energy law f
    0<k : 0# < k
    0<k = 0<+0≤ 0<1 (energy-nonneg law f)
    i = k ⁻¹[ 0<⇒#0 0<k ]
    t = inner law f g * i
    tk≈m : (t * k) ≈ inner law f g
    tk≈m = trans (*-assoc (inner law f g) i k)
      (trans (*-cong refl (trans (*-comm i k) (⁻¹-inverse (0<⇒#0 0<k)))) (*-identityʳ _))

  -- a function of energy at most zero is orthogonal to everything
  zero-orth : ∀ f g → energy law g ≤ 0# → inner law f g ≈ 0#
  zero-orth f g h = ≤-antisym (λ 0<m → h (pos-energy f g 0<m))
    (λ m<0 → h (pos-energy (λ r → - f r) g (<-respʳ-≈ (sym flip) (<0⇒0<- m<0))))
    where
    flip : inner law (λ r → - f r) g ≈ (- inner law f g)
    flip = trans (mean-cong law (λ r → trans (sym (-‿distribˡ-* (f r) (g r))) (sym (-1* _))))
      (trans (mean-*ˡ law (- 1#) (λ r → f r * g r)) (-1* _))

------------------------------------------------------------------------
-- Forms and variances

private
  dot : ∀ k → (Fin k → A) → (Fin k → A) → A
  dot k c x = total k (λ i → c i * x i)

  dot-scale : ∀ k (c : Fin k → A) s x → dot k c (λ i → s * x i) ≈ (s * dot k c x)
  dot-scale k c s x = trans (total-cong k (λ i → solve 3 (λ c s x → c :* (s :* x) := s :* (c :* x))
    refl (c i) s (x i))) (total-*ˡ k s _)

  form-scale : ∀ p (H : Matrix p) s x →
    form p H (λ i → s * x i) (λ i → s * x i) ≈ ((s * s) * form p H x x)
  form-scale p H s x = trans (total-cong p (λ i → trans (total-cong p (λ j →
      solve 4 (λ s x h y → ((s :* x) :* h) :* (s :* y) := (s :* s) :* ((x :* h) :* y)) refl s (x i) (H i j) (x j)))
    (total-*ˡ p (s * s) _))) (total-*ˡ p (s * s) _)

  form-zero : ∀ p (H : Matrix p) → form p H (λ _ → 0#) (λ _ → 0#) ≈ 0#
  form-zero p H = total-zero p (λ i → total-zero p (λ j → zeroʳ _))

module _ {R : ℕ} (law : Law R) (k n : ℕ) where

  private
    along-scale : ∀ {m} s (x : Fin m → A) (T : Fin m → Fin R → A) r →
      along law (λ i → s * x i) T r ≈ (s * along law x T r)
    along-scale {m} s x T r = trans (total-cong m (λ i → *-assoc s (x i) (T i r))) (total-*ˡ m s _)

    zeroθ : Fin k → A
    zeroθ _ = 0#

    zeroψ : Fin n → A
    zeroψ _ = 0#

  after-scale : ∀ Pθ Pψ T U N s x y →
    after law k n Pθ Pψ T U N (λ i → s * x i) (λ j → s * y j) ≈ ((s * s) * after law k n Pθ Pψ T U N x y)
  after-scale Pθ Pψ T U N s x y = trans
    (+-cong (+-cong (form-scale k Pθ s x) (form-scale n Pψ s y)) (*-cong refl (trans
      (energy-cong law (λ r → trans (+-cong (along-scale s x T r) (along-scale s y U r)) (sym (distribˡ s _ _))))
      (trans (mean-cong law (λ r → solve 2 (λ s v → (s :* v) :* (s :* v) := (s :* s) :* (v :* v)) refl s _))
        (mean-*ˡ law (s * s) _)))))
    (solve 5 (λ s a b f e → (s :* a :+ s :* b) :+ f :* (s :* e) := s :* ((a :+ b) :+ f :* e)) refl
      (s * s) (form k Pθ x x) (form n Pψ y y) (fromℕ N) _)

  variance-nonneg : ∀ Q c v → Q zeroθ zeroψ ≈ 0# → Variance law k n Q c v → 0# ≤ v
  variance-nonneg Q c v Q0 (bound , _) = ≤-respˡ-≈ value (bound zeroθ zeroψ)
    where
    d≈0 : dot k c zeroθ ≈ 0#
    d≈0 = total-zero k (λ i → zeroʳ _)
    value : ((dot k c zeroθ + dot k c zeroθ) - Q zeroθ zeroψ) ≈ 0#
    value = trans (+-cong (trans (+-cong d≈0 d≈0) (+-identityˡ 0#)) (-‿cong Q0))
      (-‿inverseʳ 0#)

  -- the value at s (x , y) of a quadratic Q
  scaled : ∀ Q c v s x y → Q (λ i → s * x i) (λ j → s * y j) ≈ ((s * s) * Q x y) →
    Variance law k n Q c v → (((s * dot k c x) + (s * dot k c x)) - ((s * s) * Q x y)) ≤ v
  scaled Q c v s x y hom (bound , _) = ≤-respˡ-≈
    (+-cong (+-cong (dot-scale k c s x) (dot-scale k c s x)) (-‿cong hom))
    (bound (λ i → s * x i) (λ j → s * y j))

  -- s Q ≤ q at (x , y), so s times the value of q there is at most v
  sharper : ∀ Q c v s q x y → 0# ≤ s → (s * Q x y) ≤ q →
    Q (λ i → s * x i) (λ j → s * y j) ≈ ((s * s) * Q x y) → Variance law k n Q c v →
    (s * ((dot k c x + dot k c x) - q)) ≤ v
  sharper Q c v s q x y 0≤s le hom var = ≤-trans
    (≤-by (0≤- (*-monoˡ 0≤s le)) (solve 4 (λ s d q Q →
      s :* ((d :+ d) :+ (:- q)) :+ (s :* q :+ (:- (s :* (s :* Q))))
      := (s :* d :+ s :* d) :+ (:- ((s :* s) :* Q))) refl s (dot k c x) q (Q x y)))
    (scaled Q c v s x y hom var)

------------------------------------------------------------------------
-- A model

  module _ {l : ℕ} (φ : Fin l → Fin R → A) (M : Model law k n φ) where

    open Model M

    private
      module Point (x : Fin k → A) (y : Fin n → A) where

        S Sᵤ â b̂ r q : Fin R → A
        S  = along law x T
        Sᵤ = along law y U
        â  = along law x T̂
        b̂  = along law y Û
        r ρ = S ρ - â ρ
        q ρ = Sᵤ ρ - b̂ ρ

        J P E prior : A
        J = energy law (λ ρ → S ρ + Sᵤ ρ)
        P = energy law (λ ρ → â ρ + b̂ ρ)
        E = energy law (λ ρ → (S ρ + Sᵤ ρ) - (â ρ + b̂ ρ))
        prior = form k Pθ x x + form n Pψ y y

        lin-â : Linear law φ â
        lin-â = fit-linear law φ fitT x

        lin-b̂ : Linear law φ b̂
        lin-b̂ = fit-linear law φ fitU y

        orth-r : Orth law φ r
        orth-r = residual-orth law φ fitT x

        orth-q : Orth law φ q
        orth-q = residual-orth law φ fitU y

        J≈P+E : J ≈ (P + E)
        J≈P+E = split law φ {f = λ ρ → â ρ + b̂ ρ} {g = λ ρ → S ρ + Sᵤ ρ}
          (linear-+ law φ {f = â} {g = b̂} lin-â lin-b̂)
          (orth-resp law φ {e = λ ρ → r ρ + q ρ}
            (λ ρ → solve 4 (λ a b c d → (a :+ b) :+ (:- (c :+ d)) := (a :+ (:- c)) :+ (b :+ (:- d))) refl
              (S ρ) (Sᵤ ρ) (â ρ) (b̂ ρ))
            (orth-+ law φ {e = r} {e′ = q} orth-r orth-q))

        0≤prior : 0# ≤ prior
        0≤prior = 0≤+ (posθ x) (posψ y)

        S≈ : energy law S ≈ (energy law â + energy law r)
        S≈ = split law φ {f = â} {g = S} lin-â orth-r

        Sᵤ≈ : energy law Sᵤ ≈ (energy law b̂ + energy law q)
        Sᵤ≈ = split law φ {f = b̂} {g = Sᵤ} lin-b̂ orth-q

    open Point

    pooled≤full : ∀ N x y → pooled N x y ≤ full N x y
    pooled≤full N x y = +-mono-≤ˡ (prior x y)
      (*-monoˡ (0≤fromℕ N) (≤-by (energy-nonneg law _) (sym (J≈P+E x y))))

    full-θ : ∀ N x → full N x zeroψ ≈ (form k Pθ x x + (fromℕ N * energy law (along law x T)))
    full-θ N x = +-cong (trans (+-cong refl (form-zero n Pψ)) (+-identityʳ _))
      (*-cong refl (energy-cong law (λ ρ → trans (+-cong refl (total-zero n (λ j → zeroˡ _))) (+-identityʳ _))))

    pooled-zero : ∀ N → pooled N zeroθ zeroψ ≈ 0#
    pooled-zero N = trans (+-cong (trans (+-cong (form-zero k Pθ) (form-zero n Pψ)) (+-identityˡ 0#))
        (trans (*-cong refl (mean-zero law (λ ρ → trans (*-cong (z ρ) refl) (zeroˡ _)))) (zeroʳ _)))
      (+-identityˡ 0#)
      where
      z : ∀ ρ → (along law zeroθ T̂ ρ + along law zeroψ Û ρ) ≈ 0#
      z ρ = trans (+-cong (total-zero k (λ i → zeroˡ _)) (total-zero n (λ j → zeroˡ _))) (+-identityˡ 0#)

    -- pooling loses information, so its variance is not smaller
    below : ∀ N c v u → Variance law k n (full N) c v → Variance law k n (pooled N) c u → v ≤ u
    below N c v u (_ , x , y , at) (bound , _) = ≤-respˡ-≈ at
      (≤-trans (+-mono-≤ˡ _ (-‿anti-≤ (pooled≤full N x y))) (bound x y))

    -- the uncorrelated case
    cross-ab : Uncorrelated → ∀ x y → inner law (along law x T) (along law y U) ≈ 0#
    cross-ab unc x y = trans (mean-cong law (λ ρ → trans
        (trans (*-comm _ _) (sym (total-*ˡ k (along law y U ρ) _)))
        (total-cong k (λ i → trans (trans (*-comm _ _) (sym (total-*ˡ n (x i * T i ρ) _)))
          (total-cong n (λ j → solve 4 (λ x t y u → (x :* t) :* (y :* u) := (x :* y) :* (t :* u)) refl
            (x i) (T i ρ) (y j) (U j ρ)))))))
      (trans (mean-total law k _) (total-zero k (λ i → trans (mean-total law n _)
        (total-zero n (λ j → trans (mean-*ˡ law (x i * y j) _) (trans (*-cong refl (unc i j)) (zeroʳ _)))))))

    -- ⟨â , b̂⟩ = − ⟨r , q⟩
    cross-fit : Uncorrelated → ∀ x y → inner law (â x y) (b̂ x y) ≈ (- inner law (r x y) (q x y))
    cross-fit unc x y = trans (solve 2 (λ h m → h := (h :+ m) :+ (:- m)) refl
        (inner law (â x y) (b̂ x y)) (inner law (r x y) (q x y)))
      (trans (+-cong sum≈0 refl) (+-identityˡ _))
      where
      âq : inner law (â x y) (q x y) ≈ 0#
      âq = linear⊥orth law φ {f = â x y} {e = q x y} (lin-â x y) (orth-q x y)
      b̂r : inner law (b̂ x y) (r x y) ≈ 0#
      b̂r = linear⊥orth law φ {f = b̂ x y} {e = r x y} (lin-b̂ x y) (orth-r x y)
      expand : inner law (S x y) (Sᵤ x y) ≈
        ((inner law (â x y) (b̂ x y) + inner law (r x y) (q x y)) +
         (inner law (â x y) (q x y) + inner law (b̂ x y) (r x y)))
      expand = trans (mean-cong law (λ ρ → solve 4 (λ a b c d → a :* b :=
            (c :* d :+ (a :+ (:- c)) :* (b :+ (:- d))) :+ (c :* (b :+ (:- d)) :+ d :* (a :+ (:- c))))
            refl (S x y ρ) (Sᵤ x y ρ) (â x y ρ) (b̂ x y ρ)))
        (trans (mean-+ law _ _) (+-cong (mean-+ law _ _) (mean-+ law _ _)))
      sum≈0 : (inner law (â x y) (b̂ x y) + inner law (r x y) (q x y)) ≈ 0#
      sum≈0 = trans (sym (+-identityʳ _)) (trans (+-cong refl (sym (trans (+-cong âq b̂r) (+-identityˡ 0#))))
        (trans (sym expand) (cross-ab unc x y)))

    pooled-energy : Uncorrelated → ∀ x y → P x y ≈ (energy law (â x y) +
      (energy law (b̂ x y) + ((- inner law (r x y) (q x y)) + (- inner law (r x y) (q x y)))))
    pooled-energy unc x y = trans (energy-+ law _ _)
      (+-cong refl (+-cong refl (+-cong (cross-fit unc x y) (cross-fit unc x y))))

------------------------------------------------------------------------
-- The statements

floor-constant : ∀ {R} (law : Law R) k n {l} (φ : Fin l → Fin R → A) (M : Model law k n φ) →
  FloorConstant law k n φ M
floor-constant law k n φ M ρ 0≤ρ ρ<1 within N c v u varv varu =
  below law k n φ M N c v u varv varu , sharp varu
  where
  open Model M
  s : A
  s = 1# - ρ
  0≤s : 0# ≤ s
  0≤s = <⇒≤ (Equivalence.to y<x⇔0<x-y ρ<1)
  le : ∀ x y → (s * full N x y) ≤ pooled N x y
  le x y = ≤-by (0≤+ (0≤* 0≤ρ (0≤+ (posθ x) (posψ y))) (0≤* (0≤fromℕ N) (0≤- (within x y)))) eq
    where
    p f J P E : A
    p = form k Pθ x x + form n Pψ y y
    f = fromℕ N
    J = energy law (λ r → along law x T r + along law y U r)
    P = energy law (λ r → along law x T̂ r + along law y Û r)
    E = energy law (λ r → (along law x T r + along law y U r) - (along law x T̂ r + along law y Û r))
    J≈ : J ≈ (P + E)
    J≈ = split law φ {f = λ r → along law x T̂ r + along law y Û r} {g = λ r → along law x T r + along law y U r}
      (linear-+ law φ {f = along law x T̂} {g = along law y Û} (fit-linear law φ fitT x) (fit-linear law φ fitU y))
      (orth-resp law φ
        {e = λ r → (along law x T r - along law x T̂ r) + (along law y U r - along law y Û r)}
        (λ r → solve 4 (λ a b c d → (a :+ b) :+ (:- (c :+ d)) := (a :+ (:- c)) :+ (b :+ (:- d))) refl
          (along law x T r) (along law y U r) (along law x T̂ r) (along law y Û r))
        (orth-+ law φ {e = λ r → along law x T r - along law x T̂ r}
          {e′ = λ r → along law y U r - along law y Û r}
          (residual-orth law φ fitT x) (residual-orth law φ fitU y)))
    eq : ((s * (p + (f * J))) + ((ρ * p) + (f * ((ρ * J) - E)))) ≈ (p + (f * P))
    eq = trans (+-cong (*-cong refl (+-cong refl (*-cong refl J≈)))
        (+-cong refl (*-cong refl (+-cong (*-cong refl J≈) refl))))
      (trans (solve 6 (λ one ρ p f P E → (one :+ (:- ρ)) :* (p :+ f :* (P :+ E))
          :+ (ρ :* p :+ f :* (ρ :* (P :+ E) :+ (:- E)))
          := one :* p :+ f :* (one :* P :+ (one :* E :+ (:- E)))) refl 1# ρ p f P E)
        (+-cong (*-identityˡ _) (*-cong refl (trans (+-cong (*-identityˡ _)
          (trans (+-cong (*-identityˡ _) refl) (-‿inverseʳ E))) (+-identityʳ _)))))
  sharp : Variance law k n (pooled N) c u → (s * u) ≤ v
  sharp (_ , x , y , at) = ≤-respˡ-≈ (*-cong refl at)
    (sharper law k n (full N) c v s (pooled N x y) x y 0≤s (le x y) (after-scale law k n Pθ Pψ T U N s x y) varv)

hidden-free : ∀ {R} (law : Law R) k n {l} (φ : Fin l → Fin R → A) (M : Model law k n φ) →
  HiddenFree law k n φ M
hidden-free law k n φ M unc within N c v u varv@(bound , _) varu@(_ , x , y , at) =
  ≤-antisym′ (below law k n φ M N c v u varv varu)
    (≤-respˡ-≈ at (≤-trans (+-mono-≤ˡ _ (-‿anti-≤ le)) (bound x z)))
  where
  open Model M
  z : Fin n → A
  z _ = 0#
  a₀ â₀ b̂₀ r₀ q₀ : Fin _ → A
  a₀ = along law x T
  â₀ = along law x T̂
  b̂₀ = along law y Û
  r₀ ρ = along law x T ρ - along law x T̂ ρ
  q₀ ρ = along law y U ρ - along law y Û ρ
  Er≤0 : energy law r₀ ≤ 0#
  Er≤0 = ≤-respʳ-≈ (zeroˡ _) (within x)
  A₀ Eb : A
  A₀ = energy law a₀
  Eb = energy law b̂₀
  Â≈A : energy law â₀ ≈ A₀
  Â≈A = sym (trans (split law φ {f = â₀} {g = a₀} (fit-linear law φ fitT x) (residual-orth law φ fitT x))
    (trans (+-cong refl (≤-antisym′ Er≤0 (energy-nonneg law r₀))) (+-identityʳ _)))
  cross≈0 : inner law â₀ b̂₀ ≈ 0#
  cross≈0 = trans (cross-fit law k n φ M unc x y) (trans (-‿cong
      (trans (mean-cong law (λ ρ → *-comm (r₀ ρ) (q₀ ρ))) (zero-orth law q₀ r₀ Er≤0)))
    (trans (sym (+-identityˡ _)) (-‿inverseʳ 0#)))
  P≈ : energy law (λ ρ → â₀ ρ + b̂₀ ρ) ≈ (A₀ + Eb)
  P≈ = trans (energy-+ law _ _) (+-cong Â≈A
    (trans (+-cong refl (trans (+-cong cross≈0 cross≈0) (+-identityˡ 0#))) (+-identityʳ _)))
  le : full N x z ≤ pooled N x y
  le = ≤-respˡ-≈ (sym (full-θ law k n φ M N x))
    (≤-by (0≤+ (posψ y) (0≤* (0≤fromℕ N) (energy-nonneg law b̂₀)))
      (trans (solve 5 (λ pθ pψ f A B → (pθ :+ f :* A) :+ (pψ :+ f :* B) := (pθ :+ pψ) :+ f :* (A :+ B))
          refl (form k Pθ x x) (form n Pψ y y) (fromℕ N) A₀ Eb)
        (+-cong refl (*-cong refl (sym P≈)))))

hidden-share : ∀ {R} (law : Law R) k n {l} (φ : Fin l → Fin R → A) (M : Model law k n φ) →
  HiddenShare law k n φ M
hidden-share law k n φ M unc ρ ρ′ 0≤ρ 0≤ρ′ ρ′<1 withinT withinU N c v u varv varu@(_ , x , y , at) =
  below law k n φ M N c v u varv varu , sharp
  where
  open Model M
  z₀ : Fin n → A
  z₀ _ = 0#
  s′ s : A
  s′ = 1# - ρ′
  s = s′ - ρ
  0<s′ : 0# < s′
  0<s′ = Equivalence.to y<x⇔0<x-y ρ′<1
  0≤s′ : 0# ≤ s′
  0≤s′ = <⇒≤ 0<s′

  -- s ‖a‖² ≤ s′ ‖â + b̂‖²
  energies : ∀ x y → (s * energy law (along law x T)) ≤
    (s′ * energy law (λ r → along law x T̂ r + along law y Û r))
  energies x y = ≤-by 0≤D (trans (+-cong refl D≈) (solve 2 (λ a b → a :+ (b :+ (:- a)) := b) refl _ _))
    where
    a₀ b₀ â₀ b̂₀ r₀ q₀ : Fin _ → A
    a₀ = along law x T
    b₀ = along law y U
    â₀ = along law x T̂
    b̂₀ = along law y Û
    r₀ ρ = along law x T ρ - along law x T̂ ρ
    q₀ ρ = along law y U ρ - along law y Û ρ
    A₀ B₀ Â B̂ Er Eq m P D : A
    A₀ = energy law a₀
    B₀ = energy law b₀
    Â = energy law â₀
    B̂ = energy law b̂₀
    Er = energy law r₀
    Eq = energy law q₀
    m = inner law r₀ q₀
    P = energy law (λ ρ → â₀ ρ + b̂₀ ρ)
    D = (ρ * A₀) + ((- (s′ * Er)) + ((s′ * ((1# * B₀) - Eq)) + (- (s′ * (m + m)))))
    a≈ : A₀ ≈ (Â + Er)
    a≈ = split law φ {f = â₀} {g = a₀} (fit-linear law φ fitT x) (residual-orth law φ fitT x)
    b≈ : B₀ ≈ (B̂ + Eq)
    b≈ = split law φ {f = b̂₀} {g = b₀} (fit-linear law φ fitU y) (residual-orth law φ fitU y)
    B̂≈ : ((1# * B₀) - Eq) ≈ B̂
    B̂≈ = trans (+-cong (trans (*-identityˡ _) b≈) refl)
      (solve 2 (λ b e → (b :+ e) :+ (:- e) := b) refl B̂ Eq)
    D≈ : D ≈ ((s′ * P) - (s * A₀))
    D≈ = trans (+-cong (*-cong refl a≈) (+-cong refl (+-cong (*-cong refl B̂≈) refl)))
      (trans (solve 7 (λ ρ σ h g e m one →
            ρ :* (h :+ e) :+ ((:- (σ :* e)) :+ (σ :* g :+ (:- (σ :* (m :+ m)))))
            := σ :* (h :+ (g :+ ((:- m) :+ (:- m)))) :+ (:- ((σ :+ (:- ρ)) :* (h :+ e))))
          refl ρ s′ Â B̂ Er m 1#)
        (+-cong (*-cong refl (sym (pooled-energy law k n φ M unc x y))) (-‿cong (*-cong refl (sym a≈)))))
    d₁ : 0# ≤ ((ρ * A₀) - (1# * Er))
    d₁ = ≤-respʳ-≈ (+-cong refl (-‿cong (sym (*-identityˡ Er)))) (0≤- (withinT x))
    d₂ : 0# ≤ ((ρ′ * B₀) - Eq)
    d₂ = 0≤- (withinU y)
    0≤B : 0# ≤ B₀
    0≤B = energy-nonneg law b₀

    0≤D : 0# ≤ D
    0≤D D<0 = 0≤ρ′D ρ′D<0
      where
      rest : A
      rest = ((ρ * A₀) - (1# * Er)) + ((ρ′ * Er) + ((s′ * ((ρ′ * B₀) - Eq)) + ((s′ * s′) * B₀)))
      0≤rest : 0# ≤ rest
      0≤rest = 0≤+ d₁ (0≤+ (0≤* 0≤ρ′ (energy-nonneg law r₀)) (0≤+ (0≤* 0≤s′ d₂) (0≤* (0≤* 0≤s′ 0≤s′) 0≤B)))
      sum : (rest + (- D)) ≈ (s′ * (m + m))
      sum = solve 8 (λ ρ ρ′ A B e f m one → let σ = one :+ (:- ρ′) in
          ((ρ :* A :+ (:- (one :* e))) :+ (ρ′ :* e :+ (σ :* (ρ′ :* B :+ (:- f)) :+ (σ :* σ) :* B)))
          :+ (:- (ρ :* A :+ ((:- (σ :* e)) :+ (σ :* (one :* B :+ (:- f)) :+ (:- (σ :* (m :+ m)))))))
          := σ :* (m :+ m)) refl ρ ρ′ A₀ B₀ Er Eq m 1#
      0<2m : 0# < (m + m)
      0<2m = 0<*⇒0<ʳ (<-respʳ-≈ sum (0≤+0< 0≤rest (<0⇒0<- D<0))) 0≤s′
      0<m : 0# < m
      0<m = [ (λ h → h) , (λ h → h) ]′ (0<+⇒0<⊎0< 0<2m)
      0<ρ′ : 0# < ρ′
      0<ρ′ = 0<*⇒0<ˡ (<-≤-trans (pos-energy law r₀ q₀ 0<m) (withinU y)) 0≤B
      ρ′D<0 : (D * ρ′) < 0#
      ρ′D<0 = <-respʳ-≈ (zeroˡ ρ′) (*-mono-<-pos 0<ρ′ D<0)
      comb : A
      comb = energy law (λ r → (ρ′ * r₀ r) + ((- s′) * q₀ r))
      terms : A
      terms = (ρ′ * ((ρ * A₀) - (1# * Er))) + (comb + (s′ * (1# * ((ρ′ * B₀) - Eq))))
      0≤terms : 0# ≤ terms
      0≤terms = 0≤+ (0≤* 0≤ρ′ d₁) (0≤+ (energy-nonneg law _)
        (0≤* 0≤s′ (0≤* (<⇒≤ 0<1) d₂)))
      terms≈ : terms ≈ (D * ρ′)
      terms≈ = trans (+-cong refl (+-cong (energy-comb law ρ′ (- s′) r₀ q₀) refl))
        (solve 8 (λ ρ ρ′ A B e f m one → let σ = one :+ (:- ρ′) in
          ρ′ :* (ρ :* A :+ (:- (one :* e)))
          :+ (((ρ′ :* ρ′) :* e :+ (((:- σ) :* (:- σ)) :* f :+ ((ρ′ :* (:- σ)) :* m :+ (ρ′ :* (:- σ)) :* m)))
              :+ σ :* (one :* (ρ′ :* B :+ (:- f))))
          := (ρ :* A :+ ((:- (σ :* e)) :+ (σ :* (one :* B :+ (:- f)) :+ (:- (σ :* (m :+ m)))))) :* ρ′)
          refl ρ ρ′ A₀ B₀ Er Eq m 1#)
      0≤ρ′D : 0# ≤ (D * ρ′)
      0≤ρ′D = ≤-respʳ-≈ terms≈ 0≤terms

  le : ∀ x y → (s * full N x z₀) ≤ (s′ * pooled N x y)
  le x y = ≤-respˡ-≈ (*-cong refl (sym (full-θ law k n φ M N x)))
    (≤-by (0≤+ (0≤+ (0≤* 0≤s′ (posψ y)) (0≤* 0≤ρ (posθ x))) (0≤* (0≤fromℕ N) (0≤- (energies x y))))
      (solve 8 (λ σ ρ a b f A P one →
          (σ :+ (:- ρ)) :* (a :+ f :* A) :+ ((σ :* b :+ ρ :* a) :+ f :* (σ :* P :+ (:- ((σ :+ (:- ρ)) :* A))))
          := σ :* ((a :+ b) :+ f :* P))
        refl s′ ρ (form k Pθ x x) (form n Pψ y y) (fromℕ N) _ _ 1#))

  -- s′ − ρ may have either sign: z u ≤ v for z = (s′ − ρ)/s′
  sharp : (s * u) ≤ (s′ * v)
  sharp = ≤-respˡ-≈ s′zu (*-monoˡ 0≤s′ zu≤v)
    where
    i z : A
    i = s′ ⁻¹[ 0<⇒#0 0<s′ ]
    z = s * i
    s′i : (s′ * i) ≈ 1#
    s′i = ⁻¹-inverse _
    s′zu : (s′ * (z * u)) ≈ (s * u)
    s′zu = trans (solve 4 (λ σ s i u → σ :* ((s :* i) :* u) := (σ :* i) :* (s :* u)) refl s′ s i u)
      (trans (*-cong s′i refl) (*-identityˡ _))
    0≤u : 0# ≤ u
    0≤u = variance-nonneg law k n (pooled N) c u (pooled-zero law k n φ M N) varu
    0≤v : 0# ≤ v
    0≤v = variance-nonneg law k n (full N) c v full-zero varv
      where
      full-zero : full N (λ _ → 0#) z₀ ≈ 0#
      full-zero = trans (full-θ law k n φ M N (λ _ → 0#))
        (trans (+-cong (total-zero k (λ i → total-zero k (λ j → zeroʳ _)))
          (trans (*-cong refl (mean-zero law (λ r → trans (*-cong (total-zero k (λ i → zeroˡ _)) refl) (zeroˡ _))))
            (zeroʳ _)))
          (+-identityˡ 0#))
    zu≤v : (z * u) ≤ v
    zu≤v v<zu = [ 0≤v , positive-case ]′ (cotrans v<zu 0#)
      where
      positive-case : 0# < (z * u) → ⊥
      positive-case 0<zu = bound v<zu
        where
        0<z : 0# < z
        0<z = 0<*⇒0<ˡ 0<zu 0≤u
        le′ : (z * full N x z₀) ≤ pooled N x y
        le′ = ≤-respˡ-≈ (solve 3 (λ i s F → i :* (s :* F) := (s :* i) :* F) refl i s (full N x z₀))
          (≤-respʳ-≈ (trans (solve 3 (λ i σ p → i :* (σ :* p) := (σ :* i) :* p) refl i s′ (pooled N x y))
              (trans (*-cong s′i refl) (*-identityˡ _)))
            (*-monoˡ (<⇒≤ (0<⇒0<⁻¹ 0<s′ (0<⇒#0 0<s′))) (le x y)))
        bound : (z * u) ≤ v
        bound = ≤-respˡ-≈ (*-cong refl at)
          (sharper law k n (full N) c v z (pooled N x y) x z₀ (<⇒≤ 0<z) le′
            (after-scale law k n Pθ Pψ T U N z x z₀) varv)
