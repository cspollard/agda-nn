{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The arithmetic of Stats.Pairs.GaussProfileScale and
-- Stats.Pairs.GaussProfile, at the signed values.
--
--   half               t/2 + t/2 = t
--   cancel, cancel-neg a positive factor cancels
--   cross              S₀ = E S₁ and S₀′ = E S₁′ give S₀ S₁′ = S₁ S₀′
--   double-shift, term-shift   the exponent with b replaced by b − d
--   bound-low, bound-high      the exponent −S e^{2s} + n s is at most n c
--   above              1 + x + x ≥ x
--   quot-bound         q K ≥ n for every K ≥ n / q
--   mirror             quad n a q θ = quad n (−a) q (−θ)
--   apart              (S₀ + δ) S₁ = (S₁ + δ) S₀ with δ > 0 and S₀ < S₁
--                      is impossible
--
-- Route: as Stats.Pairs.GaussArithmetic, all over an abstract ordered field,
-- then at qbs's signed values.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussProfileArithmetic (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Core using (Op₁; Op₂)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

private
  module Arithmetic
    {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
    {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
    (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_) where

    open IsOrderedHeytingField F
    open import Data.Real.Abstract.Field.Properties F

    private
      CR : CommutativeRing a ℓ
      CR = record { isCommutativeRing = isCommutativeRing }

    open import Data.Real.Abstract.Solver.Ring CR

    private
      0<2 : 0# < (1# + 1#)
      0<2 = 0<+0< 0<1 0<1

      2#0 : (1# + 1#) # 0#
      2#0 = 0<⇒#0 0<2

    h : A
    h = (1# + 1#) ⁻¹[ 2#0 ]

    half : ∀ t → ((t * h) + (t * h)) ≈ t
    half t = trans
      (solve 2 (λ t h → t :* h :+ t :* h := t :* (h :* (con (+ 1) :+ con (+ 1)))) refl t h)
      (trans (*-cong refl (⁻¹-inverseˡ 2#0)) (*-identityʳ t))

    cancel : ∀ {x y p} → 0# < p → (x * p) ≈ (y * p) → x ≈ y
    cancel {x} {y} {p} 0<p e = trans (sym (undo x)) (trans (*-cong e refl) (undo y))
      where
      p#0 : p # 0#
      p#0 = 0<⇒#0 0<p
      undo : ∀ z → ((z * p) * (p ⁻¹[ p#0 ])) ≈ z
      undo z = trans (*-assoc z p _) (trans (*-cong refl (trans (*-comm p _) (⁻¹-inverseˡ p#0))) (*-identityʳ z))

    cancel-neg : ∀ {n d d′} → 0# < n → (- (n * d)) ≈ (- (n * d′)) → d ≈ d′
    cancel-neg {n} {d} {d′} 0<n e = cancel 0<n (trans (flip d) (trans (-‿cong e) (sym (flip d′))))
      where
      flip : ∀ d → (d * n) ≈ (- (- (n * d)))
      flip d = solve 2 (λ n d → d :* n := :- (:- (n :* d))) refl n d

    cross : ∀ {s₀ s₁ s₀′ s₁′ E E′} → s₀ ≈ (E * s₁) → s₀′ ≈ (E′ * s₁′) → E ≈ E′ → (s₀ * s₁′) ≈ (s₁ * s₀′)
    cross {s₀} {s₁} {s₀′} {s₁′} {E} {E′} p q e = trans (*-cong p refl) (trans
      (solve 3 (λ E s s′ → (E :* s) :* s′ := s :* (E :* s′)) refl E s₁ s₁′)
      (*-cong refl (trans (*-cong e refl) (sym q))))

    double-shift : ∀ b d → (- ((b + (- d)) + (b + (- d)))) ≈ ((- (b + b)) + (d + d))
    double-shift = solve 2 (λ b d → :- ((b :+ (:- d)) :+ (b :+ (:- d))) := (:- (b :+ b)) :+ (d :+ d)) refl

    term-shift : ∀ n s₀ s₁ E D b d → s₀ ≈ (D * s₁) →
      ((- (s₁ * (E * D))) + (- (n * (b + (- d))))) ≈ ((n * d) + ((- (s₀ * E)) + (- (n * b))))
    term-shift n s₀ s₁ E D b d e = trans
      (solve 6 (λ n s E D b d → (:- (s :* (E :* D))) :+ (:- (n :* (b :+ (:- d))))
        := n :* d :+ ((:- ((D :* s) :* E)) :+ (:- (n :* b)))) refl n s₁ E D b d)
      (+-cong refl (+-cong (-‿cong (*-cong (sym e) refl)) refl))

    private
      diff≥0 : ∀ {x y} → x ≤ y → 0# ≤ (y + (- x))
      diff≥0 {x} {y} q = ≤-respˡ-≈ (-‿inverseʳ x) (+-mono-≤ (- x) q)

      prod≥0 : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x * y)
      prod≥0 {x} {y} p q = ≤-respˡ-≈ (zeroˡ y) (*-mono-≤-nonneg q p)

      neg-nonpos : ∀ {x} → 0# ≤ x → (- x) ≤ 0#
      neg-nonpos {x} p = ≤-respʳ-≈ (solve 0 (:- con (+ 0) := con (+ 0)) refl) (-‿anti-≤ p)

    bound-low : ∀ n s c q E → 0# ≤ n → 0# ≤ q → 0# ≤ E → s ≤ c →
      ((- (q * E)) + (- (n * (- s)))) ≤ (n * c)
    bound-low n s c q E 0≤n 0≤q 0≤E s≤c = ≤-respʳ-≈ (+-identityˡ _)
      (+-mono-≤-≤ (neg-nonpos (prod≥0 0≤q 0≤E))
        (≤-respˡ-≈ (solve 2 (λ n s → s :* n := :- (n :* (:- s))) refl n s)
          (≤-respʳ-≈ (*-comm c n) (*-mono-≤-nonneg 0≤n s≤c))))

    bound-high : ∀ n s c q K G → 0# ≤ n → n ≤ (q * K) → (s + (- c)) ≤ G → 0# ≤ (s + (- c)) →
      ((- (q * (K * G))) + (- (n * (- s)))) ≤ (n * c)
    bound-high n s c q K G 0≤n n≤qK u≤G 0≤u =
      ≤-respʳ-≈ (solve 3 (λ n s c → (:- (n :* (s :+ (:- c)))) :+ (:- (n :* (:- s))) := n :* c) refl n s c)
        (+-mono-≤ (- (n * (- s))) (-‿anti-≤ (≤-respʳ-≈ (*-assoc q K G) big)))
      where
      big : (n * (s + (- c))) ≤ ((q * K) * G)
      big = ≤-trans (≤-respˡ-≈ (*-comm _ _) (≤-respʳ-≈ (*-comm _ _) (*-mono-≤-nonneg 0≤n u≤G)))
        (*-mono-≤-nonneg (≤-trans 0≤u u≤G) n≤qK)

    quot-bound : ∀ n q → 0# ≤ n → 0# < q → Σ[ c ∈ A ] (0# ≤ c) × (∀ K → c ≤ K → n ≤ (q * K))
    quot-bound n q 0≤n 0<q = c , 0≤c , (λ K c≤K → ≤-respˡ-≈ cq (≤-respʳ-≈ (*-comm K q)
      (*-mono-≤-nonneg (<⇒≤ 0<q) c≤K)))
      where
      q#0 : q # 0#
      q#0 = 0<⇒#0 0<q
      i c : A
      i = q ⁻¹[ q#0 ]
      c = n * i
      cq : (c * q) ≈ n
      cq = trans (*-assoc n i q) (trans (*-cong refl (⁻¹-inverseˡ q#0)) (*-identityʳ n))
      -- c < 0 would make n = c q negative
      0≤c : 0# ≤ c
      0≤c c<0 = 0≤n (<-respˡ-≈ cq (<-respʳ-≈ (zeroˡ q) (*-mono-<-pos 0<q c<0)))

    split-double : ∀ s c → (s + s) ≈ ((c + c) + ((s + (- c)) + (s + (- c))))
    split-double = solve 2 (λ s c → s :+ s := (c :+ c) :+ ((s :+ (:- c)) :+ (s :+ (:- c)))) refl

    neg-double : ∀ b → (- (b + b)) ≈ ((- b) + (- b))
    neg-double = solve 1 (λ b → :- (b :+ b) := (:- b) :+ (:- b)) refl

    neg-neg : ∀ b → b ≈ (- (- b))
    neg-neg = solve 1 (λ b → b := :- (:- b)) refl

    nonneg-diff : ∀ {x y} → x ≤ y → 0# ≤ (y + (- x))
    nonneg-diff = diff≥0

    sum≥0 : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x + y)
    sum≥0 = 0≤+0≤

    above : ∀ x → 0# ≤ x → x ≤ (1# + (x + x))
    above x 0≤x = ≤-respʳ-≈ (solve 1 (λ x → (con (+ 1) :+ x) :+ x := con (+ 1) :+ (x :+ x)) refl x)
      (y≤x+y (0≤+0≤ (<⇒≤ 0<1) 0≤x))
      where
      y≤x+y : ∀ {y z} → 0# ≤ z → y ≤ (z + y)
      y≤x+y {y} {z} p = ≤-respʳ-≈ (+-comm y z) (x≤x+y p)

    quad : A → A → A → A → A
    quad n a q θ = (((n * θ) * θ) + (- ((a + a) * θ))) + q

    mirror : ∀ n a q θ → quad n a q θ ≈ quad n (- a) q (- θ)
    mirror = solve 4 (λ n a q t → ((n :* t) :* t :+ (:- ((a :+ a) :* t))) :+ q
      := ((n :* (:- t)) :* (:- t) :+ (:- (((:- a) :+ (:- a)) :* (:- t)))) :+ q) refl

    apart : ∀ {s₀ s₁ u v δ} → s₀ ≈ (u + δ) → s₁ ≈ (v + δ) → (s₀ * v) ≈ (s₁ * u) → 0# < δ → u < v → ⊥
    apart {s₀} {s₁} {u} {v} {δ} p q e 0<δ u<v = irrefl (sym same) (*-mono-<-pos 0<δ u<v)
      where
      split : ∀ x y → ((x + δ) * y) ≈ ((x * y) + (y * δ))
      split x y = solve 3 (λ x y d → (x :+ d) :* y := x :* y :+ y :* d) refl x y δ

      same : (v * δ) ≈ (u * δ)
      same = +-cancel (u * v) (trans (sym (split u v)) (trans (*-cong (sym p) refl) (trans e
        (trans (*-cong q refl) (trans (split v u) (+-cong (*-comm v u) refl))))))
        where
        +-cancel : ∀ z {x y} → (z + x) ≈ (z + y) → x ≈ y
        +-cancel z {x} {y} e′ = trans (sym (undo x)) (trans (+-cong refl e′) (undo y))
          where
          undo : ∀ w → ((- z) + (z + w)) ≈ w
          undo w = solve 2 (λ z w → (:- z) :+ (z :+ w) := w) refl z w

------------------------------------------------------------------------
-- At the signed values

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S)
open SignedOrderTotal lem₁ using (_<S_; _≤S_; ≤S-stable; ≤S⇒≯S)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open import Stats.Pairs.GaussArithmetic lem₁ using (quad)

private
  module Ar = Arithmetic F

  to≤ : ∀ {x y} → (y <S x → ⊥) → x ≤S y
  to≤ p = ≤S-stable p

  from≤ : ∀ {x y} → x ≤S y → y <S x → ⊥
  from≤ p = ≤S⇒≯S p

halve : ∀ t → Σ[ d ∈ Sg ] (d +S d) ≃ t
halve t = (t *S Ar.h) , Ar.half t

cancel : ∀ {x y p} → 0S <S p → (x *S p) ≃ (y *S p) → x ≃ y
cancel {x} {y} {p} = Ar.cancel {x} {y} {p}

cancel-neg : ∀ {n d d′} → 0S <S n → (-S (n *S d)) ≃ (-S (n *S d′)) → d ≃ d′
cancel-neg {n} {d} {d′} = Ar.cancel-neg {n} {d} {d′}

cross : ∀ {s₀ s₁ s₀′ s₁′ E E′} → s₀ ≃ (E *S s₁) → s₀′ ≃ (E′ *S s₁′) → E ≃ E′ → (s₀ *S s₁′) ≃ (s₁ *S s₀′)
cross {s₀} {s₁} {s₀′} {s₁′} {E} {E′} = Ar.cross {s₀} {s₁} {s₀′} {s₁′} {E} {E′}

double-shift : ∀ b d → (-S ((b +S (-S d)) +S (b +S (-S d)))) ≃ ((-S (b +S b)) +S (d +S d))
double-shift b d = Ar.double-shift b d

term-shift : ∀ n s₀ s₁ E D b d → s₀ ≃ (D *S s₁) →
  ((-S (s₁ *S (E *S D))) +S (-S (n *S (b +S (-S d))))) ≃ ((n *S d) +S ((-S (s₀ *S E)) +S (-S (n *S b))))
term-shift n s₀ s₁ E D b d = Ar.term-shift n s₀ s₁ E D b d

bound-low : ∀ n s c q E → 0S ≤S n → 0S ≤S q → 0S ≤S E → s ≤S c → ((-S (q *S E)) +S (-S (n *S (-S s)))) ≤S (n *S c)
bound-low n s c q E a b d f = to≤ (Ar.bound-low n s c q E (from≤ a) (from≤ b) (from≤ d) (from≤ f))

bound-high : ∀ n s c q K G → 0S ≤S n → n ≤S (q *S K) → (s +S (-S c)) ≤S G → 0S ≤S (s +S (-S c)) →
  ((-S (q *S (K *S G))) +S (-S (n *S (-S s)))) ≤S (n *S c)
bound-high n s c q K G a b d f = to≤ (Ar.bound-high n s c q K G (from≤ a) (from≤ b) (from≤ d) (from≤ f))

above : ∀ x → 0S ≤S x → x ≤S (1S +S (x +S x))
above x p = to≤ (Ar.above x (from≤ p))

mirror : ∀ n a q θ → quad n a q θ ≃ quad n (-S a) q (-S θ)
mirror n a q θ = Ar.mirror n a q θ

apart : ∀ {s₀ s₁ u v δ} → s₀ ≃ (u +S δ) → s₁ ≃ (v +S δ) → (s₀ *S v) ≃ (s₁ *S u) → 0S <S δ → u <S v → ⊥
apart {s₀} {s₁} {u} {v} {δ} = Ar.apart {s₀} {s₁} {u} {v} {δ}

quot-bound : ∀ n q → 0S ≤S n → 0S <S q → Σ[ c ∈ Sg ] (0S ≤S c) × (∀ K → c ≤S K → n ≤S (q *S K))
quot-bound n q 0≤n 0<q = let c , 0≤c , up = Ar.quot-bound n q (from≤ 0≤n) 0<q
  in c , to≤ 0≤c , λ K c≤K → to≤ (up K (from≤ c≤K))

split-double : ∀ s c → (s +S s) ≃ ((c +S c) +S ((s +S (-S c)) +S (s +S (-S c))))
split-double s c = Ar.split-double s c

neg-double : ∀ b → (-S (b +S b)) ≃ ((-S b) +S (-S b))
neg-double b = Ar.neg-double b

neg-neg : ∀ b → b ≃ (-S (-S b))
neg-neg b = Ar.neg-neg b

nonneg-diff : ∀ {x y} → x ≤S y → 0S ≤S (y +S (-S x))
nonneg-diff p = to≤ (Ar.nonneg-diff (from≤ p))

sum≥0 : ∀ {x y} → 0S ≤S x → 0S ≤S y → 0S ≤S (x +S y)
sum≥0 p q = to≤ (Ar.sum≥0 (from≤ p) (from≤ q))
