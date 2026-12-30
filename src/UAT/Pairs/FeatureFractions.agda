{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Exact fractions in an ordered field, decided by computing with ℕ
--
--   Frac p m d   stands for (p − m) / (1 + d)
--   V            an element of the field with a fraction equal to it.  The
--                element is written as usual, so a term of the field built
--                with +V, *V, −V and Σ₂ has the element asked for
--   Le , Eqv     a comparison that evaluates to true; le and eq turn it into ≤ and ≈
--
-- Only ℕ is evaluated (by Agda's built-in arithmetic), never an element of the
-- field, so large denominators cost nothing and no ring solver is needed.
--
-- V has no eta, its sum and product are given by copatterns, and Le and Eqv are
-- records over the two elements.  Without this, comparing two mentions of one
-- statement computes fractions with variables in them and exhausts the heap.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
module UAT.Pairs.FeatureFractions
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Bool.Base using (Bool; true; false; T; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≡ᵇ_; _≤ᵇ_)
open import Data.Nat.Properties using (≤ᵇ⇒≤; ≡ᵇ⇒≡)
open import Data.Unit.Base using (tt)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; fromℕ-+; fromℕ-mono-≤)
open import Data.Real.Abstract.Field.Modulus F using (fromℕ-*)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
import Data.Real.Abstract.Solver.Ring

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; con; _:+_; _:*_; :-_; _:=_)

infix 7 _/_-_

record Frac : Set where
  constructor _/_-_
  field
    den pos neg : ℕ

⟦_⟧ : Frac → A
⟦ d / p - m ⟧ = (fromℕ p + (- fromℕ m)) * 1/[1+ d ]

-- cancel between the two parts, to keep the numbers small
norm : ℕ → ℕ → ℕ → Frac
norm d p m = d / p ∸ m - (m ∸ p)

norm-value : ∀ p m → (fromℕ (p ∸ m) + (- fromℕ (m ∸ p))) ≈ (fromℕ p + (- fromℕ m))
norm-value zero    zero    = refl
norm-value zero    (suc m) = refl
norm-value (suc p) zero    = refl
norm-value (suc p) (suc m) = trans (norm-value p m) (sym cancel)
  where
  cancel : ((1# + fromℕ p) + (- (1# + fromℕ m))) ≈ (fromℕ p + (- fromℕ m))
  cancel = trans (solve 3 (λ o x y → (o :+ x) :+ (:- (o :+ y)) := (x :+ (:- y)) :+ (o :+ (:- o))) refl 1# (fromℕ p) (fromℕ m))
    (trans (+-cong refl (-‿inverseʳ 1#)) (+-identityʳ _))

norm-sound : ∀ d p m → ⟦ norm d p m ⟧ ≈ ⟦ d / p - m ⟧
norm-sound d p m = *-cong (norm-value p m) refl

private
  num : ℕ → A
  num d = fromℕ (suc d)

  -- the denominator of a product; suc (d ⊠ e) is suc d * suc e by definition
  _⊠_ : ℕ → ℕ → ℕ
  d ⊠ e = e ℕ.+ d ℕ.* suc e

  num-⊠ : ∀ d e → num (d ⊠ e) ≈ (num d * num e)
  num-⊠ d e = fromℕ-* (suc d) (suc e)

  inv-⊠ : ∀ d e → 1/[1+ d ⊠ e ] ≈ (1/[1+ d ] * 1/[1+ e ])
  inv-⊠ d e = trans (sym (*-identityʳ _)) (trans (*-cong refl (sym one)) (trans (sym (*-assoc _ _ _))
      (trans (*-cong (trans (*-comm _ _) (1/[1+]-inverse (d ⊠ e))) refl) (*-identityˡ _))))
    where
    one : (num (d ⊠ e) * (1/[1+ d ] * 1/[1+ e ])) ≈ 1#
    one = trans (*-cong (num-⊠ d e) refl) (trans (solve 4 (λ n m i j → (n :* m) :* (i :* j) := (n :* i) :* (m :* j)) refl
        (num d) (num e) 1/[1+ d ] 1/[1+ e ])
      (trans (*-cong (1/[1+]-inverse d) (1/[1+]-inverse e)) (*-identityˡ 1#)))

  widenˡ : ∀ x d e → (x * 1/[1+ d ]) ≈ ((x * num e) * 1/[1+ d ⊠ e ])
  widenˡ x d e = sym (trans (*-cong refl (inv-⊠ d e)) (trans
    (solve 4 (λ x m i j → (x :* m) :* (i :* j) := (x :* i) :* (m :* j)) refl x (num e) 1/[1+ d ] 1/[1+ e ])
    (trans (*-cong refl (1/[1+]-inverse e)) (*-identityʳ _))))

  widenʳ : ∀ x d e → (x * 1/[1+ e ]) ≈ ((x * num d) * 1/[1+ d ⊠ e ])
  widenʳ x d e = sym (trans (*-cong refl (inv-⊠ d e)) (trans
    (solve 4 (λ x n i j → (x :* n) :* (i :* j) := (x :* j) :* (n :* i)) refl x (num d) 1/[1+ d ] 1/[1+ e ])
    (trans (*-cong refl (1/[1+]-inverse d)) (*-identityʳ _))))

  cross : ∀ x d y e → fromℕ (x ℕ.* suc e ℕ.+ y ℕ.* suc d) ≈ ((fromℕ x * num e) + (fromℕ y * num d))
  cross x d y e = trans (fromℕ-+ (x ℕ.* suc e) (y ℕ.* suc d)) (+-cong (fromℕ-* x (suc e)) (fromℕ-* y (suc d)))

------------------------------------------------------------------------
-- The operations

addSame addCross _⊕_ _⊗_ : Frac → Frac → Frac
addSame  (d / p - m) (e / q - n) = norm d (p ℕ.+ q) (m ℕ.+ n)
addCross (d / p - m) (e / q - n) = norm (d ⊠ e) (p ℕ.* suc e ℕ.+ q ℕ.* suc d) (m ℕ.* suc e ℕ.+ n ℕ.* suc d)
x ⊕ y = if Frac.den x ≡ᵇ Frac.den y then addSame x y else addCross x y
(d / p - m) ⊗ (e / q - n) = norm (d ⊠ e) (p ℕ.* q ℕ.+ m ℕ.* n) (p ℕ.* n ℕ.+ m ℕ.* q)

⊖_ : Frac → Frac
⊖ (d / p - m) = d / m - p

private
  addCross-sound : ∀ x y → (⟦ x ⟧ + ⟦ y ⟧) ≈ ⟦ addCross x y ⟧
  addCross-sound (d / p - m) (e / q - n) = sym (trans (norm-sound (d ⊠ e) (p ℕ.* suc e ℕ.+ q ℕ.* suc d) (m ℕ.* suc e ℕ.+ n ℕ.* suc d)) (trans
    (*-cong (+-cong (cross p d q e) (-‿cong (cross m d n e))) refl)
    (trans (solve 7 (λ p m q n e d i → ((p :* e :+ q :* d) :+ (:- (m :* e :+ n :* d))) :* i :=
        ((p :+ (:- m)) :* e) :* i :+ ((q :+ (:- n)) :* d) :* i) refl
        (fromℕ p) (fromℕ m) (fromℕ q) (fromℕ n) (num e) (num d) 1/[1+ d ⊠ e ])
      (+-cong (sym (widenˡ _ d e)) (sym (widenʳ _ d e))))))

  addSame-sound : ∀ x y → Frac.den x ≡ Frac.den y → (⟦ x ⟧ + ⟦ y ⟧) ≈ ⟦ addSame x y ⟧
  addSame-sound (d / p - m) (.d / q - n) ≡.refl = sym (trans (norm-sound d (p ℕ.+ q) (m ℕ.+ n)) (trans
    (*-cong (+-cong (fromℕ-+ p q) (-‿cong (fromℕ-+ m n))) refl)
    (solve 5 (λ p q m n i → ((p :+ q) :+ (:- (m :+ n))) :* i := (p :+ (:- m)) :* i :+ (q :+ (:- n)) :* i) refl
      (fromℕ p) (fromℕ q) (fromℕ m) (fromℕ n) 1/[1+ d ])))

  choose : ∀ x y b → (T b → Frac.den x ≡ Frac.den y) → (⟦ x ⟧ + ⟦ y ⟧) ≈ ⟦ if b then addSame x y else addCross x y ⟧
  choose x y true  same = addSame-sound x y (same tt)
  choose x y false same = addCross-sound x y

⊕-sound : ∀ x y → (⟦ x ⟧ + ⟦ y ⟧) ≈ ⟦ x ⊕ y ⟧
⊕-sound x y = choose x y _ (≡ᵇ⇒≡ _ _)

⊗-sound : ∀ x y → (⟦ x ⟧ * ⟦ y ⟧) ≈ ⟦ x ⊗ y ⟧
⊗-sound (d / p - m) (e / q - n) = sym (trans (norm-sound (d ⊠ e) (p ℕ.* q ℕ.+ m ℕ.* n) (p ℕ.* n ℕ.+ m ℕ.* q)) (trans
  (*-cong (+-cong (both p q m n) (-‿cong (both p n m q))) (inv-⊠ d e))
  (solve 6 (λ p m q n i j → ((p :* q :+ m :* n) :+ (:- (p :* n :+ m :* q))) :* (i :* j) :=
    ((p :+ (:- m)) :* i) :* ((q :+ (:- n)) :* j)) refl (fromℕ p) (fromℕ m) (fromℕ q) (fromℕ n) 1/[1+ d ] 1/[1+ e ])))
  where
  both : ∀ x y z w → fromℕ (x ℕ.* y ℕ.+ z ℕ.* w) ≈ ((fromℕ x * fromℕ y) + (fromℕ z * fromℕ w))
  both x y z w = trans (fromℕ-+ (x ℕ.* y) (z ℕ.* w)) (+-cong (fromℕ-* x y) (fromℕ-* z w))

⊖-sound : ∀ x → (- ⟦ x ⟧) ≈ ⟦ ⊖ x ⟧
⊖-sound (d / p - m) = solve 3 (λ p m i → :- ((p :+ (:- m)) :* i) := (m :+ (:- p)) :* i) refl (fromℕ p) (fromℕ m) 1/[1+ d ]

------------------------------------------------------------------------
-- Comparison

_≤?ᶠ_ _≟ᶠ_ : Frac → Frac → Bool
(d / p - m) ≤?ᶠ (e / q - n) = (p ℕ.* suc e ℕ.+ n ℕ.* suc d) ≤ᵇ (q ℕ.* suc d ℕ.+ m ℕ.* suc e)
x ≟ᶠ y = (x ≤?ᶠ y) ∧ (y ≤?ᶠ x)

≤-sound : ∀ x y → T (x ≤?ᶠ y) → ⟦ x ⟧ ≤ ⟦ y ⟧
≤-sound (d / p - m) (e / q - n) t = ≤-respˡ-≈ (sym (widenˡ _ d e)) (≤-respʳ-≈ (sym (widenʳ _ d e))
  (*-mono-≤-nonneg (<⇒≤ (0<1/[1+] (d ⊠ e))) parts))
  where
  P M Q N D E c : A
  P = fromℕ p
  M = fromℕ m
  Q = fromℕ q
  N = fromℕ n
  D = num d
  E = num e
  c = (- (M * E)) + (- (N * D))
  sums : ((P * E) + (N * D)) ≤ ((Q * D) + (M * E))
  sums = ≤-respˡ-≈ (cross p d n e) (≤-respʳ-≈ (cross q e m d) (fromℕ-mono-≤ {p ℕ.* suc e ℕ.+ n ℕ.* suc d} {q ℕ.* suc d ℕ.+ m ℕ.* suc e} (≤ᵇ⇒≤ _ _ t)))
  parts : ((P + (- M)) * E) ≤ ((Q + (- N)) * D)
  parts = ≤-respˡ-≈ (solve 5 (λ p m n d e → (p :* e :+ n :* d) :+ ((:- (m :* e)) :+ (:- (n :* d))) := (p :+ (:- m)) :* e) refl P M N D E)
    (≤-respʳ-≈ (solve 5 (λ q m n d e → (q :* d :+ m :* e) :+ ((:- (m :* e)) :+ (:- (n :* d))) := (q :+ (:- n)) :* d) refl Q M N D E)
      (+-mono-≤ c sums))

------------------------------------------------------------------------
-- Elements of the field with their fractions

infixl 6 _+V_ _-V_
infixl 7 _*V_
infix  8 negV_

-- no eta: elements with variables are compared as written, not by their fractions
record V : Set (a ⊔ˡ ℓ) where
  no-eta-equality
  constructor mkV
  field
    val  : A
    frac : Frac
    same : val ≈ ⟦ frac ⟧

open V public

-- by copatterns, so that a sum or product is compared by its two terms; computing
-- the fractions of a term with variables in order to compare it does not end
_+V_ _*V_ : V → V → V
val  (x +V y) = val x + val y
frac (x +V y) = frac x ⊕ frac y
same (x +V y) = trans (+-cong (same x) (same y)) (⊕-sound (frac x) (frac y))
val  (x *V y) = val x * val y
frac (x *V y) = frac x ⊗ frac y
same (x *V y) = trans (*-cong (same x) (same y)) (⊗-sound (frac x) (frac y))

negV_ : V → V
val  (negV x) = - val x
frac (negV x) = ⊖ frac x
same (negV x) = trans (-‿cong (same x)) (⊖-sound (frac x))

_-V_ : V → V → V
x -V y = x +V (negV y)

lit : Frac → V
lit p = mkV ⟦ p ⟧ p refl

private
  unit : ∀ x → x ≈ ((x + (- 0#)) * 1/[1+ 0 ])
  unit x = sym (trans (*-cong (trans (+-cong refl minus0) (+-identityʳ x)) one) (*-identityʳ x))
    where
    minus0 : (- 0#) ≈ 0#
    minus0 = trans (sym (+-identityˡ _)) (-‿inverseʳ 0#)
    one : 1/[1+ 0 ] ≈ 1#
    one = trans (sym (*-identityˡ _)) (trans (*-cong (sym (+-identityʳ 1#)) refl) (1/[1+]-inverse 0))

natV : ℕ → V
natV n = mkV (fromℕ n) (0 / n - 0) (unit (fromℕ n))

0V 1V ½V : V
0V = mkV 0# (0 / 0 - 0) (unit 0#)
1V = mkV 1# (0 / 1 - 0) (trans (sym (+-identityʳ 1#)) (unit (fromℕ 1)))
½V = mkV 1/[1+ 1 ] (1 / 1 - 0) (sym (trans (*-cong inner refl) (*-identityˡ _)))
  where
  inner : (fromℕ 1 + (- 0#)) ≈ 1#
  inner = trans (+-cong (+-identityʳ 1#) (trans (sym (+-identityˡ _)) (-‿inverseʳ 0#))) (+-identityʳ 1#)

-- n / (1 + d) for any x written so
ratioV : (x : A) (n d : ℕ) → x ≈ (fromℕ n * 1/[1+ d ]) → V
ratioV x n d e = mkV x (d / n - 0) (trans e (*-cong (sym (trans (+-cong refl minus0) (+-identityʳ _))) refl))
  where
  minus0 : (- 0#) ≈ 0#
  minus0 = trans (sym (+-identityˡ _)) (-‿inverseʳ 0#)

Σ₂ : (Fin 2 → V) → V
Σ₂ f = f zero +V (f (suc zero) +V 0V)

------------------------------------------------------------------------
-- Deciding.  The results are records over the two elements: two mentions of one
-- are compared by the elements, without evaluating anything

record Le (x y : V) : Set where
  constructor le!
  field
    holds : T (frac x ≤?ᶠ frac y)

record Eqv (x y : V) : Set where
  constructor eq!
  field
    holds : T (frac x ≟ᶠ frac y)

∧ˡ : ∀ {x y} → T (x ∧ y) → T x
∧ˡ {true} _ = tt

∧ʳ : ∀ {x y} → T (x ∧ y) → T y
∧ʳ {true} t = t

le : ∀ {x y} → Le x y → val x ≤ val y
le {x} {y} (le! t) = ≤-respˡ-≈ (sym (same x)) (≤-respʳ-≈ (sym (same y)) (≤-sound (frac x) (frac y) t))

eq : ∀ {x y} → Eqv x y → val x ≈ val y
eq {x} {y} (eq! t) = ≤-antisym (le {x} {y} (le! (∧ˡ t))) (le {y} {x} (le! (∧ʳ {frac x ≤?ᶠ frac y} t)))

-- a test on every value
all₂ : (Fin 2 → Bool) → Bool
all₂ f = f zero ∧ f (suc zero)

at : ∀ {f} → T (all₂ f) → ∀ i → T (f i)
at     t zero       = ∧ˡ t
at {f} t (suc zero) = ∧ʳ {f zero} t
