{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- What grows with the sizes: the proofs of Capacity and LargeSize of
-- UAT.Pairs.ScalingStatements.
--
--   total-…     finite sums: order, one term, exchange of two sums
--   form-…      a form with a matrix V + c Σₑ βₑ βₑᵀ
--   capacity    M ⟨βₑ , G βₑ⟩ ≤ 1 for each of the d vectors βₑ: at
--               x = G βₑ the term e alone of H M is M ⟨βₑ , G βₑ⟩²
--   large-size  cancel N
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.ScalingSizes
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Function.Base using (_∘_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; 0<fromℕ-suc; fromℕ-+)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤-≤; +-mono-≤ˡ;
  *-mono-≤-nonneg; *-mono-<-pos; 0<*⇒0<ʳ; square-nonneg)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Vector; Matrix; form; apply; trace; _⊗_)
open import UAT.Pairs.Floor F L using (0≤+; total-cong; total-+; total-*ˡ; total-zero; total-nonneg)
open import UAT.Pairs.ScalingStatements F L using (Capacity; LargeSize)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; _:=_)

------------------------------------------------------------------------
-- Order

*-monoˡ : ∀ {x y c} → 0# ≤ c → x ≤ y → (c * x) ≤ (c * y)
*-monoˡ {x} {y} {c} 0≤c h = ≤-respˡ-≈ (*-comm x c) (≤-respʳ-≈ (*-comm y c) (*-mono-≤-nonneg 0≤c h))

≤-addʳ : ∀ x {d} → 0# ≤ d → x ≤ (x + d)
≤-addʳ x h = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x h)

------------------------------------------------------------------------
-- Finite sums

total-mono : ∀ n {f g : Fin n → A} → (∀ i → f i ≤ g i) → total n f ≤ total n g
total-mono zero    h = ≤-refl
total-mono (suc n) h = +-mono-≤-≤ (h zero) (total-mono n (h ∘ suc))

total-term : ∀ n {f : Fin n → A} → (∀ i → 0# ≤ f i) → ∀ i → f i ≤ total n f
total-term (suc n) h zero    = ≤-addʳ _ (total-nonneg n (h ∘ suc))
total-term (suc n) h (suc i) = ≤-trans (total-term n (h ∘ suc) i)
  (≤-respˡ-≈ (+-identityˡ _) (+-mono-≤-≤ (h zero) ≤-refl))

total-*ʳ : ∀ n c (f : Fin n → A) → total n (λ i → f i * c) ≈ (total n f * c)
total-*ʳ n c f = trans (total-cong n (λ i → *-comm (f i) c)) (trans (total-*ˡ n c f) (*-comm c _))

total-swap : ∀ m n (f : Fin m → Fin n → A) →
  total m (λ i → total n (λ j → f i j)) ≈ total n (λ j → total m (λ i → f i j))
total-swap zero    n f = sym (total-zero n (λ _ → refl))
total-swap (suc m) n f = trans (+-cong refl (total-swap m n (f ∘ suc))) (sym (total-+ n (f zero) _))

total-ones : ∀ n → total n (λ _ → 1#) ≈ fromℕ n
total-ones zero    = refl
total-ones (suc n) = +-cong refl (total-ones n)

total-*-total : ∀ m n (f : Fin m → A) (g : Fin n → A) →
  (total m f * total n g) ≈ total m (λ i → total n (λ j → f i * g j))
total-*-total m n f g = trans (sym (total-*ʳ m (total n g) f))
  (total-cong m (λ i → sym (total-*ˡ n (f i) g)))

------------------------------------------------------------------------
-- Sums of two indices

sum₂ : ∀ p → (Fin p → Fin p → A) → A
sum₂ p f = total p (λ i → total p (λ j → f i j))

module _ (p : ℕ) where

  sum₂-cong : ∀ {f g : Matrix p} → (∀ i j → f i j ≈ g i j) → sum₂ p f ≈ sum₂ p g
  sum₂-cong h = total-cong p (λ i → total-cong p (h i))

  sum₂-+ : ∀ (f g : Matrix p) → sum₂ p (λ i j → f i j + g i j) ≈ (sum₂ p f + sum₂ p g)
  sum₂-+ f g = trans (total-cong p (λ i → total-+ p (f i) (g i))) (total-+ p _ _)

  sum₂-*ˡ : ∀ c (f : Matrix p) → sum₂ p (λ i j → c * f i j) ≈ (c * sum₂ p f)
  sum₂-*ˡ c f = trans (total-cong p (λ i → total-*ˡ p c (f i))) (total-*ˡ p c _)

  sum₂-total : ∀ d (f : Fin d → Matrix p) →
    sum₂ p (λ i j → total d (λ e → f e i j)) ≈ total d (λ e → sum₂ p (f e))
  sum₂-total d f = trans (total-cong p (λ i → total-swap p d (λ j e → f e i j)))
    (total-swap p d (λ i e → total p (λ j → f e i j)))

------------------------------------------------------------------------
-- Capacity

private
  regroup₁ : ∀ x v m s y → ((x * (v + (m * s))) * y) ≈ (((x * v) * y) + (m * ((x * s) * y)))
  regroup₁ = solve 5 (λ x v m s y → (x :* (v :+ (m :* s))) :* y := ((x :* v) :* y) :+ (m :* ((x :* s) :* y))) refl

  regroup₂ : ∀ x b c y → ((x * (b * c)) * y) ≈ ((x * b) * (c * y))
  regroup₂ = solve 4 (λ x b c y → (x :* (b :* c)) :* y := (x :* b) :* (c :* y)) refl

  regroup₃ : ∀ v m s g → ((v + (m * s)) * g) ≈ ((v * g) + (m * (s * g)))
  regroup₃ = solve 4 (λ v m s g → (v :+ (m :* s)) :* g := (v :* g) :+ (m :* (s :* g))) refl

  regroup₄ : ∀ v m k s → (v + ((m + k) * s)) ≈ ((v + (m * s)) + (k * s))
  regroup₄ = solve 4 (λ v m k s → v :+ ((m :+ k) :* s) := (v :+ (m :* s)) :+ (k :* s)) refl

  regroup₅ : ∀ m t k s → (m * (t + (k * s))) ≈ ((m * t) + (k * (m * s)))
  regroup₅ = solve 4 (λ m t k s → m :* (t :+ (k :* s)) := (m :* t) :+ (k :* (m :* s))) refl

  at-most-one : ∀ m t → 0# ≤ m → 0# ≤ t → (m * (t * t)) ≤ t → (m * t) ≤ 1#
  at-most-one m t 0≤m 0≤t h 1<mt = h (<-respʳ-≈ (*-assoc m t t) (<-respˡ-≈ (*-identityˡ t)
      (*-mono-<-pos (0<*⇒0<ʳ (<-trans 0<1 1<mt) 0≤m) 1<mt)))

capacity : Capacity
capacity p d V G β V⪰0 Gsym G⪰0 M bound more =
  ≤-respˡ-≈ (sym split) (+-mono-≤ˡ _ (≤-respʳ-≈ (*-comm (fromℕ more) (fromℕ d))
    (*-monoˡ (0≤fromℕ more) (≤-respʳ-≈ (total-ones d) (total-mono d small)))))
  where
  H : ℕ → Matrix p
  H n i j = V i j + (fromℕ n * total d (λ e → β e i * β e j))
  t : Fin d → A
  t e = form p G (β e) (β e)
  small : ∀ e → (fromℕ M * t e) ≤ 1#
  small e = at-most-one (fromℕ M) (t e) (0≤fromℕ M) (G⪰0 (β e)) (≤-trans low (bound (β e)))
    where
    x : Vector p
    x = apply p G (β e)
    left : Fin d → A
    left e′ = total p (λ i → x i * β e′ i)
    right : Fin d → A
    right e′ = total p (λ j → β e′ j * x j)
    flip : ∀ e′ → left e′ ≈ right e′
    flip e′ = total-cong p (λ i → *-comm (x i) (β e′ i))
    value : right e ≈ t e
    value = total-cong p (λ i → trans (sym (total-*ˡ p (β e i) (λ j → G i j * β e j)))
      (total-cong p (λ j → sym (*-assoc (β e i) (G i j) (β e j)))))
    outer : sum₂ p (λ i j → (x i * total d (λ e′ → β e′ i * β e′ j)) * x j) ≈
      total d (λ e′ → left e′ * right e′)
    outer = trans (sum₂-cong p (λ i j → trans
        (*-cong (sym (total-*ˡ d (x i) (λ e′ → β e′ i * β e′ j))) refl)
        (trans (sym (total-*ʳ d (x j) (λ e′ → x i * (β e′ i * β e′ j))))
          (total-cong d (λ e′ → regroup₂ (x i) (β e′ i) (β e′ j) (x j))))))
      (trans (sum₂-total p d (λ e′ i j → (x i * β e′ i) * (β e′ j * x j)))
        (total-cong d (λ e′ → sym (total-*-total p p (λ i → x i * β e′ i) (λ j → β e′ j * x j)))))
    expand : form p (H M) x x ≈ (form p V x x + (fromℕ M * total d (λ e′ → left e′ * right e′)))
    expand = trans (sum₂-cong p (λ i j → regroup₁ (x i) (V i j) (fromℕ M) _ (x j)))
      (trans (sum₂-+ p _ _) (+-cong refl (trans (sum₂-*ˡ p (fromℕ M) _) (*-cong refl outer))))
    term : (t e * t e) ≤ total d (λ e′ → left e′ * right e′)
    term = ≤-respˡ-≈ (*-cong (trans (flip e) value) value)
      (total-term d (λ e′ → ≤-respʳ-≈ (*-cong refl (flip e′))
        (square-nonneg (left e′))) e)
    low : (fromℕ M * (t e * t e)) ≤ form p (H M) x x
    low = ≤-respʳ-≈ (sym expand) (≤-trans (*-monoˡ (0≤fromℕ M) term)
      (≤-respˡ-≈ (+-identityˡ _) (+-mono-≤-≤ (V⪰0 x) ≤-refl)))
  step : ∀ i k → (H (M +ℕ more) i k * G k i) ≈
    ((H M i k * G k i) + (fromℕ more * total d (λ e → (β e i * G i k) * β e k)))
  step i k = trans (*-cong (trans (+-cong refl (*-cong (fromℕ-+ M more) refl)) (regroup₄ _ _ _ _)) refl)
    (trans (regroup₃ _ (fromℕ more) _ (G k i)) (+-cong refl (*-cong refl
      (trans (sym (total-*ʳ d (G k i) (λ e → β e i * β e k))) (total-cong d (λ e →
        trans (*-cong refl (Gsym k i)) (swap₃ (β e i) (β e k) (G i k))))))))
    where
    swap₃ : ∀ x y g → ((x * y) * g) ≈ ((x * g) * y)
    swap₃ = solve 3 (λ x y g → (x :* y) :* g := (x :* g) :* y) refl
  traces : trace p (_⊗_ p (H (M +ℕ more)) G) ≈
    (trace p (_⊗_ p (H M) G) + (fromℕ more * total d t))
  traces = trans (sum₂-cong p step) (trans (sum₂-+ p _ _) (+-cong refl
    (trans (sum₂-*ˡ p (fromℕ more) _) (*-cong refl (sum₂-total p d (λ e i k → (β e i * G i k) * β e k))))))
  split : (fromℕ M * trace p (_⊗_ p (H (M +ℕ more)) G)) ≈
    ((fromℕ M * trace p (_⊗_ p (H M) G)) + (fromℕ more * total d (λ e → fromℕ M * t e)))
  split = trans (*-cong refl traces) (trans (regroup₅ (fromℕ M) _ (fromℕ more) (total d t))
    (+-cong refl (*-cong refl (sym (total-*ˡ d (fromℕ M) t)))))

------------------------------------------------------------------------
-- Sizes of the training set

large-size : LargeSize
large-size P I b v q N′ 0≤P 0≤I 0≤q eq h =
  below (*-mono-<-pos (0<fromℕ-suc N′) h)
  where
  N : A
  N = fromℕ (suc N′)
  rhs : A
  rhs = (N * b) + v
  below : (rhs * N) < ((I * q) * N) → ⊥
  below lt = le (<-respˡ-≈ (trans (*-comm rhs N) (sym eq)) (<-respʳ-≈ (swap₃ I q N) lt))
    where
    swap₃ : ∀ i q n → ((i * q) * n) ≈ ((n * i) * q)
    swap₃ = solve 3 (λ i q n → (i :* q) :* n := (n :* i) :* q) refl
    le : ((N * I) * q) ≤ ((P + (N * I)) * q)
    le = *-mono-≤-nonneg 0≤q (≤-respˡ-≈ (+-identityˡ _) (+-mono-≤-≤ 0≤P ≤-refl))
