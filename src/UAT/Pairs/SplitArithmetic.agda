{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The arithmetic of the example where the embedder loses something
-- (Stats.Pairs.SplitExample).  Two parameters and two data points x, y,
-- the same pool.  The log-posteriors are
--
--   at x   (1 − u, −u)      at y   (−u′, 1 − u′)     pooled  (−v, −v)
--
-- each summing to 1 after exp.  Then
--
--   swap       e^{p i} at x and at y add up to 2 e^{r i}: r is the
--              posterior given the pool under the counting measure
--   positive   KL (posterior at x ‖ pooled) > 0
--
-- Route: swap, the two normalisers agree; positive, RatioSquare
-- (UAT.Pairs.SmallStatements): the two log-ratios differ by 1, so
-- e^{−u} ≤ 16 KL.  It needs ExpSquare and l ≤ 1, that is v ≤ u.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; module IsNaturalExp)

module UAT.Pairs.SplitArithmetic
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_; _,_)

open IsOrderedHeytingField F hiding (zero)
open IsNaturalExp E using (exp-cong; exp-+; 1+≤exp; isExp; exp-0)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; +-mono-<-≤;
  +-mono-≤-<; -‿anti-≤; 0<*⇒0<ʳ; *-mono-≤-nonneg)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-mono-≤; exp-reflects-≤; exp-pos)

open import UAT.Pairs.SmallStatements F L E
open import UAT.Pairs.SmallSquare F L E using (ratio-square)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

private
  Two : Set a
  Two = Fin 2 → A

  i₀ i₁ : Fin 2
  i₀ = zero
  i₁ = suc zero

  0≤1 : 0# ≤ 1#
  0≤1 = <⇒≤ 0<1

  0≤+ : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x + y)
  0≤+ hx hy = ≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤-≤ hx hy)

  2≤e : (1# + 1#) ≤ exp 1#
  2≤e = 1+≤exp 1#

  -- x + x ≤ y + y gives x ≤ y
  halve : ∀ {x y} → (x + x) ≤ (y + y) → x ≤ y
  halve {x} {y} le y<x = le (+-mono-<-≤ y<x (<⇒≤ y<x))

-- the two points: the log-posteriors and the normalisers
record Model (p q r : Two) (u u′ v : A) : Set (ℓ) where
  field
    p₀ : p i₀ ≈ (1# - u)
    p₁ : p i₁ ≈ (- u)
    q₀ : q i₀ ≈ (- u′)
    q₁ : q i₁ ≈ (1# - u′)
    r₀ : r i₀ ≈ (- v)
    r₁ : r i₁ ≈ (- v)
    mass-p : (exp (p i₀) + (exp (p i₁) + 0#)) ≈ 1#
    mass-q : (exp (q i₀) + (exp (q i₁) + 0#)) ≈ 1#
    mass-r : (exp (r i₀) + (exp (r i₁) + 0#)) ≈ 1#

module _ {p q r : Two} {u u′ v : A} (m : Model p q r u u′ v) where
  open Model m

  private
    k : A
    k = exp 1# + 1#

    at-one : ∀ w → exp (1# - w) ≈ (exp 1# * exp (- w))
    at-one w = exp-+ 1# (- w)

    total : ∀ x y w → x ≈ (1# - w) → y ≈ (- w) → (exp x + (exp y + 0#)) ≈ 1# → (k * exp (- w)) ≈ 1#
    total x y w ex ey mass = trans (trans (distribʳ _ _ _) (+-cong (sym (at-one w)) (*-identityˡ _)))
      (trans (+-cong (exp-cong (sym ex)) (trans (exp-cong (sym ey)) (sym (+-identityʳ _)))) mass)

    total-p : (k * exp (- u)) ≈ 1#
    total-p = total (p i₀) (p i₁) u p₀ p₁ mass-p

    total-q : (k * exp (- u′)) ≈ 1#
    total-q = total (q i₁) (q i₀) u′ q₁ q₀
      (trans (solve 3 (λ a b z → a :+ (b :+ z) := b :+ (a :+ z)) refl _ _ _) mass-q)

    same : exp (- u) ≈ exp (- u′)
    same = trans (sym (*-identityʳ _)) (trans (*-cong refl (sym total-q))
      (trans (solve 3 (λ a k b → a :* (k :* b) := (k :* a) :* b) refl _ _ _)
        (trans (*-cong total-p refl) (*-identityˡ _))))

    q₀≈p₁ : exp (q i₀) ≈ exp (p i₁)
    q₀≈p₁ = trans (exp-cong q₀) (trans (sym same) (exp-cong (sym p₁)))

    q₁≈p₀ : exp (q i₁) ≈ exp (p i₀)
    q₁≈p₀ = trans (exp-cong q₁) (trans (at-one u′) (trans (*-cong refl (sym same))
      (trans (sym (at-one u)) (exp-cong (sym p₀)))))

    r-same : exp (r i₁) ≈ exp (r i₀)
    r-same = exp-cong (trans r₁ (sym r₀))

    drop : ∀ {x y} → (x + (y + 0#)) ≈ 1# → (x + y) ≈ 1#
    drop e = trans (+-cong refl (sym (+-identityʳ _))) e

  swap : ∀ i → (exp (p i) + exp (q i)) ≈ (exp (r i) + exp (r i))
  swap zero = trans (+-cong refl q₀≈p₁) (trans (drop mass-p)
    (sym (trans (+-cong refl (sym r-same)) (drop mass-r))))
  swap (suc zero) = trans (+-cong refl q₁≈p₀) (trans (+-comm _ _) (trans (drop mass-p)
    (sym (trans (+-cong r-same refl) (trans (+-comm _ _) (trans (+-comm _ _) (drop mass-r)))))))

  private
    -- v ≤ u, as e^{−u} ≤ e^{−v} = 1/2
    e≤ : exp (- u) ≤ exp (- v)
    e≤ = halve (≤-respʳ-≈ (sym two-v) (≤-respʳ-≈ total-p
      (≤-respˡ-≈ (trans (distribʳ _ _ _) (+-cong (*-identityˡ _) (*-identityˡ _)))
        (*-mono-≤-nonneg (<⇒≤ (exp-pos (- u))) two≤k))))
      where
      two-v : (exp (- v) + exp (- v)) ≈ 1#
      two-v = trans (+-cong (exp-cong (sym r₀)) (exp-cong (sym r₁))) (drop mass-r)
      two≤k : (1# + 1#) ≤ k
      two≤k = +-mono-≤ 1# (≤-trans (≤-respˡ-≈ (+-identityʳ 1#) (+-mono-≤ˡ 1# 0≤1)) 2≤e)

    v≤u : v ≤ u
    v≤u = ≤-respˡ-≈ (neg-neg v) (≤-respʳ-≈ (neg-neg u) (-‿anti-≤ (exp-reflects-≤ e≤)))
      where
      neg-neg : ∀ x → (- (- x)) ≈ x
      neg-neg x = solve 1 (λ x → :- (:- x) := x) refl x

  positive : ExpSquare → 0# < mean (λ i → exp (p i)) (λ i → p i - r i)
  positive expsq = 0<*⇒0<ʳ (<-≤-trans (exp-pos (- u)) bound) 0≤sixteen
    where
    weight l : Two
    weight i = exp (p i)
    l i = p i - r i

    tilted : Tilted weight l
    tilted = (λ i → <⇒≤ (exp-pos _)) , mass-p , trans (+-cong (tilt i₀) (+-cong (tilt i₁) refl)) mass-r
      where
      tilt : ∀ i → (exp (p i) * exp (- (p i - r i))) ≈ exp (r i)
      tilt i = trans (sym (exp-+ (p i) (- (p i - r i))))
        (exp-cong (solve 2 (λ x y → x :+ (:- (x :+ (:- y))) := y) refl (p i) (r i)))

    l₀ : l i₀ ≈ ((1# - u) - (- v))
    l₀ = +-cong p₀ (-‿cong r₀)

    l₁ : l i₁ ≈ ((- u) - (- v))
    l₁ = +-cong p₁ (-‿cong r₁)

    l₀≤ : l i₀ ≤ 1#
    l₀≤ = ≤-respˡ-≈ (sym (trans l₀ (solve 3 (λ o u v → (o :+ (:- u)) :+ (:- (:- v)) := o :+ (v :+ (:- u))) refl 1# u v)))
      (≤-respʳ-≈ (+-identityʳ 1#) (+-mono-≤ˡ 1# v-u≤0))
      where
      v-u≤0 : (v - u) ≤ 0#
      v-u≤0 = ≤-respʳ-≈ (-‿inverseʳ u) (+-mono-≤ (- u) v≤u)

    l₁≤ : l i₁ ≤ 1#
    l₁≤ = ≤-respˡ-≈ (sym (trans l₁ (solve 2 (λ u v → (:- u) :+ (:- (:- v)) := v :+ (:- u)) refl u v)))
      (≤-trans (≤-respʳ-≈ (-‿inverseʳ u) (+-mono-≤ (- u) v≤u)) 0≤1)

    l≤1 : ∀ i → l i ≤ 1#
    l≤1 zero = l₀≤
    l≤1 (suc zero) = l₁≤

    below : ∀ i → exp (- u) ≤ weight i
    below zero = ≤-respˡ-≈ (exp-cong (sym refl)) (≤-respʳ-≈ (exp-cong (sym p₀))
      (exp-mono-≤ (≤-respˡ-≈ (+-identityˡ (- u)) (+-mono-≤ (- u) 0≤1))))
    below (suc zero) = ≤-respʳ-≈ (exp-cong (sym p₁)) ≤-refl

    one : (l i₀ - l i₁) ≈ 1#
    one = trans (+-cong l₀ (-‿cong l₁))
      (solve 3 (λ o u v → ((o :+ (:- u)) :+ (:- (:- v))) :+ (:- ((:- u) :+ (:- (:- v)))) := o) refl 1# u v)

    bound : exp (- u) ≤ (sixteen * mean weight l)
    bound = ≤-respˡ-≈ (trans (*-cong refl (trans (*-cong one one) (*-identityˡ 1#))) (*-identityʳ _))
      (ratio-square expsq weight l tilted l≤1 (exp (- u)) (<⇒≤ (exp-pos _)) below i₀ i₁)

    0≤sixteen : 0# ≤ sixteen
    0≤sixteen = ≤-respˡ-≈ (zeroˡ four) (*-mono-≤-nonneg 0≤four 0≤four)
      where
      0≤four : 0# ≤ four
      0≤four = 0≤+ (0≤+ 0≤1 0≤1) (0≤+ 0≤1 0≤1)
