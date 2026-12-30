{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M independent draws from a finite law, as a finite law on Fin (R ^ M),
-- and the mean square about a point.
--
--   total-combine  a sum over Fin (m * n) is a double sum
--   power          the law of M draws; draw i of z is finToFun z i
--   mean-power     its mean, one draw at a time
--   mean-sum       the mean of G (f x₁ + … + f x_M) is drawn law f M G, the
--                  iterated mean of LinearHeadStatements
--   about          E (f − c)² = (E f − c)² + var f
--   0≤var, square-mean
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.PowerLaw
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc; _↑ˡ_; _↑ʳ_; combine; remQuot; finToFun)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Nat.Base using (ℕ; zero; suc; _^_) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
open import Data.Product.Base using (proj₁; proj₂)
open import Function.Base using (_∘_)
import Relation.Binary.PropositionalEquality.Core as ≡

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Properties F using (square-nonneg)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.Floor F L using (0≤*; total-cong; total-*ˡ)
  renaming (mean-cong to law-cong; mean-const to law-const; mean-+ to law-+; mean-*ˡ to law-*; mean-nonneg to law-nonneg)
open import UAT.Pairs.ScalingSizes F L using (≤-addʳ)
open import UAT.Pairs.LinearHeadStatements F L using (drawn)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  sq : A → A
  sq x = x * x

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- Sums over pairs

private
  total-split : ∀ m n (f : Fin (m +ℕ n) → A) → total (m +ℕ n) f ≈ (total m (λ i → f (i ↑ˡ n)) + total n (λ j → f (m ↑ʳ j)))
  total-split zero    n f = sym (+-identityˡ _)
  total-split (suc m) n f = trans (+-cong refl (total-split m n (f ∘ suc))) (sym (+-assoc _ _ _))

total-combine : ∀ m n (f : Fin (m *ℕ n) → A) → total (m *ℕ n) f ≈ total m (λ i → total n (λ j → f (combine i j)))
total-combine zero    n f = refl
total-combine (suc m) n f = trans (total-split n (m *ℕ n) f) (+-cong refl (total-combine m n (λ j → f (n ↑ʳ j))))

------------------------------------------------------------------------
-- The law of M draws

module _ {R : ℕ} (law : Law R) where

  open Law law

  private
    weights : ∀ M → Fin (R ^ M) → A
    weights zero    _ = 1#
    weights (suc M) z = weight (proj₁ (remQuot (R ^ M) z)) * weights M (proj₂ (remQuot {R} (R ^ M) z))

    weights-combine : ∀ M r y → weights (suc M) (combine r y) ≈ (weight r * weights M y)
    weights-combine M r y = reflexive (≡.cong (λ p → weight (proj₁ p) * weights M (proj₂ p)) (remQuot-combine r y))

    weights-positive : ∀ M z → 0# ≤ weights M z
    weights-positive zero    z = <⇒≤ 0<1
    weights-positive (suc M) z = 0≤* (positive _) (weights-positive M _)

    split : ∀ M (G : Fin (R ^ suc M) → A) → total (R ^ suc M) (λ z → weights (suc M) z * G z) ≈
      mean (λ r → total (R ^ M) (λ y → weights M y * G (combine r y)))
    split M G = trans (total-combine R (R ^ M) _) (total-cong R (λ r →
      trans (total-cong (R ^ M) (λ y → trans (*-cong (weights-combine M r y) refl) (*-assoc _ _ _))) (total-*ˡ (R ^ M) (weight r) _)))

    weights-one : ∀ M → total (R ^ M) (weights M) ≈ 1#
    weights-one zero    = +-identityʳ 1#
    weights-one (suc M) = trans (total-cong (R ^ suc M) (λ z → sym (*-identityʳ _))) (trans (split M (λ _ → 1#))
      (trans (law-cong law (λ r → trans (total-cong (R ^ M) (λ y → *-identityʳ _)) (weights-one M))) (law-const law 1#)))

  power : ∀ M → Law (R ^ M)
  power M = record { weight = weights M ; positive = weights-positive M ; one = weights-one M }

  mean-power : ∀ M (G : Fin (R ^ suc M) → A) →
    Law.mean (power (suc M)) G ≈ mean (λ r → Law.mean (power M) (λ y → G (combine r y)))
  mean-power = split

  -- f x₁ + … + f x_M
  sum : (Fin R → A) → ∀ M → Fin (R ^ M) → A
  sum f M z = total M (λ i → f (finToFun {R} {M} z i))

  private
    sum-combine : ∀ f M r y → sum f (suc M) (combine r y) ≈ (f r + sum f M y)
    sum-combine f M r y = +-cong (reflexive (≡.cong (λ p → f (proj₁ p)) (remQuot-combine r y)))
      (total-cong M (λ i → reflexive (≡.cong (λ p → f (finToFun {R} {M} (proj₂ p) i)) (remQuot-combine {R} r y))))

  mean-sum : ∀ f M (G : A → A) → (∀ {x y} → x ≈ y → G x ≈ G y) →
    Law.mean (power M) (λ z → G (sum f M z)) ≈ drawn law f M G
  mean-sum f zero    G resp = trans (+-identityʳ _) (*-identityˡ _)
  mean-sum f (suc M) G resp = trans (mean-power M _) (law-cong law (λ r →
    trans (law-cong (power M) (λ y → resp (sum-combine f M r y))) (mean-sum f M (λ y → G (f r + y)) (λ e → resp (+-cong refl e)))))

  drawn-linear : ∀ f n p c → drawn law f n (λ y → (p * y) + c) ≈ ((p * (fromℕ n * mean f)) + c)
  drawn-linear f zero    p c = +-cong (*-cong refl (sym (zeroˡ _))) refl
  drawn-linear f (suc n) p c = trans (law-cong law step) (trans (law-+ law _ _) (trans (+-cong (law-* law p f) (law-const law _))
      (trans (solve 5 (λ p μ n c o → p :* μ :+ (p :* (n :* μ) :+ c) := p :* (μ :+ n :* μ) :+ c) refl p (mean f) (fromℕ n) c c)
        (+-cong (*-cong refl (trans (+-cong (sym (*-identityˡ _)) refl) (sym (distribʳ _ 1# _)))) refl))))
    where
    step : ∀ r → drawn law f n (λ y → (p * (f r + y)) + c) ≈ ((p * f r) + ((p * (fromℕ n * mean f)) + c))
    step r = trans (cong-drawn n (λ y → solve 4 (λ p x y c → p :* (x :+ y) :+ c := p :* y :+ (p :* x :+ c)) refl p (f r) y c))
      (trans (drawn-linear f n p ((p * f r) + c)) (solve 3 (λ x y c → y :+ (x :+ c) := x :+ (y :+ c)) refl (p * f r) (p * (fromℕ n * mean f)) c))
      where
      cong-drawn : ∀ n {G H : A → A} → (∀ y → G y ≈ H y) → drawn law f n G ≈ drawn law f n H
      cong-drawn zero    h = h 0#
      cong-drawn (suc n) h = law-cong law (λ r → cong-drawn n (λ y → h (f r + y)))

------------------------------------------------------------------------
-- The mean square about a point

  about : ∀ f c → mean (λ r → sq (f r - c)) ≈ (sq (mean f - c) + var f)
  about f c = trans (law-cong law (λ r → solve 2 (λ x c → (x :+ (:- c)) :* (x :+ (:- c)) := x :* x :+ ((:- (c :+ c)) :* x :+ c :* c)) refl (f r) c))
    (trans (law-+ law _ _) (trans (+-cong refl (trans (law-+ law _ _) (+-cong (law-* law _ f) (law-const law _))))
      (solve 3 (λ q m c → q :+ ((:- (c :+ c)) :* m :+ c :* c) := (m :+ (:- c)) :* (m :+ (:- c)) :+ (q :+ (:- (m :* m)))) refl
        (mean (λ r → f r * f r)) (mean f) c)))

  0≤var : ∀ f → 0# ≤ var f
  0≤var f = ≤-respʳ-≈ (trans (about f (mean f)) (trans (+-cong (trans (*-cong (-‿inverseʳ _) refl) (zeroˡ _)) refl) (+-identityˡ _)))
    (law-nonneg law (λ r → square-nonneg _))

  -- (E f − c)² ≤ E (f − c)²
  square-mean : ∀ f c → sq (mean f - c) ≤ mean (λ r → sq (f r - c))
  square-mean f c = ≤-respʳ-≈ (sym (about f c)) (≤-addʳ _ (0≤var f))
