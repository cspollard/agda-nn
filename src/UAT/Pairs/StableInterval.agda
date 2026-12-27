{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Stability on a segment (UAT.Pairs.StableStatements, B3): a bounded
-- error that vanishes at the ends and has pair defect δ is at most δ.
--
--   segment-stable : SegmentStable e p
--
-- Route.  If s x lies in the lower half, x twice has the pool of the
-- lower end and the datum at 2 s x − l; in the upper half use the upper
-- end.  So a bound δ + C on the whole segment improves to δ + C/2.
-- After n halvings C is at most B/(1 + n), and the field is
-- Archimedean.  The split into halves is under ¬¬, which is enough for
-- a ≤ goal.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.StableInterval
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ; fromℕ-zero; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper; ∣∣≤-resp-≈; ∣+∣≤; 0≤bound; 0≤*0≤; ≤⇒0≤-; 0≤-⇒≤)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; bound-ℕ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; 0≤+0≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Inverse F L using (≤0-approx)
open import Data.Real.Abstract.Order.Properties using (≤⊎>-¬¬; ¬¬-≤)

open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import UAT.Pairs.StableStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  ½ : A
  ½ = 1/[1+ 1 ]

  0≤½ : 0# ≤ ½
  0≤½ = 0≤1/[1+] 1

  2½ : (½ + ½) ≈ 1#
  2½ = trans (solve 1 (λ t → t :+ t := (con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* t) refl ½)
             (1/[1+]-inverse 1)

  halve : ∀ t → ((t + t) * ½) ≈ t
  halve t = trans (solve 2 (λ t h → (t :+ t) :* h := t :* (h :+ h)) refl t ½)
                  (trans (*-cong refl 2½) (*-identityʳ t))

  halve-≤ : ∀ {s t} → (s + s) ≤ (t + t) → s ≤ t
  halve-≤ {s} {t} h = ≤-respˡ-≈ (halve s) (≤-respʳ-≈ (halve t) (*-mono-≤-nonneg 0≤½ h))

  halve-∣∣≤ : ∀ {s t} → ∣ s + s ∣ ≤ (t + t) → ∣ s ∣ ≤ t
  halve-∣∣≤ {s} h = ∣∣≤-intro (halve-≤ (∣∣≤-lower h))
    (halve-≤ (≤-respˡ-≈ (solve 1 (λ s → :- (s :+ s) := (:- s) :+ (:- s)) refl s) (∣∣≤-upper h)))

  nonneg : ∀ {s t v} → v ≈ (t - s) → s ≤ t → 0# ≤ v
  nonneg e s≤t = ≤-respʳ-≈ (sym e) (≤⇒0≤- s≤t)

  from-nonneg : ∀ {s t v} → v ≈ (t - s) → 0# ≤ v → s ≤ t
  from-nonneg e 0≤v = 0≤-⇒≤ (≤-respʳ-≈ e 0≤v)

  -- C halved n times.
  halved : A → ℕ → A
  halved C zero    = C
  halved C (suc n) = halved C n * ½

  0≤halved : ∀ {C} → 0# ≤ C → ∀ n → 0# ≤ halved C n
  0≤halved 0≤C zero    = 0≤C
  0≤halved 0≤C (suc n) = 0≤*0≤ (0≤halved 0≤C n) 0≤½

  halved-small : ∀ {C} → 0# ≤ C → ∀ n → (halved C n * fromℕ (suc n)) ≤ C
  halved-small {C} 0≤C zero =
    ≤-reflexive (trans (*-cong refl (trans (+-cong refl fromℕ-zero) (+-identityʳ 1#))) (*-identityʳ C))
  halved-small {C} 0≤C (suc n) = ≤-trans step (halved-small 0≤C n)
    where
    t : A
    t = fromℕ n

    -- (2 + n) / 2 ≤ 1 + n
    factor : (½ * (1# + (1# + t))) ≤ (1# + t)
    factor = ≤-respˡ-≈ (*-comm _ _) (≤-respʳ-≈ (halve (1# + t)) (*-mono-≤-nonneg 0≤½
      (from-nonneg (solve 1 (λ t → t := ((con (+ 1) :+ t) :+ (con (+ 1) :+ t)) :- (con (+ 1) :+ (con (+ 1) :+ t))) refl t)
                   (0≤fromℕ n))))

    step : (halved C (suc n) * fromℕ (suc (suc n))) ≤ (halved C n * fromℕ (suc n))
    step = ≤-respˡ-≈ (sym (*-assoc (halved C n) ½ (fromℕ (suc (suc n)))))
             (≤-respˡ-≈ (*-comm _ _) (≤-respʳ-≈ (*-comm _ _)
               (*-mono-≤-nonneg (0≤halved 0≤C n) factor)))

segment-stable : ∀ {e p} → SegmentStable e p
segment-stable arch {D} {s} {g} {P} {l} {u} {δ} {B} seg bounded x Px =
  from-nonneg′ (≤0-approx arch close)
  where
  open Segment seg

  0≤δ : 0# ≤ δ
  0≤δ = 0≤bound (pairs x₀ x₀ x₀ x₀ P-x₀ P-x₀ P-x₀ P-x₀ refl)

  0≤B : 0# ≤ B
  0≤B = 0≤bound (bounded x₀ P-x₀)

  Within : A → Set _
  Within C = ∀ y → P y → ∣ g y ∣ ≤ (δ + C)

  -- y twice has the pool of an end z and the datum at v.
  reflect : ∀ {C} → Within C → ∀ y → P y → ∀ z → P z → g z ≈ 0# → ∀ v → v ∈[ l , u ] →
            (s y + s y) ≈ (s z + v) → ∣ g y ∣ ≤ (δ + (C * ½))
  reflect {C} within-C y Py z Pz gz v v∈ same = halve-∣∣≤ (≤-respʳ-≈ total
    (∣∣≤-resp-≈ split
      (∣+∣≤ (pairs y y z w Py Py Pz (on v v∈) (trans same (+-cong refl (sym (attains v v∈)))))
            (within-C w (on v v∈)))))
    where
    w : D
    w = section v

    split : (((g y + g y) - (g z + g w)) + g w) ≈ (g y + g y)
    split = trans (+-cong (+-cong refl (-‿cong (trans (+-cong gz refl) (+-identityˡ _)))) refl)
                  (solve 2 (λ p q → (p :- q) :+ q := p) refl (g y + g y) (g w))

    total : (δ + (δ + C)) ≈ ((δ + (C * ½)) + (δ + (C * ½)))
    total = trans (+-cong refl (+-cong refl (sym (trans (*-cong refl 2½) (*-identityʳ C)))))
                  (solve 3 (λ d c h → d :+ (d :+ c :* (h :+ h)) := (d :+ c :* h) :+ (d :+ c :* h)) refl δ C ½)

  better : ∀ {C} → Within C → Within (C * ½)
  better {C} within-C y Py = ¬¬-≤ isPseudoOrder (≤⊎>-¬¬ isPseudoOrder (s y + s y) (l + u))
    λ { (inj₁ low)  → reflect within-C y Py x₀ P-x₀ g-x₀ ((s y + s y) - l) (lower low)
                        (trans (solve 2 (λ t l → t := l :+ (t :- l)) refl (s y + s y) l) (+-cong (sym s-x₀) refl))
      ; (inj₂ high) → reflect within-C y Py x₁ P-x₁ g-x₁ ((s y + s y) - u) (upper (<⇒≤ high))
                        (trans (solve 2 (λ t u → t := u :+ (t :- u)) refl (s y + s y) u) (+-cong (sym s-x₁) refl))
      }
    where
    t : A
    t = s y

    l≤t : l ≤ t
    l≤t = _∈[_,_].lo (within y Py)

    t≤u : t ≤ u
    t≤u = _∈[_,_].hi (within y Py)

    lower : (t + t) ≤ (l + u) → ((t + t) - l) ∈[ l , u ]
    lower low = mk∈
      (from-nonneg (solve 2 (λ t l → (t :- l) :+ (t :- l) := ((t :+ t) :- l) :- l) refl t l)
                   (0≤+0≤ (≤⇒0≤- l≤t) (≤⇒0≤- l≤t)))
      (from-nonneg (solve 3 (λ t l u → (l :+ u) :- (t :+ t) := u :- ((t :+ t) :- l)) refl t l u) (≤⇒0≤- low))

    upper : (l + u) ≤ (t + t) → ((t + t) - u) ∈[ l , u ]
    upper high = mk∈
      (from-nonneg (solve 3 (λ t l u → (t :+ t) :- (l :+ u) := ((t :+ t) :- u) :- l) refl t l u) (≤⇒0≤- high))
      (from-nonneg (solve 2 (λ t u → (u :- t) :+ (u :- t) := u :- ((t :+ t) :- u)) refl t u)
                   (0≤+0≤ (≤⇒0≤- t≤u) (≤⇒0≤- t≤u)))

  all : ∀ n → Within (halved B n)
  all zero    y Py = ≤-trans (bounded y Py) (≤-respˡ-≈ (+-identityˡ B) (+-mono-≤ B 0≤δ))
  all (suc n) = better (all n)

  K : ℕ
  K = proj₁ (bound-ℕ arch B)

  tiny : ∀ m → halved B (m ⊗ K) ≤ 1/[1+ m ]
  tiny m = ≤-trans
    (≤-respˡ-≈ (trans (*-assoc _ _ _) (trans (*-cong refl (1/[1+]-inverse n)) (*-identityʳ _)))
      (*-mono-≤-nonneg (0≤1/[1+] n) (halved-small 0≤B n)))
    (*1/[1+]-⊗≤ K m (proj₂ (bound-ℕ arch B)))
    where
    n : ℕ
    n = m ⊗ K

  close : ∀ m → (∣ g x ∣ - δ) ≤ 1/[1+ m ]
  close m = ≤-respʳ-≈ (solve 2 (λ d h → (d :+ h) :- d := h) refl δ 1/[1+ m ])
              (+-mono-≤ (- δ) (≤-trans (all (m ⊗ K) x Px) (+-mono-≤ˡ δ (tiny m))))

  from-nonneg′ : (∣ g x ∣ - δ) ≤ 0# → ∣ g x ∣ ≤ δ
  from-nonneg′ h = ≤-respˡ-≈ (solve 2 (λ t d → (t :- d) :+ d := t) refl (∣ g x ∣) δ)
                     (≤-respʳ-≈ (+-identityˡ δ) (+-mono-≤ δ h))
