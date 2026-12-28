{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The scalar facts behind the rates for networks
-- (Stats.Pairs.NetworkGrid, NetworkHats, NetworkRates), over abstract
-- scalars, so that they are checked without qbs's signed values.
--
--   clamp∈, clamp-id   t ↦ (t ⊔ a) ⊓ b goes into [a, b] and fixes it
--   to-∣∣, from-∣∣ˡ, from-∣∣ʳ   x ≤ t + e and t ≤ x + e is ∣x − t∣ ≤ e
--   mesh≈              (1 + m) h summed up to 1 gives h = 1/(1 + m)
--   eight-limit        x ≤ 8 (c + 1/(1 + n)) + η for every n gives
--                      x ≤ 8 c + η
--   square-room        64 ((2 c)² + κ) < y gives the same with c raised
--                      to c + 1/(1 + n), for some n
--
-- Nothing here is about networks or probability.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.NetworkAlgebra
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Function.Bundles using (Equivalence)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; ⊓-glb)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-<ˡ; x<y⇔0<y-x)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; small-modulus)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]≤1; bound-ℕ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; ∣∣≤-resp-≈; x≤∣x∣; ∣x-y∣≈∣y-x∣; *-mono-≤ˡ)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-split)
open import Data.Real.Abstract.Series.Convergence F L using (arch-≤)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Clamping

clamp : A → A → A → A
clamp a b t = (t ⊔ a) ⊓ b

clamp-lo : ∀ {a b} t → a ≤ b → a ≤ clamp a b t
clamp-lo {a} t a≤b = ⊓-glb (y≤x⊔y t a) a≤b

clamp-hi : ∀ a b t → clamp a b t ≤ b
clamp-hi a b t = x⊓y≤y (t ⊔ a) b

clamp-id : ∀ {a b t} → a ≤ t → t ≤ b → clamp a b t ≈ t
clamp-id {a} {b} {t} a≤t t≤b =
  ≤-antisym′ (≤-trans (x⊓y≤x (t ⊔ a) b) (⊔-lub ≤-refl a≤t)) (⊓-glb (x≤x⊔y t a) t≤b)

------------------------------------------------------------------------
-- Two-sided bounds

private
  to-diff : ∀ {x t e} → x ≤ (t + e) → (x - t) ≤ e
  to-diff {x} {t} {e} le =
    ≤-respʳ-≈ (solve 2 (λ t e → (t :+ e) :- t := e) refl t e) (+-mono-≤ (- t) le)

  from-diff : ∀ {x t e} → (x - t) ≤ e → x ≤ (t + e)
  from-diff {x} {t} {e} le =
    ≤-respˡ-≈ (solve 2 (λ x t → t :+ (x :- t) := x) refl x t) (+-mono-≤ˡ t le)

  flip : ∀ x t → (- (x - t)) ≈ (t - x)
  flip = solve 2 (λ x t → :- (x :- t) := t :- x) refl

to-∣∣ : ∀ {x t e} → x ≤ (t + e) → t ≤ (x + e) → ∣ x - t ∣ ≤ e
to-∣∣ {x} {t} p q = ∣∣≤-intro (to-diff p) (≤-respˡ-≈ (sym (flip x t)) (to-diff q))

from-∣∣ˡ : ∀ {x t e} → ∣ x - t ∣ ≤ e → x ≤ (t + e)
from-∣∣ˡ {x} {t} le = from-diff (≤-trans (x≤∣x∣ (x - t)) le)

from-∣∣ʳ : ∀ {x t e} → ∣ x - t ∣ ≤ e → t ≤ (x + e)
from-∣∣ʳ {x} {t} le = from-∣∣ˡ (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ x t) le)

------------------------------------------------------------------------
-- The mesh

Σ-const : ∀ n h → (Σ[< n ] (λ _ → h)) ≈ (fromℕ n * h)
Σ-const zero    h = sym (zeroˡ h)
Σ-const (suc n) h =
  trans (Σ-split (λ _ → h) 1 n)
  (trans (+-cong (+-identityˡ h) (Σ-const n h))
         (solve 2 (λ h k → h :+ k :* h := (con (+ 1) :+ k) :* h) refl h (fromℕ n)))

mesh≈ : ∀ m h → (fromℕ (suc m) * h) ≈ 1# → h ≈ 1/[1+ m ]
mesh≈ m h eq =
  trans (sym (*-identityˡ h))
  (trans (*-cong (sym (1/[1+]-inverse m)) refl)
  (trans (solve 3 (λ s i h → (s :* i) :* h := (s :* h) :* i) refl (fromℕ (suc m)) 1/[1+ m ] h)
  (trans (*-cong eq refl) (*-identityˡ 1/[1+ m ]))))

------------------------------------------------------------------------
-- Limits

eight-limit : IsArchimedean → ∀ {x c η} →
              (∀ n → x ≤ ((fromℕ 8 * (c + 1/[1+ n ])) + η)) → x ≤ ((fromℕ 8 * c) + η)
eight-limit arch {x} {c} {η} h = arch-≤ arch λ k →
  ≤-trans (h (k ⊗ 8))
    (≤-respˡ-≈ (sym (expand (k ⊗ 8))) (+-mono-≤ˡ ((fromℕ 8 * c) + η) (*1/[1+]-⊗≤ 8 k ≤-refl)))
  where
  expand : ∀ n → ((fromℕ 8 * (c + 1/[1+ n ])) + η) ≈ (((fromℕ 8 * c) + η) + (fromℕ 8 * 1/[1+ n ]))
  expand n = solve 4 (λ e c η i → e :* (c :+ i) :+ η := (e :* c :+ η) :+ e :* i) refl (fromℕ 8) c η 1/[1+ n ]

private
  -- some 1/(1 + n) is below a positive number
  small : IsArchimedean → ∀ {d} → 0# < d → Σ[ n ∈ ℕ ] 1/[1+ n ] < d
  small arch {d} 0<d =
    let n , two = small-modulus arch 0<d
    in n , ≤-<-trans (≤-respˡ-≈ (+-identityʳ 1/[1+ n ]) (+-mono-≤ˡ 1/[1+ n ] (0≤1/[1+] n))) two

-- the quantity on the left of the strict inequality
quad : A → A → A → A
quad s κ e = s * (((e + e) * (e + e)) + κ)

-- The type spells both inequalities out: a user over concrete scalars
-- then matches them as written, without unfolding.
square-room : IsArchimedean → ∀ {s c κ y} → 0# ≤ s → (s * (((c + c) * (c + c)) + κ)) < y →
              Σ[ n ∈ ℕ ] (s * ((((c + 1/[1+ n ]) + (c + 1/[1+ n ])) * ((c + 1/[1+ n ]) + (c + 1/[1+ n ]))) + κ)) < y
square-room arch {s} {c} {κ} {y} 0≤s lt = n , <-respʳ-≈ (solve 2 (λ q y → q :+ (y :- q) := y) refl (quad s κ c) y)
    (≤-<-trans upper (+-mono-<ˡ (quad s κ c) (≤-<-trans step (proj₂ j))))
  where
  d : A
  d = y - quad s κ c

  j : Σ[ j ∈ ℕ ] 1/[1+ j ] < d
  j = small arch (Equivalence.to x<y⇔0<y-x lt)

  C : A
  C = s * ((fromℕ 8 * ∣ c ∣) + fromℕ 4)

  K : ℕ
  K = proj₁ (bound-ℕ arch C)

  n : ℕ
  n = proj₁ j ⊗ K

  e : A
  e = 1/[1+ n ]

  step : (C * e) ≤ 1/[1+ proj₁ j ]
  step = *1/[1+]-⊗≤ K (proj₁ j) (proj₂ (bound-ℕ arch C))

  0≤e : 0# ≤ e
  0≤e = 0≤1/[1+] n

  inner : ((fromℕ 8 * c) + (fromℕ 4 * e)) ≤ ((fromℕ 8 * ∣ c ∣) + fromℕ 4)
  inner = ≤-trans (+-mono-≤ (fromℕ 4 * e) (*-mono-≤ˡ (0≤fromℕ 8) (x≤∣x∣ c)))
    (+-mono-≤ˡ (fromℕ 8 * ∣ c ∣)
      (≤-respʳ-≈ (*-identityʳ (fromℕ 4)) (*-mono-≤ˡ (0≤fromℕ 4) (1/[1+]≤1 n))))

  gap : (s * (e * ((fromℕ 8 * c) + (fromℕ 4 * e)))) ≤ (C * e)
  gap = ≤-respʳ-≈ (solve 3 (λ s e t → s :* (e :* t) := (s :* t) :* e) refl s e _)
    (*-mono-≤ˡ 0≤s (*-mono-≤ˡ 0≤e inner))

  expand : quad s κ (c + e) ≈ (quad s κ c + (s * (e * ((fromℕ 8 * c) + (fromℕ 4 * e)))))
  expand = solve 4 (λ s c κ e →
      s :* (((c :+ e) :+ (c :+ e)) :* ((c :+ e) :+ (c :+ e)) :+ κ)
      := s :* ((c :+ c) :* (c :+ c) :+ κ) :+ s :* (e :* ((con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ con (+ 0))))))))) :* c
        :+ (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ con (+ 0))))) :* e)))
    refl s c κ e

  upper : quad s κ (c + e) ≤ (quad s κ c + (C * e))
  upper = ≤-respˡ-≈ (sym expand) (+-mono-≤ˡ (quad s κ c) gap)
