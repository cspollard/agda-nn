{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The arithmetic of "affine from sums" (Stats.Pairs.AffineFromSums), over
-- an abstract ordered Heyting field, so that qbs's signed values need not
-- be unfolded.  K times a is written fromℕ K * a.
--
--   times-cancel   (k+1) a = (k+1) b gives a = b
--   gap            for every n there is a k such that (k+1) δ = s − t with
--                  ∣s∣, ∣t∣ ≤ B gives ∣δ∣ ≤ 1/(n+1)
--   fits           for l < u and k there is a j such that ∣δ∣ ≤ 1/(j+1)
--                  puts the points (l+u ± (k+1) δ)/2 into [l , u]
--   apart, crossing, moved   the two points differ by e = (k+1) δ; and the
--                  sums with k+1 copies added
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.SumsArithmetic
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Base using () renaming (zero to fzero; suc to fsuc)
open import Data.Nat.Base using () renaming (zero to nzero; suc to suc)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper; ≤⇒0≤-; 0≤-⇒≤)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; fromℕ-*; 0≤1/[1+]; 1/[1+]-⊗; small-ℕ; shrink-ˡ; shrink-ʳ; 1/[1+]≤1)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; +-mono-≤; x<y⇔0<y-x)
open import Data.Real.Abstract.Archimedean F using (fromℕ-+; fromℕ-mono-≤; fromℕ-zero; fromℕ-suc)
open import Function.Bundles using (module Equivalence)
import Data.Nat.Properties as ℕP

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  ½ : A
  ½ = 1/[1+ 1 ]

  2½ : (½ + ½) ≈ 1#
  2½ = trans (solve 1 (λ t → t :+ t := (con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* t) refl ½)
             (1/[1+]-inverse 1)

  halve : ∀ t → ((t + t) * ½) ≈ t
  halve t = trans (solve 2 (λ t h → (t :+ t) :* h := t :* (h :+ h)) refl t ½)
                  (trans (*-cong refl 2½) (*-identityʳ t))

  -- a ≤ b, c ≥ 0 gives c a ≤ c b
  scale : ∀ {c x y} → 0# ≤ c → x ≤ y → (c * x) ≤ (c * y)
  scale {c} 0≤c x≤y = ≤-respˡ-≈ (*-comm _ c) (≤-respʳ-≈ (*-comm _ c) (*-mono-≤-nonneg 0≤c x≤y))

  add : ∀ {w x y z} → w ≤ x → y ≤ z → (w + y) ≤ (x + z)
  add {w} {x} {y} {z} p q = ≤-trans (+-mono-≤ y p)
    (≤-respˡ-≈ (+-comm y x) (≤-respʳ-≈ (+-comm z x) (+-mono-≤ x q)))

  unit : ∀ k t → (1/[1+ k ] * (fromℕ (suc k) * t)) ≈ t
  unit k t = trans (solve 3 (λ i f t → i :* (f :* t) := (f :* i) :* t) refl 1/[1+ k ] (fromℕ (suc k)) t)
                   (trans (*-cong (1/[1+]-inverse k) refl) (*-identityˡ t))

times-cancel : ∀ k {x y} → (fromℕ (suc k) * x) ≈ (fromℕ (suc k) * y) → x ≈ y
times-cancel k {x} {y} e = trans (sym (unit k x)) (trans (*-cong refl e) (unit k y))

------------------------------------------------------------------------
-- The bound on a difference

gap : ∀ (B n : ℕ) → Σ[ k ∈ ℕ ] (∀ δ s t → (fromℕ (suc k) * δ) ≈ (s - t) → ∣ s ∣ ≤ fromℕ B → ∣ t ∣ ≤ fromℕ B →
  ∣ δ ∣ ≤ 1/[1+ n ])
gap B n = k , bound
  where
  C = B ℕ.+ B
  k = C ℕ.* suc n

  i = 1/[1+ k ]
  j = 1/[1+ n ]

  large : (fromℕ C * fromℕ (suc n)) ≤ fromℕ (suc k)
  large = ≤-respˡ-≈ (fromℕ-* C (suc n)) (fromℕ-mono-≤ (ℕP.n≤1+n k))

  -- C / (k+1) ≤ 1 / (n+1)
  small : (i * fromℕ C) ≤ j
  small = ≤-respˡ-≈ left (≤-respʳ-≈ (trans (*-cong refl (*-comm j _)) (unit k j))
    (scale (0≤1/[1+] k) (scale (0≤1/[1+] n) large)))
    where
    left : (i * (j * (fromℕ C * fromℕ (suc n)))) ≈ (i * fromℕ C)
    left = *-cong refl (trans (solve 3 (λ j c f → j :* (c :* f) := (f :* j) :* c) refl j (fromℕ C) (fromℕ (suc n)))
      (trans (*-cong (1/[1+]-inverse n) refl) (*-identityˡ _)))

  bound : ∀ δ s t → (fromℕ (suc k) * δ) ≈ (s - t) → ∣ s ∣ ≤ fromℕ B → ∣ t ∣ ≤ fromℕ B → ∣ δ ∣ ≤ j
  bound δ s t e hs ht = ∣∣≤-intro (side δ (≤-respˡ-≈ (sym e) up)) (side (- δ)
    (≤-respˡ-≈ (sym flipped) down))
    where
    up : (s - t) ≤ fromℕ C
    up = ≤-respʳ-≈ (sym (fromℕ-+ B B)) (add (∣∣≤-lower hs) (∣∣≤-upper ht))

    down : (t - s) ≤ fromℕ C
    down = ≤-respʳ-≈ (sym (fromℕ-+ B B)) (add (∣∣≤-lower ht) (∣∣≤-upper hs))

    flipped : (fromℕ (suc k) * (- δ)) ≈ (t - s)
    flipped = trans (solve 2 (λ f d → f :* (:- d) := :- (f :* d)) refl (fromℕ (suc k)) δ)
      (trans (-‿cong e) (solve 2 (λ s t → :- (s :- t) := t :- s) refl s t))

    side : ∀ x → (fromℕ (suc k) * x) ≤ fromℕ C → x ≤ j
    side x h = ≤-trans (≤-respˡ-≈ (unit k x) (scale (0≤1/[1+] k) h)) small

------------------------------------------------------------------------
-- The two points of the box

module _ (arch : IsArchimedean) where

  -- a step no longer than the width
  step : ∀ {l u} → l < u → Σ[ j ∈ ℕ ] 1/[1+ j ] ≤ (u - l)
  step {l} {u} l<u = small-ℕ arch (Equivalence.to (x<y⇔0<y-x {l} {u}) l<u)

  fits : ∀ {l u} → l < u → ∀ k → Σ[ j ∈ ℕ ] (∀ δ → ∣ δ ∣ ≤ 1/[1+ j ] →
    ((fromℕ (suc k) * δ) ≤ (u - l)) × ((- (fromℕ (suc k) * δ)) ≤ (u - l)))
  fits {l} {u} l<u k = w ⊗ k , λ δ h →
    ≤-trans (≤-respʳ-≈ (1/[1+]-⊗ w k) (scale (0≤fromℕ (suc k)) (∣∣≤-lower h))) width ,
    ≤-respˡ-≈ (solve 2 (λ f d → f :* (:- d) := :- (f :* d)) refl (fromℕ (suc k)) δ)
      (≤-trans (≤-respʳ-≈ (1/[1+]-⊗ w k) (scale (0≤fromℕ (suc k)) (∣∣≤-upper h))) width)
    where
    w = proj₁ (step l<u)
    width = proj₂ (step l<u)

point : A → A → A → A
point l u e = ((l + u) + e) * ½

point-∈ : ∀ {l u e} → e ≤ (u - l) → (- e) ≤ (u - l) → point l u e ∈[ l , u ]
point-∈ {l} {u} {e} e≤ -e≤ = mk∈
  (≤-respˡ-≈ (halve l) (*-mono-≤-nonneg (0≤1/[1+] 1) (0≤-⇒≤
    (≤-respʳ-≈ (solve 3 (λ l u e → (u :- l) :- (:- e) := ((l :+ u) :+ e) :- (l :+ l)) refl l u e) (≤⇒0≤- -e≤)))))
  (≤-respʳ-≈ (halve u) (*-mono-≤-nonneg (0≤1/[1+] 1) (0≤-⇒≤
    (≤-respʳ-≈ (solve 3 (λ l u e → (u :- l) :- e := (u :+ u) :- ((l :+ u) :+ e)) refl l u e) (≤⇒0≤- e≤)))))

apart : ∀ l u e → (point l u e - point l u (- e)) ≈ e
apart l u e = trans (solve 4 (λ l u e h → ((l :+ u) :+ e) :* h :- ((l :+ u) :+ (:- e)) :* h := (e :+ e) :* h)
  refl l u e ½) (halve e)

-- with p − q = K (b − a),  K a + p = K b + q
crossing : ∀ K a b p q → (p - q) ≈ (K * (b - a)) → ((K * a) + p) ≈ ((K * b) + q)
crossing K a b p q e =
  trans (solve 3 (λ Ka p q → Ka :+ p := (Ka :+ q) :+ (p :- q)) refl (K * a) p q)
  (trans (+-cong refl e)
    (solve 4 (λ K a b q → (K :* a :+ q) :+ K :* (b :- a) := K :* b :+ q) refl K a b q))

-- K x + p = K y + q  gives  K (y − x) = p − q
moved : ∀ K x y p q → ((K * x) + p) ≈ ((K * y) + q) → (K * (y - x)) ≈ (p - q)
moved K x y p q e =
  trans (solve 5 (λ K x y p q → K :* (y :- x) := (K :* y :+ q) :- (K :* x :+ p) :+ (p :- q)) refl K x y p q)
  (trans (+-cong (+-cong (sym e) refl) refl)
    (solve 2 (λ s d → (s :- s) :+ d := d) refl ((K * x) + p) (p - q)))

------------------------------------------------------------------------
-- A precision finer than each of finitely many

total : ∀ {n} → (Fin n → ℕ) → ℕ
total {nzero}  f = 0
total {suc n} f = f fzero ℕ.+ total (λ i → f (fsuc i))

total-≥ : ∀ {n} (f : Fin n → ℕ) i → f i ℕ.≤ total f
total-≥ f fzero    = ℕP.m≤m+n _ _
total-≥ f (fsuc i) = ℕP.≤-trans (total-≥ (λ i → f (fsuc i)) i) (ℕP.m≤n+m _ (f fzero))

total-shrink : ∀ {n} (f : Fin n → ℕ) i {z} → z ≤ 1/[1+ total f ] → z ≤ 1/[1+ f i ]
total-shrink f fzero    h = shrink-ˡ (f fzero) _ h
total-shrink f (fsuc i) h = total-shrink (λ i → f (fsuc i)) i (shrink-ʳ (f fzero) _ h)

------------------------------------------------------------------------

unit-bound : ∀ {y} → y ∈[ 0# , 1# ] → ∣ y ∣ ≤ fromℕ 1
unit-bound {y} (mk∈ low high) = ∣∣≤-intro (≤-respʳ-≈ one high) (≤-respʳ-≈ one (≤-trans
  (0≤-⇒≤ (≤-respʳ-≈ (solve 1 (λ y → y := con (+ 0) :- (:- y)) refl y) low)) positive))
  where
  one : 1# ≈ fromℕ 1
  one = sym (trans (fromℕ-suc 0) (trans (+-cong refl fromℕ-zero) (+-identityʳ 1#)))

  positive : 0# ≤ 1#
  positive = ≤-trans (0≤1/[1+] 0) (1/[1+]≤1 0)
