{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- For UAT.Pairs.Basis: the points of the grid of mesh 2t = 1/g in the
-- cube [0,1]ᵈ, numbered by the digits in base 1 + g, and a 1-Lipschitz
-- function that takes a given value ±t at each of the first 1 + M of
-- them: the least of v n + (the sup distance to point n).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.BasisHat
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; _≢_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; *-mono-≤-nonneg; 0≤+0≤)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb; ⊔-lub; ⊔-lub-<)
open IsPseudoOrderedLattice L using (x⊓y≤x; x⊓y≤y; x≤x⊔y; y≤x⊔y)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈)
open import UAT.Base F L using (Point; Close)
open import Upstream.Field.Kernel F L using (search)
open import UAT.Graph.Digits using (dm; dm-ok; dig)
open import UAT.Pairs.BasisStatements F L
import Data.Real.Abstract.Solver.Ring

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; _:-_; :-_; _:=_)

------------------------------------------------------------------------
-- Moving terms across ≤

≤+⇒-≤ : ∀ {x y r} → x ≤ (y + r) → (x - r) ≤ y
≤+⇒-≤ {x} {y} {r} h = ≤-respʳ-≈ (solve 2 (λ y r → (y :+ r) :+ (:- r) := y) refl y r) (+-mono-≤ (- r) h)

-≤⇒≤+ : ∀ {x y r} → (x - r) ≤ y → x ≤ (y + r)
-≤⇒≤+ {x} {y} {r} h = ≤-respˡ-≈ (solve 2 (λ x r → (x :+ (:- r)) :+ r := x) refl x r) (+-mono-≤ r h)

≤+⇒-≤′ : ∀ {x y r} → x ≤ (y + r) → (x - y) ≤ r
≤+⇒-≤′ {x} {y} {r} h = ≤-respʳ-≈ (solve 2 (λ y r → (y :+ r) :+ (:- y) := r) refl y r) (+-mono-≤ (- y) h)

------------------------------------------------------------------------
-- The least and the greatest of f 0, …, f m

least : (ℕ → A) → ℕ → A
least f zero    = f 0
least f (suc m) = least f m ⊓ f (suc m)

most : (ℕ → A) → ℕ → A
most f zero    = f 0
most f (suc m) = most f m ⊔ f (suc m)

private
  last-or : ∀ {p} {P : ℕ → Set p} m → (∀ i → i ℕ.≤ m → P i) → P (suc m) →
            ∀ i → i ℕ.≤ suc m → P i
  last-or {P = P} m h l i i≤ = split (ℕP.m≤n⇒m<n∨m≡n i≤)
    where
    split : (i ℕ.< suc m) ⊎ (i ≡ suc m) → P i
    split (inj₁ (s≤s i≤m)) = h i i≤m
    split (inj₂ ≡.refl)    = l

least-≤ : ∀ f m i → i ℕ.≤ m → least f m ≤ f i
least-≤ f zero    .zero ℕ.z≤n = ≤-refl
least-≤ f (suc m) = last-or m
  (λ i i≤m → ≤-trans (x⊓y≤x (least f m) (f (suc m))) (least-≤ f m i i≤m))
  (x⊓y≤y (least f m) (f (suc m)))

least-glb : ∀ f m {z} → (∀ i → i ℕ.≤ m → z ≤ f i) → z ≤ least f m
least-glb f zero    h = h 0 ℕ.z≤n
least-glb f (suc m) h = ⊓-glb (least-glb f m (λ i i≤m → h i (ℕP.m≤n⇒m≤1+n i≤m))) (h (suc m) ℕP.≤-refl)

≤-most : ∀ f m i → i ℕ.≤ m → f i ≤ most f m
≤-most f zero    .zero ℕ.z≤n = ≤-refl
≤-most f (suc m) = last-or m
  (λ i i≤m → ≤-trans (≤-most f m i i≤m) (x≤x⊔y (most f m) (f (suc m))))
  (y≤x⊔y (most f m) (f (suc m)))

most-< : ∀ f m {z} → (∀ i → i ℕ.≤ m → f i < z) → most f m < z
most-< f zero    h = h 0 ℕ.z≤n
most-< f (suc m) h = ⊔-lub-< (most-< f m (λ i i≤m → h i (ℕP.m≤n⇒m≤1+n i≤m))) (h (suc m) ℕP.≤-refl)

------------------------------------------------------------------------
-- The sup distance on the first d coordinates

dist : ℕ → Point → Point → A
dist zero    x y = 0#
dist (suc d) x y = dist d x y ⊔ ∣ x d - y d ∣

0≤dist : ∀ d x y → 0# ≤ dist d x y
0≤dist zero    x y = ≤-refl
0≤dist (suc d) x y = ≤-trans (0≤dist d x y) (x≤x⊔y _ _)

≤-dist : ∀ d x y i → i ℕ.< d → ∣ x i - y i ∣ ≤ dist d x y
≤-dist (suc d) x y i (s≤s i≤d) = split (ℕP.m≤n⇒m<n∨m≡n i≤d)
  where
  split : (i ℕ.< d) ⊎ (i ≡ d) → ∣ x i - y i ∣ ≤ dist (suc d) x y
  split (inj₁ i<d)    = ≤-trans (≤-dist d x y i i<d) (x≤x⊔y _ _)
  split (inj₂ ≡.refl) = y≤x⊔y _ _

dist-lub : ∀ d x y {r} → 0# ≤ r → (∀ i → i ℕ.< d → ∣ x i - y i ∣ ≤ r) → dist d x y ≤ r
dist-lub zero    x y 0≤r h = 0≤r
dist-lub (suc d) x y 0≤r h = ⊔-lub (dist-lub d x y 0≤r (λ i i<d → h i (ℕP.m<n⇒m<1+n i<d))) (h d (ℕP.n<1+n d))

------------------------------------------------------------------------
-- The grid

-- two indices below (1 + g)ᵈ with the same d digits are equal
digits-inj : ∀ g d n n′ → n ℕ.< suc g ^ d → n′ ℕ.< suc g ^ d →
             (∀ i → i ℕ.< d → dig g n i ≡ dig g n′ i) → n ≡ n′
digits-inj g zero    zero    zero     _       _        _ = ≡.refl
digits-inj g zero    (suc n) n′       (s≤s ()) _       _
digits-inj g zero    zero    (suc n′) _       (s≤s ()) _
digits-inj g (suc d) n n′ n< n′< same =
  ≡.trans (≡.sym (proj₁ (dm-ok g n)))
    (≡.trans (≡.cong₂ (λ q r → q ℕ.* suc g ℕ.+ r) quot (same 0 (s≤s ℕ.z≤n))) (proj₁ (dm-ok g n′)))
  where
  small : ∀ j → j ℕ.< suc g ^ suc d → proj₁ (dm g j) ℕ.< suc g ^ d
  small j j< = ℕP.*-cancelʳ-< (suc g) (proj₁ (dm g j)) (suc g ^ d)
    (ℕP.≤-<-trans (ℕP.≤-trans (ℕP.m≤m+n _ (proj₂ (dm g j))) (ℕP.≤-reflexive (proj₁ (dm-ok g j))))
      (ℕP.<-≤-trans j< (ℕP.≤-reflexive (ℕP.*-comm (suc g) (suc g ^ d)))))
  quot : proj₁ (dm g n) ≡ proj₁ (dm g n′)
  quot = digits-inj g d _ _ (small n n<) (small n′ n′<) (λ i i<d → same (suc i) (s≤s i<d))

differ : ∀ (f h : ℕ → ℕ) d → (Σ[ i ∈ ℕ ] (i ℕ.< d × f i ≢ h i)) ⊎ (∀ i → i ℕ.< d → f i ≡ h i)
differ f h = search (λ i → decide (f i ℕP.≟ h i))
  where
  decide : ∀ {x y : ℕ} → Dec (x ≡ y) → (x ≢ y) ⊎ (x ≡ y)
  decide (yes p) = inj₂ p
  decide (no np) = inj₁ np

module Grid (g d : ℕ) (t : A) (0<t : 0# < t) (mesh : (fromℕ g * (t + t)) ≈ 1#) where

  h : A
  h = t + t

  0≤t : 0# ≤ t
  0≤t = <⇒≤ 0<t

  0≤h : 0# ≤ h
  0≤h = 0≤+0≤ 0≤t 0≤t

  point : ℕ → Point
  point n i = fromℕ (dig g n i) * h

  -- every digit is at most g
  private
    dig≤ : ∀ i n → dig g n i ℕ.≤ g
    dig≤ zero    n = ℕ.s≤s⁻¹ (proj₂ (dm-ok g n))
    dig≤ (suc i) n = dig≤ i (proj₁ (dm g n))

  point-cube : ∀ n → InCube d (point n)
  point-cube n i _ = mk∈
    (≤-respˡ-≈ (zeroˡ h) (*-mono-≤-nonneg 0≤h (0≤fromℕ (dig g n i))))
    (≤-respʳ-≈ mesh (*-mono-≤-nonneg 0≤h (fromℕ-mono-≤ (dig≤ i n))))

  private
    gap< : ∀ p q → p ℕ.< q → h ≤ ∣ (fromℕ p * h) - (fromℕ q * h) ∣
    gap< p q p<q = ≤-trans
      (≤-respˡ-≈ (solve 2 (λ x h → (x :* h :+ h) :+ (:- (x :* h)) := h) refl (fromℕ p) h)
        (+-mono-≤ (- (fromℕ p * h)) step))
      (≤-respˡ-≈ (solve 2 (λ x y → :- (x :- y) := y :+ (:- x)) refl (fromℕ p * h) (fromℕ q * h))
        (-x≤∣x∣ _))
      where
      step : ((fromℕ p * h) + h) ≤ (fromℕ q * h)
      step = ≤-respˡ-≈ (trans (distribʳ h 1# (fromℕ p)) (trans (+-cong (*-identityˡ h) refl) (+-comm _ _)))
        (*-mono-≤-nonneg 0≤h (fromℕ-mono-≤ p<q))

    gap : ∀ p q → p ≢ q → h ≤ ∣ (fromℕ p * h) - (fromℕ q * h) ∣
    gap p q p≢q = split (ℕP.<-cmp p q)
      where
      split : _ → h ≤ ∣ (fromℕ p * h) - (fromℕ q * h) ∣
      split (tri< p<q _ _) = gap< p q p<q
      split (tri≈ _ p≡q _) = ⊥-elim (p≢q p≡q)
      split (tri> _ _ q<p) = ≤-respʳ-≈ (∣x-y∣≈∣y-x∣ _ _) (gap< q p q<p)

  -- different points are a mesh apart
  apart : ∀ n n′ → n ℕ.< suc g ^ d → n′ ℕ.< suc g ^ d → n ≢ n′ → h ≤ dist d (point n) (point n′)
  apart n n′ n< n′< n≢ = split (differ (dig g n) (dig g n′) d)
    where
    split : (Σ[ i ∈ ℕ ] (i ℕ.< d × dig g n i ≢ dig g n′ i)) ⊎ (∀ i → i ℕ.< d → dig g n i ≡ dig g n′ i) →
            h ≤ dist d (point n) (point n′)
    split (inj₁ (i , i<d , ne)) = ≤-trans (gap _ _ ne) (≤-dist d (point n) (point n′) i i<d)
    split (inj₂ same) = ⊥-elim (n≢ (digits-inj g d n n′ n< n′< same))

  ----------------------------------------------------------------------
  -- The function with the value v n at point n, for n ≤ M

  module Hat (M : ℕ) (M< : M ℕ.< suc g ^ d) (v : ℕ → A)
             (v≤ : ∀ n → v n ≤ t) (≤v : ∀ n → (- t) ≤ v n) where

    cone : Point → ℕ → A
    cone x n = v n + dist d x (point n)

    T : Point → A
    T x = least (cone x) M

    private
      T-step : ∀ x y r → 0# ≤ r → Close d r x y → T x ≤ (T y + r)
      T-step x y r 0≤r close = -≤⇒≤+ (least-glb (cone y) M (λ n n≤ →
        ≤+⇒-≤ (≤-trans (least-≤ (cone x) M n n≤)
          (≤-respʳ-≈ (sym (+-assoc _ _ _)) (+-mono-≤ˡ (v n) (move n))))))
        where
        move : ∀ n → dist d x (point n) ≤ (dist d y (point n) + r)
        move n = dist-lub d x (point n) (0≤+0≤ (0≤dist d y (point n)) 0≤r) (λ i i<d →
          ∣∣≤-resp-≈
            (solve 3 (λ x y p → (y :- p) :+ (x :- y) := x :- p) refl (x i) (y i) (point n i))
            (∣+∣≤ (≤-dist d y (point n) i i<d) (close i i<d)))

    T-lipschitz : Lipschitz₁ d T
    T-lipschitz x y r 0≤r close = ∣∣≤-intro
      (≤+⇒-≤′ (T-step x y r 0≤r close))
      (≤-respˡ-≈ (solve 2 (λ a b → b :- a := :- (a :- b)) refl (T x) (T y))
        (≤+⇒-≤′ (T-step y x r 0≤r (λ i i<d → ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (x i) (y i)) (close i i<d)))))

    T-point : ∀ n → n ℕ.≤ M → T (point n) ≈ v n
    T-point n n≤ = ≤-antisym upper (least-glb (cone (point n)) M lower)
      where
      zero-dist : dist d (point n) (point n) ≤ 0#
      zero-dist = dist-lub d (point n) (point n) ≤-refl (λ i _ →
        ∣∣≤-resp-≈ (sym (-‿inverseʳ (point n i))) (∣∣≤-nonneg ≤-refl))
      upper : T (point n) ≤ v n
      upper = ≤-trans (least-≤ (cone (point n)) M n n≤)
        (≤-respʳ-≈ (+-identityʳ (v n)) (+-mono-≤ˡ (v n) zero-dist))
      lower : ∀ n′ → n′ ℕ.≤ M → v n ≤ cone (point n) n′
      lower n′ n′≤ = split (n ℕP.≟ n′)
        where
        split : Dec (n ≡ n′) → v n ≤ cone (point n) n′
        split (yes ≡.refl) = ≤-respˡ-≈ (+-identityʳ (v n))
          (+-mono-≤ˡ (v n) (0≤dist d (point n) (point n)))
        split (no n≢) = ≤-trans (v≤ n) (≤-respˡ-≈ (solve 1 (λ t → (:- t) :+ (t :+ t) := t) refl t)
          (+-mono-≤-≤ (≤v n′)
            (apart n n′ (ℕP.≤-<-trans n≤ M<) (ℕP.≤-<-trans n′≤ M<) n≢)))
