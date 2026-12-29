{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A homogeneous linear system with one more unknown than equations has a
-- solution that is not zero: over an ordered Heyting field whose order
-- is decided (DecidesOrder), by elimination.  The solution has a
-- coordinate equal to 1.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Field.Kernel
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Field.Properties F using (0<⇒#0; <0⇒#0; _⁻¹[_]; ⁻¹-inverse)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-zero; Σ-cong; Σ-cong<; Σ-split; Σ--; Σ-*ˡ)
import Data.Real.Abstract.Solver.Ring

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; _:-_; :-_; _:=_)

-- The order is decided.
DecidesOrder : Set (a ⊔ˡ ℓ₃)
DecidesOrder = ∀ x y → (x ≤ y) ⊎ (y < x)

-- Below m, either some index is good or every index is bad.
search : ∀ {p q} {P : ℕ → Set p} {Q : ℕ → Set q} → (∀ n → P n ⊎ Q n) → ∀ m →
         (Σ[ n ∈ ℕ ] (n ℕ.< m × P n)) ⊎ (∀ n → n ℕ.< m → Q n)
search f zero    = inj₂ (λ _ ())
search {P = P} {Q = Q} f (suc m) = step (search f m) (f m)
  where
  last : (∀ n → n ℕ.< m → Q n) → Q m → ∀ n → n ℕ.< suc m → Q n
  last h qm n (s≤s n≤m) = split (ℕP.m≤n⇒m<n∨m≡n n≤m)
    where
    split : (n ℕ.< m) ⊎ (n ≡ m) → Q n
    split (inj₁ n<m) = h n n<m
    split (inj₂ ≡.refl) = qm
  step : (Σ[ n ∈ ℕ ] (n ℕ.< m × P n)) ⊎ (∀ n → n ℕ.< m → Q n) → P m ⊎ Q m →
         (Σ[ n ∈ ℕ ] (n ℕ.< suc m × P n)) ⊎ (∀ n → n ℕ.< suc m → Q n)
  step (inj₁ (n , n<m , pn)) _         = inj₁ (n , ℕP.m<n⇒m<1+n n<m , pn)
  step (inj₂ h)              (inj₁ pm) = inj₁ (m , ℕP.n<1+n m , pm)
  step (inj₂ h)              (inj₂ qm) = inj₂ (last h qm)

private
  apartOrZero : DecidesOrder → ∀ x → (x # 0#) ⊎ (x ≈ 0#)
  apartOrZero dec x = first (dec x 0#)
    where
    second : x ≤ 0# → (0# ≤ x) ⊎ (x < 0#) → (x # 0#) ⊎ (x ≈ 0#)
    second x≤0 (inj₁ 0≤x) = inj₂ (≤-antisym x≤0 0≤x)
    second x≤0 (inj₂ x<0) = inj₁ (<0⇒#0 x<0)
    first : (x ≤ 0#) ⊎ (0# < x) → (x # 0#) ⊎ (x ≈ 0#)
    first (inj₁ x≤0) = second x≤0 (dec 0# x)
    first (inj₂ 0<x) = inj₁ (0<⇒#0 0<x)

  -- the indices other than p, in order
  skip : ℕ → ℕ → ℕ
  skip zero    j       = suc j
  skip (suc p) zero    = zero
  skip (suc p) (suc j) = suc (skip p j)

  -- y with the value v put in at p
  ins : ℕ → A → (ℕ → A) → ℕ → A
  ins zero    v y zero    = v
  ins zero    v y (suc j) = y j
  ins (suc p) v y zero    = y zero
  ins (suc p) v y (suc j) = ins p v (λ i → y (suc i)) j

  ins-at : ∀ p v y → ins p v y p ≡ v
  ins-at zero    v y = ≡.refl
  ins-at (suc p) v y = ins-at p v (λ i → y (suc i))

  ins-skip : ∀ p v y j → ins p v y (skip p j) ≡ y j
  ins-skip zero    v y j       = ≡.refl
  ins-skip (suc p) v y zero    = ≡.refl
  ins-skip (suc p) v y (suc j) = ins-skip p v (λ i → y (suc i)) j

  skip-< : ∀ p {j n} → j ℕ.< n → skip p j ℕ.< suc n
  skip-< zero    j<n                 = s≤s j<n
  skip-< (suc p) {zero}  _           = s≤s z≤n
  skip-< (suc p) {suc j} (s≤s j<n)   = s≤s (skip-< p j<n)

  Σ-head : ∀ f n → (Σ[< suc n ] f) ≈ (f 0 + (Σ[< n ] (λ i → f (suc i))))
  Σ-head f n = trans (Σ-split f 1 n) (+-cong (+-identityˡ (f 0)) refl)

  Σ-skip : ∀ f n p → p ℕ.< suc n → (Σ[< suc n ] f) ≈ (f p + (Σ[< n ] (λ j → f (skip p j))))
  Σ-skip f n       zero    _         = Σ-head f n
  Σ-skip f zero    (suc p) (s≤s ())
  Σ-skip f (suc n) (suc p) (s≤s p<n) = trans (Σ-head f (suc n))
    (trans (+-cong refl (Σ-skip (λ i → f (suc i)) n p p<n))
    (trans (solve 3 (λ x y z → x :+ (y :+ z) := y :+ (x :+ z)) refl (f 0) (f (suc p))
              (Σ[< n ] (λ j → f (suc (skip p j)))))
      (+-cong refl (sym (Σ-head (λ j → f (skip (suc p) j)) n)))))

-- A solution of the first m equations in the unknowns x 0, …, x m.
Solution : (m : ℕ) → (ℕ → ℕ → A) → Set (a ⊔ˡ ℓ)
Solution m M = Σ[ x ∈ (ℕ → A) ] ((Σ[ j ∈ ℕ ] (j ℕ.< suc m × x j ≈ 1#)) ×
                 (∀ i → i ℕ.< m → (Σ[< suc m ] (λ j → M i j * x j)) ≈ 0#))

kernel : DecidesOrder → ∀ m M → Solution m M
kernel dec zero    M = (λ _ → 1#) , (0 , s≤s z≤n , refl) , (λ _ ())
kernel dec (suc m) M = choose (search (λ j → apartOrZero dec (M 0 j)) (suc (suc m)))
  where
  -- the first equation is empty: drop it, and the first unknown
  drop : (∀ j → j ℕ.< suc (suc m) → M 0 j ≈ 0#) → Solution (suc m) M
  drop z = lift (kernel dec m (λ i j → M (suc i) (suc j)))
    where
    lift : Solution m (λ i j → M (suc i) (suc j)) → Solution (suc m) M
    lift (y , (j , j< , yj) , eqs) = x , (suc j , s≤s j< , yj) , eqs′
      where
      x : ℕ → A
      x = ins 0 0# y
      tail : ∀ i → (Σ[< suc (suc m) ] (λ j → M i j * x j)) ≈ (Σ[< suc m ] (λ j → M i (suc j) * y j))
      tail i = trans (Σ-head (λ j → M i j * x j) (suc m))
        (trans (+-cong (zeroʳ (M i 0)) refl) (+-identityˡ _))
      first : (Σ[< suc m ] (λ j → M 0 (suc j) * y j)) ≈ 0#
      first = trans (Σ-cong< (suc m) (λ j j< → trans (*-cong (z (suc j) (s≤s j<)) refl) (zeroˡ (y j))))
                    (Σ-zero (suc m))
      eqs′ : ∀ i → i ℕ.< suc m → (Σ[< suc (suc m) ] (λ j → M i j * x j)) ≈ 0#
      eqs′ zero    _        = trans (tail 0) first
      eqs′ (suc i) (s≤s i<) = trans (tail (suc i)) (eqs i i<)

  -- eliminate the unknown p with the first equation
  pivot : ∀ p → p ℕ.< suc (suc m) → M 0 p # 0# → Solution (suc m) M
  pivot p p< ap = lift (kernel dec m N)
    where
    u : A
    u = M 0 p ⁻¹[ ap ]
    N : ℕ → ℕ → A
    N i j = M (suc i) (skip p j) - ((M (suc i) p * u) * M 0 (skip p j))
    lift : Solution m N → Solution (suc m) M
    lift (y , (j , j< , yj) , eqs) =
      x , (skip p j , skip-< p j< , trans (reflexive (ins-skip p v y j)) yj) , eqs′
      where
      S : ℕ → A
      S i = Σ[< suc m ] (λ j → M i (skip p j) * y j)
      v : A
      v = - (u * S 0)
      x : ℕ → A
      x = ins p v y
      split : ∀ i → (Σ[< suc (suc m) ] (λ j → M i j * x j)) ≈ ((M i p * v) + S i)
      split i = trans (Σ-skip (λ j → M i j * x j) (suc m) p p<)
        (+-cong (*-cong refl (reflexive (ins-at p v y)))
                (Σ-cong (suc m) (λ j → *-cong refl (reflexive (ins-skip p v y j)))))
      reduced : ∀ i → (Σ[< suc m ] (λ j → N i j * y j)) ≈ (S (suc i) - ((M (suc i) p * u) * S 0))
      reduced i = trans
        (Σ-cong (suc m) (λ j → solve 4 (λ b c d e → (b :- (c :* d)) :* e := (b :* e) :- (c :* (d :* e))) refl
           (M (suc i) (skip p j)) (M (suc i) p * u) (M 0 (skip p j)) (y j)))
        (trans (Σ-- (λ j → M (suc i) (skip p j) * y j) (λ j → (M (suc i) p * u) * (M 0 (skip p j) * y j)) (suc m))
          (+-cong refl (-‿cong (Σ-*ˡ (M (suc i) p * u) (λ j → M 0 (skip p j) * y j) (suc m)))))
      eqs′ : ∀ i → i ℕ.< suc m → (Σ[< suc (suc m) ] (λ j → M i j * x j)) ≈ 0#
      eqs′ zero _ = trans (split 0)
        (trans (solve 3 (λ b c s → (b :* (:- (c :* s))) :+ s := s :- ((b :* c) :* s)) refl (M 0 p) u (S 0))
        (trans (+-cong refl (-‿cong (trans (*-cong (⁻¹-inverse ap) refl) (*-identityˡ (S 0)))))
               (-‿inverseʳ (S 0))))
      eqs′ (suc i) (s≤s i<) = trans (split (suc i))
        (trans (solve 4 (λ b c s r → (b :* (:- (c :* s))) :+ r := r :- ((b :* c) :* s)) refl
                 (M (suc i) p) u (S 0) (S (suc i)))
          (trans (sym (reduced i)) (eqs i i<)))

  choose : (Σ[ p ∈ ℕ ] (p ℕ.< suc (suc m) × (M 0 p # 0#))) ⊎ (∀ j → j ℕ.< suc (suc m) → M 0 j ≈ 0#) →
           Solution (suc m) M
  choose (inj₁ (p , p< , ap)) = pivot p p< ap
  choose (inj₂ z)             = drop z
