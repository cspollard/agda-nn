{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Continuity.Box
-- (UPSTREAM.md).  Same parameters as the target module.
--
--   ucᴮ-resp   in an Archimedean field, a function uniformly continuous
--              on a box takes ≈ values at points of the box that agree
--              (≈) on the first d coordinates
--   common-ℕ     for finitely many i < d, a natural number serving each i
--                gives one serving all, if a larger one serves too
--   ucᴮ-common   finitely many functions uniformly continuous on a box
--                have a common modulus
--   gridᴮ K x y j   the points x + j/(1+K) · (y − x) of the segment
--                from x (gridᴮ-start, j = 0) to y (gridᴮ-end, j = 1+K);
--                they lie in any box containing x and y (gridᴮ-∈)
--   gridᴮ-fine   Archimedean: one K makes consecutive points of every such
--                segment in the box 1/[1+ m ]-close
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Continuity.Box
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst) renaming (sym to ≡-sym)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; Within; mkWithin)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤-≤; -‿anti-≤; *-mono-≤-nonneg; 0≤+0≤)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]-anti; bound-ℕ)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ≈0⇒∣∣≤; ∣∣≤-upper; ∣∣≤-lower; ∣∣≤-nonneg; ∣∣≤-resp-≈; ∣∣≤-intro; ∣*∣≤; ≤⇒0≤-; 0≤-⇒≤; 0≤*0≤)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Continuity.Box F L using (Point; _∈ᴮ[_,_]; Close; IsUniformlyContinuousᴮ)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import Upstream.Complete F using (Within-all⇒≈)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

ucᴮ-resp : IsArchimedean → ∀ {d l u f} → IsUniformlyContinuousᴮ d l u f →
           ∀ {x y} → _∈ᴮ[_,_] {d} x l u → _∈ᴮ[_,_] {d} y l u →
           (∀ i → i <ℕ d → x i ≈ y i) → f x ≈ f y
ucᴮ-resp arch {f = f} uc {x} {y} x∈ y∈ e = Within-all⇒≈ arch within
  where
  open IsUniformlyContinuousᴮ uc

  close : ∀ n → ∣ f x - f y ∣ ≤ 1/[1+ n ]
  close n = est n x y x∈ y∈ (λ i i<d →
    ≈0⇒∣∣≤ (trans (+-cong (e i i<d) refl) (-‿inverseʳ (y i))) (0≤1/[1+] (ω n)))

  within : ∀ n → Within 1/[1+ n ] (f x) (f y)
  within n = mkWithin (∣∣≤-lower (close n))
    (≤-respˡ-≈ (solve 2 (λ a b → :- (a :- b) := b :- a) refl (f x) (f y)) (∣∣≤-upper (close n)))

common-ℕ : ∀ {p} d {P : ℕ → ℕ → Set p} → (∀ i {m n} → m ℕ.≤ n → P i m → P i n) →
           (∀ i → i <ℕ d → Σ[ n ∈ ℕ ] P i n) → Σ[ n ∈ ℕ ] (∀ i → i <ℕ d → P i n)
common-ℕ zero    mono each = 0 , λ i ()
common-ℕ (suc d) {P} mono each = m ℕ.+ n , λ i i<1+d → case i (ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred i<1+d))
  where
  below = common-ℕ d mono (λ i i<d → each i (ℕP.m<n⇒m<1+n i<d))

  m n : ℕ
  m = proj₁ below
  n = proj₁ (each d (ℕP.n<1+n d))

  case : ∀ i → i <ℕ d ⊎ i ≡ d → P i (m ℕ.+ n)
  case i (inj₁ i<d) = mono i (ℕP.m≤m+n m n) (proj₂ below i i<d)
  case i (inj₂ i≡d) = subst (λ k → P k (m ℕ.+ n)) (≡-sym i≡d)
                            (mono d (ℕP.m≤n+m n m) (proj₂ (each d (ℕP.n<1+n d))))

ucᴮ-common : ∀ {p l u} d (f : Point → Point) → (∀ i → i <ℕ d → IsUniformlyContinuousᴮ p l u (λ x → f x i)) →
  Σ[ ω ∈ (ℕ → ℕ) ] (∀ n x y → _∈ᴮ[_,_] {p} x l u → _∈ᴮ[_,_] {p} y l u →
    Close p 1/[1+ ω n ] x y → Close d 1/[1+ n ] (f x) (f y))
ucᴮ-common {p} {l} {u} d f uc = (λ n → proj₁ (at n)) , λ n x y x∈ y∈ close i i<d → proj₂ (at n) i i<d x y x∈ y∈ close
  where
  at : ∀ n → Σ[ m ∈ ℕ ] (∀ i → i <ℕ d → ∀ x y → _∈ᴮ[_,_] {p} x l u → _∈ᴮ[_,_] {p} y l u →
         Close p 1/[1+ m ] x y → ∣ f x i - f y i ∣ ≤ 1/[1+ n ])
  at n = common-ℕ d
    (λ i m≤m′ h x y x∈ y∈ close → h x y x∈ y∈ (λ e e<p → ≤-trans (close e e<p) (1/[1+]-anti m≤m′)))
    (λ i i<d → IsUniformlyContinuousᴮ.ω (uc i i<d) n , IsUniformlyContinuousᴮ.est (uc i i<d) n)

gridᴮ : ℕ → Point → Point → ℕ → Point
gridᴮ K x y j i = x i + ((fromℕ j * 1/[1+ K ]) * (y i - x i))

gridᴮ-start : ∀ K x y i → gridᴮ K x y 0 i ≈ x i
gridᴮ-start K x y i = solve 3 (λ x y h → x :+ (con (+ 0) :* h) :* (y :- x) := x) refl (x i) (y i) 1/[1+ K ]

gridᴮ-end : ∀ K x y i → gridᴮ K x y (suc K) i ≈ y i
gridᴮ-end K x y i = trans (+-cong refl (*-cong (1/[1+]-inverse K) refl))
                          (solve 2 (λ x y → x :+ con (+ 1) :* (y :- x) := y) refl (x i) (y i))

gridᴮ-∈ : ∀ {d l u x y} K {j} → j ℕ.≤ suc K → _∈ᴮ[_,_] {d} x l u → _∈ᴮ[_,_] {d} y l u →
          _∈ᴮ[_,_] {d} (gridᴮ K x y j) l u
gridᴮ-∈ {d} {l} {u} {x} {y} K {j} j≤ x∈ y∈ i i<d = mk∈
  (0≤-⇒≤ (≤-respʳ-≈ (solve 4 (λ t x y l → (con (+ 1) :- t) :* (x :- l) :+ t :* (y :- l)
                                          := (x :+ t :* (y :- x)) :- l) refl t (x i) (y i) (l i))
    (0≤+0≤ (0≤*0≤ (≤⇒0≤- t≤1) (≤⇒0≤- (_∈[_,_].lo (x∈ i i<d)))) (0≤*0≤ 0≤t (≤⇒0≤- (_∈[_,_].lo (y∈ i i<d)))))))
  (0≤-⇒≤ (≤-respʳ-≈ (solve 4 (λ t x y u → (con (+ 1) :- t) :* (u :- x) :+ t :* (u :- y)
                                          := u :- (x :+ t :* (y :- x))) refl t (x i) (y i) (u i))
    (0≤+0≤ (0≤*0≤ (≤⇒0≤- t≤1) (≤⇒0≤- (_∈[_,_].hi (x∈ i i<d)))) (0≤*0≤ 0≤t (≤⇒0≤- (_∈[_,_].hi (y∈ i i<d)))))))
  where
  t : A
  t = fromℕ j * 1/[1+ K ]

  0≤t : 0# ≤ t
  0≤t = 0≤*0≤ (0≤fromℕ j) (0≤1/[1+] K)

  t≤1 : t ≤ 1#
  t≤1 = ≤-respʳ-≈ (1/[1+]-inverse K) (*-mono-≤-nonneg (0≤1/[1+] K) (fromℕ-mono-≤ j≤))

gridᴮ-fine : IsArchimedean → ∀ d l u m → Σ[ K ∈ ℕ ] (∀ x y → _∈ᴮ[_,_] {d} x l u → _∈ᴮ[_,_] {d} y l u →
  ∀ j → Close d 1/[1+ m ] (gridᴮ K x y j) (gridᴮ K x y (suc j)))
gridᴮ-fine arch d l u m = m ⊗ B , λ x y x∈ y∈ j i i<d →
  ∣∣≤-resp-≈ (solve 4 (λ x y f h → (x :- y) :* h
                                   := (x :+ (f :* h) :* (y :- x)) :- (x :+ ((con (+ 1) :+ f) :* h) :* (y :- x)))
                      refl (x i) (y i) (fromℕ j) 1/[1+ m ⊗ B ])
    (≤-trans (∣*∣≤ (∣∣≤-intro (spread (x∈ i i<d) (y∈ i i<d))
                              (≤-respˡ-≈ (solve 2 (λ x y → y :- x := :- (x :- y)) refl (x i) (y i))
                                         (spread (y∈ i i<d) (x∈ i i<d))))
                   (∣∣≤-nonneg (0≤1/[1+] (m ⊗ B))))
             (*1/[1+]-⊗≤ B m (proj₂ bound i i<d)))
  where
  bound : Σ[ B ∈ ℕ ] (∀ i → i <ℕ d → (u i - l i) ≤ fromℕ B)
  bound = common-ℕ d (λ i m≤n h → ≤-trans h (fromℕ-mono-≤ m≤n)) (λ i _ → bound-ℕ arch (u i - l i))

  B : ℕ
  B = proj₁ bound

  spread : ∀ {i x y} → _∈[_,_] x (l i) (u i) → _∈[_,_] y (l i) (u i) → (x - y) ≤ (u i - l i)
  spread x∈ y∈ = +-mono-≤-≤ (_∈[_,_].hi x∈) (-‿anti-≤ (_∈[_,_].lo y∈))
