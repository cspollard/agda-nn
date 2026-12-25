{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The pair condition makes a uniformly continuous function on a box
-- affine.  This is the analytic core of the embedder half of the PAIRS
-- theorem (Wehenkel, Kagan, Heinrich and Pollard, 2026): an embedder
-- sufficient on sets of size 2 determines a sufficient statistic that
-- is affine in the embedding (UAT.Pairs.Embedder).  The statistical
-- half, that an affine relation gives equal posteriors at every sample
-- size, is qbs's Inference.PairsTheorem.
--
--   PairCondition d l u g   g y₁ + g y₂ depends only on y₁ + y₂, for
--                           y₁, y₂ in the box Πᵢ<d [ l i , u i ]
--   IsAffineᴮ d l u g       g y ≈ b + Σᵢ<d a i · y i on the box
--   pair⇒affine             Archimedean, l i < u i, g uniformly
--                           continuous on the box with the pair
--                           condition ⇒ IsAffineᴮ
--   PairConditionᵛ, IsAffineᵛ, pair⇒affineᵛ
--                           the same for g with k coordinates, by
--                           coordinates: a matrix M and a vector b
--
-- Route: with c the midpoint of the box and h its half-widths, G x =
-- g (c + h·x) − g c is uniformly continuous on [−1, 1]ᵈ, and the pair
-- condition at (c + h·x, c + h·y) and (c + h·(x + y), c) makes it
-- additive there.  Cauchy's equation on a box (Data.Real.Abstract.
-- Continuity.Additive) makes G linear.
--
-- d = 0 is included (g is then constant).  Coordinates i ≥ d of a point
-- play no part.  g is not asked to respect ≈: uniform continuity gives
-- that in an Archimedean field (Upstream.Continuity.Box).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Affine
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
  using (_⁻¹[_]; ⁻¹-inverse; x<y⇔0<y-x; 0<*0<; 0<⇒#0; 0<⇒0<⁻¹; *-mono-≤-nonneg; +-mono-≤; +-mono-≤ˡ; -‿anti-≤; ≤⇒-≤0)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-resp-≈; ∣*∣≤; 0≤∣x∣; *-mono-≤ˡ)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; bound-ℕ; fromℕ≤suc)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong<; Σ--; Σ-single≤; δ)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Continuity.Additive F L using (additive⇒linear)

open import UAT.Base F L using (Point; _∈ᴮ[_,_]; IsUniformlyContinuousᴮ)
open import Upstream.Continuity.Box F L using (ucᴮ-resp)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Statements

-- g y₁ + g y₂ depends only on y₁ + y₂ (coordinates i < d).
PairCondition : (d : ℕ) (l u : Point) → (Point → A) → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
PairCondition d l u g = ∀ y₁ y₂ z₁ z₂ →
  _∈ᴮ[_,_] {d} y₁ l u → _∈ᴮ[_,_] {d} y₂ l u → _∈ᴮ[_,_] {d} z₁ l u → _∈ᴮ[_,_] {d} z₂ l u →
  (∀ i → i <ℕ d → (y₁ i + y₂ i) ≈ (z₁ i + z₂ i)) → (g y₁ + g y₂) ≈ (g z₁ + g z₂)

IsAffineᴮ : (d : ℕ) (l u : Point) → (Point → A) → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
IsAffineᴮ d l u g = Σ[ α ∈ (ℕ → A) ] Σ[ β ∈ A ]
  (∀ y → _∈ᴮ[_,_] {d} y l u → g y ≈ (β + (Σ[< d ] (λ i → α i * y i))))

PairConditionᵛ : (d k : ℕ) (l u : Point) → (Point → Point) → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
PairConditionᵛ d k l u g = ∀ y₁ y₂ z₁ z₂ →
  _∈ᴮ[_,_] {d} y₁ l u → _∈ᴮ[_,_] {d} y₂ l u → _∈ᴮ[_,_] {d} z₁ l u → _∈ᴮ[_,_] {d} z₂ l u →
  (∀ i → i <ℕ d → (y₁ i + y₂ i) ≈ (z₁ i + z₂ i)) →
  ∀ j → j <ℕ k → (g y₁ j + g y₂ j) ≈ (g z₁ j + g z₂ j)

-- M j i is the coefficient of y i in the j-th coordinate.
IsAffineᵛ : (d k : ℕ) (l u : Point) → (Point → Point) → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
IsAffineᵛ d k l u g = Σ[ M ∈ (ℕ → ℕ → A) ] Σ[ β ∈ (ℕ → A) ]
  (∀ y → _∈ᴮ[_,_] {d} y l u → ∀ j → j <ℕ k → g y j ≈ (β j + (Σ[< d ] (λ i → M j i * y i))))

------------------------------------------------------------------------
-- The scalar theorem

private
  module Rescaled (arch : IsArchimedean) (d : ℕ) (l u : Point)
                  (l<u : ∀ i → i <ℕ d → l i < u i)
                  (g : Point → A) (uc : IsUniformlyContinuousᴮ d l u g)
                  (pc : PairCondition d l u g) where

    open IsUniformlyContinuousᴮ uc

    ½ : A
    ½ = 1/[1+ 1 ]

    2½ : (½ + ½) ≈ 1#
    2½ = trans (solve 1 (λ t → t :+ t := (con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* t) refl ½)
               (1/[1+]-inverse 1)

    -- The midpoint and the half-widths of the box.
    c h : Point
    c i = (l i + u i) * ½
    h i = (u i - l i) * ½

    0<h : ∀ i → i <ℕ d → 0# < h i
    0<h i i<d = 0<*0< (Equivalence.to x<y⇔0<y-x (l<u i i<d)) (0<1/[1+] 1)

    0≤h : ∀ i → i <ℕ d → 0# ≤ h i
    0≤h i i<d = <⇒≤ (0<h i i<d)

    c-h : ∀ i → (c i + (h i * (- 1#))) ≈ l i
    c-h i = trans (solve 3 (λ l u t → (l :+ u) :* t :+ ((u :- l) :* t) :* (:- con (+ 1))
                                      := l :* (t :+ t)) refl (l i) (u i) ½)
                  (trans (*-cong refl 2½) (*-identityʳ (l i)))

    c+h : ∀ i → (c i + (h i * 1#)) ≈ u i
    c+h i = trans (solve 3 (λ l u t → (l :+ u) :* t :+ ((u :- l) :* t) :* con (+ 1)
                                      := u :* (t :+ t)) refl (l i) (u i) ½)
                  (trans (*-cong refl 2½) (*-identityʳ (u i)))

    -- The cube [−1, 1]ᵈ and the map from it onto the box.
    Cube : Point → Set ℓ₃
    Cube x = _∈ᴮ[_,_] {d} x (λ _ → - 1#) (λ _ → 1#)

    Box : Point → Set ℓ₃
    Box y = _∈ᴮ[_,_] {d} y l u

    φ : Point → Point
    φ x i = c i + (h i * x i)

    φ∈ : ∀ {x} → Cube x → Box (φ x)
    φ∈ x∈ i i<d = mk∈
      (≤-respˡ-≈ (c-h i) (+-mono-≤ˡ (c i) (*-mono-≤ˡ (0≤h i i<d) (_∈[_,_].lo (x∈ i i<d)))))
      (≤-respʳ-≈ (c+h i) (+-mono-≤ˡ (c i) (*-mono-≤ˡ (0≤h i i<d) (_∈[_,_].hi (x∈ i i<d)))))

    0∈Cube : Cube (λ _ → 0#)
    0∈Cube _ _ = mk∈ (≤-respʳ-≈ (solve 0 (:- con (+ 0) := con (+ 0)) refl) (-‿anti-≤ (<⇒≤ 0<1)))
                     (<⇒≤ 0<1)

    G : Point → A
    G x = g (φ x) - g (φ (λ _ → 0#))

    -- A common bound of the half-widths, for the modulus of G.
    H : A
    H = Σ[< d ] (λ i → ∣ h i ∣)

    B : ℕ
    B = proj₁ (bound-ℕ arch H)

    h≤B : ∀ i → i <ℕ d → ∣ h i ∣ ≤ fromℕ B
    h≤B i i<d = ≤-trans (Σ-single≤ d i (λ j _ → 0≤∣x∣ (h j)) i<d) (proj₂ (bound-ℕ arch H))

    G-uc : IsUniformlyContinuousᴮ d (λ _ → - 1#) (λ _ → 1#) G
    G-uc = record
      { ω   = λ n → ω n ⊗ B
      ; est = λ n x y x∈ y∈ close →
          ∣∣≤-resp-≈ (solve 3 (λ p q z → p :- q := (p :- z) :- (q :- z)) refl
                               (g (φ x)) (g (φ y)) (g (φ (λ _ → 0#))))
            (est n (φ x) (φ y) (φ∈ x∈) (φ∈ y∈) (λ i i<d →
              ∣∣≤-resp-≈ (solve 4 (λ h x y c → h :* (x :- y) := (c :+ h :* x) :- (c :+ h :* y))
                                  refl (h i) (x i) (y i) (c i))
                (≤-trans (∣*∣≤ (≤-refl {∣ h i ∣}) (close i i<d))
                         (*1/[1+]-⊗≤ B (ω n) (h≤B i i<d)))))
      }

    G-add : ∀ x y → Cube x → Cube y → Cube (λ i → x i + y i) → G (λ i → x i + y i) ≈ (G x + G y)
    G-add x y x∈ y∈ s∈ =
      trans (solve 2 (λ s z → s :- z := (s :+ z) :- (z :+ z)) refl gs gz)
      (trans (+-cong (sym pair) refl)
             (solve 3 (λ p q z → (p :+ q) :- (z :+ z) := (p :- z) :+ (q :- z)) refl
                    (g (φ x)) (g (φ y)) gz))
      where
      gs gz : A
      gs = g (φ (λ i → x i + y i))
      gz = g (φ (λ _ → 0#))

      pair : (g (φ x) + g (φ y)) ≈ (gs + gz)
      pair = pc (φ x) (φ y) (φ (λ i → x i + y i)) (φ (λ _ → 0#)) (φ∈ x∈) (φ∈ y∈) (φ∈ s∈)
                (φ∈ 0∈Cube) (λ i _ →
                  solve 4 (λ c h x y → (c :+ h :* x) :+ (c :+ h :* y)
                                       := (c :+ h :* (x :+ y)) :+ (c :+ h :* con (+ 0)))
                        refl (c i) (h i) (x i) (y i))

    -- G is linear on the cube, with these coefficients.
    κ : ℕ → A
    κ i = (1# ⁻¹[ 0<⇒#0 0<1 ]) * G (λ j → 1# * δ i j)

    G-linear : ∀ x → Cube x → G x ≈ (Σ[< d ] (λ i → κ i * x i))
    G-linear = additive⇒linear 0<1 arch d G G-uc G-add

    -- The inverse half-widths (0# past d, where nothing is asked).
    h⁻¹-in : ∀ i → Dec (i <ℕ d) → A
    h⁻¹-in i (yes i<d) = h i ⁻¹[ 0<⇒#0 (0<h i i<d) ]
    h⁻¹-in i (no  _)   = 0#

    h⁻¹ : ℕ → A
    h⁻¹ i = h⁻¹-in i (i ℕP.<? d)

    h*h⁻¹ : ∀ i → i <ℕ d → (h i * h⁻¹ i) ≈ 1#
    h*h⁻¹ i i<d = go (i ℕP.<? d)
      where
      go : (p : Dec (i <ℕ d)) → (h i * h⁻¹-in i p) ≈ 1#
      go (yes q)  = ⁻¹-inverse (0<⇒#0 (0<h i q))
      go (no  ¬q) = ⊥-elim (¬q i<d)

    0≤h⁻¹ : ∀ i → i <ℕ d → 0# ≤ h⁻¹ i
    0≤h⁻¹ i i<d = go (i ℕP.<? d)
      where
      go : (p : Dec (i <ℕ d)) → 0# ≤ h⁻¹-in i p
      go (yes q)  = <⇒≤ (0<⇒0<⁻¹ (0<h i q) (0<⇒#0 (0<h i q)))
      go (no  ¬q) = ⊥-elim (¬q i<d)

    -- The inverse of φ on the box.
    ψ : Point → Point
    ψ y i = (y i - c i) * h⁻¹ i

    ψ∈ : ∀ {y} → Box y → Cube (ψ y)
    ψ∈ {y} y∈ i i<d = mk∈
      (≤-respˡ-≈ (trans (solve 2 (λ h k → (h :* (:- con (+ 1))) :* k := :- (h :* k)) refl (h i) (h⁻¹ i))
                        (-‿cong (h*h⁻¹ i i<d)))
                 (*-mono-≤-nonneg (0≤h⁻¹ i i<d) below))
      (≤-respʳ-≈ (trans (solve 2 (λ h k → (h :* con (+ 1)) :* k := h :* k) refl (h i) (h⁻¹ i))
                        (h*h⁻¹ i i<d))
                 (*-mono-≤-nonneg (0≤h⁻¹ i i<d) above))
      where
      below : (h i * (- 1#)) ≤ (y i - c i)
      below = ≤-respˡ-≈ (solve 2 (λ c t → (c :+ t) :- c := t) refl (c i) (h i * (- 1#)))
                (+-mono-≤ (- c i) (≤-respˡ-≈ (sym (c-h i)) (_∈[_,_].lo (y∈ i i<d))))

      above : (y i - c i) ≤ (h i * 1#)
      above = ≤-respʳ-≈ (solve 2 (λ c t → (c :+ t) :- c := t) refl (c i) (h i * 1#))
                (+-mono-≤ (- c i) (≤-respʳ-≈ (sym (c+h i)) (_∈[_,_].hi (y∈ i i<d))))

    φψ : ∀ y i → i <ℕ d → φ (ψ y) i ≈ y i
    φψ y i i<d =
      trans (solve 4 (λ c h y k → c :+ h :* ((y :- c) :* k) := c :+ (h :* k) :* (y :- c))
                   refl (c i) (h i) (y i) (h⁻¹ i))
      (trans (+-cong refl (trans (*-cong (h*h⁻¹ i i<d) refl) (*-identityˡ (y i - c i))))
             (solve 2 (λ c y → c :+ (y :- c) := y) refl (c i) (y i)))

    α : ℕ → A
    α i = κ i * h⁻¹ i

    β : A
    β = g (φ (λ _ → 0#)) - (Σ[< d ] (λ i → α i * c i))

    affine : ∀ y → Box y → g y ≈ (β + (Σ[< d ] (λ i → α i * y i)))
    affine y y∈ =
      trans (sym (ucᴮ-resp arch uc (φ∈ (ψ∈ y∈)) y∈ (φψ y)))
      (trans (solve 2 (λ p z → p := z :+ (p :- z)) refl (g (φ (ψ y))) (g (φ (λ _ → 0#))))
      (trans (+-cong refl (trans (G-linear (ψ y) (ψ∈ y∈)) sum))
             (solve 3 (λ z s t → z :+ (s :- t) := (z :- t) :+ s) refl
                    (g (φ (λ _ → 0#))) (Σ[< d ] (λ i → α i * y i)) (Σ[< d ] (λ i → α i * c i)))))
      where
      sum : (Σ[< d ] (λ i → κ i * ψ y i))
            ≈ ((Σ[< d ] (λ i → α i * y i)) - (Σ[< d ] (λ i → α i * c i)))
      sum = trans (Σ-cong< d (λ i _ →
              solve 4 (λ k y c j → k :* ((y :- c) :* j) := (k :* j) :* y :- (k :* j) :* c)
                    refl (κ i) (y i) (c i) (h⁻¹ i)))
            (Σ-- (λ i → α i * y i) (λ i → α i * c i) d)

pair⇒affine : IsArchimedean → ∀ d l u → (∀ i → i <ℕ d → l i < u i) →
              ∀ g → IsUniformlyContinuousᴮ d l u g → PairCondition d l u g → IsAffineᴮ d l u g
pair⇒affine arch d l u l<u g uc pc = R.α , R.β , R.affine
  where module R = Rescaled arch d l u l<u g uc pc

------------------------------------------------------------------------
-- The vector-valued theorem

pair⇒affineᵛ : IsArchimedean → ∀ d k l u → (∀ i → i <ℕ d → l i < u i) →
               ∀ g → (∀ j → j <ℕ k → IsUniformlyContinuousᴮ d l u (λ y → g y j)) →
               PairConditionᵛ d k l u g → IsAffineᵛ d k l u g
pair⇒affineᵛ arch d k l u l<u g uc pc =
    (λ j i → M-in j (j ℕP.<? k) i)
  , (λ j → β-in j (j ℕP.<? k))
  , (λ y y∈ j j<k → affine y y∈ j j<k (j ℕP.<? k))
  where
  coord : ∀ j → j <ℕ k → IsAffineᴮ d l u (λ y → g y j)
  coord j j<k = pair⇒affine arch d l u l<u (λ y → g y j) (uc j j<k)
    (λ y₁ y₂ z₁ z₂ p q r s e → pc y₁ y₂ z₁ z₂ p q r s e j j<k)

  M-in : ∀ j → Dec (j <ℕ k) → ℕ → A
  M-in j (yes j<k) = proj₁ (coord j j<k)
  M-in j (no  _)   = λ _ → 0#

  β-in : ∀ j → Dec (j <ℕ k) → A
  β-in j (yes j<k) = proj₁ (proj₂ (coord j j<k))
  β-in j (no  _)   = 0#

  affine : ∀ y → _∈ᴮ[_,_] {d} y l u → ∀ j → j <ℕ k → (p : Dec (j <ℕ k)) →
           g y j ≈ (β-in j p + (Σ[< d ] (λ i → M-in j p i * y i)))
  affine y y∈ j j<k (yes q) = proj₂ (proj₂ (coord j q)) y y∈
  affine y y∈ j j<k (no ¬q) = ⊥-elim (¬q j<k)
