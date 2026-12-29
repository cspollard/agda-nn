{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- No fixed basis is good for every model (step B25b, UAT.md): the
-- statement, proved in UAT.Pairs.Basis.
--
-- For any k functions φ j on the cube [0,1]ᵈ there is a T, 1-Lipschitz
-- in the sup norm on the first d coordinates, such that no head linear
-- in the pool of φ is within less than N t of the sum of T over every
-- data set of size N.  Here t = 1/(2g), where (1 + g)ᵈ ≥ k + 2.
--
-- T is meant as the log-odds of one datum for the family
-- exp(θ T x − A θ), θ ∈ {0,1}, up to a constant, which the offset a of
-- the head absorbs.  T depends on φ: it is a different model for each
-- basis.  Nothing is said about heads that are not linear in the pool.
--
-- The order must be decided (DecidesOrder): the proof takes the signs
-- of the coefficients of a linear dependence.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.BasisStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; suc; _^_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)
open import UAT.Base F L using (Point; _∈ᴮ[_,_]; Close)
open import Upstream.Field.Kernel F L public using (DecidesOrder)

-- x lies in the cube [0,1]ᵈ.
InCube : ℕ → Point → Set ℓ₃
InCube d x = _∈ᴮ[_,_] {d} x (λ _ → 0#) (λ _ → 1#)

-- T is 1-Lipschitz in the sup norm on the first d coordinates.
Lipschitz₁ : ℕ → (Point → A) → Set (a ⊔ˡ ℓ₃)
Lipschitz₁ d T = ∀ x y r → 0# ≤ r → Close d r x y → ∣ T x - T y ∣ ≤ r

-- Every head linear in the pool of φ is wrong by at least N t on some
-- data set of N points of the cube.
Beats : ℕ → ℕ → (Point → A) → (ℕ → Point → A) → A → Set (a ⊔ˡ ℓ₃)
Beats k d T φ t = ∀ (b : A) (w : ℕ → A) (N : ℕ) →
  Σ[ xs ∈ (ℕ → Point) ] ((∀ m → m ℕ.< N → InCube d (xs m)) ×
    ((fromℕ N * t) ≤
     ∣ (Σ[< N ] (λ m → T (xs m))) - (b + (Σ[< k ] (λ j → w j * (Σ[< N ] (λ m → φ j (xs m)))))) ∣))

-- T takes both values t and −t in the cube.
Spans : ℕ → (Point → A) → A → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
Spans d T t = Σ[ x ∈ Point ] Σ[ y ∈ Point ] (InCube d x × InCube d y × (T x ≈ t) × (T y ≈ (- t)))

NoBasis : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
NoBasis = DecidesOrder → ∀ (k d g : ℕ) (t : A) → 0# < t → (fromℕ g * (t + t)) ≈ 1# →
  suc (suc k) ℕ.≤ suc g ^ d → (φ : ℕ → Point → A) →
  Σ[ T ∈ (Point → A) ] (Lipschitz₁ d T × Beats k d T φ t × Spans d T t)
