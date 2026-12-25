{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Networks side by side, for any activation.
--
--   ⟦diag⟧⟨⟩    diag N₁ N₂ computes N₁ and N₂ on separate inputs
--   ⟦∥⟧⟨⟩       N₁ ∥ N₂ computes both on the same input
--   ⟦stackᵈ⟧⟨⟩  stackᵈ K g computes g 0, …, g K
--   stackₖ      k scalar networks side by side, k = 0 included
--               (⟦stackₖ⟧⟨⟩)
--
-- The activation need only respect ≈.  The constructions are those of
-- UAT.Net.Deep, whose ⟦diag⟧, ⟦∥⟧ and ⟦stackᵈ⟧ are these facts for
-- relu; the affine maps (aff-stack, aff-diag) do not see σ.  A network
-- with no outputs is any network followed by the empty affine map.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Stack
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s) renaming (_<_ to _<ℕ_)

open IsOrderedHeytingField F

open import UAT.Base F L using (Point)
open import UAT.Family using (pick; pick-map)
open import UAT.Net.Deep F L
  using (Affine; aff; Deep; out; hid; ≡⇒≈; aff-stack; aff-diag; diag; _∥_; stackᵈ; post)
open import UAT.Act.Base F L using (Cong; ⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Layer F L using (⟦⟧ᵈ⟨⟩-cong)

module _ {σ : Op₁ A} (cσ : Cong σ) where

  -- σ after a side-by-side layer is side by side.
  private
    σ-pick : ∀ n p q j → σ (pick n p q j) ≈ pick n (λ i → σ (p i)) (λ i → σ (q i)) j
    σ-pick n p q j = ≡⇒≈ (pick-map σ n p q j)

  ⟦diag⟧⟨⟩ : ∀ {k₁ k₂ D n₁ n₂} (N₁ : Deep k₁ D n₁) (N₂ : Deep k₂ D n₂) y₁ y₂ j →
             ⟦ diag N₁ N₂ ⟧ᵈ⟨ σ ⟩ (pick k₁ y₁ y₂) j ≈ pick n₁ (⟦ N₁ ⟧ᵈ⟨ σ ⟩ y₁) (⟦ N₂ ⟧ᵈ⟨ σ ⟩ y₂) j
  ⟦diag⟧⟨⟩ (out A₁) (out A₂) y₁ y₂ j = aff-diag A₁ A₂ y₁ y₂ j
  ⟦diag⟧⟨⟩ (hid {k = h₁} A₁ N₁) (hid A₂ N₂) y₁ y₂ j =
    trans (⟦⟧ᵈ⟨⟩-cong cσ (diag N₁ N₂)
            (λ i _ → trans (cσ (aff-diag A₁ A₂ y₁ y₂ i)) (σ-pick h₁ (aff A₁ y₁) (aff A₂ y₂) i)) j)
          (⟦diag⟧⟨⟩ N₁ N₂ (λ i → σ (aff A₁ y₁ i)) (λ i → σ (aff A₂ y₂ i)) j)

  ⟦∥⟧⟨⟩ : ∀ {m D n₁ n₂} (N₁ : Deep m D n₁) (N₂ : Deep m D n₂) x j →
          ⟦ N₁ ∥ N₂ ⟧ᵈ⟨ σ ⟩ x j ≈ pick n₁ (⟦ N₁ ⟧ᵈ⟨ σ ⟩ x) (⟦ N₂ ⟧ᵈ⟨ σ ⟩ x) j
  ⟦∥⟧⟨⟩ (out A₁) (out A₂) x j = ≡⇒≈ (aff-stack A₁ A₂ x j)
  ⟦∥⟧⟨⟩ (hid {k = h₁} A₁ N₁) (hid A₂ N₂) x j =
    trans (⟦⟧ᵈ⟨⟩-cong cσ (diag N₁ N₂)
            (λ i _ → trans (cσ (≡⇒≈ (aff-stack A₁ A₂ x i))) (σ-pick h₁ (aff A₁ x) (aff A₂ x) i)) j)
          (⟦diag⟧⟨⟩ N₁ N₂ (λ i → σ (aff A₁ x i)) (λ i → σ (aff A₂ x i)) j)

  ⟦stackᵈ⟧⟨⟩ : ∀ {m D} K (g : ℕ → Deep m D 1) x k → k ℕ.≤ K →
               ⟦ stackᵈ K g ⟧ᵈ⟨ σ ⟩ x k ≈ ⟦ g k ⟧ᵈ⟨ σ ⟩ x 0
  ⟦stackᵈ⟧⟨⟩ zero    g x zero    _         = refl
  ⟦stackᵈ⟧⟨⟩ (suc K) g x zero    _         = ⟦∥⟧⟨⟩ (g 0) (stackᵈ K (λ k → g (suc k))) x 0
  ⟦stackᵈ⟧⟨⟩ (suc K) g x (suc k) (s≤s k≤K) =
    trans (⟦∥⟧⟨⟩ (g 0) (stackᵈ K (λ k → g (suc k))) x (suc k))
          (⟦stackᵈ⟧⟨⟩ K (λ k → g (suc k)) x k k≤K)

-- k scalar networks side by side: output j < k is g j.
private
  none : Affine 1 0
  none = record { W = λ _ _ → 0# ; b = λ _ → 0# }

stackₖ : ∀ {m D} k → (ℕ → Deep m D 1) → Deep m D k
stackₖ zero    g = post none (g 0)
stackₖ (suc K) g = stackᵈ K g

⟦stackₖ⟧⟨⟩ : ∀ {σ} → Cong σ → ∀ {m D} k (g : ℕ → Deep m D 1) x j → j <ℕ k →
             ⟦ stackₖ k g ⟧ᵈ⟨ σ ⟩ x j ≈ ⟦ g j ⟧ᵈ⟨ σ ⟩ x 0
⟦stackₖ⟧⟨⟩ cσ (suc K) g x j (s≤s j≤K) = ⟦stackᵈ⟧⟨⟩ cσ K g x j j≤K
