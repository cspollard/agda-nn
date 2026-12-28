{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hat functions of a grid, all at once, as the outputs of one ReLU
-- network.
--
--   vert, Σ-vert   the (1 + N)ᵈ vertices of UAT.PL.Lattice listed by the
--                  indices below (1 + N)ᵈ, and a sum over that list is
--                  Σᵛ
--   hats           a network with d inputs, hidden depth 1 + d and
--                  (1 + N)ᵈ outputs
--   ⟦hats⟧         output j is the hat at vertex j
--   hats-interp    so Σⱼ val(vertex j) · output j is the interpolant
--
-- Route.  UAT.ReLU.Box has each hat as a network of depth 1 + d
-- (Net.termᵈ, here with value 1); UAT.Act.Stack sets them side by side.
-- The network is not small: nothing is shared between the hats.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.HatNet
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_) renaming (_<_ to _<ℕ_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F

open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ-cong<; Σ-split)
open import UAT.Base F L using (Point)
open import UAT.Family using (_∷ᶠ_; pick; pick-<; pick-+)
open import UAT.PL.Lattice F L using (Vertex; Σᵛ; Σᵛ-cong; module Hats)
open import UAT.Net.Shallow F L using (relu)
open import UAT.Net.Deep F L using (Deep; ≡⇒≈; relu-cong; castᵈ; ⟦castᵈ⟧; _+ᵗ_; +ᵗ-≡)
open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩; ⟦⟧ᵈ⟨relu⟩)
open import UAT.Act.Stack F L using (stackₖ; ⟦stackₖ⟧⟨⟩)
open import UAT.ReLU.Box F L using (module Net)

------------------------------------------------------------------------
-- A list of m blocks of n

blocks : ℕ → ℕ → (ℕ → ℕ → Vertex) → ℕ → Vertex
blocks zero    n g = g 0
blocks (suc m) n g = pick n (g 0) (blocks m n (λ k → g (suc k)))

private
  Σ-blocks : ∀ (f : Vertex → A) m n g →
             (Σ[< m ℕ.* n ] (λ j → f (blocks m n g j))) ≈ (Σ[< m ] (λ k → Σ[< n ] (λ r → f (g k r))))
  Σ-blocks f zero    n g = refl
  Σ-blocks f (suc m) n g =
    trans (Σ-split (λ j → f (blocks (suc m) n g j)) n (m ℕ.* n))
    (trans (+-cong (Σ-cong< n (λ i i<n → ≡⇒≈ (≡.cong f (pick-< n (g 0) rest i i<n))))
                   (trans (Σ-cong (m ℕ.* n) (λ i → ≡⇒≈ (≡.cong f (pick-+ n (g 0) rest i))))
                          (Σ-blocks f m n (λ k → g (suc k)))))
           (sym (trans (Σ-split (λ k → Σ[< n ] (λ r → f (g k r))) 1 m) (+-cong (+-identityˡ _) refl))))
    where
    rest : ℕ → Vertex
    rest = blocks m n (λ k → g (suc k))

------------------------------------------------------------------------
-- The vertices, first coordinate outermost

vert : ℕ → ℕ → ℕ → Vertex
vert zero    K _ = λ _ → 0
vert (suc d) K   = blocks K (K ^ d) (λ k r → k ∷ᶠ vert d K r)

Σ-vert : ∀ d K (f : Vertex → A) → (Σ[< K ^ d ] (λ j → f (vert d K j))) ≈ Σᵛ d K f
Σ-vert zero    K f = +-identityˡ _
Σ-vert (suc d) K f =
  trans (Σ-blocks f K (K ^ d) (λ k r → k ∷ᶠ vert d K r))
        (Σ-cong K (λ k → Σ-vert d K (λ v → f (k ∷ᶠ v))))

------------------------------------------------------------------------
-- The network

module _ (d : ℕ) (l u : Point) (M N : ℕ) where

  open Hats d l u M N
  open Net d l u M N (λ _ → 1#) using (termᵈ; ⟦termᵈ⟧)

  private
    one : ℕ → Deep d (suc d) 1
    one j = castᵈ (≡.cong suc (+ᵗ-≡ 0 d)) (termᵈ (vert d K j))

  hats : Deep d (suc d) (K ^ d)
  hats = stackₖ (K ^ d) one

  ⟦hats⟧ : ∀ x j → j <ℕ K ^ d → ⟦ hats ⟧ᵈ⟨ relu ⟩ x j ≈ hat (vert d K j) x
  ⟦hats⟧ x j j<k =
    trans (⟦stackₖ⟧⟨⟩ relu-cong (K ^ d) one x j j<k)
    (trans (≡⇒≈ (≡.cong (λ g → g 0) (⟦⟧ᵈ⟨relu⟩ (one j) x)))
    (trans (⟦castᵈ⟧ (≡.cong suc (+ᵗ-≡ 0 d)) (termᵈ (vert d K j)) x 0)
    (trans (⟦termᵈ⟧ (vert d K j) x) (*-identityʳ _))))

  hats-interp : ∀ (val : Vertex → A) x →
                (Σ[< K ^ d ] (λ j → val (vert d K j) * ⟦ hats ⟧ᵈ⟨ relu ⟩ x j)) ≈ interp val x
  hats-interp val x =
    trans (Σ-cong< (K ^ d) (λ j j<k → trans (*-cong refl (⟦hats⟧ x j j<k)) (*-comm _ _)))
          (Σ-vert d K (λ v → hat v x * val v))
