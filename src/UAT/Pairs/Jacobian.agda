{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The strict derivative of a deep network of any widths and depth, for a
-- general activation, and the box in its image.
--
--   SlopesAt σ τ N x₀  σ is strictly differentiable at every pre-activation
--                      of the input x₀, with slope τ n j at unit j of the
--                      hidden layer n
--   jacobian τ N       W_D · diag τ_{D−1} · W_{D−1} ⋯ diag τ₀ · W₀
--   network-strict     it is the strict derivative of ⟦ N ⟧ᵈ⟨ σ ⟩ at x₀
--   network-box        so if it has a right inverse, the image of the network
--                      contains a box round the output at x₀, attained by inputs
--                      as near x₀ as one wants (UAT.Pairs.Newton)
--
-- For an activation differentiable everywhere the slopes always exist:
--
--   differentiable⇒strict   Differentiable σ σ′ gives slope σ′ t at t
--   slopes             σ′ at the pre-activations, with slopes-at
--
-- Nothing is asked of σ away from the pre-activations of x₀; a piecewise
-- linear σ qualifies wherever none of them is at a kink.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Jacobian
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Properties F using (+-mono-<ˡ; 0<⇒-<0)

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Continuity F L using (Differentiable)
open import UAT.Base F L using (Point)
open import UAT.Net.Deep F L using (Affine; aff; Deep; out; hid)
open import UAT.Pairs.Newton F L using (RightInverse; BoxNear; strict⇒box)
open import UAT.Pairs.Strict F L
  using (Matrix; StrictDerivative; StrictAt; product; diagonal-row; strict-affine; strict-coordinates; strict-∘;
         strict-resp; derivative⇒strict)

------------------------------------------------------------------------
-- Statements

-- The slopes of the layers after the first.
later : (ℕ → Point) → ℕ → Point
later τ n = τ (suc n)

SlopesAt : (σ : Op₁ A) (τ : ℕ → Point) → ∀ {m D n} → Deep m D n → Point → Set (a ⊔ˡ ℓ₃)
SlopesAt σ τ (out B)         x = ⊤
SlopesAt σ τ (hid {k} B N) x =
  (∀ j → j <ℕ k → StrictAt σ (τ 0 j) (aff B x j)) × SlopesAt σ (later τ) N (λ j → σ (aff B x j))

jacobian : (τ : ℕ → Point) → ∀ {m D n} → Deep m D n → Matrix
jacobian τ (out B)         = Affine.W B
jacobian τ (hid {k} B N) = product k (jacobian (later τ) N) (λ j i → τ 0 j * Affine.W B j i)

------------------------------------------------------------------------
-- Proofs

module _ (arch : IsArchimedean) {σ : Op₁ A} where

  network-strict : ∀ {m D n} τ (N : Deep m D n) x → SlopesAt σ τ N x →
                   StrictDerivative m n ⟦ N ⟧ᵈ⟨ σ ⟩ (jacobian τ N) x
  network-strict τ (out B)         x _        = strict-affine B x
  network-strict τ (hid {k} B N) x (S , S′) = strict-∘ arch
    (strict-resp (λ j i j<k → diagonal-row (τ 0) j (λ l → Affine.W B l i) j<k)
      (strict-∘ arch (strict-affine B x) (strict-coordinates S)))
    (network-strict (later τ) N (λ j → σ (aff B x j)) S′)

  network-box : IsCauchyComplete → ∀ {m D n} τ (N : Deep m D n) x → SlopesAt σ τ N x →
    ∀ {R} → RightInverse m n (jacobian τ N) R → ∀ ρ → BoxNear m n ⟦ N ⟧ᵈ⟨ σ ⟩ x 1/[1+ ρ ]
  network-box CC τ N x S inverse = strict⇒box arch CC (network-strict τ N x S) inverse

------------------------------------------------------------------------
-- An activation with a derivative on every interval

module _ (arch : IsArchimedean) {σ σ′ : Op₁ A} (D : Differentiable σ σ′) where

  differentiable⇒strict : ∀ t → StrictAt σ (σ′ t) t
  differentiable⇒strict t = derivative⇒strict arch (D (<-trans below above)) below above
    where
    below : (t - 1#) < t
    below = <-respʳ-≈ (+-identityʳ t) (+-mono-<ˡ t (0<⇒-<0 0<1))

    above : t < (t + 1#)
    above = <-respˡ-≈ (+-identityʳ t) (+-mono-<ˡ t 0<1)

-- The slopes at the pre-activations of x.
slopes : (σ σ′ : Op₁ A) → ∀ {m D n} → Deep m D n → Point → ℕ → Point
slopes σ σ′ (out B)   x _       _ = 0#
slopes σ σ′ (hid B N) x zero    j = σ′ (aff B x j)
slopes σ σ′ (hid B N) x (suc n) j = slopes σ σ′ N (λ j → σ (aff B x j)) n j

slopes-at : IsArchimedean → ∀ {σ σ′} → Differentiable σ σ′ → ∀ {m D n} (N : Deep m D n) x →
            SlopesAt σ (slopes σ σ′ N x) N x
slopes-at arch D (out B)   x = tt
slopes-at arch D (hid B N) x = (λ j _ → differentiable⇒strict arch D (aff B x j)) , slopes-at arch D N _
