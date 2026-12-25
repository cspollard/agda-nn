{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A deep network is uniformly continuous on every box of inputs if its
-- activation is so on every interval.
--
--   LocallyUC σ        σ is uniformly continuous on every [ l , u ], l < u
--   Differentiable σ σ′   σ′ is the derivative of σ on every [ l , u ], l < u
--                      (agda-reals' IsDerivative, which has a modulus)
--   differentiable⇒uc  the second gives the first
--   affine-uc, activation-uc   one affine map; the activation after a function
--   network-uc         each output of ⟦ N ⟧ᵈ⟨ σ ⟩, any widths and depth
--
-- A layer maps a box into the box [ −M , M ]ᵏ for some natural number M,
-- on which the next layer is uniformly continuous by induction.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Continuity
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-mono-≤; 0<fromℕ-suc)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Continuity.Bounded F L using (uc⇒bounded)
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative; _∈[_,_]; mk∈)
open import Data.Real.Abstract.Derivative.Theorems F L using (derivative⇒uc)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤⇔; ∣∣≤-intro; ∣-x∣≈∣x∣; x≤∣x∣; 0≤∣x∣)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; bound-ℕ; fromℕ≤suc)
open import Data.Real.Abstract.Field.Properties F
  using (-‿anti-≤; 0<⇒-<0; x≤x+y)
open import Function.Bundles using (module Equivalence)

open import UAT.Base F L using (_∈ᴮ[_,_]; IsUniformlyContinuousᴮ)
open import UAT.Net.Deep F L using (Affine; aff; Deep; out; hid)
open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Transfer F L using (ρ; β; aff-bound; aff-lip)
open import Upstream.Continuity.Box F L using (common-ℕ; ucᴮ-common)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)

LocallyUC : Op₁ A → Set (a ⊔ˡ ℓ₃)
LocallyUC σ = ∀ {l u} → l < u → IsUniformlyContinuous l u σ

Differentiable : (σ σ′ : Op₁ A) → Set (a ⊔ˡ ℓ₃)
Differentiable σ σ′ = ∀ {l u} → l < u → IsDerivative l u σ σ′

differentiable⇒uc : IsArchimedean → ∀ {σ σ′} → Differentiable σ σ′ → LocallyUC σ
differentiable⇒uc arch D l<u = derivative⇒uc arch l<u (D l<u)

private
  -- [ −M , M ]
  in-ball : ∀ {x M} → ∣ x ∣ ≤ M → x ∈[ - M , M ]
  in-ball h = mk∈ (proj₁ (Equivalence.to ∣∣≤⇔ h)) (proj₂ (Equivalence.to ∣∣≤⇔ h))

  ball-< : ∀ M → (- fromℕ (suc M)) < fromℕ (suc M)
  ball-< M = <-trans (0<⇒-<0 (0<fromℕ-suc M)) (0<fromℕ-suc M)

module _ (arch : IsArchimedean) where

  -- The points of a box have a common bound.
  box-bound : ∀ m l u → Σ[ T ∈ ℕ ] (∀ x → _∈ᴮ[_,_] {m} x l u → ∀ i → i <ℕ m → ∣ x i ∣ ≤ fromℕ T)
  box-bound m l u = T , λ x x∈ i i<m → ≤-trans
    (∣∣≤-intro (≤-trans (_∈[_,_].hi (x∈ i i<m))
                 (≤-trans (x≤∣x∣ (u i)) (≤-respʳ-≈ (+-comm ∣ u i ∣ ∣ l i ∣) (x≤x+y (0≤∣x∣ (l i))))))
               (≤-trans (-‿anti-≤ (_∈[_,_].lo (x∈ i i<m)))
                        (≤-trans (≤-respʳ-≈ (∣-x∣≈∣x∣ (l i)) (x≤∣x∣ (- l i))) (x≤x+y (0≤∣x∣ (u i))))))
    (proj₂ bound i i<m)
    where
    bound = common-ℕ m (λ i m≤n h → ≤-trans h (fromℕ-mono-≤ m≤n)) (λ i _ → bound-ℕ arch (∣ l i ∣ + ∣ u i ∣))

    T : ℕ
    T = proj₁ bound

  affine-uc : ∀ {m k} (B : Affine m k) l u → ∀ j → j <ℕ k → IsUniformlyContinuousᴮ m l u (λ x → aff B x j)
  affine-uc B l u j j<k = record
    { ω   = λ n → n ⊗ K
    ; est = λ n x y _ _ close → ≤-trans (aff-lip B j j<k (0≤1/[1+] (n ⊗ K)) close)
                                        (*1/[1+]-⊗≤ K n (proj₂ (bound-ℕ arch (ρ B))))
    }
    where
    K : ℕ
    K = proj₁ (bound-ℕ arch (ρ B))

  module _ {σ : Op₁ A} (uc : LocallyUC σ) where

    -- σ after a function that is uniformly continuous and bounded on the box.
    activation-uc : ∀ {m l u f} M → (∀ x → _∈ᴮ[_,_] {m} x l u → ∣ f x ∣ ≤ fromℕ (suc M)) →
                    IsUniformlyContinuousᴮ m l u f → IsUniformlyContinuousᴮ m l u (λ x → σ (f x))
    activation-uc M f≤ ucf = record
      { ω   = λ n → IsUniformlyContinuousᴮ.ω ucf (ω n)
      ; est = λ n x y x∈ y∈ close → est n _ _ (in-ball (f≤ x x∈)) (in-ball (f≤ y y∈))
                (IsUniformlyContinuousᴮ.est ucf (ω n) x y x∈ y∈ close)
      }
      where open IsUniformlyContinuous (uc (ball-< M))

    network-uc : ∀ {m D n} (N : Deep m D n) l u → ∀ j → j <ℕ n → IsUniformlyContinuousᴮ m l u (λ x → ⟦ N ⟧ᵈ⟨ σ ⟩ x j)
    network-uc (out B) l u j j<n = affine-uc B l u j j<n
    network-uc {m} (hid {k = k} B N) l u j j<n = record
      { ω   = λ n → proj₁ layer (ω n)
      ; est = λ n x y x∈ y∈ close → est n _ _ (into x x∈) (into y y∈) (proj₂ layer (ω n) x y x∈ y∈ close)
      }
      where
      -- Pre-activations are bounded by M + 1, activations by V.
      T M V : ℕ
      T = proj₁ (box-bound m l u)
      M = proj₁ (bound-ℕ arch ((ρ B * fromℕ T) + β B))
      V = proj₁ (uc⇒bounded arch (<⇒≤ (ball-< M)) (uc (ball-< M)))

      pre≤ : ∀ i → i <ℕ k → ∀ x → _∈ᴮ[_,_] {m} x l u → ∣ aff B x i ∣ ≤ fromℕ (suc M)
      pre≤ i i<k x x∈ = ≤-trans (aff-bound B x i i<k (0≤fromℕ T) (proj₂ (box-bound m l u) x x∈))
        (≤-trans (proj₂ (bound-ℕ arch ((ρ B * fromℕ T) + β B))) (fromℕ≤suc M))

      into : ∀ x → _∈ᴮ[_,_] {m} x l u → _∈ᴮ[_,_] {k} (λ i → σ (aff B x i)) (λ _ → - fromℕ V) (λ _ → fromℕ V)
      into x x∈ i i<k = in-ball (proj₂ (uc⇒bounded arch (<⇒≤ (ball-< M)) (uc (ball-< M))) (aff B x i) (in-ball (pre≤ i i<k x x∈)))

      layer = ucᴮ-common k (λ x i → σ (aff B x i)) (λ i i<k → activation-uc M (pre≤ i i<k) (affine-uc B l u i i<k))

      open IsUniformlyContinuousᴮ (network-uc N (λ _ → - fromℕ V) (λ _ → fromℕ V) j j<n)
