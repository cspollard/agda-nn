{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- ReLU networks with (2 + m)ᵖ outputs, for data in [0, 1]ᵖ
-- (Stats.Pairs.NetworkRatesStatements).
--
--   hat-network   HatNetwork: depth 1 + p, error L h for h = 1/(1 + m)
--
-- Route.  The outputs of UAT.Pairs.HatNet's network are the hat functions
-- of the grid, and the weights are s at the vertices, so
-- Σⱼ wⱼ(θ) net(x)ⱼ is the piecewise-linear interpolant of s · θ; its
-- error is `bound` of UAT.PL.Lattice, as s is L-Lipschitz.  Nothing is
-- approximated: the error is that of interpolation alone.
--
-- NOT proved: any bound on the width; the network keeps every hat apart.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NetworkHats (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Nat.Base using (ℕ; suc; _^_) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.GridCells using (module GridCells)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open SgLinAlg signedRing using (Vec; _·_)
open ExpFamAlg signedRing using (scaleA)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-stable; ≤S⇒≯S; ≤S-total; 0<1S)
open SignedTest lem₁ using (SgT; FinT; FinTs; constT; FinT-constT)
open ExpFamilyPostAux lem₁ using (atSg-const)
open ExpWeight lem₁ using (atSg)
open EmbeddingSizeStatements lem₁ using (at; weightsAt; Separated)
open GridCells lem₁ using (mesh-nonneg)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; _-_; <⇒≤; 0<1; ≤-refl; ≤-reflexive; ≤-respˡ-≈; ≤-respʳ-≈; +-cong; -‿cong; +-identityˡ; +-identityʳ;
         *-cong)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣-cong)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.PL.Lattice F L using (Vertex; module Hats)
open import UAT.Net.Deep F L using (Deep)
open import UAT.Net.Shallow F L using (relu)
open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Pairs.HatNet F L using (vert; hats; hats-interp)
open import UAT.Pairs.NetworkAlgebra F L using (to-∣∣; from-∣∣ˡ; from-∣∣ʳ; Σ-const; mesh≈)

open import Stats.Pairs.Coordinates lem₁ using (ext; res; ≡⇒≃; ext-toℕ; all-fin; Σ-fin)
open import Stats.Pairs.Inputs lem₁ using (Input)
open import Stats.Pairs.NetworkGrid lem₁ using (box-point)
open import Stats.Pairs.NetworkRatesStatements lem₁

module _ {p : ℕ} {Θ : QBS S} (s : Input {p} (λ _ → 0S) (λ _ → 1S) → SgT Θ) (fin : ∀ x → FinT (s x)) where

  private
    zeros ones : Vec p
    zeros _ = 0S
    ones _ = 1S

    l u : Point
    l = ext zeros
    u = ext ones

    0≤1 : 0S ≤ 1S
    0≤1 = <⇒≤ 0<1

    origin : Input zeros ones
    origin = zeros , λ _ → mk∈ ≤-refl 0≤1

  hat-network : HatNetwork s fin
  hat-network L′ lip m h mesh = net , w , fw , constT 0S , FinT-constT 0S , sep
    where
    open Hats p l u m (suc m) using (t; pt; pt∈; interp; bound) renaming (h to h₀)

    K : ℕ
    K = suc (suc m)

    net : Deep p (suc p) (K ^ p)
    net = hats p l u m (suc m)

    -- vertex v, as a datum
    vertex : Vertex → Input zeros ones
    vertex v = res (pt v) , λ i →
      let inside = pt∈ v (box-point origin) (toℕ i) (toℕ<n i)
      in mk∈ (≤-respˡ-≈ (≡⇒≃ (ext-toℕ zeros i)) (_∈[_,_].lo inside))
             (≤-respʳ-≈ (≡⇒≃ (ext-toℕ ones i)) (_∈[_,_].hi inside))

    w : Fin (K ^ p) → SgT Θ
    w j = s (vertex (vert p K (toℕ j)))

    fw : FinTs w
    fw j = fin (vertex (vert p K (toℕ j)))

    h≈ : h ≃ h₀
    h≈ = mesh≈ m h (≃-trans (≃-sym (Σ-const (suc m) h)) (≃-trans (Σ-fin (suc m) (λ _ → h)) mesh))

    reaches : ∀ i → i <ℕ p → u i ≤ t i (suc m)
    reaches = all-fin _ (λ i → ≤-reflexive (≃-trans (≡⇒≃ (ext-toℕ ones i))
      (≃-sym (≃-trans (+-cong (≡⇒≃ (ext-toℕ zeros i)) (1/[1+]-inverse m)) (+-identityˡ 1S)))))

    sep : Separated s fin w (constT 0S) fw (FinT-constT 0S) (outputs relu net) (λ _ → 0S) (L′ *S h)
    sep x θ = ≤S-stable (≤-respʳ-≈ (+-cong (≃-sym value) ≃-refl) (from-∣∣ˡ close)) ,
              ≤S-stable (≤-respˡ-≈ (≃-sym value) (from-∣∣ʳ close))
      where
      z : Point
      z = ext (proj₁ x)

      val : Vertex → Sg
      val v = at s fin (vertex v) θ

      T : Vec (K ^ p)
      T = outputs relu net x

      W : Vec (K ^ p)
      W = weightsAt s fin w (constT 0S) fw (FinT-constT 0S) θ

      dot : (W · T) ≃ interp val z
      dot = ≃-trans (≃-sym (Σ-fin (K ^ p) (λ j → val (vert p K j) *S ⟦ net ⟧ᵈ⟨ relu ⟩ z j)))
                    (hats-interp p l u m (suc m) val z)

      value : ((atSg (constT {Θ} 0S) (FinT-constT 0S) θ +S 0S) +S (W · T)) ≃ interp val z
      value = ≃-trans (+-cong (≃-trans (+-identityʳ _) (atSg-const {Θ} 0S θ)) dot) (+-identityˡ _)

      near : ∀ v → (∀ i → i <ℕ p → ∣ z i - pt v i ∣ ≤ h₀) → ∣ at s fin x θ - val v ∣ ≤ (L′ *S h)
      near v c = to-∣∣ (≤S⇒≯S (proj₁ lips)) (≤S⇒≯S (proj₂ lips))
        where
        coordinate : ∀ i → ∣ proj₁ x i - proj₁ (vertex v) i ∣ ≤ h
        coordinate i = ≤-respʳ-≈ (≃-sym h≈)
          (≤-respˡ-≈ (∣∣-cong (+-cong (≡⇒≃ (ext-toℕ (proj₁ x) i)) ≃-refl)) (c (toℕ i) (toℕ<n i)))

        lips = lip x (vertex v) h (mesh-nonneg m h mesh)
          (λ i → ≤S-stable (from-∣∣ˡ (coordinate i)) , ≤S-stable (from-∣∣ʳ (coordinate i))) θ

      close : ∣ at s fin x θ - interp val z ∣ ≤ (L′ *S h)
      close = bound val (box-point x) reaches near
