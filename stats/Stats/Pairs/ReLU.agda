{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem for ReLU networks: the activation is continuous but has
-- no derivative at 0, and is constant on the negative numbers.
--
--   relu-uc          relu is 1-Lipschitz, so uniformly continuous on every
--                    interval
--   relu-nonconstant   relu 1 # relu 0
--   relu-pairs       every ReLU network whose weight matrices all have right
--                    inverses can be given biases for which PAIRS holds
--   identity-theorem   an instance that meets every hypothesis, for every
--                    exponential family: weights 1, D hidden layers of width
--                    d, inputs in [ −1 , 1 ]ᵈ, the biases that relu-pairs
--                    chooses, and the output of that network as the statistic
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.ReLU (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₂)
open import Function.Bundles using (module Equivalence)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedOrderTotal lem₁ using (_<S_; 0<1S)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedInstance lem₁
  using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (module IsPseudoOrderedLattice)
open IsOrderedHeytingField F using (sym; trans; refl; +-identityˡ; <⇒≤; ≤-refl; #⇔<⊎>; <-respˡ-≈; <-respʳ-≈)
open IsPseudoOrderedLattice L using (⊔-cong)
open import Data.Real.Abstract.Field.Properties F using (0<⇒-<0)
open import Data.Real.Abstract.Lattice.Properties L using (y≤x⇒x⊔y≈x)
open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Continuity F L using (LocallyUC)
open import UAT.Act.Transfer F L using (relu-lip)
open import UAT.Net.Deep F L using (Deep)
open import UAT.Net.Shallow F L using (relu)
open import UAT.Pairs.Bias F L using (SameWeights; NonConstant)
open import UAT.Pairs.Layers F L using (WeightsInvertible; identity-network; identity-invertible)

open import Stats.Pairs.Example lem₁ using (sums-sufficient)
open import Stats.Pairs.Network lem₁ using (Input; embed; PairsBox; continuous-pairs)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt)

relu-uc : LocallyUC relu
relu-uc _ = record { ω = λ n → n ; est = λ n x y _ _ close → relu-lip close }

relu-nonconstant : NonConstant relu
relu-nonconstant = 0S , 1S , Equivalence.from #⇔<⊎> (inj₂
  (<-respˡ-≈ (sym (y≤x⇒x⊔y≈x ≤-refl))
    (<-respʳ-≈ (sym (trans (⊔-cong (+-identityˡ 1S) refl) (y≤x⇒x⊔y≈x (<⇒≤ 0<1S)))) 0<1S)))

relu-pairs : ∀ {p D d} (N : Deep p D d) → WeightsInvertible N →
  ∀ {a b x₀ : Vec p} → (∀ i → (a i <S x₀ i) × (x₀ i <S b i)) →
  Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ × PairsBox {a = a} {b} {d} (embed ⟦ N′ ⟧ᵈ⟨ relu ⟩))
relu-pairs N weights inside = continuous-pairs N inside relu-uc weights relu-nonconstant

------------------------------------------------------------------------
-- An instance

module _ (D d : ℕ) where

  lower upper : Vec d
  lower _ = -S 1S
  upper _ = 1S

  private
    chosen = relu-pairs (identity-network D d) (identity-invertible D d) {lower} {upper} {λ _ → 0S}
      (λ _ → 0<⇒-<0 0<1S , 0<1S)

  -- The identity weights with the biases that the theorem chooses.
  biased : Deep d D d
  biased = proj₁ chosen

  biased-weights : SameWeights (identity-network D d) biased
  biased-weights = proj₁ (proj₂ chosen)

  network : Input lower upper → Vec d
  network = embed ⟦ biased ⟧ᵈ⟨ relu ⟩

  identity-pairs : PairsBox network
  identity-pairs = proj₂ (proj₂ chosen)

  module _ {Θ : QBS S} (η : Fin d → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) where

    identity-sufficient : ∀ n → SufficientAt {Θ} η A-stat finη finA network network n
    identity-sufficient n xs ys equal =
      sums-sufficient {Θ} η A-stat finη finA (λ i → network (xs i)) (λ i → network (ys i)) equal

    identity-theorem : ∀ n → SufficientAt {Θ} η A-stat finη finA network network n
    identity-theorem = proj₂ (proj₂ (proj₂ (proj₂ identity-pairs))) {Θ} η A-stat finη finA network {λ n → n}
      (λ n x x′ _ _ close → close) (identity-sufficient 2)
