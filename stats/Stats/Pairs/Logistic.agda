{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem for networks with a concrete smooth activation, the
-- logistic function.
--
--   logistic           1/(1 + exp (− x)) at qbs's signed values; exp is
--                      agda-reals' power series, by Stats.Complete
--   logistic-pairs     every network with this activation, of any widths and
--                      depth and with any biases, whose weight matrices all have
--                      right inverses
--   logistic-biases    for weights of which only the product has a right
--                      inverse: some biases do
--   identity-theorem   an instance that meets every hypothesis, for every
--                      exponential family: weights 1 and biases 0, D hidden
--                      layers of width d, inputs in [ −1 , 1 ]ᵈ, and the output
--                      of the network as the statistic
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Logistic (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₂)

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
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)
import Data.Real.Abstract.Exp.Series F L as Series
open import Data.Real.Abstract.Field.Properties F using (0<⇒-<0)
import UAT.Act.Logistic F L as Logistic
import UAT.Act.LogisticSmooth F L as Smooth
open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Net.Deep F L using (Deep)
open import UAT.Pairs.Bias F L using (weight-product; SameWeights; slope⇒nonconstant)
open import UAT.Pairs.Jacobian F L using (differentiable⇒strict)
open import UAT.Pairs.Layers F L using (WeightsInvertible; identity-network; identity-invertible)
open import UAT.Pairs.Newton F L using (RightInverse)

open import Stats.Complete lem₁ using (signed-complete)
open import Stats.Pairs.Example lem₁ using (sums-sufficient)
open import Stats.Pairs.Network lem₁ using (Input; embed; PairsBox; regular-pairs; nonconstant-pairs)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt)

exp : Sg → Sg
exp = Series.Exps.exp isArchimedean signed-complete

exp-natural : IsNaturalExp F exp
exp-natural = Series.Exps.isNaturalExp isArchimedean signed-complete

logistic : Sg → Sg
logistic = Logistic.logistic exp-natural

logistic-pairs : ∀ {p D d} (N : Deep p D d) → WeightsInvertible N →
  ∀ {a b x₀ : Vec p} → (∀ i → (a i <S x₀ i) × (x₀ i <S b i)) → PairsBox {a = a} {b} {d} (embed ⟦ N ⟧ᵈ⟨ logistic ⟩)
logistic-pairs N weights inside = regular-pairs N inside
  (Smooth.logistic-derivative exp-natural isArchimedean) (Smooth.logistic′-#0 exp-natural) weights

logistic-biases : ∀ {p D d} (N : Deep p D d) {R} → RightInverse p d (weight-product N) R →
  ∀ {a b x₀ : Vec p} → (∀ i → (a i <S x₀ i) × (x₀ i <S b i)) →
  Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ × PairsBox {a = a} {b} {d} (embed ⟦ N′ ⟧ᵈ⟨ logistic ⟩))
logistic-biases N inverse inside = nonconstant-pairs N inside derivative inverse
  (slope⇒nonconstant isArchimedean {t = 0S} (differentiable⇒strict isArchimedean derivative 0S)
                     (Smooth.logistic′-#0 exp-natural 0S))
  where derivative = Smooth.logistic-derivative exp-natural isArchimedean

------------------------------------------------------------------------
-- An instance

module _ (D d : ℕ) where

  lower upper : Vec d
  lower _ = -S 1S
  upper _ = 1S

  network : Input lower upper → Vec d
  network = embed ⟦ identity-network D d ⟧ᵈ⟨ logistic ⟩

  identity-pairs : PairsBox network
  identity-pairs = logistic-pairs (identity-network D d) (identity-invertible D d) {x₀ = λ _ → 0S}
    (λ _ → 0<⇒-<0 0<1S , 0<1S)

  module _ {Θ : QBS S} (η : Fin d → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) where

    identity-sufficient : ∀ n → SufficientAt {Θ} η A-stat finη finA network network n
    identity-sufficient n xs ys equal =
      sums-sufficient {Θ} η A-stat finη finA (λ i → network (xs i)) (λ i → network (ys i)) equal

    identity-theorem : ∀ n → SufficientAt {Θ} η A-stat finη finA network network n
    identity-theorem = proj₂ (proj₂ (proj₂ (proj₂ identity-pairs))) {Θ} η A-stat finη finA network {λ n → n}
      (λ n x x′ _ _ close → close) (identity-sufficient 2)
