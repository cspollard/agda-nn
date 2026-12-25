{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem when the embedder is a deep network with a general
-- activation, on a box of inputs [ a , b ] ⊂ Sgᵖ.
--
--   embed φ x          the embedding of the datum x, for φ on points
--   PairsHolds tω l u  for every exponential family, with statistic tstar
--                      uniformly continuous in tω on the data sent into the
--                      box [ l , u ]: sufficient on sets of size 2 implies
--                      sufficient on sets of every size
--   image⇒pairs        PairsHolds (embed φ), if φ is uniformly continuous on
--                      the inputs and its image contains a box
--
-- Then for a network N of any widths and depth, with an activation σ:
--
--   jacobian-pairs     σ uniformly continuous on every interval, with slopes
--                      at the pre-activations of an interior input x₀; the
--                      Jacobian at x₀ has a right inverse
--   regular-pairs      σ has a derivative on every interval, which vanishes
--                      nowhere, and every weight matrix has a right inverse
--                      (any biases)
--   nonconstant-pairs, nonpoly-pairs   σ has a derivative on every interval
--                      and is not constant, in particular if it is no
--                      polynomial, and the product of the weights has a right
--                      inverse: for suitable biases
--   continuous-pairs, continuous-nonpoly-pairs   σ is only uniformly
--                      continuous on every interval and not constant (in
--                      particular no polynomial), and every weight matrix has
--                      a right inverse: for suitable biases
--   signed-total       the total order on the signed values that this needs
--
-- The conclusions give the box and its corners.  Some hypothesis on the
-- weights is unavoidable: with weights 0 a network is constant.
-- Completeness of the signed values is Stats.Complete.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Network (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Nat.Base using (ℕ) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (map)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.PropositionalEquality.Core using (sym; subst; subst₂)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; 0S; signedRing; ≃-refl; ≃-trans)
open SgLinAlg signedRing using (Vec)
open SignedOrderTotal lem₁ using (_<S_; _#S_; ≤S-total; ≤S⇒≯S)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])
open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩; NonPoly)
open import UAT.Act.Continuity F L using (LocallyUC; Differentiable; differentiable⇒uc; network-uc)
open import UAT.Base F L using (IsUniformlyContinuousᴮ)
open import UAT.Net.Deep F L using (Deep)
open import UAT.Pairs.Bias F L using (weight-product; SameWeights; NonConstant; nonpoly⇒nonconstant)
open import UAT.Pairs.Jacobian F L using (SlopesAt; jacobian)
open import UAT.Pairs.Layers F L using (WeightsInvertible)
open import UAT.Pairs.Network F L
  using (ImageBox; module ImageBox; Interior; jacobian-image; regular-image; nonconstant-image; continuous-image)
open import UAT.Pairs.Newton F L using (RightInverse)
open import UAT.Pairs.Strict F L using (Matrix)
open import Upstream.Continuity.Box F L using (ucᴮ-common; ucᴮ-resp)
open import Upstream.Continuity.IntermediateValue F L using (TotalOrder)

open import Stats.Complete lem₁ using (signed-complete)
open import Stats.Pairs.Affine lem₁
  using (InBox; ContainsBox; FromBox; DatumContinuous; ContinuousOn; at; from-diff; res-in; ext-in)
open import Stats.Pairs.Coordinates lem₁ using (ext; res; ext-toℕ; all-fin)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt; box-data-pairs-theorem)

-- From lem₁; the continuous case takes it as an argument in src/.
signed-total : TotalOrder
signed-total x y = map (≤S⇒≯S {x} {y}) (≤S⇒≯S {y} {x}) (≤S-total x y)

------------------------------------------------------------------------
-- Statements

Point : Set₁
Point = ℕ → Sg

module _ {p : ℕ} (a b : Vec p) where

  -- The data: the inputs in the box [ a , b ].
  Input : Set₁
  Input = Σ[ v ∈ Vec p ] InBox a b v

module _ {p : ℕ} {a b : Vec p} where

  embed : ∀ {d} → (Point → Point) → Input a b → Vec d
  embed φ x j = φ (ext (proj₁ x)) (toℕ j)

  PairsHolds : ∀ {d} → (Input a b → Vec d) → (l u : Vec d) → Set₂
  PairsHolds tω l u = ∀ {Θ : QBS S} {k} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
    (tstar : Input a b → Vec k) {ω} → ContinuousOn tω l u tstar ω →
    SufficientAt {Θ} η A-stat finη finA tstar tω 2 → ∀ n → SufficientAt {Θ} η A-stat finη finA tstar tω n

------------------------------------------------------------------------
-- A function whose image contains a box

  module _ {d : ℕ} {φ : Point → Point} (uc : ∀ j → j <ℕ d → IsUniformlyContinuousᴮ p (ext a) (ext b) (λ x → φ x j)) where

    private
      common = ucᴮ-common d φ uc

    inputs-from-box : FromBox (embed {d} φ) a b
    inputs-from-box = record { datum = _,_ ; every = λ x → proj₁ x , proj₂ x , λ i → ≃-refl }

    inputs-continuous : DatumContinuous (embed φ) inputs-from-box (proj₁ common)
    inputs-continuous n z z′ z∈ z′∈ close j = proj₂ common n (ext z) (ext z′) (ext-in z z∈) (ext-in z′ z′∈)
      (all-fin _ (λ i → from-diff z z′ i 1/[1+ proj₁ common n ] (close i))) (toℕ j) (toℕ<n j)

    module _ (box : ImageBox p (ext a) (ext b) d φ) where
      open ImageBox box

      image-contains : ContainsBox (embed φ) (res l) (res u)
      image-contains = record { section = λ y → input (ext y) ; attains = hits }
        where
        input : Point → Input a b
        input y = res (proj₁ (section y)) , res-in (proj₁ (section y)) (proj₂ (section y))

        in-box : ∀ y → InBox (res l) (res u) y → ∀ i → i <ℕ d → ext y i ∈[ l i , u i ]
        in-box y y∈ = all-fin _ (λ i → subst (λ t → t ∈[ l (toℕ i) , u (toℕ i) ]) (sym (ext-toℕ y i)) (y∈ i))

        hits : ∀ y → InBox (res l) (res u) y → ∀ j → embed φ (input (ext y)) j ≃ y j
        hits y y∈ j = ≃-trans
          (ucᴮ-resp isArchimedean (uc (toℕ j) (toℕ<n j)) (ext-in (proj₁ (input (ext y))) (proj₂ (input (ext y))))
            (proj₂ (section (ext y))) (all-fin _ (λ i → at (proj₁ (input (ext y))) i)))
          (≃-trans (attains (ext y) (in-box y y∈) (toℕ j) (toℕ<n j)) (at y j))

      image⇒pairs : PairsHolds (embed φ) (res l) (res u)
      image⇒pairs {Θ} η A-stat finη finA tstar cont = box-data-pairs-theorem {Θ} η A-stat finη finA tstar (embed φ)
        {res l} {res u} (λ j → l<u (toℕ j) (toℕ<n j)) image-contains inputs-from-box inputs-continuous cont

------------------------------------------------------------------------
-- Networks

-- The corners of a box of embeddings, for which PAIRS holds.
PairsBox : ∀ {p} {a b : Vec p} {d} → (Input a b → Vec d) → Set₂
PairsBox {d = d} tω = Σ[ l ∈ Vec d ] Σ[ u ∈ Vec d ] (∀ j → l j <S u j) × ContainsBox tω l u × PairsHolds tω l u

module _ {p D d : ℕ} (N : Deep p D d) {a b x₀ : Vec p} (inside : ∀ i → (a i <S x₀ i) × (x₀ i <S b i)) where

  private
    interior : Interior p (ext a) (ext b) (ext x₀)
    interior = all-fin _ (λ i → subst₂ _<S_ (sym (ext-toℕ a i)) (sym (ext-toℕ x₀ i)) (proj₁ (inside i)) ,
                                 subst₂ _<S_ (sym (ext-toℕ x₀ i)) (sym (ext-toℕ b i)) (proj₂ (inside i)))

    network-pairs : ∀ {σ} → LocallyUC σ → (N′ : Deep p D d) → ImageBox p (ext a) (ext b) d ⟦ N′ ⟧ᵈ⟨ σ ⟩ →
                    PairsBox {a = a} {b} {d} (embed ⟦ N′ ⟧ᵈ⟨ σ ⟩)
    network-pairs uc N′ box = res l , res u , (λ j → l<u (toℕ j) (toℕ<n j)) , image-contains cont box , image⇒pairs cont box
      where
      open ImageBox box
      cont = network-uc isArchimedean uc N′ (ext a) (ext b)

  jacobian-pairs : ∀ {σ} → LocallyUC σ → ∀ {τ} → SlopesAt σ τ N (ext x₀) →
    ∀ {R : Matrix} → RightInverse p d (jacobian τ N) R → PairsBox {a = a} {b} {d} (embed ⟦ N ⟧ᵈ⟨ σ ⟩)
  jacobian-pairs uc slopes inverse =
    network-pairs uc N (jacobian-image isArchimedean signed-complete N interior slopes inverse)

  module _ {σ σ′ : Sg → Sg} (diff : Differentiable σ σ′) where

    regular-pairs : (∀ t → σ′ t #S 0S) → WeightsInvertible N → PairsBox {a = a} {b} {d} (embed ⟦ N ⟧ᵈ⟨ σ ⟩)
    regular-pairs σ′#0 weights = network-pairs (differentiable⇒uc isArchimedean diff) N
      (regular-image isArchimedean signed-complete N interior diff σ′#0 weights)

    module _ {R : Matrix} (inverse : RightInverse p d (weight-product N) R) where

      nonconstant-pairs : NonConstant σ →
        Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ × PairsBox {a = a} {b} {d} (embed ⟦ N′ ⟧ᵈ⟨ σ ⟩))
      nonconstant-pairs nc = proj₁ image , proj₁ (proj₂ image) ,
        network-pairs (differentiable⇒uc isArchimedean diff) (proj₁ image) (proj₂ (proj₂ image))
        where image = nonconstant-image isArchimedean signed-complete N interior diff inverse nc

      nonpoly-pairs : NonPoly σ →
        Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ × PairsBox {a = a} {b} {d} (embed ⟦ N′ ⟧ᵈ⟨ σ ⟩))
      nonpoly-pairs np = nonconstant-pairs (nonpoly⇒nonconstant np)

  module _ {σ : Sg → Sg} (uc : LocallyUC σ) (weights : WeightsInvertible N) where

    continuous-pairs : NonConstant σ →
      Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ × PairsBox {a = a} {b} {d} (embed ⟦ N′ ⟧ᵈ⟨ σ ⟩))
    continuous-pairs nc = proj₁ image , proj₁ (proj₂ image) , network-pairs uc (proj₁ image) (proj₂ (proj₂ image))
      where image = continuous-image isArchimedean signed-complete N interior signed-total uc weights nc

    continuous-nonpoly-pairs : NonPoly σ →
      Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ × PairsBox {a = a} {b} {d} (embed ⟦ N′ ⟧ᵈ⟨ σ ⟩))
    continuous-nonpoly-pairs np = continuous-pairs (nonpoly⇒nonconstant np)
