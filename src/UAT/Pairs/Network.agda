{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The embedder half of PAIRS for deep networks with a general activation:
-- D is a box of inputs, the embedder the network on it.
--
--   ImageBox p l₀ u₀ d φ   the image of φ on the box Πₑ<p [ l₀ e , u₀ e ] of
--                      inputs contains a box Πⱼ<d [ l j , u j ], l j < u j, with a
--                      section
--   near⇒image         from UAT.Pairs.Newton's BoxNear at an interior point
--   PairsAffine        the conclusion: every tstar on the inputs that is
--                      uniformly continuous in φ on those sent into the box, and
--                      has PairSufficient, is affine in φ on all inputs; so
--                      (affine⇒sum-sufficient) equal sums of embeddings give
--                      equal sums of statistics at every sample size
--   image⇒affine       it holds if φ is uniformly continuous on the inputs
--
-- For N of any widths and depth and σ uniformly continuous on every
-- interval:
--
--   jacobian-image, jacobian-affine   if σ has slopes at the pre-activations of
--                      an interior input x₀ and the Jacobian there has a
--                      right inverse
--   regular-image, regular-affine     if σ has a derivative on every interval that
--                      vanishes nowhere, and every weight matrix has a right
--                      inverse, for all biases
--   nonconstant-image, nonconstant-affine, nonpoly-affine   if σ has a
--                      derivative on every interval and is not constant (in
--                      particular if it is no polynomial), and the product of
--                      the weights has a right inverse, for suitable biases
--   sum-image          for the sum map of a network at m inputs
--                      (UAT.Pairs.Fold), from a right inverse of its
--                      Jacobians at m interior inputs side by side: a box of
--                      sums, attained by inputs in the box
--   continuous-image, continuous-affine, continuous-nonpoly-affine   if σ is
--                      only uniformly continuous on every interval and not
--                      constant, the field has a total order, and every
--                      weight matrix has a right inverse, for suitable biases
--                      (UAT.Pairs.Onto)
--
-- Everything is computed; there is no excluded middle.  The total order that
-- the continuous case takes is an argument.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Network
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base using (ℕ) renaming (_<_ to _<ℕ_; _+_ to _ℕ+_; _*_ to _ℕ*_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈)
open import Data.Real.Abstract.Field.Modulus F using (1/[1+]-anti; small-ℕ)
open import Data.Real.Abstract.Field.Properties F using (x<y⇔0<y-x)

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩; NonPoly)
open import UAT.Act.Continuity F L using (LocallyUC; Differentiable; differentiable⇒uc; network-uc)
open import UAT.Base F L using (Point; _∈ᴮ[_,_]; Close; IsUniformlyContinuousᴮ)
open import UAT.Net.Deep F L using (Deep)
open import UAT.Pairs.Bias F L using (weight-product; SameWeights; NonConstant; nonpoly⇒nonconstant; nonconstant-box)
open import UAT.Pairs.Connected F L using (Inputs; network-affine)
open import UAT.Pairs.Embedder F L using (PairSufficient; IsAffine)
open import UAT.Pairs.Fold F L using (fold; block; blocks; beside; block-blocks; block-close; strict-point; fold-box)
open import UAT.Pairs.Jacobian F L using (SlopesAt; jacobian; slopes; slopes-at; network-strict; network-box)
open import UAT.Pairs.Layers F L using (WeightsInvertible; weights⇒layers; layers⇒inverse)
open import UAT.Pairs.Newton F L using (RightInverse; BoxNear)
open import UAT.Pairs.Onto F L using (onto-box; continuous⇒onto; locally-cong)
open import UAT.Pairs.Strict F L using (ball-inside; Matrix; StrictDerivative)
open import Upstream.Continuity.Box F L using (common-ℕ)
open import Upstream.Continuity.IntermediateValue F L using (TotalOrder)

------------------------------------------------------------------------
-- Statements

-- x₀ lies in the interior of the box.
Interior : ℕ → (l₀ u₀ x₀ : Point) → Set ℓ₃
Interior p l₀ u₀ x₀ = ∀ i → i <ℕ p → (l₀ i < x₀ i) × (x₀ i < u₀ i)

record ImageBox (p : ℕ) (l₀ u₀ : Point) (d : ℕ) (φ : Point → Point) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    l u     : Point
    l<u     : ∀ j → j <ℕ d → l j < u j
    section : Point → Inputs p l₀ u₀
    attains : ∀ y → _∈ᴮ[_,_] {d} y l u → ∀ j → j <ℕ d → φ (proj₁ (section y)) j ≈ y j

module _ {e} {D : Set e} (d k : ℕ) (tω tstar : D → Point) where

  -- tstar is uniformly continuous as a function of tω, on the data sent into
  -- the box, with modulus ω.
  ContinuousOn : (l u : Point) → (ℕ → ℕ) → Set (ℓ₃ ⊔ˡ e)
  ContinuousOn l u ω = ∀ n x x′ → _∈ᴮ[_,_] {d} (tω x) l u → _∈ᴮ[_,_] {d} (tω x′) l u →
    (∀ i → i <ℕ d → ∣ tω x i - tω x′ i ∣ ≤ 1/[1+ ω n ]) → ∀ j → j <ℕ k → ∣ tstar x j - tstar x′ j ∣ ≤ 1/[1+ n ]

module _ {p : ℕ} {l₀ u₀ : Point} {d : ℕ} {φ : Point → Point} where

  PairsAffine : ImageBox p l₀ u₀ d φ → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
  PairsAffine box = ∀ k (tstar : Inputs p l₀ u₀ → Point) {ω} →
    ContinuousOn d k (λ x → φ (proj₁ x)) tstar (ImageBox.l box) (ImageBox.u box) ω →
    PairSufficient d k (λ x → φ (proj₁ x)) tstar → IsAffine d k (λ x → φ (proj₁ x)) tstar

------------------------------------------------------------------------
-- For any function on a box of inputs

  image⇒affine : IsArchimedean → (∀ j → j <ℕ d → IsUniformlyContinuousᴮ p l₀ u₀ (λ x → φ x j)) →
                 (box : ImageBox p l₀ u₀ d φ) → PairsAffine box
  image⇒affine arch φ-uc box k tstar {ω} cont suff = network-affine p l₀ u₀ d φ φ-uc arch k tstar l u l<u
    (record { section = section ; attains = attains ; modulus = ω ; continuous = cont ; sufficient = suff })
    where open ImageBox box

-- A ball round an interior point stays in the box.
interior-radius : IsArchimedean → ∀ {p l₀ u₀ x₀} → Interior p l₀ u₀ x₀ →
  Σ[ ρ ∈ ℕ ] (∀ x → Close p 1/[1+ ρ ] x₀ x → _∈ᴮ[_,_] {p} x l₀ u₀)
interior-radius arch {p} {l₀} {u₀} {x₀} inside = proj₁ room , λ x close i i<p →
  ball-inside (proj₁ (proj₂ room i i<p)) (proj₂ (proj₂ room i i<p)) (close i i<p)
  where
  room : Σ[ ρ ∈ ℕ ] (∀ i → i <ℕ p → (1/[1+ ρ ] ≤ (x₀ i - l₀ i)) × (1/[1+ ρ ] ≤ (u₀ i - x₀ i)))
  room = common-ℕ p (λ i m≤n h → ≤-trans (1/[1+]-anti m≤n) (proj₁ h) , ≤-trans (1/[1+]-anti m≤n) (proj₂ h)) (λ i i<p →
    let below = small-ℕ arch (Equivalence.to x<y⇔0<y-x (proj₁ (inside i i<p)))
        above = small-ℕ arch (Equivalence.to x<y⇔0<y-x (proj₂ (inside i i<p)))
    in proj₁ below ℕ+ proj₁ above ,
       ≤-trans (1/[1+]-anti (ℕP.m≤m+n (proj₁ below) (proj₁ above))) (proj₂ below) ,
       ≤-trans (1/[1+]-anti (ℕP.m≤n+m (proj₁ above) (proj₁ below))) (proj₂ above))

near⇒image : ∀ {p d φ x₀ r l₀ u₀} → (∀ x → Close p r x₀ x → _∈ᴮ[_,_] {p} x l₀ u₀) →
             BoxNear p d φ x₀ r → ImageBox p l₀ u₀ d φ
near⇒image inside box = record
  { l = l ; u = u ; l<u = l<u ; section = λ y → section y , inside (section y) (near y) ; attains = attains }
  where open BoxNear box

------------------------------------------------------------------------
-- Networks

module _ (arch : IsArchimedean) (CC : IsCauchyComplete) {p D d : ℕ} (N : Deep p D d)
         {l₀ u₀ x₀ : Point} (inside : Interior p l₀ u₀ x₀) where

  jacobian-image : ∀ {σ τ} → SlopesAt σ τ N x₀ → ∀ {R} → RightInverse p d (jacobian τ N) R →
                   ImageBox p l₀ u₀ d ⟦ N ⟧ᵈ⟨ σ ⟩
  jacobian-image {τ = τ} S inverse = near⇒image (proj₂ radius) (network-box arch CC τ N x₀ S inverse (proj₁ radius))
    where radius = interior-radius arch inside

  jacobian-affine : ∀ {σ} → LocallyUC σ → ∀ {τ} (S : SlopesAt σ τ N x₀) {R} (inverse : RightInverse p d (jacobian τ N) R) →
                    PairsAffine (jacobian-image S inverse)
  jacobian-affine uc S inverse = image⇒affine arch (network-uc arch uc N l₀ u₀) (jacobian-image S inverse)

  module _ {σ σ′ : Op₁ A} (diff : Differentiable σ σ′) where

    private
      -- Every network, with the statement for it, given the box.
      affine-on : ∀ (N′ : Deep p D d) (box : ImageBox p l₀ u₀ d ⟦ N′ ⟧ᵈ⟨ σ ⟩) → PairsAffine box
      affine-on N′ = image⇒affine arch (network-uc arch (differentiable⇒uc arch diff) N′ l₀ u₀)

    -- For the given weights and biases.
    module _ (σ′#0 : ∀ t → σ′ t # 0#) (weights : WeightsInvertible N) where

      regular-image : ImageBox p l₀ u₀ d ⟦ N ⟧ᵈ⟨ σ ⟩
      regular-image = jacobian-image (slopes-at arch diff N x₀)
        (proj₂ (layers⇒inverse (slopes σ σ′ N x₀) N (weights⇒layers σ′#0 N weights x₀)))

      regular-affine : PairsAffine regular-image
      regular-affine = affine-on N regular-image

    -- For the given weights and some biases.
    module _ {R} (inverse : RightInverse p d (weight-product N) R) where

      nonconstant-image : NonConstant σ → Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ × ImageBox p l₀ u₀ d ⟦ N′ ⟧ᵈ⟨ σ ⟩)
      nonconstant-image nc = proj₁ biased , proj₁ (proj₂ biased) , near⇒image (proj₂ radius) (proj₂ (proj₂ biased))
        where
        radius = interior-radius arch inside
        biased = nonconstant-box arch diff nc CC N inverse x₀ (proj₁ radius)

      nonconstant-affine : NonConstant σ → Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ ×
        Σ[ box ∈ ImageBox p l₀ u₀ d ⟦ N′ ⟧ᵈ⟨ σ ⟩ ] PairsAffine box)
      nonconstant-affine nc = proj₁ image , proj₁ (proj₂ image) , proj₂ (proj₂ image) ,
        affine-on (proj₁ image) (proj₂ (proj₂ image))
        where image = nonconstant-image nc

      nonpoly-affine : NonPoly σ → Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ ×
        Σ[ box ∈ ImageBox p l₀ u₀ d ⟦ N′ ⟧ᵈ⟨ σ ⟩ ] PairsAffine box)
      nonpoly-affine np = nonconstant-affine (nonpoly⇒nonconstant np)

  -- For the given weights and some biases, with σ only continuous.
  module _ (total : TotalOrder) {σ : Op₁ A} (uc : LocallyUC σ) (weights : WeightsInvertible N) where

    continuous-image : NonConstant σ → Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ × ImageBox p l₀ u₀ d ⟦ N′ ⟧ᵈ⟨ σ ⟩)
    continuous-image nc = proj₁ biased , proj₁ (proj₂ biased) , near⇒image (proj₂ radius) (proj₂ (proj₂ biased))
      where
      radius = interior-radius arch inside
      biased = onto-box arch CC (locally-cong arch uc) (continuous⇒onto arch CC total uc nc) N weights x₀ (proj₁ radius)

    continuous-affine : NonConstant σ → Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ ×
      Σ[ box ∈ ImageBox p l₀ u₀ d ⟦ N′ ⟧ᵈ⟨ σ ⟩ ] PairsAffine box)
    continuous-affine nc = proj₁ image , proj₁ (proj₂ image) , proj₂ (proj₂ image) ,
      image⇒affine arch (network-uc arch uc (proj₁ image) l₀ u₀) (proj₂ (proj₂ image))
      where image = continuous-image nc

    continuous-nonpoly-affine : NonPoly σ → Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ ×
      Σ[ box ∈ ImageBox p l₀ u₀ d ⟦ N′ ⟧ᵈ⟨ σ ⟩ ] PairsAffine box)
    continuous-nonpoly-affine np = continuous-affine (nonpoly⇒nonconstant np)

------------------------------------------------------------------------
-- The sum map

-- A box of sums of m outputs, each attained by inputs in the box.
record SumImage (m p : ℕ) (l₀ u₀ : Point) (d : ℕ) (φ : Point → Point) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    l u     : Point
    l<u     : ∀ j → j <ℕ d → l j < u j
    section : Point → Point
    inputs  : ∀ y i → i <ℕ m → _∈ᴮ[_,_] {p} (block p i (section y)) l₀ u₀
    attains : ∀ y → _∈ᴮ[_,_] {d} y l u → ∀ j → j <ℕ d → fold m p φ (section y) j ≈ y j

sum-image : (arch : IsArchimedean) → IsCauchyComplete → ∀ {p D d} (N : Deep p D d) {σ : Op₁ A} (m : ℕ)
  {l₀ u₀ : Point} (x : ℕ → Point) → (∀ i → i <ℕ m → Interior p l₀ u₀ (x i)) →
  (τ : ℕ → ℕ → Point) → (∀ i → i <ℕ m → SlopesAt σ (τ i) N (x i)) →
  ∀ {R} → RightInverse (m ℕ* p) d (beside m p (λ i → jacobian (τ i) N)) R →
  SumImage m p l₀ u₀ d ⟦ N ⟧ᵈ⟨ σ ⟩
sum-image arch CC {p} {D} {d} N {σ} m {l₀} {u₀} x inside τ S {R} inverse = record
  { l = B.l ; u = B.u ; l<u = B.l<u ; section = B.section ; inputs = inputs ; attains = B.attains }
  where
  X : Point
  X = blocks m p x

  at-block : ∀ i → i <ℕ m → ∀ j → j <ℕ p → block p i X j ≈ x i j
  at-block i i<m j j<p = reflexive (block-blocks m p x i i<m j j<p)

  Good : ℕ → ℕ → Set (a ⊔ˡ ℓ₃)
  Good i ρ = ∀ z → Close p 1/[1+ ρ ] (x i) z → _∈ᴮ[_,_] {p} z l₀ u₀

  -- One radius for which the balls round all the inputs stay in the box.
  radius : Σ[ ρ ∈ ℕ ] (∀ i → i <ℕ m → Good i ρ)
  radius = common-ℕ m {Good} (λ i ρ≤ρ′ good z close → good z (λ e h → ≤-trans (close e h) (1/[1+]-anti ρ≤ρ′)))
                             (λ i i<m → interior-radius arch (inside i i<m))

  derivs : ∀ i → i <ℕ m → StrictDerivative p d ⟦ N ⟧ᵈ⟨ σ ⟩ (jacobian (τ i) N) (block p i X)
  derivs i i<m = strict-point (λ j j<p → sym (at-block i i<m j j<p)) (network-strict arch (τ i) N (x i) (S i i<m))

  module B = BoxNear (fold-box arch CC m {p} {d} {⟦ N ⟧ᵈ⟨ σ ⟩} {λ i → jacobian (τ i) N} {R} {X}
                        derivs inverse (proj₁ radius))

  inputs : ∀ y i → i <ℕ m → _∈ᴮ[_,_] {p} (block p i (B.section y)) l₀ u₀
  inputs y i i<m = proj₂ radius i i<m (block p i (B.section y)) (λ j j<p →
    ∣∣≤-resp-≈ (+-cong (at-block i i<m j j<p) refl) (block-close m i i<m (B.near y) j j<p))
