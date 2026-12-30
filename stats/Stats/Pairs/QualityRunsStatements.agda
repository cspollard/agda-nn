{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The mean and the variance over training runs of the loss of PAIRS, for real likelihoods
-- with a hidden nuisance: goal 2 (UAT.md, B31e and f).  Statements only.
--
-- E is the mean over runs.  Everything that is trained depends on the run r: the embedder
-- e r with its best head at M, and the head H r trained on it at N.  The model, ε, the
-- mismatch and the bound Λ for the width of the tails do not.
--
--   IsLoss      l is the KL divergence itself: the least k with Loss P H k
--   IsBest      D is the greatest lower bound of the losses of a class of heads
--   QualityRuns  E eN ≤ E loss ≤ E eN + budget, and Var loss = Var eN up to spread
--               (MeanBounds and VarBounds of UAT.Pairs.RunsStatements), where
--     budget = E S + ½ (1 + w) E (√mismatch + √gap)² + (1 + w′) Λ (M ε² + E eφ)
--
-- The runs satisfy the hypotheses of Quality, each by itself; Terms has the numbers.
-- p, q r and g r are the roots of the mismatch, of 2 Λ (M ε² + eφ r) and of the gap; a
-- real number ≥ 0 has one.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.QualityRunsStatements (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ) renaming (_*_ to _*ℕ_)
open import Data.Product.Base using (_×_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open Bounded A using (Sg; _≃_; _+S_; _*S_; 0S; 1S; signedRing)
open ExpFamAlg signedRing using (scaleA)
open SFinite (lemOf lem₁) using (XW; TQ; module C)
open SignedOrderTotal lem₁ using (_≤S_)
open SignedTest lem₁ using (SgT; FinT)
open EmbeddingSizeReals lem₁ using (expS)
open CondIID lem₁ using (jointM)
open QBS using () renaming (∣_∣ to Pt)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.FeatureStatements F L using (Setting; Products)
open import UAT.Pairs.RunsStatements F L using (Terms; MeanBounds; VarBounds)

open import Stats.Pairs.NearCases lem₁ using (Near)
open import Stats.Pairs.QualityStatements lem₁

------------------------------------------------------------------------
-- The loss as a number

module _ {Y : QBS S} (P : C.Pre (XW Y)) where

  IsLoss : C.Pre (XW Y) → Sg → Set₁
  IsLoss H l = Loss {Y} P H l × (∀ k → Loss {Y} P H k → l ≤ k)

  Below : (C.Pre (XW Y) → Set₁) → Sg → Set₁
  Below Heads b = ∀ U → Heads U → ∀ k → Loss {Y} P U k → b ≤ k

  IsBest : (C.Pre (XW Y) → Set₁) → Sg → Set₁
  IsBest Heads D = Below Heads D × (∀ b → Below Heads b → b ≤ D)

-- a loss is not negative, and may be replaced by a larger number
LossNonneg LossLoosen : QBS S → Set₁
LossNonneg Y = ∀ P H → Mass₁′ P → Mass₁′ H → ∀ k → Loss {Y} P H k → 0S ≤ k
  where open import Stats.Pairs.HeadAtNStatements lem₁ using (Mass₁)
        Mass₁′ = Mass₁ {Y}
LossLoosen Y = ∀ P H k k′ → k ≤ k′ → Loss {Y} P H k → Loss {Y} P H k′

------------------------------------------------------------------------
-- The runs

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    At′ = At {Θ} {Ψ} {D} π ρ ν s fin
    law′ = law {Θ} {Ψ} {D} π ρ ν s fin
    Emb′ = Embedder {Θ} {Ψ} {D} π ρ ν s fin
    Head′ : ∀ k n → Emb′ k → C.Pre (XW (At′ n)) → Set₁
    Head′ k n = Head {Θ} {Ψ} {D} π ρ ν s fin {k} n
    prior′ = jointM {Θ} {Ψ} π ρ
    AnyHead′ = AnyHead {Θ} {Ψ} {D} π ρ ν s fin

  QualityRuns : Set _
  QualityRuns = Good {Θ} {Ψ} {D} π ρ ν s fin → ∀ {k} B M t → (t *S fromℕ B) ≃ 1S → let N = B *ℕ M in
    ∀ (e₀ : Emb′ k) ε → (ε +S ε) ≤S 1S → Near {_×Q_ S Θ Ψ} {D} prior′ ν s fin (Embedder.φ e₀) (Embedder.finite e₀) ε →
    ∀ {Ω : Set} (E : Expectation Ω) → Products E →
    -- training at M: the embedder, its best head, and what they lose above the best
    ∀ (e : Ω → Emb′ k) (Q : Ω → C.Pre (XW (At′ M))) → (∀ r → Head′ k M (e r) (Q r)) →
    ∀ (eφ : Ω → Sg) → (∀ r → ExcessKL {At′ M} (law′ M) (AnyHead′ k M) (Q r) (eφ r)) →
    -- training at N: the loss of the head, and the best on this embedder
    ∀ (H : Ω → C.Pre (XW (At′ N))) → (∀ r → Head′ k N (e r) (H r)) →
    ∀ (loss best eN : Ω → Sg) → (∀ r → IsLoss {At′ N} (law′ N) (H r) (loss r)) →
    (∀ r → IsBest {At′ N} (law′ N) (Head′ k N (e r)) (best r)) →
    -- a head at N that uses the estimates, and the terms of the bound
    ∀ (R : Ω → C.Pre (XW (At′ N))) → (∀ r → Head′ k N (e r) (R r)) →
    ∀ E₁ Eᴮ → Represents {At′ M} (law′ M) E₁ → Represents {At′ N} (law′ N) Eᴮ →
    ∀ (Eq : Ω → Expectation (Pt (At′ M))) (Er : Ω → Expectation (Pt (At′ N))) →
    (∀ r → Represents {At′ M} (Q r) (Eq r)) → (∀ r → Represents {At′ N} (R r) (Er r)) →
    ∀ {m} (S₀ : Ω → Sg) Λ (X : ∀ r → Setting E₁ Eᴮ (block {D} B M) {m} t expS (Eq r) (Er r) (S₀ r) Λ) →
    ∀ (G : Ω → Sg) w w′ p q g → let floor = scaleA M (ε *S ε) in
    Terms E loss best eN eφ S₀ G floor Λ w w′ (λ r → Setting.mismatch (X r)) (λ r → Setting.gap (X r)) p q g →
    MeanBounds E loss best eN eφ S₀ G floor Λ w w′ × VarBounds E loss best eN eφ S₀ G floor Λ w w′
