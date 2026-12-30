{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The quality of PAIRS for real likelihoods with a hidden nuisance ψ (Quality of
-- Stats.Pairs.QualityStatements): k outputs, an embedder trained at M and frozen, a new
-- head trained at N = B · M.  The mean KL divergence from the true marginal posterior
-- of θ to the head is at most
--   S + ½ (√mismatch + √(2λ (M ε² + e_φ)) + √gap)² + e_N.
--
-- The argument over abstract expectations is UAT.Pairs.Feature.quality.  Here it is
-- applied to the measures of qbs:
--   LawExpectation            a law has an expectation; products are integrable
--   GibbsWithin, WithinGibbs  KL (P ‖ Q) ≤ k is Within, so an excess in KL is one there
--   QualityIid                each block of M data has the law of size M
--   QualityFloor              the laws have mass 1; the floor M ε²
--
-- NOT claimed: that mismatch, gap, S or an error of training is small.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁)

module Stats.Pairs.QualityKL (lem₁ : LEM₁) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import QBS.Classical using (lemOf)
open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open SFinite (lemOf lem₁) using (XW; TQ; module C)
open SignedTest lem₁ using (SgT; FinT)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.FeatureStatements F L using (Excess)
open import UAT.Pairs.Feature F L using (quality)
open import Stats.Pairs.GibbsWithin lem₁ using (kl-within)
open import Stats.Pairs.HeadAtNStatements lem₁ using (Mass₁)
open import Stats.Pairs.LawExpectation lem₁ using (exists; products-of)
open import Stats.Pairs.QualityFloor lem₁ using (law-mass; floor-at)
open import Stats.Pairs.QualityIid lem₁ using (iid)
open import Stats.Pairs.QualityStatements lem₁
open import Stats.Pairs.WithinGibbs lem₁ using (within-kl)

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  quality-kl : Quality {Θ} {Ψ} {D} π ρ ν s fin
  quality-kl good {k} B M t size e₀ ε small near e Q headQ eφ trained H headH eN trainedᴮ
             R headR E₁ Eᴮ Eq Er rep₁ repᴮ repQ repR S₀ λ′ X p q r 0≤p 0≤q 0≤r mis loss gap′ =
    within-kl {AtN} (lawₙ N) H massᴮ (mass headH) Eᴮ (proj₁ ofH) repᴮ (proj₂ ofH) (dominated headH) _
      (quality E₁ Eᴮ (block {D} B M) t expS Embedded Pooled exp-laws (iid π ρ ν s fin good B M E₁ Eᴮ rep₁ repᴮ)
        (products-of {AtM} (lawₙ M) mass₁ E₁ rep₁) (products-of {AtN} (lawₙ N) massᴮ Eᴮ repᴮ) size
        (proj₁ of₀) _ (Q₀ , (e₀ , head₀) , proj₂ of₀)
        (kl-within {AtM} (lawₙ M) Q₀ mass₁ (mass head₀) E₁ (proj₁ of₀) rep₁ (proj₂ of₀) _ (proj₂ (proj₂ best)))
        Eq eφ (carry {AtM} (lawₙ M) mass₁ E₁ rep₁ (AnyHead′ M) (λ (_ , h) → mass h) (λ (_ , h) → dominated h) Q (mass headQ) Eq repQ eφ trained)
        (proj₁ ofH) eN (carry {AtN} (lawₙ N) massᴮ Eᴮ repᴮ (Head′ N e) mass dominated H (mass headH) (proj₁ ofH) (proj₂ ofH) eN trainedᴮ)
        Er S₀ λ′ (R , headR , repR) X p q r 0≤p 0≤q 0≤r mis loss gap′)
    where
    open import Data.Nat.Base using (ℕ) renaming (_*_ to _*ℕ_)
    N : ℕ
    N = B *ℕ M
    lawₙ = law {Θ} {Ψ} {D} π ρ ν s fin
    AtM = At {Θ} {Ψ} {D} π ρ ν s fin M
    AtN = At {Θ} {Ψ} {D} π ρ ν s fin N
    Head′ = Head {Θ} {Ψ} {D} π ρ ν s fin {k}
    AnyHead′ = AnyHead {Θ} {Ψ} {D} π ρ ν s fin k
    mass₁ = law-mass π ρ ν s fin good M
    massᴮ = law-mass π ρ ν s fin good N

    mass : ∀ {n e U} → Head′ n e U → Mass₁ {At {Θ} {Ψ} {D} π ρ ν s fin n} U
    mass (_ , _ , _ , m , _) = m
    dominated : ∀ {n e U} → Head′ n e U → Dominated {At {Θ} {Ψ} {D} π ρ ν s fin n} (lawₙ n) U
    dominated (_ , _ , _ , _ , d) = d

    exp-laws : Exp expS
    exp-laws = record { exp-cong = λ {x} {y} → exp-cong {x} {y} ; exp-+ = exp-+ ; above = 1+≤exp }
      where open IsNaturalExp isNaturalExp

    -- the expectations of the laws in a class
    Expected : ∀ {Y : QBS S} → (C.Pre (XW Y) → Set₁) → Expectation (Pt Y) → Set₁
    Expected {Y} Heads E = Σ[ U ∈ C.Pre (XW Y) ] (Heads U × Represents {Y} U E)

    Embedded = Expected {AtM} (AnyHead′ M)
    Pooled   = Expected {AtN} (Head′ N e)

    best = floor-at π ρ ν s fin good e₀ ε small near M
    Q₀ = proj₁ best
    head₀ = proj₁ (proj₂ best)
    of₀ = exists {AtM} Q₀ (mass head₀)
    ofH = exists {AtN} H (mass headH)

    -- an excess in KL is one in Within
    carry : ∀ {Y : QBS S} P → Mass₁ {Y} P → ∀ E → Represents {Y} P E → ∀ (Heads : C.Pre (XW Y) → Set₁) →
      (∀ {U} → Heads U → Mass₁ {Y} U) → (∀ {U} → Heads U → Dominated {Y} P U) →
      ∀ G → Mass₁ {Y} G → ∀ E′ → Represents {Y} G E′ → ∀ x → ExcessKL {Y} P Heads G x →
      Excess expS E (Expected {Y} Heads) E′ x
    carry {Y} P mP E rP Heads m d G mG E′ rG x ex E″ (U , hU , rU) c within =
      kl-within {Y} P G mP mG E E′ rP rG _ (ex U hU c (within-kl {Y} P U mP (m hU) E E″ rP rU (d hU) c within))
