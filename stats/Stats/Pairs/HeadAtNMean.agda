{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A head that is trained at N (Stats.Pairs.HeadAtNStatements): HeadAtN,
-- given NewHead.
--
-- U is the law of (θ , xs) under the data law of the model and the
-- posterior of the surrogate of uniform-loss.  It is within N ε² of the
-- truth (HeadAtNMeanJoint), and it is the law of the data with the head
-- σ, a function of the pool (HeadAtNMeanPool).  So the posterior r given
-- the pool has density r / σ by U: where σ = ∞ the measure apart is
-- null, as U has mass 1, and where σ = 0 the truth, which has a density
-- by U, is null, so r = 0 there.  NewHead then adds the error of the
-- head.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HeadAtNMean (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; 1#; refl; sym; trans; *-identityʳ)
open Bounded A using (Sg; _+S_; _*S_; 1S; signedRing)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-map; _≈ᴹ_; mapM; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open ExpWeight lem₁ using (atSg)
open Entropy lem₁ using (densPre; ∫-dens)
open KLDiv lem₁ using (KLInt; KL)
open SignedInf lem₁ using (_≤∞_; _+∞_; ι∞; mk≤∞; ≃∞-refl; ≤∞-refl; ≤∞-trans; +∞-mono)
open SignedOrderTotal lem₁ using (_≤S_; mk≤S)
open EmbeddingSizeStatements lem₁ using (Separated)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.NearLinearStatements lem₁ using (p)
open import Stats.Pairs.NearLinearHiddenStatements lem₁ using (prior)
open import Stats.Pairs.NearLinearHiddenMean lem₁ using (module At)
open import Stats.Pairs.Processing lem₁ using (processing)
open import Stats.Pairs.HeadAtNStatements lem₁
open import Stats.Pairs.HeadAtNMeanModel lem₁ using (model)
open import Stats.Pairs.HeadAtNMeanJoint lem₁ using (module Joint)
open import Stats.Pairs.HeadAtNMeanPool lem₁ using (module Pool)
open import Stats.Pairs.HeadAtNMeanDensity lem₁ using (pool-density)
private
  ι-mono : ∀ {x y} → x ≤S y → ι∞ x ≤∞ ι∞ y
  ι-mono (mk≤S k fk le) = mk≤∞ k fk le

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s)
         (N : ℕ) {k : ℕ} (φ : Fin k → SgT D) (fφ : FinTs φ) {𝒵 : QBS S} (T : Hom S (DN {_×Q_ S Θ Ψ} {D} N) 𝒵) where

  private
    Φ : QBS S
    Φ = _×Q_ S Θ Ψ

    μ : C.Pre (XW Φ)
    μ = prior π ρ ν s fin

    XD Y Zq : QBS S
    XD = DN {Φ} {D} N
    Y = _×Q_ S Θ XD
    Zq = _×Q_ S Θ 𝒵

    M : C.Pre (XW Y)
    M = apart π ρ ν s fin N

    wp : Hom S Y Zq
    wp = withPool π ρ ν s fin N φ fφ T

    hl : Hom S Zq WQ → C.Pre (XW Y)
    hl = headLaw π ρ ν s fin N φ fφ T

    abstract
      ∫hl : ∀ h g → ∫ᴹ {Y} (hl h) g ≈ ∫ᴹ {Y} M (mulH {Y} (_∘H_ S h wp) g)
      ∫hl h g = ∫-dens {Y} M (_∘H_ S h wp) g

  head-at-n : NewHead → HeadAtN π ρ ν s fin N φ fφ T
  head-at-n newHead proper (zᵗ , fz , coords) w a b fw fa fb ε small sep r₀ post h hmass u hu i κ hκ t ht j =
    ≤∞-trans (newHead {Y} {Zq} wp (truth π ρ ν s fin N) (hl r₀) (hl h) U truth-mass hmass U-mass post
        ṽ density u′ u′-density u hu t ht jU i j)
      (≤∞-trans (+∞-mono (≤∞-trans (KL-U step) (ι-mono (proj₂ (loss N)))) hκ)
        (≤∞-refl ≃∞-refl))
    where
    mdl = model {Φ} {D} μ ν s fin φ fφ proper w a b fw fa fb ε small sep

    rr : SgT (_×Q_ S Φ D)
    rr = proj₁ mdl
    frr : FinT rr
    frr = proj₁ (proj₂ mdl)
    norm : Normalised {Φ} {D} μ ν (p {Φ} {D} μ ν s fin) rr frr
    norm = proj₁ (proj₂ (proj₂ mdl))
    c : SgT Φ
    c = proj₁ (proj₂ (proj₂ (proj₂ mdl)))
    fc : FinT c
    fc = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ mdl))))
    bv = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ mdl)))))
    wv = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ mdl))))))
    fwv = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ mdl)))))))
    linear = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ mdl))))))))
    loss = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ mdl))))))))

    step : StepThree {Φ} {D} μ ν (p {Φ} {D} μ ν s fin) rr frr N
    step = proj₁ (loss N)

    open Joint π ρ ν s fin rr frr norm N using (U; U-mass; J-mass; density; KL-U) renaming (j to jU)
    open At π ρ ν s fin processing rr frr norm N using (ṽ)
    open Pool π ρ ν s fin rr frr norm N φ fφ T zᵗ fz coords c fc bv wv fwv linear using (σ; U-head)

    u′ : Hom S Zq WQ
    u′ = mulH {Zq} r₀ (_∘H_ S recH σ)

    ∫U : ∀ g → ∫ᴹ {Y} U g ≈ ∫ᴹ {Y} M (mulH {Y} (_∘H_ S σ wp) g)
    ∫U g = trans (U-head g) (∫hl σ g)

    ∫truth : ∀ g → ∫ᴹ {Y} (truth π ρ ν s fin N) g ≈ ∫ᴹ {Y} U (mulH {Y} ṽ g)
    ∫truth g = trans (sym (density g)) (∫-dens {Y} U ṽ g)

    truth-mass : Mass₁ {Y} (truth π ρ ν s fin N)
    truth-mass = trans (∫ᴹ-map {_×Q_ S Φ XD} {Y} (forget π ρ ν s fin N)
        (JN {Φ} {D} μ ν (p {Φ} {D} μ ν s fin) s fin N) (constW {Y} 1#))
      (trans (∫ᴹ-cong {_×Q_ S Φ XD} (JN {Φ} {D} μ ν (p {Φ} {D} μ ν s fin) s fin N)
                {_∘H_ S (constW {Y} 1#) (forget π ρ ν s fin N)} {constW {_×Q_ S Φ XD} 1#} (λ _ → refl))
        J-mass)

    u′-density : IsDensity {Y} (hl r₀) U (_∘H_ S u′ wp)
    u′-density = pool-density {Y} {Zq} wp M (truth π ρ ν s fin N) (hl r₀) U σ r₀ ṽ ∫U (∫hl r₀) ∫truth U-mass post
