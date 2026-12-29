{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A head that is trained at N, for a real likelihood with a hidden nuisance ψ
-- (UAT.md, "A head trained at N"): head-at-n of Stats.Pairs.HeadAtNMean and
-- new-head of Stats.Pairs.NewHead together, for every case.
--
--   HeadLoss ε     a head that is within κ of the posterior given the pool, in
--                  mean KL, is within N ε² + κ of the true posterior of θ
--   head-loss      this for an embedder that is Near within ε ≤ ½
--   head-histogram, head-grid, head-trained
--                  histograms, grids, and embedders within η on pairs (as a
--                  hypothesis: PAIRS shows ψ to no head)
--
-- That the posterior given the pool exists is assumed.  Without a nuisance, take
-- one point for Ψ.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HeadAtN (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.GridStatements using (module GridStatements)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _+S_; _*S_; 1S; signedRing)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (XW; TQ; module C)
open KLDiv lem₁ using (KLInt; KL)
open SignedInf lem₁ using (_≤∞_; ι∞)
open SignedOrderTotal lem₁ using (_≤S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open CondIID lem₁ using (jointM)
open GridStatements lem₁ using (Indicators; FlatD; LipschitzD; InCube; Mesh; coords)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.HeadAtNMean lem₁ using (head-at-n)
open import Stats.Pairs.HeadAtNStatements lem₁
open import Stats.Pairs.NearCases lem₁ using (Near; histogram-near; grid-near; trained-near)
open import Stats.Pairs.NearLinearStatements lem₁ using (values; datum; datum-fin; Proper)
open import Stats.Pairs.NewHead lem₁ using (new-head)
open import Stats.Pairs.WithTrained lem₁ using (WithTrained)

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    Φ : QBS S
    Φ = _×Q_ S Θ Ψ

    prior : C.Pre (XW Φ)
    prior = jointM {Θ} {Ψ} π ρ

    sᵈ : Pt D → SgT Φ
    sᵈ = datum {Φ} {D} prior ν s fin

    finᵈ : ∀ x → FinT (sᵈ x)
    finᵈ = datum-fin {Φ} {D} prior ν s fin

    -- the prior has mass 1, and the likelihood is a density at every (θ , ψ)
    Good : Set₁
    Good = Proper {Φ} {D} prior ν s fin

  -- for every size N and every T from which the pool can be read off
  HeadLoss : ∀ {k} (φ : Fin k → SgT D) → FinTs φ → Sg → Set₂
  HeadLoss φ fφ ε = ∀ N {𝒵 : QBS S} (T : Hom S (Xs {Θ} {Ψ} {D} π ρ ν s fin N) 𝒵) →
    let ΘX = _×Q_ S Θ (Xs {Θ} {Ψ} {D} π ρ ν s fin N)
        law = headLaw {Θ} {Ψ} {D} π ρ ν s fin N φ fφ {𝒵} T
        withP = withPool {Θ} {Ψ} {D} π ρ ν s fin N φ fφ {𝒵} T in
    PoolCoords {Θ} {Ψ} {D} π ρ ν s fin N φ fφ {𝒵} T →
    ∀ r → IsPoolPosterior {Θ} {Ψ} {D} π ρ ν s fin N φ fφ {𝒵} T r → ∀ h → Mass₁ {ΘX} (law h) →
    ∀ (u : Hom S (_×Q_ S Θ 𝒵) WQ) → IsDensity {ΘX} (law r) (law h) (_∘H_ S u withP) →
    ∀ (i : KLInt {ΘX} (law h) (_∘H_ S u withP)) κ → KL {ΘX} (law h) (_∘H_ S u withP) i ≤∞ ι∞ κ →
    ∀ (t : Hom S ΘX WQ) → IsDensity {ΘX} (truth {Θ} {Ψ} {D} π ρ ν s fin N) (law h) t →
    ∀ (j : KLInt {ΘX} (law h) t) → KL {ΘX} (law h) t j ≤∞ ι∞ (scaleA N (ε *S ε) +S κ)

  head-loss : Good → ∀ {k} (φ : Fin k → SgT D) (fφ : FinTs φ) → ∀ ε → (ε +S ε) ≤S 1S →
    Near {Φ} {D} prior ν s fin φ fφ ε → HeadLoss φ fφ ε
  head-loss good φ fφ ε small (w , a , b , fw , fa , fb , sep) N {𝒵} T coord =
    head-at-n {Θ} {Ψ} {D} π ρ ν s fin N φ fφ {𝒵} T new-head good coord w a b fw fa fb ε small sep

  head-histogram : Good → Pt D → ∀ {k} (cell : Pt D → Fin k) (φ : Fin k → SgT D) (fφ : FinTs φ) →
    Indicators {D} cell φ fφ → ∀ ε → (ε +S ε) ≤S 1S → FlatD {Θ = Φ} sᵈ finᵈ cell ε → HeadLoss φ fφ ε
  head-histogram good x₀ cell φ fφ ind ε small flat =
    head-loss good φ fφ ε small (histogram-near {Φ} {D} prior ν s fin x₀ cell φ fφ ind ε flat)

  head-grid : Good → Pt D → ∀ {d} (c : Fin d → SgT D) (fc : FinTs c) → InCube (coords {D} c fc) →
    ∀ L → LipschitzD {Θ = Φ} sᵈ finᵈ (coords {D} c fc) L → ∀ m h → Mesh m h → ((L *S h) +S (L *S h)) ≤S 1S →
    Σ[ cell ∈ (Pt D → Fin (suc m ^ d)) ] Σ[ φ ∈ (Fin (suc m ^ d) → SgT D) ] Σ[ fφ ∈ FinTs φ ]
      (Indicators {D} cell φ fφ × HeadLoss φ fφ (L *S h))
  head-grid good x₀ c fc cube L lip m h mesh small =
    let cell , φ , fφ , ind , near = grid-near {Φ} {D} prior ν s fin x₀ c fc cube L lip m h mesh
    in cell , φ , fφ , ind , head-loss good φ fφ (L *S h) small near

  head-trained : Good → ∀ d′ (φ : Fin (suc d′) → SgT D) (fφ : FinTs φ) →
    WithTrained {Θ = Φ} sᵈ finᵈ d′ (values {D} φ fφ) (λ C → (C +S C) ≤S 1S → HeadLoss φ fφ C)
  head-trained good d′ φ fφ θ₀ l u box η head joined J short small =
    head-loss good φ fφ _ small (trained-near {Φ} {D} prior ν s fin d′ φ fφ θ₀ l u box η head joined J short)
