{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The loss of an embedder for a real likelihood with a hidden nuisance ψ,
-- on average over data (UAT.md, "B29c with a hidden nuisance"): marginalise
-- of Stats.Pairs.NearLinearHiddenMean, applied to every case of
-- Stats.Pairs.NearLinear and Stats.Pairs.AnyEmbedder.
--
--   marginal-mean     LossAtMost κ for (θ , ψ) gives the mean divergence at
--                     most N κ for the marginal posterior of θ
--   hidden-uniform    the log-likelihood is within ε ≤ ½, at every (θ , ψ), of
--                     a function linear in the outputs: N ε²
--   hidden-embedder   the same with the mean square error E e²
--   hidden-histogram, hidden-grid
--                     k cells, and a grid for a Lipschitz log-likelihood
--   hidden-trained    some head is within η, on every pair, of the
--                     log-likelihood ratios in (θ , ψ).  A hypothesis on the
--                     embedder: PAIRS shows ψ to no head, and that training on
--                     θ alone gives such an embedder is not proved
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AnyEmbedderHidden (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (suc; _^_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.GridStatements using (module GridStatements)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using () renaming (_·_ to _∙_)
open SFinite (lemOf lem₁) using (XW; TQ; module C)
open SignedTest lem₁ using (SgT; FinT; FinTs; _*T_)
open SignedExpect lem₁ using (Int; Ex)
open ExpWeight lem₁ using (atSg)
open SignedOrderTotal lem₁ using (_≤S_)
open CondIID lem₁ using (jointM)
open EmbeddingSizeStatements lem₁ using (Separated)
open GridStatements lem₁ using (Indicators; FlatD; LipschitzD; InCube; Mesh; coords)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AnyEmbedder lem₁ using (histogram-mean; grid-mean; trained-mean)
open import Stats.Pairs.AverageStatements lem₁ using (J1)
open import Stats.Pairs.NearLinear lem₁ using (embedder-loss; uniform-loss)
open import Stats.Pairs.NearLinearHiddenMean lem₁ using (marginalise)
open import Stats.Pairs.NearLinearHiddenStatements lem₁ using (Marginalise; MarginalLossAtMost)
open import Stats.Pairs.NearLinearStatements lem₁ using (values; p; datum; datum-fin; Proper)
open import Stats.Pairs.Processing lem₁ using (processing)
open import Stats.Pairs.WithTrained lem₁ using (WithTrained)

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    Φ : QBS S
    Φ = _×Q_ S Θ Ψ

    prior : C.Pre (XW Φ)
    prior = jointM {Θ} {Ψ} π ρ

    law : C.Pre (XW (_×Q_ S Φ D))
    law = J1 {Φ} {D} prior ν (p {Φ} {D} prior ν s fin) s fin

    -- the log-likelihood of each datum, as a function of (θ , ψ)
    sᵈ : Pt D → SgT Φ
    sᵈ = datum {Φ} {D} prior ν s fin

    finᵈ : ∀ x → FinT (sᵈ x)
    finᵈ = datum-fin {Φ} {D} prior ν s fin

    -- the prior has mass 1, and the likelihood is a density at every (θ , ψ)
    Good : Set₁
    Good = Proper {Φ} {D} prior ν s fin

    Loss : ∀ {k} (φ : Fin k → SgT D) → FinTs φ → Sg → Set₁
    Loss = MarginalLossAtMost {Θ} {Ψ} {D} π ρ ν s fin

  marginal-mean : ∀ {k} (φ : Fin k → SgT D) (fφ : FinTs φ) → Marginalise {Θ} {Ψ} {D} π ρ ν s fin φ fφ
  marginal-mean = marginalise {Θ} {Ψ} {D} π ρ ν s fin processing

  hidden-embedder : ∀ {k} (φ : Fin k → SgT D) (fφ : FinTs φ) → Good →
    ∀ (w : Fin k → SgT Φ) (a : SgT Φ) (b : SgT D) (fw : FinTs w) (fa : FinT a) (fb : FinT b)
      (e : SgT (_×Q_ S Φ D)) (fe : FinT e) →
    (∀ θ x → atSg s fin (θ , x) ≃
      (((atSg a fa θ +S atSg b fb x) +S (values {Φ} w fw θ ∙ values {D} φ fφ x)) +S atSg e fe (θ , x))) →
    ∀ ε → (ε +S ε) ≤S 1S → (∀ z → (atSg e fe z ≤S ε) × (0S ≤S (atSg e fe z +S ε))) →
    ∀ (i : Int {_×Q_ S Φ D} law (e *T e)) → Loss φ fφ (Ex {_×Q_ S Φ D} law (e *T e) i)
  hidden-embedder φ fφ good w a b fw fa fb e fe split ε small bound i =
    marginal-mean φ fφ _ (embedder-loss {Φ} {D} prior ν s fin φ fφ good w a b fw fa fb e fe split ε small bound i)

  hidden-uniform : ∀ {k} (φ : Fin k → SgT D) (fφ : FinTs φ) → Good →
    ∀ (w : Fin k → SgT Φ) (a : SgT Φ) (b : SgT D) (fw : FinTs w) (fa : FinT a) (fb : FinT b) → ∀ ε → (ε +S ε) ≤S 1S →
    Separated {Θ = Φ} sᵈ finᵈ w a fw fa (values {D} φ fφ) (λ x → atSg b fb x) ε → Loss φ fφ (ε *S ε)
  hidden-uniform φ fφ good w a b fw fa fb ε small sep =
    marginal-mean φ fφ _ (uniform-loss {Φ} {D} prior ν s fin φ fφ good w a b fw fa fb ε small sep)

  hidden-histogram : Good → Pt D → ∀ {k} (cell : Pt D → Fin k) (φ : Fin k → SgT D) (fφ : FinTs φ) →
    Indicators {D} cell φ fφ → ∀ ε → (ε +S ε) ≤S 1S → FlatD {Θ = Φ} sᵈ finᵈ cell ε → Loss φ fφ (ε *S ε)
  hidden-histogram good x₀ cell φ fφ ind ε small flat =
    marginal-mean φ fφ _ (histogram-mean {Φ} {D} prior ν s fin good x₀ cell φ fφ ind ε small flat)

  hidden-grid : Good → Pt D → ∀ {d} (c : Fin d → SgT D) (fc : FinTs c) → InCube (coords {D} c fc) →
    ∀ L → LipschitzD {Θ = Φ} sᵈ finᵈ (coords {D} c fc) L → ∀ m h → Mesh m h → ((L *S h) +S (L *S h)) ≤S 1S →
    Σ[ cell ∈ (Pt D → Fin (suc m ^ d)) ] Σ[ φ ∈ (Fin (suc m ^ d) → SgT D) ] Σ[ fφ ∈ FinTs φ ]
      (Indicators {D} cell φ fφ × Loss φ fφ ((L *S h) *S (L *S h)))
  hidden-grid good x₀ c fc cube L lip m h mesh small =
    let cell , φ , fφ , ind , loss = grid-mean {Φ} {D} prior ν s fin good x₀ c fc cube L lip m h mesh small
    in cell , φ , fφ , ind , marginal-mean φ fφ _ loss

  hidden-trained : Good → ∀ d′ (φ : Fin (suc d′) → SgT D) (fφ : FinTs φ) →
    WithTrained {Θ = Φ} sᵈ finᵈ d′ (values {D} φ fφ) (λ C → (C +S C) ≤S 1S → Loss φ fφ (C *S C))
  hidden-trained good d′ φ fφ θ₀ l u box η head joined J short small =
    marginal-mean φ fφ _ (trained-mean {Φ} {D} prior ν s fin good d′ φ fφ θ₀ l u box η head joined J short small)
