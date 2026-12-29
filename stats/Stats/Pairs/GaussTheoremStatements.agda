{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Theorem 1 for a Gaussian mean θ whose precision τ is a hidden nuisance,
-- in dimension 1 (UAT.md, B24f): statements, as types.
--
-- The density is e^{−τ(x − θ)² − b}, as in
-- Stats.Pairs.GaussNuisanceStatements; the law ρ of ψ is the same for all
-- θ.  The statistic and the paper's s are (x , x²).
--
--   ExpMoment           ∫ e^{cτ − M b} dρ < ∞ for some c > 0
--   GaussCorner         with τ ≥ 0 this gives the corner condition of
--                       Stats.Pairs.UnboundedStatements
--   GaussExpMoment      and ∫ e^{−M b} dρ < ∞
--   GaussSpreadMass     Spread gives positive mass of ρ
--   GaussMarginalMin    (x , x²) is minimal at size M, for the likelihood
--   GaussMarginalSuff   and sufficient at every size
--   ValueContinuity     x² is continuous when x is
--   TheoremOneGauss     theorem-1 with every hypothesis on the model
--                       discharged
--   GaussUnbounded      the hypotheses on ρ are met with τ unbounded:
--                       τ = 1 + E with E exponential, e^{−2b} = τ
--
-- The proofs are in Stats.Pairs.GaussTheoremMoments,
-- GaussTheoremMarginal, GaussTheorem and GaussTheoremExample.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussTheoremStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _≤_; _+_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _+S_; -S_; 0S; Bnd)
open OmegaSemiring A using (_≈_; 0#; 1#) renaming (_≤_ to _≤ᶜ_)
open SgLinAlg (Bounded.signedRing A) using (Vec)
open ExpWeight lem₁ using (atSg; expWT)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (TQ; ∫ᴹ)
open SFiniteNorm (lemOf lem₁) using (massP)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SignedLog lem₁ using (PosQ)
open SignedOrderTotal lem₁ using (_<S_; _≤S_)
open SignedTest lem₁ using (SgT; FinT; FinTs; scaleT; -T_; _+T_; at⁺; at⁻)
open BoolOn S using (constQ)
open NuisanceStatements lem₁ using (Pt; pow)
open Hom

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import Stats.Pairs.Affine lem₁ using (_≤1/_; ChainConnected)
import Stats.Pairs.AlmostStatements lem₁ as Almost
open import Stats.Pairs.GaussNuisanceStatements lem₁
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.TheoremOneStatements lem₁
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox)
open import Stats.Pairs.UnboundedStatements lem₁

-- the constant kernel
kernel : ∀ {Θ Ψ : QBS S} → Prior Ψ → Hom S Θ (TQ Ψ)
kernel {Θ} {Ψ} ρ = constQ {Θ} {TQ Ψ} ρ

module _ {Ψ : QBS S} where

  -- e^{cτ} e^{−M b}
  expIntegrand : (rate base : SgT Ψ) → Sg → ℕ → Hom S Ψ WQ
  expIntegrand rate base c M = mulH {Ψ} (expWT (scaleT c rate)) (pow {Ψ} M (expWT (-T base)))

  ExpMoment : (rate base : SgT Ψ) → Prior Ψ → ℕ → Set₁
  ExpMoment rate base ρ M = Σ[ c ∈ Sg ] (0S <S c × Bnd (∫ᴹ {Ψ} ρ (expIntegrand rate base c M)))

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) (ρ : Prior Ψ) where

  private
    module G = Family {Θ} {Ψ} loc rate base

    fη = G.finη finloc finrate finbase
    fA = G.finA finloc finrate finbase

    κ : Hom S Θ (TQ Ψ)
    κ = kernel {Θ} {Ψ} ρ

  GaussExpMoment : ℕ → Set₁
  GaussExpMoment M = Nonnegative {Ψ} rate finrate → ExpMoment {Ψ} rate base ρ M → Moment {Ψ} base ρ M

  GaussSpreadMass : Set₁
  GaussSpreadMass = Spread {Ψ} rate finrate ρ → PositiveMass {Θ} {Ψ} G.η G.A-stat fη fA κ

  module _ {e} {D : Set e} (value : D → Sg) (M : ℕ) where

    private
      stat : D → Vec 2
      stat x = powers (value x)

      lik₁ = L-lik {Θ} {Ψ} G.η G.A-stat fη fA κ stat

    GaussCorner : Set (lsuc 0ℓ ⊔ˡ e)
    GaussCorner = Nonnegative {Ψ} rate finrate → ExpMoment {Ψ} rate base ρ M →
      CornerCondition {Θ} {Ψ} G.η G.A-stat fη fA κ stat M

    GaussMarginalMin : Set (lsuc 0ℓ ⊔ˡ e)
    GaussMarginalMin = Unbounded {Θ} loc finloc → Nonnegative {Ψ} rate finrate → Spread {Ψ} rate finrate ρ →
      Moment {Ψ} base ρ M → MarginalMinimal {Θ} {Ψ} lik₁ κ stat M

    GaussMarginalSuff : Set (lsuc 0ℓ ⊔ˡ e)
    GaussMarginalSuff = ∀ N → MarginalSufficient {Θ} {Ψ} lik₁ κ stat N

    module _ {r} (Near : ℕ → D → D → Set r) where

      ValueContinuous : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
      ValueContinuous = ∀ x n → Σ[ δ ∈ ℕ ] (∀ y → Near δ x y → (value y +S -S value x) ≤1/ n)

      ValueContinuity : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
      ValueContinuity = ValueContinuous → StatisticContinuous {Θ} {Ψ} G.η G.A-stat fη fA κ stat M Near

      module _ {n : ℕ} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z))
        (𝒳 : QBS S) (sets : Pt 𝒳 → Fin M → D) (m : ℕ) where

        TheoremOneGauss : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
        TheoremOneGauss =
          1 ≤ m → (box : TupleBox m tω) → BoundedOnBox m tω stat box → ChainConnected tω → m + m ≤ M →
          Unbounded {Θ} loc finloc → Nonnegative {Ψ} rate finrate → Spread {Ψ} rate finrate ρ →
          ExpMoment {Ψ} rate base ρ M → ValueContinuous →
          ∀ P loss → Law {Θ} {Ψ} lik₁ κ M tω q finq Near 𝒳 sets P loss → ∀ π →
          Decreasing {Θ} {Ψ} lik₁ κ M tω q finq Near → EmbedderContinuous {Θ} {Ψ} lik₁ κ M tω q finq Near →
          Almost.HeadContinuous q finq →
          LossIsKL {Θ} {Ψ} lik₁ κ M tω q finq Near 𝒳 sets stat m loss π →
          SeesOff {Θ} {Ψ} lik₁ κ M tω q finq Near 𝒳 sets stat m loss π →
          Everything {Θ} {Ψ} lik₁ κ M tω q finq Near 𝒳 sets stat m

-- The hypotheses on ρ can be met with τ unbounded: a nuisance, τ ≥ 0 and
-- b with e^{−2b} = τ, and a probability ρ of the nuisance, with Spread, all
-- exponential moments, and for every K a set of positive mass where τ ≥ K.
GaussUnbounded : Set₂
GaussUnbounded =
  Σ[ Ψ ∈ QBS S ] Σ[ rate ∈ SgT Ψ ] Σ[ finrate ∈ FinT {Ψ} rate ] Σ[ base ∈ SgT Ψ ] Σ[ finbase ∈ FinT {Ψ} base ]
  Σ[ ρ ∈ Prior Ψ ]
    massP {Ψ} ρ ≈ 1# × Nonnegative {Ψ} rate finrate × Spread {Ψ} rate finrate ρ ×
    (∀ M → ExpMoment {Ψ} rate base ρ M) ×
    (∀ ψ → (at⁺ {Ψ} rate ψ ≈ map (expWT {Ψ} (-T (base +T base))) ⟨$⟩ ψ) × (at⁻ {Ψ} rate ψ ≈ 0#)) ×
    (∀ K → Σ[ V ∈ Hom S Ψ WQ ] (∀ ψ → map V ⟨$⟩ ψ ≤ᶜ 1#) ×
      (∀ ψ → PosQ (map V ⟨$⟩ ψ) → fromℕ K ≤S atSg rate finrate ψ) × PosQ (∫ᴹ {Ψ} ρ V))
