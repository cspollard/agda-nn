{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Theorem 1 for a Gaussian mean with its precision as hidden nuisance.
-- The proof has the type of the same name in
-- Stats.Pairs.GaussTheoremStatements:
--
--   theorem-1-gauss   theorem-1-unbounded, with every hypothesis on the
--                     model discharged: what is left of it is that the
--                     mean is unbounded, τ ≥ 0, Spread, ExpMoment and a
--                     continuous value
--
-- Route: Stats.Pairs.GaussTheoremMoments gives the corner condition, the
-- positive mass and the moment, Stats.Pairs.GaussTheoremMarginal
-- minimality, sufficiency and the continuity of the statistic.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussTheorem (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT)
open NuisanceStatements lem₁ using (Pt)

open import Stats.Pairs.GaussNuisanceStatements lem₁ using (module Family; powers)
open import Stats.Pairs.GaussTheoremMarginal lem₁ using (gauss-marginal-min; gauss-marginal-suff; value-continuity)
open import Stats.Pairs.GaussTheoremMoments lem₁ using (gauss-corner; exp-moment; spread-mass)
open import Stats.Pairs.GaussTheoremStatements lem₁
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.UnboundedTheorem lem₁ using (theorem-1-unbounded)

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) (ρ : Prior Ψ)
  {e} {D : Set e} (value : D → Sg) (M : ℕ) {r} (Near : ℕ → D → D → Set r)
  {n : ℕ} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z))
  (𝒳 : QBS S) (sets : Pt 𝒳 → Fin M → D) (m : ℕ) where

  private
    module G = Family {Θ} {Ψ} loc rate base

    fη = G.finη finloc finrate finbase
    fA = G.finA finloc finrate finbase

    stat : D → Vec 2
    stat x = powers (value x)

  abstract
    theorem-1-gauss : TheoremOneGauss {Θ} {Ψ} loc rate base finloc finrate finbase ρ value M Near tω q finq 𝒳 sets m
    theorem-1-gauss 1≤m box bounded chain m≤M unbounded nonneg spread moment continuous
                    P loss law π decreasing embedder head isKL sees =
      theorem-1-unbounded {Θ} {Ψ} G.η G.A-stat fη fA (kernel {Θ} {Ψ} ρ) stat M Near tω q finq 𝒳 sets stat m
        ( 1≤m , (box , bounded) , chain , m≤M
        , gauss-marginal-min loc rate base finloc finrate finbase ρ value M unbounded nonneg spread
            (exp-moment {Θ} {Ψ} loc rate base finloc finrate finbase ρ M nonneg moment)
        , gauss-marginal-suff loc rate base finloc finrate finbase ρ value M )
        P loss law π decreasing embedder head
        (spread-mass loc rate base finloc finrate finbase ρ spread)
        (value-continuity loc rate base finloc finrate finbase ρ value M Near continuous)
        (gauss-corner loc rate base finloc finrate finbase ρ value M nonneg moment)
        isKL sees
