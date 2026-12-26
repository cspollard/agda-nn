{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- All the hypotheses of gauss-marginal (Stats.Pairs.GaussNuisance) met at
-- once, the embedder included: data x in [ −2 , 2 ], the embedder (x , x²)
-- of Stats.Pairs.Parabola, m = 2 and sets of 4.
--
--   parabola-marginal   it is sufficient for the mean, at every size
--   parabola-gauss      so gauss-marginal applies to it
--   parabola-example    with the means, variances and prior of
--                       Stats.Pairs.GaussExample
--
-- The conclusion is no news for this embedder, whose sums are Σx and Σx²;
-- the point is that the hypotheses do not exclude each other.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussParabola (lem₁ : LEM₁) where

open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base using (s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; proj₁)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg)
open SignedTest lem₁ using (SgT; FinT)

open import Stats.Pairs.Example lem₁ using (sums-sufficient)
open import Stats.Pairs.GaussExample lem₁ using (gauss-example)
open import Stats.Pairs.GaussNuisance lem₁ using (gauss-marginal)
open import Stats.Pairs.GaussNuisanceStatements lem₁
open import Stats.Pairs.Marginal lem₁ using (joint-marginals)
open import Stats.Pairs.MarginalStatements lem₁ using (times; SumsDetermine; MarginalSufficientAt)
open import Stats.Pairs.Parabola lem₁ using (Interval; parabola; parabola-box; parabola-connected)

value : Interval → Sg
value d = proj₁ d zero

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) where

  private
    module G = Family {Θ} {Ψ} loc rate base

    fη = G.finη finloc finrate finbase
    fA = G.finA finloc finrate finbase

  parabola-marginal : ∀ ρ N →
    MarginalSufficientAt {Θ} {Ψ} G.η G.A-stat fη fA (λ d → powers (value d)) (times {Θ} {Ψ} ρ) parabola N
  parabola-marginal ρ = joint-marginals {Θ} {Ψ} G.η G.A-stat fη fA (λ d → powers (value d)) parabola
    (λ N xs ys equal → sums-sufficient {_×Q_ S Θ Ψ} G.η G.A-stat fη fA
      (λ i → powers (value (xs i))) (λ i → powers (value (ys i)))
      (λ { zero → equal zero ; (suc zero) → equal (suc zero) }))
    (times {Θ} {Ψ} ρ)

  parabola-gauss : Unbounded {Θ} loc finloc → Nonnegative {Ψ} rate finrate →
    ∀ ρ → Spread {Ψ} rate finrate ρ → Moment {Ψ} base ρ 4 → SumsDetermine parabola (λ d → powers (value d))
  parabola-gauss unbounded nonneg ρ spread moment =
    gauss-marginal {Θ} {Ψ} loc rate base finloc finrate finbase value 2 parabola unbounded nonneg ρ spread
      (s≤s z≤n) parabola-box parabola-connected {4} ℕP.≤-refl moment (parabola-marginal ρ 4)

parabola-example : SumsDetermine parabola (λ d → powers (value d))
parabola-example =
  let (Θ , loc , finloc , unbounded) , (Ψ , rate , finrate , base , finbase , ρ , nonneg , spread , moment , _) = gauss-example
  in parabola-gauss {Θ} {Ψ} loc rate base finloc finrate finbase unbounded nonneg ρ spread (moment 4)
