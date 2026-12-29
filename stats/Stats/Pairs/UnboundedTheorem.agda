{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Theorem 1 with a nuisance whose natural parameters may be unbounded.
-- The proof has the type of the same name in
-- Stats.Pairs.UnboundedStatements:
--
--   theorem-1-unbounded   theorem-1, with the corner condition, positive
--                         mass of ρ(θ) and a continuous statistic in
--                         place of the continuity of the log marginal
--                         likelihood
--
-- Route: Stats.Pairs.UnboundedMarginal.corner-marginal gives that
-- continuity.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.UnboundedTheorem (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (signedRing)
open SgLinAlg signedRing using (Vec)
open SFinite (lemOf lem₁) using (TQ)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open NuisanceStatements lem₁ using (Pt)

open import Stats.Pairs.TheoremOne lem₁ using (theorem-1)
open import Stats.Pairs.UnboundedMarginal lem₁ using (corner-marginal)
open import Stats.Pairs.UnboundedStatements lem₁

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  (ρ : Hom S Θ (TQ Ψ)) {e} {D : Set e} (t : D → Vec k) (M : ℕ) {r} (Near : ℕ → D → D → Set r)
  {n : ℕ} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z))
  (𝒳 : QBS S) (sets : Pt 𝒳 → Fin M → D) {j : ℕ} (s : D → Vec j) (m : ℕ) where

  abstract
    theorem-1-unbounded : TheoremOneUnbounded {Θ} {Ψ} η A-stat finη finA ρ t M Near tω q finq 𝒳 sets s m
    theorem-1-unbounded sizes P loss law π decreasing embedder head mass statistic corner isKL sees =
      theorem-1 (L-lik {Θ} {Ψ} η A-stat finη finA ρ t) ρ M tω q finq Near 𝒳 sets s m sizes P loss law π
        (decreasing , embedder ,
          corner-marginal η A-stat finη finA ρ t M Near mass decreasing statistic corner tω q finq , head)
        isKL sees
