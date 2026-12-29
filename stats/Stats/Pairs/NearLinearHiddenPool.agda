{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- MarginalPoolOnly of Stats.Pairs.NearLinearHiddenStatements: the marginal
-- posterior of θ under a pooled surrogate depends on the data only through
-- N and the pool.  It is pool-only of Stats.Pairs.NearLinearPool at the
-- parameter (θ , ψ), with the prior π ⋉ ρ, pushed forward to θ.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearLinearHiddenPool (lem₁ : LEM₁) where

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (sym; trans)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ-map; module C)
open SignedTest lem₁ using (SgT; FinT; FinTs)

open import Stats.Pairs.NearLinearPool lem₁ using (pool-only)
open import Stats.Pairs.NearLinearHiddenStatements lem₁ using (prior; MarginalPoolOnly)

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    Φ′ : QBS S
    Φ′ = _×Q_ S Θ Ψ

  marginal-pool-only : ∀ {k} φ fφ → MarginalPoolOnly π ρ ν s fin {k} φ fφ
  marginal-pool-only φ fφ r fr model N xs ys same n n′ hn hn′ h =
    trans (∫ᴹ-map {Φ′} {Θ} (fstQ S) _ h)
      (trans (pool-only {Φ′} {D} (prior π ρ ν s fin) ν s fin φ fφ r fr model N xs ys same n n′ hn hn′
               (_∘H_ S h (fstQ S)))
        (sym (∫ᴹ-map {Φ′} {Θ} (fstQ S) _ h)))
