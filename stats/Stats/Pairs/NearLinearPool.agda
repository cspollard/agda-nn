{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- PoolOnly of Stats.Pairs.NearLinearStatements: the posterior under a
-- pooled model depends on the data only through N and the pool.  The
-- linear form of PooledModel is that of pool-posterior of
-- Stats.Pairs.AverageData, with a = offset, b = base, w = weight and
-- T = values φ.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearLinearPool (lem₁ : LEM₁) where

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)

open SFinite (lemOf lem₁) using (XW; module C)
open SignedTest lem₁ using (SgT; FinT)

open import Stats.Pairs.AverageData lem₁ using (pool-posterior)
open import Stats.Pairs.NearLinearStatements lem₁ using (p; values; module PooledModel; PoolOnly)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S Θ D)) (fin : FinT s) where

  pool-only : ∀ {k} (φ : _) (fφ : _) → PoolOnly {Θ} {D} π ν s fin {k} φ fφ
  pool-only φ fφ r fr model =
    pool-posterior {Θ} {D} π ν (p {Θ} {D} π ν s fin) r fr
      (PooledModel.offset model) (PooledModel.base model) (PooledModel.weight model)
      (values {D} φ fφ) (PooledModel.linear model)
