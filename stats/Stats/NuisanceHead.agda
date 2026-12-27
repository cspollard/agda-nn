{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Heads that are about θ alone.  Each proof has the type of the same name
-- in Stats.NuisanceHeadStatements:
--
--   marginal-one-size, marginal-small-sizes, marginal-from-statistic,
--   profile-one-size, profile-small-sizes, profile-from-statistic
--                    a minimal statistic of the head is determined by the
--                    pool of the embedder
--   every-sense      if that statistic is sufficient for (θ , ψ), so is the
--                    embedder, in every sense
--   one-size-every-sense, marginal-every-sense, profile-every-sense
--                    so a head for θ alone, exact at one size, gives
--                    sufficiency in every sense at every size
--
-- Route: UAT.Exchange.Minimal, which asks nothing of the relation the head
-- learns.  Then equal pools of t give equal pools of s, those give equal
-- likelihood ratios, and qbs's ratio-sufficient does the rest.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.NuisanceHead (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.List.Base using (List; length)
open import Data.Product.Base using (_,_)
open import Level using (Level)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Inference.Heads using (module Heads)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

open import UAT.Exchange.Minimal using (one-size-minimal; small-sizes-minimal; from-statistic)

open SFinite (lemOf lem₁) using (module C; XW)
open Heads lem₁ using (ratio-sufficient)
open NuisanceStatements lem₁ using (Lik)

open import Stats.JoinStatements lem₁ using (SamePool)
open import Stats.NuisanceHeadStatements lem₁

module _ {Θ Ψ : QBS S} {δ : Level} {D : Set δ} (L : D → Lik {Θ} {Ψ})
         {c ℓ c′ ℓ′ : Level} (M : CommutativeMonoid c ℓ) (t : D → CommutativeMonoid.Carrier M)
         (N : CommutativeMonoid c′ ℓ′) (s : D → CommutativeMonoid.Carrier N) where

  private
    ΘΨ = _×Q_ S Θ Ψ

  module _ {i} {I : Set i} (μs : I → C.Pre (XW ΘΨ)) where

    private
      _~_ = MarginalHead {Θ} {Ψ} L μs

    marginal-one-size : MarginalOneSize {Θ} {Ψ} L M t N s μs
    marginal-one-size = one-size-minimal M t N s _~_

    marginal-small-sizes : MarginalSmallSizes {Θ} {Ψ} L M t N s μs
    marginal-small-sizes = small-sizes-minimal M t N s _~_

    marginal-from-statistic : MarginalFromStatistic {Θ} {Ψ} L M t N s μs
    marginal-from-statistic = from-statistic M t N s _~_

  profile-one-size : ProfileOneSize {Θ} {Ψ} L M t N s
  profile-one-size = one-size-minimal M t N s (ProfileHead {Θ} {Ψ} L)

  profile-small-sizes : ProfileSmallSizes {Θ} {Ψ} L M t N s
  profile-small-sizes = small-sizes-minimal M t N s (ProfileHead {Θ} {Ψ} L)

  profile-from-statistic : ProfileFromStatistic {Θ} {Ψ} L M t N s
  profile-from-statistic = from-statistic M t N s (ProfileHead {Θ} {Ψ} L)

  every-sense : EverySense {Θ} {Ψ} L M t N s
  every-sense p₀ pos sufficient determine =
    ratio-sufficient {Θ} {Ψ} L (SamePool {Θ} {Ψ} L M t) 0 p₀ pos
      (λ xs ys (len , e) → sufficient (length xs) xs ys ≡.refl (≡.sym len)
        (determine (length xs) xs ys ≡.refl (≡.sym len) e))

  one-size-every-sense : ∀ {r} (_~_ : Rel (List D) r) → OneSizeEverySense {Θ} {Ψ} L M t N s _~_
  one-size-every-sense _~_ p₀ pos sufficient cancel d≤K minimal suff linked =
    every-sense p₀ pos sufficient (λ n → one-size-minimal M t N s _~_ cancel d≤K minimal suff n (linked n))

  marginal-every-sense : ∀ {i} {I : Set i} (μs : I → C.Pre (XW ΘΨ)) → MarginalEverySense {Θ} {Ψ} L M t N s μs
  marginal-every-sense μs = one-size-every-sense (MarginalHead {Θ} {Ψ} L μs)

  profile-every-sense : ProfileEverySense {Θ} {Ψ} L M t N s
  profile-every-sense = one-size-every-sense (ProfileHead {Θ} {Ψ} L)
