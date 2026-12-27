{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Heads that are about θ alone, pooled in any commutative monoid:
-- statements, as types.  The proofs are in Stats.NuisanceHead.
--
-- Data x : D have independent likelihoods L x (θ , ψ), with a nuisance ψ,
-- and are embedded by t : D → M.  What a head can learn about θ is a
-- relation between data sets, "they give the same answer":
--
--   MarginalHead μs  the same posterior of θ, with ψ integrated out, under
--                    every joint prior of the family μs
--   ProfileHead      the same profile likelihood ratios of θ, with ψ
--                    maximised out
--
-- Neither is congruent or cancellative.  s : D → N is a statistic that is
-- minimal for the head (MinimalAt of UAT.Exchange.Minimal).
--
--   MarginalOneSize, MarginalSmallSizes, MarginalFromStatistic,
--   ProfileOneSize, ProfileSmallSizes, ProfileFromStatistic
--                    the statements of UAT.Exchange.Minimal for the heads
--
-- Everything, from a head for θ alone.  If L is positive and s is
-- sufficient for all parameters at every size:
--   EverySense       if pools of t determine pools of s at every size, t is
--                    sufficient in every sense: proportional likelihoods,
--                    equal posteriors and marginal posteriors under every
--                    prior, equal profile likelihood ratios, and Fisher and
--                    Neyman's factorisation (SufficientEverySense, qbs)
--   OneSizeEverySense   so it is if the head is minimal and t sufficient
--                    for it at one size, N is cancellative, and pools of t
--                    are stably linked
--   MarginalEverySense, ProfileEverySense   for the two heads
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.NuisanceHeadStatements (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.Definitions using (LeftCancellative)
open import Data.List.Base using (List)
open import Data.Nat.Base using (_≤_)
open import Level using (Level; _⊔_) renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Core using (Rel)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

import UAT.Exchange.Base as Base
open import UAT.Exchange.Minimal
  using (PoolsDetermine; MinimalAt; OneSizeMinimal; SmallSizesMinimal; FromStatistic)

open SFinite (lemOf lem₁) using (module C; XW)
open HeadsStatements lem₁ using (lik; SufficientEverySense)
open NuisanceStatements lem₁ using (Pt; Lik; SameMarginal; SameProfile)

open import Stats.JoinStatements lem₁ using (PositiveLik; SameLik; SamePool)

module _ {Θ Ψ : QBS S} {δ : Level} {D : Set δ} (L : D → Lik {Θ} {Ψ}) where

  private
    ΘΨ = _×Q_ S Θ Ψ

  ----------------------------------------------------------------------
  -- The heads

  MarginalHead : ∀ {i} {I : Set i} → (I → C.Pre (XW ΘΨ)) → Rel (List D) (i ⊔ lsuc 0ℓ)
  MarginalHead μs xs ys = ∀ i → SameMarginal {Θ} {Ψ} (μs i) (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys)

  ProfileHead : Rel (List D) (lsuc 0ℓ)
  ProfileHead xs ys = SameProfile {Θ} {Ψ} (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys)

  module _ {c ℓ c′ ℓ′ : Level} (M : CommutativeMonoid c ℓ) (t : D → CommutativeMonoid.Carrier M)
           (N : CommutativeMonoid c′ ℓ′) (s : D → CommutativeMonoid.Carrier N) where
    private
      module N = CommutativeMonoid N
    open Base M using (StablyLinkedAt; SufficientAt)

    --------------------------------------------------------------------
    -- The statements of UAT.Exchange.Minimal for the two heads

    module _ {i} {I : Set i} (μs : I → C.Pre (XW ΘΨ)) where

      MarginalOneSize : Set _
      MarginalOneSize = OneSizeMinimal M t N s (MarginalHead μs)

      MarginalSmallSizes : Set _
      MarginalSmallSizes = SmallSizesMinimal M t N s (MarginalHead μs)

      MarginalFromStatistic : Set _
      MarginalFromStatistic = FromStatistic M t N s (MarginalHead μs)

    ProfileOneSize : Set _
    ProfileOneSize = OneSizeMinimal M t N s ProfileHead

    ProfileSmallSizes : Set _
    ProfileSmallSizes = SmallSizesMinimal M t N s ProfileHead

    ProfileFromStatistic : Set _
    ProfileFromStatistic = FromStatistic M t N s ProfileHead

    --------------------------------------------------------------------
    -- Everything, from a head for θ alone

    EverySense : Set _
    EverySense = Pt ΘΨ → PositiveLik {Θ} {Ψ} L → (∀ n → Base.SufficientAt N s (SameLik {Θ} {Ψ} L) n) →
      (∀ n → PoolsDetermine M t N s n) → SufficientEverySense {Θ} {Ψ} L (SamePool {Θ} {Ψ} L M t) 0

    OneSizeEverySense : ∀ {r} → Rel (List D) r → Set _
    OneSizeEverySense _~_ = Pt ΘΨ → PositiveLik {Θ} {Ψ} L → (∀ n → Base.SufficientAt N s (SameLik {Θ} {Ψ} L) n) →
      LeftCancellative N._≈_ N._∙_ → ∀ {d K} → d ≤ K → MinimalAt M t N s _~_ K → SufficientAt t _~_ K →
      (∀ n → StablyLinkedAt t d n) → SufficientEverySense {Θ} {Ψ} L (SamePool {Θ} {Ψ} L M t) 0

    MarginalEverySense : ∀ {i} {I : Set i} → (I → C.Pre (XW ΘΨ)) → Set _
    MarginalEverySense μs = OneSizeEverySense (MarginalHead μs)

    ProfileEverySense : Set _
    ProfileEverySense = OneSizeEverySense ProfileHead
