{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Random training (UAT.md, B14): the statements for any bound that holds
-- run by run.
--
-- A point ω of Ω is everything random in one run of training: the initial
-- weights, the simulated data and the order of the batches.  R is its law.
-- loss ω is the mean divergence at size N of the head that the run ends
-- with, and excess ω the part of it that comes from training at size N.
-- Both must be measurable in ω; this is assumed (they are morphisms).
--
--   RunBound β Good   where Good ω holds, and excess ω ≤ x, also
--                     loss ω ≤ β + x
--   Rare W v          a weight W on the runs with ∫ W dR ≤ v.  The runs with
--                     W ω ≥ 1 have R-mass at most v
--   Off W X           at every ω, X ω or 1 ≤ W ω
--   HighProbability   if Good holds off W₀, ∫ W₀ ≤ v and ∫ excess ≤ K, then
--                     for every τ with r τ ≥ 1: loss ≤ β + τ off a weight of
--                     integral at most v + r K.  So the runs with a larger
--                     loss have mass at most v + K/τ
--   LargeRuns         that last clause: a measurable set of runs where
--                     loss ≤ β + τ fails has mass at most v + r K
--   Chebyshev         the same from a bound V on ∫ (excess − m)²:
--                     loss ≤ β + (m + τ) off a weight of integral ≤ v + r² V
--   Threshold         if Good ω follows from pre ω ≤ κ, r κ ≥ 1 and
--                     ∫ pre ≤ K, then Good holds off a weight ≤ r K
--   MeanBound         if Good holds almost surely, ∫ loss ≤ β + K
--   MeanCap           if loss ≤ β + excess + cap · W₀ at every run, with
--                     ∫ W₀ ≤ v: ∫ loss ≤ β + (K + cap · v)
--
-- NOT proved: any value of K, v or V for a training method.
--
-- The proofs are in Stats.Pairs.Random; Stats.Pairs.RandomFinal applies
-- them to the bounds without a nuisance (joined-final) and with one that
-- training does not see (hidden-final).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.RandomStatements (lem₁ : LEM₁) where

open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Data.Sum.Base using (_⊎_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#)
open Bounded A using (Sg; _*S_; 0S)
open SignedLog lem₁ using (PosQ)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_) renaming (_≤_ to _≤F_)

open import Stats.Pairs.LossBase lem₁ using (Val; nn)

module _ {Ω : QBS S} (R : C.Pre (XW Ω)) where

  Weight : Set₁
  Weight = Hom S Ω WQ

  Total : Set₁
  Total = ∫ᴹ {Ω} R (constW {Ω} 1#) ≈ 1#

  Off : ∀ {g} → Weight → (Pt Ω → Set g) → Set (lsuc 0ℓ ⊔ˡ g)
  Off W X = ∀ ω → X ω ⊎ (1# ≤ (map W ⟨$⟩ ω))

  Rare : Weight → Sg → Set₁
  Rare W v = ∫ᴹ {Ω} R W ≤ nn v

  AlmostSurely : ∀ {g} → (Pt Ω → Set g) → Set (lsuc 0ℓ ⊔ˡ g)
  AlmostSurely X = Σ[ W ∈ Weight ] ((∫ᴹ {Ω} R W ≈ 0#) × (∀ ω → (map W ⟨$⟩ ω) ≈ 0# → X ω))

  -- the runs in a measurable set (an indicator U) where X fails
  Failing : ∀ {g} → (Pt Ω → Set g) → Weight → Set (lsuc 0ℓ ⊔ˡ g)
  Failing X U = (∀ ω → (map U ⟨$⟩ ω) ≤ 1#) × (∀ ω → PosQ (map U ⟨$⟩ ω) → X ω → ⊥)

  Threshold : ∀ {g} → (Pt Ω → Set g) → Set (lsuc 0ℓ ⊔ˡ g)
  Threshold Good = ∀ (pre : Weight) κ r K → 0S ≤F κ → 0S ≤F r → 0S ≤F K → 1# ≤ (nn r * nn κ) →
    (∀ ω → (map pre ⟨$⟩ ω) ≤ nn κ → Good ω) → Rare pre K →
    Σ[ W ∈ Weight ] (Rare W (r *S K) × Off W Good)

  module _ (loss excess : Weight) where

    RunBound : ∀ {g} → Sg → (Pt Ω → Set g) → Set (lsuc 0ℓ ⊔ˡ g)
    RunBound β Good = ∀ ω → Good ω → ∀ x → 0S ≤F x → (map excess ⟨$⟩ ω) ≤ nn x →
      (map loss ⟨$⟩ ω) ≤ (nn β + nn x)

    Within : Sg → Sg → Pt Ω → Set₁
    Within β x ω = (map loss ⟨$⟩ ω) ≤ (nn β + nn x)

    module _ {g : Level} (Good : Pt Ω → Set g) where

      HighProbability : Set (lsuc 0ℓ ⊔ˡ g)
      HighProbability = ∀ β v K r τ → 0S ≤F v → 0S ≤F K → 0S ≤F r → 0S ≤F τ → 1# ≤ (nn r * nn τ) →
        RunBound β Good → ∀ W₀ → Rare W₀ v → Off W₀ Good → Rare excess K →
        Σ[ W ∈ Weight ] ((∫ᴹ {Ω} R W ≤ (nn v + nn (r *S K))) × Off W (Within β τ))

      LargeRuns : Set (lsuc 0ℓ ⊔ˡ g)
      LargeRuns = ∀ β v K r τ → 0S ≤F v → 0S ≤F K → 0S ≤F r → 0S ≤F τ → 1# ≤ (nn r * nn τ) →
        RunBound β Good → ∀ W₀ → Rare W₀ v → Off W₀ Good → Rare excess K →
        ∀ U → Failing (Within β τ) U → ∫ᴹ {Ω} R U ≤ (nn v + nn (r *S K))

      -- sq is the squared distance of excess to m
      Chebyshev : Set (lsuc 0ℓ ⊔ˡ g)
      Chebyshev = ∀ β v m V r τ → 0S ≤F v → 0S ≤F m → 0S ≤F V → 0S ≤F r → 0S ≤F τ → 1# ≤ (nn r * nn τ) →
        RunBound β Good → ∀ W₀ → Rare W₀ v → Off W₀ Good →
        ∀ (sq : Weight) → (∀ ω → Σ[ x ∈ Sg ] (Val x (map excess ⟨$⟩ ω) × Val ((x - m) *S (x - m)) (map sq ⟨$⟩ ω))) →
        Rare sq V →
        Σ[ W ∈ Weight ] ((∫ᴹ {Ω} R W ≤ (nn v + nn ((r *S r) *S V))) ×
          Off W (λ ω → (map loss ⟨$⟩ ω) ≤ (nn β + (nn m + nn τ))))

      MeanBound : Set (lsuc 0ℓ ⊔ˡ g)
      MeanBound = ∀ β K → 0S ≤F β → 0S ≤F K → Total → RunBound β Good → AlmostSurely Good → Rare excess K →
        ∫ᴹ {Ω} R loss ≤ (nn β + nn K)

    MeanCap : Set₁
    MeanCap = ∀ β K v cap → 0S ≤F β → 0S ≤F K → 0S ≤F v → 0S ≤F cap → Total →
      ∀ W₀ → Rare W₀ v → Rare excess K →
      (∀ ω → (map loss ⟨$⟩ ω) ≤ (nn β + ((map excess ⟨$⟩ ω) + (nn cap * (map W₀ ⟨$⟩ ω))))) →
      ∫ᴹ {Ω} R loss ≤ (nn β + (nn K + nn (cap *S v)))
