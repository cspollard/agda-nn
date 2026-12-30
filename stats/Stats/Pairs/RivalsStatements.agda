{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- When does training end to end beat PAIRS?  Goal 3 (UAT.md, B32 d and h), for real
-- likelihoods with a hidden nuisance.  Statements only.
--
-- The rival trains an embedder with k outputs and a head together at size N, with ψ hidden,
-- so it may use any embedder: star is the best loss of that class, and eE what the rival
-- loses above it.  PAIRS keeps the embedder e r from M: its best loss is best r, and its
-- head loses eN r above that.  A run r trains both methods.
--
--   Rivals   star ≤ best r and 0 ≤ eE r;
--            PAIRS wins run r EXACTLY when (best r − star) + eN r < eE r;
--            it wins on average if E eN + budget < star + E eE, and does not if
--            E eE ≤ E eN, with budget from QualityRuns (MeansOrdered);
--            and the chance that it does not win is at most Var (difference) / δ², if it
--            is better by δ on average (ChanceBound)
--
-- Costs, and rivals that see ψ, are in UAT.Pairs.RivalsStatements, with their losses as
-- parameters.  NOT claimed: a lower bound for star but 0, nor for best r − star.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.RivalsStatements (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open Bounded A using (Sg; _≃_; _+S_; 0S)
open SFinite (lemOf lem₁) using (XW; TQ; module C)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_; _-_)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.FeatureStatements F L using (Square; Products)
open import UAT.Pairs.RivalsStatements F L using (Exactly; MeansOrdered; ChanceBound)

open import Stats.Pairs.QualityStatements lem₁
open import Stats.Pairs.QualityRunsStatements lem₁ using (IsLoss; IsBest)

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    At′ = At {Θ} {Ψ} {D} π ρ ν s fin
    law′ = law {Θ} {Ψ} {D} π ρ ν s fin
    Emb′ = Embedder {Θ} {Ψ} {D} π ρ ν s fin
    AnyHead′ = AnyHead {Θ} {Ψ} {D} π ρ ν s fin
    Head′ : ∀ k n → Emb′ k → C.Pre (XW (At′ n)) → Set₁
    Head′ k n = Head {Θ} {Ψ} {D} π ρ ν s fin {k} n

  Rivals : Set _
  Rivals = ∀ k N {Ω : Set} (E : Expectation Ω) → Products E →
    -- PAIRS
    ∀ (e : Ω → Emb′ k) (loss best eN : Ω → Sg) → (∀ r → IsBest {At′ N} (law′ N) (Head′ k N (e r)) (best r)) →
    (∀ r → loss r ≃ (best r +S eN r)) →
    -- the rival
    ∀ star → IsBest {At′ N} (law′ N) (AnyHead′ k N) star →
    ∀ (H : Ω → C.Pre (XW (At′ N))) → (∀ r → AnyHead′ k N (H r)) →
    ∀ (loss₂ eE : Ω → Sg) → (∀ r → IsLoss {At′ N} (law′ N) (H r) (loss₂ r)) → (∀ r → loss₂ r ≃ (star +S eE r)) →
    Square E loss → Square E eN → Square E loss₂ → Square E eE →
    (∀ r → star ≤ best r) × (∀ r → 0S ≤ eE r) ×
    (∀ r → Exactly (loss r <S loss₂ r) (((best r - star) +S eN r) <S eE r)) ×
    (∀ budget → Expectation.mean E loss ≤ (Expectation.mean E eN +S budget) → MeansOrdered E loss eN loss₂ star eE budget) ×
    ChanceBound E loss loss₂
