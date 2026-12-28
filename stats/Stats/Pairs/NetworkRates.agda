{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- PAIRS is nearly optimal among networks with a given number of outputs
-- (Stats.Pairs.NetworkRatesStatements).
--
--   grid-net-rates   GridNetRates: (1 + m)ᵈ outputs, Rate (L h) η
--   hat-net-rates    HatNetRates: ReLU, (2 + m)ᵖ outputs, Rate (L h) η
--
-- Route.  As in Stats.Pairs.Rates, with a network in place of qbs's
-- embedder: separated-pairs gives its defect on pairs, NearBestNet that of
-- tω, and trained-pairs' theorems the rest.  The grid network has error
-- L h + 1/(1 + n); tω is compared with one network for each n, and the
-- defect, a closed "≤", keeps the limit.  The hat network has error L h.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NetworkRates (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_; proj₁)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _+S_; _*S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import UAT.Net.Shallow F L using (relu)
open import UAT.Pairs.NetworkAlgebra F L using (eight-limit)

open import Stats.Pairs.Inputs lem₁ using (Input)
open import Stats.Pairs.NetworkRatesStatements lem₁
open import Stats.Pairs.NetworkGrid lem₁ using (grid-network)
open import Stats.Pairs.NetworkHats lem₁ using (hat-network)
open import Stats.Pairs.RatesStatements lem₁ using (Rate)
open import Stats.Pairs.TrainedStatements lem₁ using (PairsDefect; PairsDefectOf)
open import Stats.Pairs.TrainedOptimal lem₁ using (separated-pairs)
open import Stats.Pairs.TrainedPairs lem₁ using (approximate-pairs; nearly-sufficient-at)

module _ {p : ℕ} {a b : Vec p} {Θ : QBS S} (s : Input a b → SgT Θ) (fin : ∀ x → FinT (s x))
         (σ : Sg → Sg) (θ₀ : QBS.∣_∣ Θ) (d′ : ℕ) (tω : Input a b → Vec (suc d′)) where

  -- a network with Separated outputs bounds the defect of tω
  net-defect : ∀ {D k ε η} → NetSeparated s fin σ D k ε → NearBestNet s fin σ θ₀ d′ tω D k η →
               PairsDefect s fin d′ tω θ₀ ((fromℕ 8 *S ε) +S η)
  net-defect {ε = ε} (net , w , fw , c , fc , sep) near =
    near net (fromℕ 8 *S ε) (separated-pairs s fin θ₀ (outputs σ net) c w fc fw (λ _ → 0S) ε sep)

  rate-of : ∀ {ε η} → PairsDefect s fin d′ tω θ₀ ((fromℕ 8 *S ε) +S η) → Rate s fin θ₀ d′ tω ε η
  rate-of defect l u box joined J short =
    approximate-pairs s fin d′ tω θ₀ l u box _ defect joined J short ,
    nearly-sufficient-at s fin d′ tω θ₀ l u box _ defect joined J short

module _ {p : ℕ} {a b : Vec p} {Θ : QBS S} (s : Input a b → SgT Θ) (fin : ∀ x → FinT (s x))
         (σ : Sg → Sg) (θ₀ : QBS.∣_∣ Θ) (d′ : ℕ) (tω : Input a b → Vec (suc d′)) where

  grid-net-rates : GridNetRates s fin σ θ₀ d′ tω
  grid-net-rates loc np cont cᵗ fc cube L′ lip m h mesh D η near =
    rate-of s fin σ θ₀ d′ tω {ε = L′ *S h} {η} (λ θ xs ys same → eight-limit isArchimedean (λ n →
      net-defect s fin σ θ₀ d′ tω {η = η}
        (grid-network s fin σ loc np cont θ₀ cᵗ fc cube L′ lip m h mesh D n) near θ xs ys same))

module _ {p : ℕ} {Θ : QBS S} (s : Input {p} (λ _ → 0S) (λ _ → 1S) → SgT Θ) (fin : ∀ x → FinT (s x)) where

  hat-net-rates : HatNetRates s fin
  hat-net-rates θ₀ d′ tω L′ lip m h mesh η near =
    rate-of s fin relu θ₀ d′ tω {ε = L′ *S h} {η}
      (net-defect s fin relu θ₀ d′ tω {η = η} (hat-network s fin L′ lip m h mesh) near)
