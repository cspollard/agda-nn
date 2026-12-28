{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Rates for networks with a given number of outputs (item 88 of qbs's
-- plans/ExpFam.md; UAT.md, step B10 for networks): the statements.
--
-- The data are the inputs x in a box [ a , b ] of Sgᵖ, s x θ is the finite
-- log-likelihood of one datum, and an embedder is a network with an
-- activation σ, hidden depth D and k outputs.  Its width is not bounded:
-- the networks exist, by universal approximation, or as sums of hats.
--
--   ContinuousData     s is uniformly continuous in the datum, at each θ
--                      (the modulus may depend on θ)
--   NetSeparated D k ε some network with depth D and k outputs has s
--                      Separated within ε, with b = 0
--   NetPosteriors D k ε   and one head of its pools, for every number N of
--                      data and every prior, has KL ≤ (N ε)²
--   GridNetwork        parameters with d coordinates in [0, 1], s
--                      L-Lipschitz in them: k = (1 + m)ᵈ outputs and any
--                      depth ≥ 1 give ε = L h + 1/(1 + n), for every n,
--                      with h = 1/(1 + m)
--   HatNetwork         data in [0, 1]ᵖ, s L-Lipschitz in them: a ReLU
--                      network with k = (2 + m)ᵖ outputs and depth 1 + p
--                      gives ε = L h
--
-- By hand.  Grid: one parameter θⱼ in each cell, target outputs s(x, θⱼ).
-- The weights are the indicators of the cells, so of the k errors of the
-- network only one counts, and the error is not multiplied by k.  Hats:
-- the outputs are the hat functions of UAT.PL.Lattice, which are ReLU
-- networks exactly, and the weights are s at the vertices.  The hats are
-- ≥ 0 with sum 1, and vanish unless x is within h of the vertex.
--
-- PAIRS among networks.  tω is any embedder, for example a network with k
-- outputs that was trained on pairs.
--
--   NearBestNet D k η  the defect of tω on pairs is within η of that of
--                      every network with depth D and k outputs.  Weaker
--                      than NearBest, which compares with every function
--   GridNetRates, HatNetRates   then Rate (L h) η, the bound of
--                      Stats.Pairs.RatesStatements.  The 1/(1 + n) is gone:
--                      a bound for every n holds in the limit
--
-- NOT proved: any bound on the width; a lower bound on k; better rates for
-- smoother s.  The joined bound with the training loss is in
-- Stats.Pairs.NetworkFinalStatements.
--
-- The proofs are in Stats.Pairs.NetworkGrid, NetworkHats and NetworkRates.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NetworkRatesStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Product.Base using (Σ-syntax; _×_; proj₁)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.GridStatements using (module GridStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _+S_; _*S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open EmbeddingSizeStatements lem₁ using (at; Separated)
open GridStatements lem₁ using (InCube; Mesh; coords; LipschitzΘ; LipschitzD)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L′)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_; _-_)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L′ using (∣_∣)

open import UAT.Act.Base F L′ using (⟦_⟧ᵈ⟨_⟩; NonPoly)
open import UAT.Act.Continuity F L′ using (LocallyUC)
open import UAT.Net.Deep F L′ using (Deep)
open import UAT.Net.Shallow F L′ using (relu)

open import Stats.Pairs.Inputs lem₁ using (Input; embed)
open import Stats.Pairs.RatesStatements lem₁ using (Rate)
open import Stats.Pairs.TrainedStatements lem₁ using (PairsDefect; PairsDefectOf; Posteriors)

-- the outputs of a network, as an embedder of the inputs
outputs : ∀ {p} {a b : Vec p} → (Sg → Sg) → ∀ {D k} → Deep p D k → Input a b → Vec k
outputs σ net = embed ⟦ net ⟧ᵈ⟨ σ ⟩

module _ {p : ℕ} {a b : Vec p} {Θ : QBS S} (s : Input a b → SgT Θ) (fin : ∀ x → FinT (s x)) where

  ContinuousData : Set₁
  ContinuousData = ∀ θ (n : ℕ) → Σ[ ω ∈ ℕ ] (∀ (x y : Input a b) →
    (∀ i → ∣ proj₁ x i - proj₁ y i ∣ ≤ 1/[1+ ω ]) → ∣ at s fin x θ - at s fin y θ ∣ ≤ 1/[1+ n ])

  module _ (σ : Sg → Sg) where

    NetSeparated : ℕ → ℕ → Sg → Set₁
    NetSeparated D k ε = Σ[ net ∈ Deep p D k ] Σ[ w ∈ (Fin k → SgT Θ) ] Σ[ fw ∈ FinTs w ]
      Σ[ c ∈ SgT Θ ] Σ[ fc ∈ FinT c ] Separated s fin w c fw fc (outputs σ net) (λ _ → 0S) ε

    NetPosteriors : ℕ → ℕ → Sg → Set₁
    NetPosteriors D k ε = Σ[ net ∈ Deep p D k ] Posteriors s fin (outputs σ net) ε

    SeparatedPosteriors : Set₁
    SeparatedPosteriors = ∀ D k ε → NetSeparated D k ε → NetPosteriors D k ε

    GridNetwork : Set₁
    GridNetwork = LocallyUC σ → NonPoly σ → ContinuousData → QBS.∣_∣ Θ →
      ∀ {d} (cᵗ : Fin d → SgT Θ) (fc : FinTs cᵗ) → InCube (coords {Θ} cᵗ fc) →
      ∀ L → LipschitzΘ s fin (coords {Θ} cᵗ fc) L → ∀ m h → Mesh m h →
      ∀ D n → NetSeparated (suc D) (suc m ^ d) ((L *S h) +S 1/[1+ n ])

    module _ (θ₀ : QBS.∣_∣ Θ) (d′ : ℕ) (tω : Input a b → Vec (suc d′)) where

      NearBestNet : ℕ → ℕ → Sg → Set₁
      NearBestNet D k η = ∀ (net : Deep p D k) δ₂ →
        PairsDefectOf s fin θ₀ (outputs σ net) δ₂ → PairsDefect s fin d′ tω θ₀ (δ₂ +S η)

      GridNetRates : Set₁
      GridNetRates = LocallyUC σ → NonPoly σ → ContinuousData →
        ∀ {d} (cᵗ : Fin d → SgT Θ) (fc : FinTs cᵗ) → InCube (coords {Θ} cᵗ fc) →
        ∀ L → LipschitzΘ s fin (coords {Θ} cᵗ fc) L → ∀ m h → Mesh m h →
        ∀ D η → NearBestNet (suc D) (suc m ^ d) η → Rate s fin θ₀ d′ tω (L *S h) η

-- data in the unit cube, and ReLU
module _ {p : ℕ} {Θ : QBS S} (s : Input {p} (λ _ → 0S) (λ _ → 1S) → SgT Θ) (fin : ∀ x → FinT (s x)) where

  HatNetwork : Set₁
  HatNetwork = ∀ L → LipschitzD {Θ = Θ} s fin proj₁ L → ∀ m h → Mesh m h →
    NetSeparated s fin relu (suc p) (suc (suc m) ^ p) (L *S h)

  HatNetRates : Set₁
  HatNetRates = ∀ (θ₀ : QBS.∣_∣ Θ) d′ (tω : Input {p} (λ _ → 0S) (λ _ → 1S) → Vec (suc d′)) →
    ∀ L → LipschitzD {Θ = Θ} s fin proj₁ L → ∀ m h → Mesh m h →
    ∀ η → NearBestNet s fin relu θ₀ d′ tω (suc p) (suc (suc m) ^ p) η → Rate s fin θ₀ d′ tω (L *S h) η
