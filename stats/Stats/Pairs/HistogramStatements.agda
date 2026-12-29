{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A histogram of a real likelihood (UAT.md, step B29c), from UniformLoss of
-- Stats.Pairs.NearLinearStatements.
--
--   HistogramLoss  φ the indicators of k cells, and s varies by at most ε in x
--                  within each: a mean divergence of at most N ε²
--   GridLoss       s is L-Lipschitz in d coordinates of x in [0, 1], and
--                  h = 1/(1 + m): (1 + m)ᵈ cells give N (L h)²
--
-- The cells may have any mass, also 0.
--
-- Statements only.  Proved in Stats.Pairs.AnyEmbedder (histogram-mean, grid-mean).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HistogramStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Product.Base using (Σ-syntax; _×_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.GridStatements using (module GridStatements)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _+S_; _*S_; 1S)
open SFinite (lemOf lem₁) using (XW; module C)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedOrderTotal lem₁ using (_≤S_)
open GridStatements lem₁ using (Indicators; FlatD; LipschitzD; InCube; Mesh; coords)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.NearLinearStatements lem₁ using (datum; datum-fin; Proper; LossAtMost)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S Θ D)) (fin : FinT s) where

  HistogramLoss : Set₁
  HistogramLoss = Proper {Θ} {D} π ν s fin → Pt D → ∀ {k} (cell : Pt D → Fin k) (φ : Fin k → SgT D) (fφ : FinTs φ) →
    Indicators {D} cell φ fφ → ∀ ε → (ε +S ε) ≤S 1S → FlatD {Θ = Θ} (datum π ν s fin) (datum-fin π ν s fin) cell ε →
    LossAtMost {Θ} {D} π ν s fin φ fφ (ε *S ε)

  -- k = (1 + m)ᵈ, d the dimension of the data
  GridLoss : Set₁
  GridLoss = Proper {Θ} {D} π ν s fin → Pt D → ∀ {d} (c : Fin d → SgT D) (fc : FinTs c) → InCube (coords {D} c fc) →
    ∀ L → LipschitzD {Θ = Θ} (datum π ν s fin) (datum-fin π ν s fin) (coords {D} c fc) L →
    ∀ m h → Mesh m h → ((L *S h) +S (L *S h)) ≤S 1S →
    Σ[ cell ∈ (Pt D → Fin (suc m ^ d)) ] Σ[ φ ∈ (Fin (suc m ^ d) → SgT D) ] Σ[ fφ ∈ FinTs φ ]
      (Indicators {D} cell φ fφ × LossAtMost {Θ} {D} π ν s fin φ fφ ((L *S h) *S (L *S h)))
