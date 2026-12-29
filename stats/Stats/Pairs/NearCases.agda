{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Embedders for which the log-likelihood s of a datum is within ε, at every
-- parameter, of a function linear in the outputs: Near φ ε.
--
--   histogram-near   the indicators of cells in which s varies by at most ε
--   grid-near        a grid of mesh h, for s L-Lipschitz in d coordinates: L h
--   trained-near     some head is within η of the log-likelihood ratios on
--                    every pair: chainEps J (2 η)
--
-- The proofs are those of Stats.Pairs.Histogram and Stats.Pairs.TrainedMean,
-- without the loss.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearCases (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (suc; _^_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.Grid using (module Grid)
open import QBS.Inference.GridCells using (module GridCells)
open import QBS.Inference.GridMeasurable using (module GridMeasurable)
open import QBS.Inference.GridStatements using (module GridStatements)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; ≃-refl; ≃-sym; +S-cong; _+S_; _*S_; 0S)
open SFinite (lemOf lem₁) using (XW; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SignedTest lem₁ using (SgT; FinT; FinTs; posT; negT; constT; FinT-constT)
open ExpWeight lem₁ using (atSg)
open ExpFamilyPostAux lem₁ using (atSg-const)
open SignedOrderTotal lem₁ using (≤S-resp)
open Grid lem₁ using (histogram-separated)
open GridCells lem₁ using (has-points; mesh-nonneg)
open GridMeasurable lem₁ using (grid-measurable)
open GridStatements lem₁ using (Indicators; FlatD; LipschitzD; InCube; Mesh; coords)
open EmbeddingSizeStatements lem₁ using (Separated)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.NearLinearStatements lem₁ using (values; datum; datum-fin)
open import Stats.Pairs.TrainedHead lem₁ using (head-defect)
open import Stats.Pairs.TrainedPairs lem₁ using (separated)
open import Stats.Pairs.WithTrained lem₁ using (WithTrained)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S Θ D)) (fin : FinT s) where

  Near : ∀ {k} (φ : Fin k → SgT D) → FinTs φ → Sg → Set₁
  Near {k} φ fφ ε = Σ[ w ∈ (Fin k → SgT Θ) ] Σ[ a ∈ SgT Θ ] Σ[ b ∈ SgT D ] Σ[ fw ∈ FinTs w ] Σ[ fa ∈ FinT a ] Σ[ fb ∈ FinT b ]
    Separated {Θ = Θ} (datum {Θ} {D} π ν s fin) (datum-fin {Θ} {D} π ν s fin) w a fw fa
      (values {D} φ fφ) (λ x → atSg b fb x) ε

  histogram-near : Pt D → ∀ {k} (cell : Pt D → Fin k) (φ : Fin k → SgT D) (fφ : FinTs φ) → Indicators {D} cell φ fφ →
    ∀ ε → FlatD {Θ = Θ} (datum {Θ} {D} π ν s fin) (datum-fin {Θ} {D} π ν s fin) cell ε → Near φ fφ ε
  histogram-near x₀ {k} cell φ fφ ind ε flat =
    w , zeroT , zeroT , (λ j → datum-fin {Θ} {D} π ν s fin (pt j)) , zeroFin , zeroFin , close
    where
      zeroT : ∀ {X : QBS S} → SgT X
      zeroT = constT 0S
      zeroFin : ∀ {X : QBS S} → FinT (zeroT {X})
      zeroFin = FinT-constT 0S
      P = has-points cell x₀
      pt : Fin k → Pt D
      pt = proj₁ P
      w : Fin k → SgT Θ
      w j = datum {Θ} {D} π ν s fin (pt j)
      sep = histogram-separated (datum {Θ} {D} π ν s fin) (datum-fin {Θ} {D} π ν s fin) cell pt (proj₂ P) ε flat
        (values {D} φ fφ) (λ x → proj₁ (ind x) , proj₂ (ind x)) zeroT zeroFin (λ θ → atSg-const {Θ} 0S θ)
      -- b is the values of the signed test 0
      zero-b : ∀ x → 0S ≃ atSg (zeroT {D}) zeroFin x
      zero-b x = ≃-sym (atSg-const {D} 0S x)
      close : _
      close x θ =
        ≤S-resp ≃-refl (+S-cong (+S-cong (+S-cong ≃-refl (zero-b x)) ≃-refl) (≃-refl {ε})) (proj₁ (sep x θ)) ,
        ≤S-resp (+S-cong (+S-cong ≃-refl (zero-b x)) ≃-refl) ≃-refl (proj₂ (sep x θ))

  grid-near : Pt D → ∀ {d} (c : Fin d → SgT D) (fc : FinTs c) → InCube (coords {D} c fc) →
    ∀ L → LipschitzD {Θ = Θ} (datum {Θ} {D} π ν s fin) (datum-fin {Θ} {D} π ν s fin) (coords {D} c fc) L →
    ∀ m h → Mesh m h →
    Σ[ cell ∈ (Pt D → Fin (suc m ^ d)) ] Σ[ φ ∈ (Fin (suc m ^ d) → SgT D) ] Σ[ fφ ∈ FinTs φ ]
      (Indicators {D} cell φ fφ × Near φ fφ (L *S h))
  grid-near x₀ c fc cube L lip m h mesh = cell , φ , fφ , ind , histogram-near x₀ cell φ fφ ind (L *S h) flat
    where
      G = grid-measurable {D} c fc cube m h mesh
      cell : Pt D → Fin (suc m ^ _)
      cell = proj₁ G
      φ : Fin (suc m ^ _) → SgT D
      φ = proj₁ (proj₂ (proj₂ G))
      fφ : FinTs φ
      fφ = proj₁ (proj₂ (proj₂ (proj₂ G)))
      ind : Indicators {D} cell φ fφ
      ind = proj₂ (proj₂ (proj₂ (proj₂ G)))
      flat : FlatD {Θ = Θ} (datum {Θ} {D} π ν s fin) (datum-fin {Θ} {D} π ν s fin) cell (L *S h)
      flat x y eq = lip x y h (mesh-nonneg m h mesh) (proj₁ (proj₂ G) x y eq)

  trained-near : ∀ d′ (φ : Fin (suc d′) → SgT D) (fφ : FinTs φ) →
    WithTrained {Θ = Θ} (datum {Θ} {D} π ν s fin) (datum-fin {Θ} {D} π ν s fin) d′ (values {D} φ fφ) (Near φ fφ)
  trained-near d′ φ fφ θ₀ l u box η head joined J short =
    let a , w , fa , fw , _ , _ , sep =
          separated (datum {Θ} {D} π ν s fin) (datum-fin {Θ} {D} π ν s fin) d′ (values {D} φ fφ) θ₀ l u box
            (η +S η)
            (head-defect (datum {Θ} {D} π ν s fin) (datum-fin {Θ} {D} π ν s fin) d′ (values {D} φ fφ) θ₀ η head)
            joined J short
    in w , a , b , fw , fa , (λ x → fin (θ₀ , x)) , sep
    where
      -- s at θ₀, as a signed test on the data
      b : SgT D
      b = fixH {Θ} {D} θ₀ (posT {_×Q_ S Θ D} s) , fixH {Θ} {D} θ₀ (negT {_×Q_ S Θ D} s)
