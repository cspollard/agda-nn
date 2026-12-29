{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- HistogramLoss and GridLoss of Stats.Pairs.HistogramStatements, from
-- UniformLoss.  qbs's has-points gives a datum in each cell that is not
-- empty, and histogram-separated that the log-likelihood is Separated by
-- the indicators, with a = b = 0 and the log-likelihoods at those data as
-- weights.  The grid is that of grid-measurable, with the Lipschitz bound
-- at e = h.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Histogram (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (suc; _^_)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.Grid using (module Grid)
open import QBS.Inference.GridCells using (module GridCells)
open import QBS.Inference.GridMeasurable using (module GridMeasurable)
open import QBS.Inference.GridStatements using (module GridStatements)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; ≃-refl; ≃-sym; +S-cong; _+S_; _*S_; 0S)
open SFinite (lemOf lem₁) using (XW; module C)
open SignedTest lem₁ using (SgT; FinT; FinTs; constT; FinT-constT)
open ExpWeight lem₁ using (atSg)
open ExpFamilyPostAux lem₁ using (atSg-const)
open SignedOrderTotal lem₁ using (≤S-resp)
open Grid lem₁ using (histogram-separated)
open GridCells lem₁ using (has-points; mesh-nonneg)
open GridMeasurable lem₁ using (grid-measurable)
open GridStatements lem₁ using (Indicators; FlatD)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.NearLinearStatements lem₁ using (values; datum; datum-fin; UniformLoss)
open import Stats.Pairs.HistogramStatements lem₁ using (HistogramLoss; GridLoss)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S Θ D)) (fin : FinT s) where

  histogram-loss : (∀ {k} (φ : Fin k → SgT D) (fφ : FinTs φ) → UniformLoss {Θ} {D} π ν s fin φ fφ) →
    HistogramLoss {Θ} {D} π ν s fin
  histogram-loss uniform proper x₀ {k} cell φ fφ ind ε small flat =
    uniform φ fφ proper w zeroT zeroT (λ j → datum-fin {Θ} {D} π ν s fin (pt j)) zeroFin zeroFin ε small separated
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
      separated : _
      separated x θ =
        ≤S-resp ≃-refl (+S-cong (+S-cong (+S-cong ≃-refl (zero-b x)) ≃-refl) (≃-refl {ε})) (proj₁ (sep x θ)) ,
        ≤S-resp (+S-cong (+S-cong ≃-refl (zero-b x)) ≃-refl) ≃-refl (proj₂ (sep x θ))

  grid-loss : HistogramLoss {Θ} {D} π ν s fin → GridLoss {Θ} {D} π ν s fin
  grid-loss histogram proper x₀ c fc cube L lip m h mesh small =
    cell , φ , fφ , ind , histogram proper x₀ cell φ fφ ind (L *S h) small flat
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
