{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- TrainedLoss of Stats.Pairs.TrainedMeanStatements, from UniformLoss.  A
-- head within η on pairs gives defect 2 η (head-defect of
-- Stats.Pairs.TrainedHead), and separated of Stats.Pairs.TrainedPairs
-- then gives Separated within C, with b x = s (θ₀ , x), which is the
-- signed test s at θ₀.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TrainedMean (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedTest using (module SignedTest)

open Bounded (Lebesgue.A (lemOf lem₁)) using (_+S_)
open SFinite (lemOf lem₁) using (XW; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SignedTest lem₁ using (SgT; FinT; FinTs; posT; negT)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.NearLinearStatements lem₁ using (values; datum; datum-fin; UniformLoss)
open import Stats.Pairs.TrainedMeanStatements lem₁ using (TrainedLoss)
open import Stats.Pairs.TrainedHead lem₁ using (head-defect)
open import Stats.Pairs.TrainedPairs lem₁ using (separated)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S Θ D)) (fin : FinT s) where

  trained-loss : (∀ {k} (φ : Fin k → SgT D) (fφ : FinTs φ) → UniformLoss {Θ} {D} π ν s fin φ fφ) →
    TrainedLoss {Θ} {D} π ν s fin
  trained-loss uniform proper d′ φ fφ θ₀ l u box η head joined J short small =
    let a , w , fa , fw , _ , _ , sep =
          separated (datum {Θ} {D} π ν s fin) (datum-fin {Θ} {D} π ν s fin) d′ (values {D} φ fφ) θ₀ l u box
            (η +S η)
            (head-defect (datum {Θ} {D} π ν s fin) (datum-fin {Θ} {D} π ν s fin) d′ (values {D} φ fφ) θ₀ η head)
            joined J short
    in uniform φ fφ proper w a b fw fa (λ x → fin (θ₀ , x)) _ small sep
    where
      -- s at θ₀, as a signed test on the data
      b : SgT D
      b = fixH {Θ} {D} θ₀ (posT {_×Q_ S Θ D} s) , fixH {Θ} {D} θ₀ (negT {_×Q_ S Θ D} s)
