{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N (UAT.md, B13).  Each proof has the type of the same
-- name in Stats.Pairs.FinalStatements:
--
--   separated-loss, separated-final   (Stats.Pairs.FinalMean)
--   defect-final      a defect δ of tω on pairs
--   trained-final     a head within η on every pair (B5)
--   near-best-final   an embedder near the best with k outputs (B10)
--   loss-final        a small mean loss on pairs (B9)
--
-- Route.  trained-pairs' box and chains give a, w by which s is Separated
-- within C_J δ, so separated-final applies; the other three only supply
-- the defect.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Final (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _+S_; _*S_; signedRing)
open SgLinAlg signedRing using (Vec)
open SFinite (lemOf lem₁) using (module C; XW)
open SignedTest lem₁ using (SgT; FinT)
open EmbeddingSizeStatements lem₁ using (at)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import Stats.Pairs.TrainedPairs lem₁ using (separated)
open import Stats.Pairs.TrainedHead lem₁ using (head-defect)
open import Stats.Pairs.TrainedOptimal lem₁ using (separated-pairs)
open import Stats.Pairs.Small lem₁ using (small-loss)
open import Stats.Pairs.FinalStatements lem₁
open import Stats.Pairs.FinalMean lem₁ public using (separated-loss; separated-final)

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
         {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ) where

  defect-final : DefectFinal s fin θs α sets T P d′ tω θ₀
  defect-final η defect coords l u box joined J short =
    let a , w , fa , fw , _ , _ , sep = separated s fin d′ tω θ₀ l u box η defect joined J short
    in separated-final s fin θs α sets T P tω coords w a fw fa (λ x → at s fin x θ₀) _ sep

  trained-final : TrainedFinal s fin θs α sets T P d′ tω θ₀
  trained-final η trained = defect-final (η +S η) (head-defect s fin d′ tω θ₀ η trained)

  near-best-final : NearBestFinal s fin θs α sets T P d′ tω θ₀
  near-best-final k ε η (T* , w , fw , a , fa , sep) near =
    defect-final ((fromℕ 8 *S ε) +S η)
      (near T* (fromℕ 8 *S ε) (separated-pairs s fin θ₀ T* a w fa fw _ ε sep))

  module _ (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
           (𝒫 : QBS S) (x₁ x₂ : Pt 𝒫 → D)
           (Aᵗ Bᵗ : Fin n → SgT 𝒫) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i))
           (Q : C.Pre (XW 𝒫)) where

    loss-final : LossFinal s fin θs α sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q
    loss-final c η m κ kl (cover , resp , measurable , 0≤c , 0≤m , almost , kl-is , balls) mean strict =
      trained-final η (small-loss s fin d′ tω θ₀ h hfin θs α 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q
        cover resp measurable c η m κ 0≤c 0≤m almost kl kl-is mean balls strict)
