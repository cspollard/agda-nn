{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Approximate PAIRS for posteriors from training sets of size M ≥ 2m
-- (UAT.md, step B6), the statements.  The form of
-- Stats.Pairs.TrainedStatements for an embedder whose embeddings contain
-- no box but whose sums of m do.
--
-- Θ is any S-space, D any type of data, s x : SgT Θ the log-likelihood
-- of one datum, finite at every θ, tω : D → Sgᵏ the embedder with
-- k = 1 + d′, θ₀ a point of Θ, ratio θ x = s x θ − s x θ₀ and m = 1 + m′.
--
-- A tuple v is m data.  Its log-likelihood tuple-s v and its embedding
-- tuple-tω v are sums, so the tuple problem is again one of
-- Stats.Pairs.TrainedStatements, with Vec D m for the data: its Box and
-- Short are used as they are.
--
--   PairsDefectAt M η   data sets of size M with equal pools have sums
--                       of each ratio within η
--   TrainedAt M η       a finite head of the pool that respects ≃ and is
--                       within η of the log-likelihood ratio of every
--                       data set of size M, at every θ
--   HeadDefects         then PairsDefectAt M (2η)
--   SeparatesAt ε       finite signed tests a and w by which s is
--                       Separated within ε, with b x = s x θ₀.  So a and w
--                       are measurable in θ
--   Conclusions ε       SeparatesAt ε; one head for all N, data and priors
--                       with KL ≤ (N ε)² (Posteriors ε); data sets of
--                       size N with equal pools have posteriors within
--                       KL (2 N ε)² (NearlySufficientAt ε)
--   ApproximateTuples   defect η at size M ≥ 2m, the box of the sums of m
--                       embeddings, every tuple joined to it in at most J
--                       steps: Conclusions (C_J η / m),
--                       C_J = (2k − 1) + J (4k − 1)
--   TrainedTuples       the same from a head within η at size M:
--                       C_J (2η) / m
--
-- The proofs are in Stats.Pairs.TuplesTrained.  Excluded middle (lem₁)
-- comes from qbs.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TuplesTrainedStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _+_) renaming (_≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Data.Vec.Base using (Vec; lookup)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.EmbeddingSizeAux using (module EmbeddingSizeAux)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; -S_; signedRing)
open SgLinAlg signedRing using (_≈V_) renaming (Vec to Vecˢ; Σ to ΣS)
open ExpFamAlg signedRing using (sumV)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open ExpWeight lem₁ using (atSg)
open EmbeddingSizeStatements lem₁
open EmbeddingSizeAux lem₁ using (FinT-sumT)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_; _-_)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.StableStatements F L using (Defect)
open import UAT.Pairs.TuplesStable F L using (tupleEps)

open import Stats.Pairs.TrainedStatements lem₁

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         (d′ : ℕ) (tω : D → Vecˢ (suc d′)) (θ₀ : QBS.∣_∣ Θ) (m′ : ℕ) where

  private
    d m : ℕ
    d = suc d′
    m = suc m′

  ----------------------------------------------------------------------
  -- The tuple problem

  tuple-s : Vec D m → SgT Θ
  tuple-s v = loglik s fin (lookup v)

  tuple-fin : ∀ v → FinT (tuple-s v)
  tuple-fin v = FinT-sumT m (λ i → s (lookup v i)) (λ i → fin (lookup v i))

  tuple-tω : Vec D m → Vecˢ d
  tuple-tω v = sumV (λ i → tω (lookup v i))

  ----------------------------------------------------------------------
  -- Defect and head at size M

  PairsDefectAt : ℕ → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
  PairsDefectAt M η = ∀ θ → Defect d
    (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) M η

  record TrainedAt (M : ℕ) (η : Sg) : Set (δ ⊔ˡ lsuc 0ℓ) where
    field
      head       : Vecˢ d → SgT Θ
      head-fin   : ∀ z → FinT (head z)
      head-resp  : ∀ z z′ → z ≈V z′ → ∀ θ → atSg (head z) (head-fin z) θ ≃ atSg (head z′) (head-fin z′) θ
      head-close : ∀ (xs : Fin M → D) θ → let z = sumV (λ i → tω (xs i)) in
        ∣ (ΣS M (λ i → at s fin (xs i) θ) - ΣS M (λ i → at s fin (xs i) θ₀)) -
          (atSg (head z) (head-fin z) θ - atSg (head z) (head-fin z) θ₀) ∣ ≤ η

  HeadDefects : Set (δ ⊔ˡ lsuc 0ℓ)
  HeadDefects = ∀ M η → TrainedAt M η → PairsDefectAt M (η +S η)

  ----------------------------------------------------------------------
  -- Conclusions

  SeparatesAt : Sg → Set (δ ⊔ˡ lsuc 0ℓ)
  SeparatesAt ε =
    Σ[ a ∈ SgT Θ ] Σ[ w ∈ (Fin d → SgT Θ) ] Σ[ fa ∈ FinT a ] Σ[ fw ∈ FinTs w ]
      Separated s fin w a fw fa tω (λ x → at s fin x θ₀) ε

  Conclusions : Sg → Set (δ ⊔ˡ lsuc 0ℓ)
  Conclusions ε = SeparatesAt ε × Posteriors s fin tω ε × NearlySufficientAt s fin tω ε

  ApproximateTuples : Set (δ ⊔ˡ lsuc 0ℓ)
  ApproximateTuples = ∀ l u (box : Box tuple-s tuple-fin d′ tuple-tω θ₀ l u) →
    ∀ M η → (m + m) ≤ℕ M → PairsDefectAt M η →
    (joined : JoinedToBox d (tωᴾ tuple-s tuple-fin d′ tuple-tω θ₀) l u) →
    ∀ J → Short tuple-s tuple-fin d′ tuple-tω θ₀ l u box joined J →
    Conclusions (tupleEps d′ m′ J η)

  TrainedTuples : Set (δ ⊔ˡ lsuc 0ℓ)
  TrainedTuples = ∀ l u (box : Box tuple-s tuple-fin d′ tuple-tω θ₀ l u) →
    ∀ M η → (m + m) ≤ℕ M → TrainedAt M η →
    (joined : JoinedToBox d (tωᴾ tuple-s tuple-fin d′ tuple-tω θ₀) l u) →
    ∀ J → Short tuple-s tuple-fin d′ tuple-tω θ₀ l u box joined J →
    Conclusions (tupleEps d′ m′ J (η +S η))
