{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N for random training on pairs, without a nuisance
-- (UAT.md, B14): the statements.  Shape and Divergences of
-- Stats.Pairs.RandomFinalStatements, for the hypotheses of joined-final:
--
--   β = (N C_J 2e)², under 64 ((2ε)² + κ) < c e² b
--
-- pre ω is the excess of the loss on pairs over the least loss with k
-- outputs.  The proofs are in Stats.Pairs.RandomJoined.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.RandomJoinedStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.GridStatements using (module GridStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; 1#) renaming (_≤_ to _≤ᶜ_)
open Bounded A using (Sg; _+S_; _*S_; 0S; signedRing)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (scaleA)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open GridStatements lem₁ using (SeparatedWith)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)

open import UAT.Pairs.SmallStatements F L isNaturalExp using (sixtyfour)
open import UAT.Pairs.TuplesStable F L using (chainEps)

open import Stats.Pairs.LossBase lem₁ using (nn)
open import Stats.Pairs.RandomStatements lem₁ using (Weight)
open import Stats.Pairs.SplitStatements lem₁ using (Logs)

open import Stats.Pairs.RandomFinalStatements lem₁ using (module Shape; Divergences)

------------------------------------------------------------------------
-- without a nuisance

import Stats.Pairs.FinalStatements lem₁ as J
import Stats.Pairs.TrainedStatements lem₁ as Tr
open import UAT.Pairs.Connected F L using (JoinedToBox)

module Joined {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg) (θ₀ : Pt Θ)
         {N : ℕ} {𝒫 𝒳 𝒵 Ω : QBS S} (x₁ x₂ : Pt 𝒫 → D) (Q : C.Pre (XW 𝒫))
         (Aᵗ : Fin n → SgT 𝒫) (finA : ∀ i → FinT (Aᵗ i))
         (sets : Pt 𝒳 → Fin N → D) (P : C.Pre (XW 𝒳)) (R : C.Pre (XW Ω))
         (d′ : ℕ) (tω : Pt Ω → D → Vec (suc d′))
         (h : Pt Ω → Vec (suc d′) → SgT Θ) (hfin : ∀ ω z → FinT (h ω z))
         (Bᵗ : Pt Ω → Fin n → SgT 𝒫) (finB : ∀ ω i → FinT (Bᵗ ω i))
         (T : Pt Ω → Hom S 𝒳 𝒵) (kl : Pt Ω → Hom S 𝒫 WQ)
         (p : Logs {n} 𝒳) (r q : Pt Ω → Logs {n} 𝒵)
         (pre excess loss : Weight {Ω} R) where

  -- k outputs allow an error ε per datum; the rest are those of joined-final
  module _ (k : ℕ) (ε c e b κ : Sg) (J′ : ℕ) where

    Model : Set (δ ⊔ˡ lsuc 0ℓ)
    Model = SeparatedWith s fin k ε × (0S ≤F κ) ×
      ((sixtyfour *S (((ε +S ε) *S (ε +S ε)) +S κ)) <S (c *S ((e *S e) *S b)))

    Hyps : Pt Ω → Set (δ ⊔ˡ lsuc 0ℓ)
    Hyps ω = J.PairTraining s fin θs α d′ (tω ω) θ₀ (h ω) (hfin ω) 𝒫 x₁ x₂ Aᵗ (Bᵗ ω) finA (finB ω) Q c e b (kl ω) ×
      (Σ[ l ∈ _ ] Σ[ u ∈ _ ] Σ[ box ∈ Tr.Box s fin d′ (tω ω) θ₀ l u ]
       Σ[ joined ∈ JoinedToBox (suc d′) (Tr.tωᴾ s fin d′ (tω ω) θ₀) l u ]
         Tr.Short s fin d′ (tω ω) θ₀ l u box joined J′)

    Runs : Set (δ ⊔ˡ lsuc 0ℓ)
    Runs = (∫ᴹ {𝒳} P (constW {𝒳} 1#) ≈ 1#) × Fin n ×
      (∀ ω → J.PoolCoords s fin θs α sets (T ω) P (tω ω)) ×
      (∀ ω → J.Posteriorsᴺ s fin θs α sets (T ω) P p (r ω)) ×
      Divergences {Ω} {𝒳} {𝒵} R P T p r q excess loss ×
      (∀ ω κ′ → 0S ≤F κ′ → (map pre ⟨$⟩ ω) ≤ᶜ nn κ′ → J.NearLeast s fin θs α {𝒫} Q k κ′ (kl ω))

    -- (N C_J 2e)²
    β : Sg
    β = scaleA N (chainEps d′ J′ (e +S e)) *S scaleA N (chainEps d′ J′ (e +S e))

    JoinedHighProbability JoinedMean : Set (δ ⊔ˡ lsuc 0ℓ)
    JoinedHighProbability = Model → Runs → Shape.HighProbability {Ω} R Hyps pre excess loss κ β
    JoinedMean            = Model → Runs → Shape.Mean {Ω} R Hyps pre excess loss κ β
