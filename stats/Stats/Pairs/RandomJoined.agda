{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N for random training on pairs, without a nuisance
-- (UAT.md, B14): the proofs of Stats.Pairs.RandomJoinedStatements.
--
--   joined-high-probability, joined-mean
--
-- At each run, joined-final bounds E KL(p ‖ q) by (N C_J 2e)² + x for any
-- x above E KL(r ‖ q); Stats.Pairs.RandomFinal does the rest.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.RandomJoined (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_+_; sym; ≤-trans; ≤-reflexive) renaming (_≤_ to _≤ᶜ_)
open Bounded A using (Sg; _+S_; _*S_; 0S; signedRing)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (scaleA)
open SignedTest lem₁ using (SgT; FinT)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)
open import Data.Real.Abstract.Field.Properties F using (square-nonneg)

open import UAT.Pairs.TuplesStable F L using (chainEps)

open import Stats.Pairs.LossBase lem₁ using (nn)
open import Stats.Pairs.RandomStatements lem₁ using (Weight)
open import Stats.Pairs.SplitStatements lem₁ using (Logs)
open import Stats.Pairs.Random lem₁ using (nn-+)
open import Stats.Pairs.RandomFinal lem₁ using (shape-high-probability; shape-mean)
open import Stats.Pairs.RandomFinalStatements lem₁ using (module Shape; Divergences)
open import Stats.Pairs.FinalRates lem₁ using (joined-final)
import Stats.Pairs.RandomJoinedStatements lem₁ as St

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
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

  private
    module J = St.Joined s fin θs α θ₀ x₁ x₂ Q Aᵗ finA sets P R d′ tω h hfin Bᵗ finB T kl p r q pre excess loss

  module _ (k : ℕ) (ε c e b κ : Sg) (J′ : ℕ) (model : J.Model k ε c e b κ J′) (runs : J.Runs k ε c e b κ J′) where

    private
      β : Sg
      β = J.β k ε c e b κ J′

      0≤β : 0S ≤F β
      0≤β = square-nonneg (scaleA N (chainEps d′ J′ (e +S e)))

      0≤κ : 0S ≤F κ
      0≤κ = proj₁ (proj₂ model)

      -- one run
      step : ∀ ω → J.Hyps k ε c e b κ J′ ω → (map pre ⟨$⟩ ω) ≤ᶜ nn κ → ∀ x → 0S ≤F x →
        (map excess ⟨$⟩ ω) ≤ᶜ nn x → (map loss ⟨$⟩ ω) ≤ᶜ (nn β + nn x)
      step ω (training , l , u , box , joined , short) pre≤ x 0≤x excess≤ =
        let sep , _ , strict = model
            mass≈1 , i₀ , coords , posts , divs , near = runs
            Dq , (krq , Krq , excess≈) , (kpq , Kpq , loss≈) = divs ω
            final = joined-final s fin θs α sets (T ω) P d′ (tω ω) θ₀ (h ω) (hfin ω) 𝒫 x₁ x₂ Aᵗ (Bᵗ ω) finA (finB ω) Q
                      k ε sep c e b κ (kl ω) training 0≤κ (near ω κ 0≤κ pre≤) strict
                      (coords ω) l u box joined J′ short
            bound = final i₀ mass≈1 p (r ω) (posts ω) (q ω) Dq krq Krq x 0≤x
                      (≤-trans (≤-reflexive (sym excess≈)) excess≤) kpq Kpq
        in ≤-trans (≤-reflexive loss≈) (≤-trans bound (≤-reflexive (nn-+ β x 0≤β 0≤x)))

    joined-high-probability′ : Shape.HighProbability {Ω} R (J.Hyps k ε c e b κ J′) pre excess loss κ β
    joined-high-probability′ =
      shape-high-probability {Ω} R (J.Hyps k ε c e b κ J′) pre excess loss κ β 0≤β 0≤κ step

    joined-mean′ : Shape.Mean {Ω} R (J.Hyps k ε c e b κ J′) pre excess loss κ β
    joined-mean′ = shape-mean {Ω} R (J.Hyps k ε c e b κ J′) pre excess loss κ β 0≤β 0≤κ step

  joined-high-probability : ∀ k ε c e b κ J′ → J.JoinedHighProbability k ε c e b κ J′
  joined-high-probability = joined-high-probability′

  joined-mean : ∀ k ε c e b κ J′ → J.JoinedMean k ε c e b κ J′
  joined-mean = joined-mean′
