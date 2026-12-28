{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N for random training, with a nuisance that training
-- does not see (UAT.md, B14): the proofs of
-- Stats.Pairs.RandomHiddenStatements, given the conclusion of hidden-final
-- at every run.  Stats.Pairs.RandomHiddenFinal puts hidden-final in.
--
--   hidden-high-probability-from, hidden-mean-from
--
-- At each run, hidden-final bounds E KL(p ‖ q) by (N H C_J w / m)² + x for
-- any x above E KL(r ‖ q); Stats.Pairs.RandomFinal does the rest.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.RandomHidden (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _+_) renaming (_≤_ to _≤ℕ_)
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
open OmegaSemiring A using (sym; ≤-trans; ≤-reflexive) renaming (_≤_ to _≤ᶜ_; _+_ to _⊞_)
open Bounded A using (Sg; _+S_; _*S_; 0S; signedRing)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (scaleA)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)
open import Data.Real.Abstract.Field.Properties F using (square-nonneg)

open import UAT.Pairs.TuplesStable F L using (tupleEps)

open import Stats.Pairs.LossBase lem₁ using (nn)
open import Stats.Pairs.RandomStatements lem₁ using (Weight)
open import Stats.Pairs.SplitStatements lem₁ using (Logs)
open import Stats.Pairs.Random lem₁ using (nn-+)
open import Stats.Pairs.RandomFinal lem₁ using (shape-high-probability; shape-mean)
open import Stats.Pairs.RandomFinalStatements lem₁ using (module Shape; Divergences)
import Stats.Pairs.HiddenStatements lem₁ as H
import Stats.Pairs.RandomHiddenStatements lem₁ as St

module _ {Ψ : QBS S} {n k : ℕ}
         (η : Fin n → Fin k → SgT Ψ) (A-stat : Fin n → SgT Ψ)
         (finη : ∀ i → FinTs (η i)) (finA : ∀ i → FinT (A-stat i))
         (ρ : Fin n → C.Pre (XW Ψ)) (α : Fin n → Sg)
         {δ} {D : Set δ} (t : D → Vec k)
         {M N : ℕ} (ℓᴹ : (Fin M → D) → Fin n → Sg) (ℓᴺ : (Fin N → D) → Fin n → Sg)
         {𝒯 𝒳 𝒵 Ω : QBS S} (draws : Pt 𝒯 → Fin M → D) (Q : C.Pre (XW 𝒯))
         (sets : Pt 𝒳 → Fin N → D) (P : C.Pre (XW 𝒳)) (R : C.Pre (XW Ω))
         (d′ : ℕ) (tω : Pt Ω → D → Vec (suc d′)) (h : Pt Ω → Vec (suc d′) → Fin n → Sg)
         (T : Pt Ω → Hom S 𝒳 𝒵) (kl : Pt Ω → Hom S 𝒯 WQ)
         (p : Logs {n} 𝒳) (r q : Pt Ω → Logs {n} 𝒵)
         (pre excess loss : Weight {Ω} R) where

  private
    module Hd = St.Hidden η A-stat finη finA ρ α t ℓᴹ ℓᴺ draws Q sets P R d′ tω h T kl p r q pre excess loss

  -- hidden-final at every run
  HiddenAt : Set _
  HiddenAt = ∀ ω → H.HiddenFinal η A-stat finη finA ρ α t d′ (tω ω) ℓᴺ sets (T ω) P ℓᴹ (h ω) 𝒯 draws Q

  module _ (hf : HiddenAt) (B c e b κ w : Sg) (m′ J : ℕ) (model : Hd.Model B c e b κ w m′ J)
           (runs : Hd.Runs B c e b κ w m′ J) where

    private
      β : Sg
      β = Hd.β B c e b κ w m′ J

      0≤β : 0S ≤F β
      0≤β = square-nonneg (scaleA N (B *S tupleEps d′ m′ J w))

      0≤κ : 0S ≤F κ
      0≤κ = let _ , _ , _ , _ , _ , 0≤κ′ , _ = model in 0≤κ′

      -- one run
      step : ∀ ω → Hd.Hyps B c e b κ w m′ J ω → (map pre ⟨$⟩ ω) ≤ᶜ nn κ → ∀ x → 0S ≤F x →
        (map excess ⟨$⟩ ω) ≤ᶜ nn x → (map loss ⟨$⟩ ω) ≤ᶜ (nn β ⊞ nn x)
      step ω (training , reach) pre≤ x 0≤x excess≤ =
        let margM , margN , bounded , minimal , enough , _ , strict = model
            mass≈1 , x₀ , i₀ , coords , posts , divs , pre≈ = runs
            Dq , (krq , Krq , excess≈) , (kpq , Kpq , loss≈) = divs ω
            final = hf ω margM margN (coords ω) x₀ B bounded c e b κ (kl ω) training 0≤κ
                      (≤-trans (≤-reflexive (sym (pre≈ ω))) pre≤) strict w minimal m′ J reach enough
            bound = final i₀ mass≈1 p (r ω) (posts ω) (q ω) Dq krq Krq x 0≤x
                      (≤-trans (≤-reflexive (sym excess≈)) excess≤) kpq Kpq
        in ≤-trans (≤-reflexive loss≈) (≤-trans bound (≤-reflexive (nn-+ β x 0≤β 0≤x)))

    high-probability′ : Shape.HighProbability {Ω} R (Hd.Hyps B c e b κ w m′ J) pre excess loss κ β
    high-probability′ =
      shape-high-probability {Ω} R (Hd.Hyps B c e b κ w m′ J) pre excess loss κ β 0≤β 0≤κ step

    mean′ : Shape.Mean {Ω} R (Hd.Hyps B c e b κ w m′ J) pre excess loss κ β
    mean′ = shape-mean {Ω} R (Hd.Hyps B c e b κ w m′ J) pre excess loss κ β 0≤β 0≤κ step

  hidden-high-probability-from : HiddenAt → ∀ B c e b κ w m′ J → Hd.HiddenHighProbability B c e b κ w m′ J
  hidden-high-probability-from = high-probability′

  hidden-mean-from : HiddenAt → ∀ B c e b κ w m′ J → Hd.HiddenMean B c e b κ w m′ J
  hidden-mean-from = mean′
