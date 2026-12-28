{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N for random training, with a nuisance that training
-- does not see (UAT.md, B14): the statements.  Shape and Divergences of
-- Stats.Pairs.RandomFinalStatements, for the hypotheses of hidden-final:
--
--   β = (N H C_J w / m)², under 64 κ < c e² b
--
-- pre ω = ∫ kl dQ is the loss on small sets.  The proofs are in
-- Stats.Pairs.RandomHidden and RandomHiddenFinal.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.RandomHiddenStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _+_) renaming (_≤_ to _≤ℕ_)
open import Data.Product.Base using (_×_)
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
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; 1#)
open Bounded A using (Sg; _+S_; _*S_; 0S; signedRing)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (scaleA)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)

open import UAT.Pairs.SmallStatements F L isNaturalExp using (sixtyfour)
open import UAT.Pairs.TuplesStable F L using (tupleEps)

open import Stats.Pairs.RandomStatements lem₁ using (Weight)
open import Stats.Pairs.SplitStatements lem₁ using (Logs)

open import Stats.Pairs.RandomFinalStatements lem₁ using (module Shape; Divergences)

------------------------------------------------------------------------
-- with a nuisance that training does not see

import Stats.Pairs.HiddenStatements lem₁ as H

module Hidden {Ψ : QBS S} {n k : ℕ}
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

  -- the constants: H bounds η, and the rest are those of hidden-final
  module _ (B c e b κ w : Sg) (m′ J : ℕ) where

    Model : Set (δ ⊔ˡ lsuc 0ℓ)
    Model = H.Marginals η A-stat finη finA ρ α t ℓᴹ × H.Marginals η A-stat finη finA ρ α t ℓᴺ ×
      H.Bound₁ η A-stat finη finA ρ α t B × H.StrongMinimal η A-stat finη finA ρ α t ℓᴹ (e +S e) w ×
      ((suc m′ + suc m′) ≤ℕ M) × (0S ≤F κ) × ((sixtyfour *S κ) <S (c *S ((e *S e) *S b)))

    Hyps : Pt Ω → Set (δ ⊔ˡ lsuc 0ℓ)
    Hyps ω = H.SetTraining η A-stat finη finA ρ α t d′ (tω ω) ℓᴹ (h ω) 𝒯 draws Q c e b (kl ω) ×
      H.TupleReach η A-stat finη finA ρ α t d′ (tω ω) m′ J

    -- at every run
    Runs : Set₁
    Runs = (∫ᴹ {𝒳} P (constW {𝒳} 1#) ≈ 1#) × Pt 𝒳 × Fin n ×
      (∀ ω → H.PoolCoords η A-stat finη finA ρ α t d′ (tω ω) ℓᴺ sets (T ω) P) ×
      (∀ ω → H.Posteriorsᴺ η A-stat finη finA ρ α t d′ (tω ω) ℓᴺ sets (T ω) P p (r ω)) ×
      Divergences {Ω} {𝒳} {𝒵} R P T p r q excess loss ×
      (∀ ω → (map pre ⟨$⟩ ω) ≈ ∫ᴹ {𝒯} Q (kl ω))

    -- (N H C_J w / m)²
    β : Sg
    β = scaleA N (B *S tupleEps d′ m′ J w) *S scaleA N (B *S tupleEps d′ m′ J w)

    HiddenHighProbability HiddenMean : Set (δ ⊔ˡ lsuc 0ℓ)
    HiddenHighProbability = Model → Runs → Shape.HighProbability {Ω} R Hyps pre excess loss κ β
    HiddenMean            = Model → Runs → Shape.Mean {Ω} R Hyps pre excess loss κ β
