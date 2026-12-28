{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- One bound at size N for networks with a given number of outputs: the
-- statements.  They are JoinedFinal of Stats.Pairs.FinalStatements with the
-- loss compared to that of networks only (Stats.Pairs.NetworkRatesStatements).
--
--   NearLeastNet D k κ kl   the mean loss ∫ kl on pairs is at most β + κ,
--                       for every β that is possible for a network with
--                       activation σ, depth D and k outputs, with any head.
--                       Weaker than NearLeast, which allows every embedder
--   JoinedNetAt D k ε   if so and 64 ((2ε)² + κ) < c η² m, then
--                       E KL(p ‖ q) ≤ (N C_J (2η))² + κN
--   GridNetFinal        this holds for k = (1 + m)ᵈ, any depth ≥ 1 and
--                       ε = L h, h = 1/(1 + m), for s L-Lipschitz in d
--                       coordinates of the parameter
--   HatNetFinal         and for ReLU, data in [0, 1]ᵖ, s L-Lipschitz in
--                       them, k = (2 + m)ᵖ and depth 1 + p
--
-- As before the width is not bounded, and that training comes within κ is a
-- hypothesis.  The proofs are in Stats.Pairs.NetworkFinal.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NetworkFinalStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Product.Base using (Σ-syntax; proj₁)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

open import QBS.Core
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
open OmegaSemiring A using (_≤_)
open Bounded A using (Sg; _+S_; _*S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open GridStatements lem₁ using (InCube; Mesh; coords; LipschitzΘ; LipschitzD)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L′)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)

open import UAT.Act.Base F L′ using (NonPoly)
open import UAT.Act.Continuity F L′ using (LocallyUC)
open import UAT.Net.Deep F L′ using (Deep)
open import UAT.Net.Shallow F L′ using (relu)
open import UAT.Pairs.SmallStatements F L′ isNaturalExp using (sixtyfour)

open import Stats.Pairs.LossBase lem₁ using (nn)
open import Stats.Pairs.FinalStatements lem₁ using (PairKL; PairTraining; ChainFinal)
open import Stats.Pairs.Inputs lem₁ using (Input)
open import Stats.Pairs.NetworkRatesStatements lem₁ using (outputs; ContinuousData)

module _ {p : ℕ} {a b : Vec p} {Θ : QBS S} (s : Input a b → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg) (σ : Sg → Sg) where

  PossibleNet : ℕ → ℕ → Sg → Set₁
  PossibleNet D k β = Σ[ net ∈ Deep p D k ] Σ[ g ∈ (Vec k → Fin n → Sg) ] PairKL s fin θs α (outputs σ net) g β

  NearLeastNet : ∀ {𝒫 : QBS S} (Q : C.Pre (XW 𝒫)) → ℕ → ℕ → Sg → Hom S 𝒫 WQ → Set₁
  NearLeastNet {𝒫} Q D k κ kl = ∀ β → PossibleNet D k β → ∫ᴹ {𝒫} Q kl ≤ nn (β +S κ)

  module _ {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → Input a b) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳))
           (d′ : ℕ) (tω : Input a b → Vec (suc d′)) (θ₀ : Pt Θ)
           (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
           (𝒫 : QBS S) (x₁ x₂ : Pt 𝒫 → Input a b)
           (Aᵗ Bᵗ : Fin n → SgT 𝒫) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i))
           (Q : C.Pre (XW 𝒫)) where

    JoinedNetAt : ℕ → ℕ → Sg → Set₁
    JoinedNetAt D k ε = ∀ c η m κ kl →
      PairTraining s fin θs α d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q c η m kl →
      0S ≤F κ → NearLeastNet {𝒫} Q D k κ kl →
      (sixtyfour *S (((ε +S ε) *S (ε +S ε)) +S κ)) <S (c *S ((η *S η) *S m)) →
      ChainFinal s fin θs α sets T P d′ tω θ₀ (η +S η)

    GridNetFinal : Set₁
    GridNetFinal = LocallyUC σ → NonPoly σ → ContinuousData {a = a} {b} s fin →
      ∀ {d} (cᵗ : Fin d → SgT Θ) (fc : FinTs cᵗ) → InCube (coords {Θ} cᵗ fc) →
      ∀ L → LipschitzΘ s fin (coords {Θ} cᵗ fc) L → ∀ m mesh → Mesh m mesh →
      ∀ D → JoinedNetAt (suc D) (suc m ^ d) (L *S mesh)

module _ {p : ℕ} {Θ : QBS S} (s : Input {p} (λ _ → 0S) (λ _ → 1S) → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
         {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → Input {p} (λ _ → 0S) (λ _ → 1S)) (T : Hom S 𝒳 𝒵)
         (P : C.Pre (XW 𝒳)) (d′ : ℕ) (tω : Input {p} (λ _ → 0S) (λ _ → 1S) → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
         (𝒫 : QBS S) (x₁ x₂ : Pt 𝒫 → Input {p} (λ _ → 0S) (λ _ → 1S))
         (Aᵗ Bᵗ : Fin n → SgT 𝒫) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i))
         (Q : C.Pre (XW 𝒫)) where

  HatNetFinal : Set₁
  HatNetFinal = ∀ L → LipschitzD {Θ = Θ} s fin proj₁ L → ∀ m mesh → Mesh m mesh →
    JoinedNetAt s fin θs α relu sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q
      (suc p) (suc (suc m) ^ p) (L *S mesh)
