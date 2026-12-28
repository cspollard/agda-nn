{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N for random training, with a nuisance that training
-- does not see (UAT.md, B14): Stats.Pairs.RandomHidden with hidden-final
-- put in at every run.
--
--   hidden-high-probability, hidden-mean
--                  the statements of Stats.Pairs.RandomHiddenStatements
--
-- A module of its own, as RandomHidden is close to the limit on the heap.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.RandomHiddenFinal (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open Bounded A using (Sg; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (module C; XW)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.Hidden lem₁ using (hidden-final)
open import Stats.Pairs.RandomHidden lem₁ using (hidden-high-probability-from; hidden-mean-from)
open import Stats.Pairs.RandomStatements lem₁ using (Weight)
open import Stats.Pairs.SplitStatements lem₁ using (Logs)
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

  hidden-high-probability : ∀ B c e b κ w m′ J → Hd.HiddenHighProbability B c e b κ w m′ J
  hidden-high-probability = hidden-high-probability-from η A-stat finη finA ρ α t ℓᴹ ℓᴺ draws Q sets P R d′ tω h T kl p r q pre excess loss
    (λ ω → hidden-final η A-stat finη finA ρ α t d′ (tω ω) ℓᴺ sets (T ω) P ℓᴹ (h ω) 𝒯 draws Q)

  hidden-mean : ∀ B c e b κ w m′ J → Hd.HiddenMean B c e b κ w m′ J
  hidden-mean = hidden-mean-from η A-stat finη finA ρ α t ℓᴹ ℓᴺ draws Q sets P R d′ tω h T kl p r q pre excess loss
    (λ ω → hidden-final η A-stat finη finA ρ α t d′ (tω ω) ℓᴺ sets (T ω) P ℓᴹ (h ω) 𝒯 draws Q)
