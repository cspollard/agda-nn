{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bounds at size N for random training (UAT.md, B14): the shape of
-- the statements, with a nuisance that training does not see
-- (Stats.Pairs.RandomHiddenStatements) and without one
-- (Stats.Pairs.RandomJoinedStatements).
--
-- ω is one run of training (Stats.Pairs.RandomStatements), R its law.  The
-- embedder tω, its pool T, the heads h (on small sets) and q (at size N),
-- the posterior r given the pool and the divergences depend on ω.  The
-- model, the law Q of the small training sets and the law P of the data
-- sets of size N do not.
--
--   pre ω      the loss on small sets: ∫ kl dQ with a nuisance, and without
--              one its excess over the least loss with k outputs
--   excess ω   E KL(r ‖ q), the excess loss at size N
--   loss ω     E KL(p ‖ q), what is wanted
--
-- The hypotheses on the trained network (Hyps ω: posterior masses, balls,
-- box, chains) hold off a weight of integral ≤ v.  All constants in them
-- are the same for every run.
--
--   HighProbability   if ∫ pre dR ≤ K₁ and ∫ excess dR ≤ K₂, then for r₁ κ ≥ 1
--                     and r₂ τ ≥ 1, off a weight of integral at most
--                     v + r₁ K₁ + r₂ K₂:  loss ω ≤ β + τ
--   Mean              if almost surely Hyps ω and pre ω ≤ κ:
--                     ∫ loss dR ≤ β + K₂
--
-- The proofs are in Stats.Pairs.RandomFinal.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.RandomFinalStatements (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _*_; 1#) renaming (_≤_ to _≤ᶜ_; _+_ to _⊞_)
open Bounded A using (Sg; _*S_; 0S)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)


open import Stats.Pairs.LossBase lem₁ using (nn)
open import Stats.Pairs.RandomStatements lem₁ using (Weight; Off; Rare; AlmostSurely; Total; Within)
open import Stats.Pairs.SplitStatements lem₁ using (Logs; Density; KLIs; pull)

------------------------------------------------------------------------
-- the shape of the two theorems, for any hypotheses Hyps on a run

module Shape {Ω : QBS S} (R : C.Pre (XW Ω)) {g} (Hyps : Pt Ω → Set g) (pre excess loss : Weight {Ω} R)
             (κ β : Sg) where

  HighProbability : Set (lsuc 0ℓ ⊔ˡ g)
  HighProbability = ∀ v r₁ K₁ r₂ K₂ τ → 0S ≤F v → 0S ≤F r₁ → 0S ≤F K₁ → 0S ≤F r₂ → 0S ≤F K₂ → 0S ≤F τ →
    1# ≤ᶜ (nn r₁ * nn κ) → 1# ≤ᶜ (nn r₂ * nn τ) →
    ∀ W₀ → Rare {Ω} R W₀ v → Off {Ω} R W₀ Hyps → Rare {Ω} R pre K₁ → Rare {Ω} R excess K₂ →
    Σ[ W ∈ Weight {Ω} R ] ((∫ᴹ {Ω} R W ≤ᶜ ((nn v ⊞ nn (r₁ *S K₁)) ⊞ nn (r₂ *S K₂))) ×
      Off {Ω} R W (Within {Ω} R loss excess β τ))

  Mean : Set (lsuc 0ℓ ⊔ˡ g)
  Mean = ∀ K₂ → 0S ≤F K₂ → Total {Ω} R →
    AlmostSurely {Ω} R (λ ω → Hyps ω × ((map pre ⟨$⟩ ω) ≤ᶜ nn κ)) → Rare {Ω} R excess K₂ →
    ∫ᴹ {Ω} R loss ≤ᶜ (nn β ⊞ nn K₂)

------------------------------------------------------------------------
-- what a run ends with, at size N

module _ {Ω 𝒳 𝒵 : QBS S} (R : C.Pre (XW Ω)) (P : C.Pre (XW 𝒳)) {n : ℕ} (T : Pt Ω → Hom S 𝒳 𝒵)
         (p : Logs {n} 𝒳) (r q : Pt Ω → Logs {n} 𝒵) (excess loss : Weight {Ω} R) where

  Divergences : Set₁
  Divergences = ∀ ω → Density {n} {𝒵} (q ω) ×
    (Σ[ krq ∈ Hom S 𝒳 WQ ] (KLIs {n} {𝒳} (pull {n} (T ω) (r ω)) (pull {n} (T ω) (q ω)) krq ×
       ((map excess ⟨$⟩ ω) ≈ ∫ᴹ {𝒳} P krq))) ×
    (Σ[ kpq ∈ Hom S 𝒳 WQ ] (KLIs {n} {𝒳} p (pull {n} (T ω) (q ω)) kpq ×
       ((map loss ⟨$⟩ ω) ≈ ∫ᴹ {𝒳} P kpq)))
