{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- What the distance Near of Upstream.Field.Distance gives for measures: the
-- statements.
--
--   HasMarginal ρ E   the integral of e^{E (i , ψ)} over ψ ~ ρ i has a
--                     finite logarithm l i, at every i
--   MarginalTopical   E ↦ l is monotone and commutes with constants, so by
--                     topical-near integrating ψ out does not expand Near
--   KLLoss, KLFinal   the one step that is not linear, taken once at the
--                     end: if at every data set x the joint log-weights
--                     J x are within e of what a head can compute from the
--                     pool T x, then E KL(p ‖ r) ≤ e² × the mass of P, and
--                     for P of mass 1 E KL(p ‖ q) ≤ e² + κN
--
-- The proofs are in Stats.Pairs.Distance; Stats.Pairs.DistanceFinal has the
-- bound for a nearly exponential family from them.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.MetricStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _*_; 1#)
open Bounded A using (Sg; _+S_; _*S_; 0S)
open ExpWeight lem₁ using (expW)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)

open import Upstream.Field.Distance F L using (Near; IsTopical)

open import Stats.Pairs.AverageFreeBase lem₁ using (val)
open import Stats.Pairs.LossBase lem₁ using (nn)
open import Stats.Pairs.SplitStatements lem₁ using (Logs; Density; Normal; KLIs; Finite; pull; PoolPosterior)

------------------------------------------------------------------------
-- Integrating the nuisance out

module _ {Ψ : QBS S} {n : ℕ} (ρ : Fin n → C.Pre (XW Ψ)) where

  HasMarginal : (Fin n × Pt Ψ → Sg) → Set₁
  HasMarginal E = Σ[ l ∈ (Fin n → Sg) ] (∀ i → Σ[ f ∈ Hom S Ψ WQ ]
    ((∀ ψ → (map f ⟨$⟩ ψ) ≈ expW (E (i , ψ))) × (∫ᴹ {Ψ} (ρ i) f ≈ expW (l i))))

  MarginalTopical : Set₁
  MarginalTopical = IsTopical HasMarginal (λ _ → proj₁)

------------------------------------------------------------------------
-- From the distance to the divergence

module _ {n : ℕ} {𝒳 𝒵 : QBS S} (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳))
         (J : Logs {n} 𝒳) (lin : Logs {n} 𝒵) (e : Sg) where

  Computable : Set₁
  Computable = ∀ (x : Pt 𝒳) → Near e (λ i → val (J i) x) (λ i → val (lin i) (map T ⟨$⟩ x))

  KLLoss KLFinal : Set₁
  KLLoss = Computable → Fin n → Finite {n} T P → ∀ (p : Logs {n} 𝒳) (r : Logs {n} 𝒵) →
    Density {n} {𝒳} p → Density {n} {𝒵} r → PoolPosterior {n} T P p r → Normal {n} {𝒳} J p →
    ∀ kpr → KLIs {n} {𝒳} p (pull {n} T r) kpr →
    ∫ᴹ {𝒳} P kpr ≤ (nn (e *S e) * ∫ᴹ {𝒳} P (constW {𝒳} 1#))
  KLFinal = Computable → Fin n → ∫ᴹ {𝒳} P (constW {𝒳} 1#) ≈ 1# → ∀ (p : Logs {n} 𝒳) (r : Logs {n} 𝒵) →
    Density {n} {𝒳} p → Density {n} {𝒵} r → PoolPosterior {n} T P p r → Normal {n} {𝒳} J p →
    ∀ (q : Logs {n} 𝒵) → Density {n} {𝒵} q →
    ∀ krq → KLIs {n} {𝒳} (pull {n} T r) (pull {n} T q) krq →
    ∀ κN → 0S ≤F κN → ∫ᴹ {𝒳} P krq ≤ nn κN →
    ∀ kpq → KLIs {n} {𝒳} p (pull {n} T q) kpq → ∫ᴹ {𝒳} P kpq ≤ nn ((e *S e) +S κN)
