{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A Gaussian with unknown mean θ, and its unknown variance profiled out:
-- statements, as types, for Stats.Pairs.ProfileStatements.  The family is
-- that of Stats.Pairs.GaussNuisanceStatements, and now
--
--   Tied        e^{−2b} = τ, so e^{−b} is σ⁻¹ but for a constant factor:
--               the Gaussian density
--   AllScales   b takes every value, so every variance σ² > 0 occurs
--
--   GaussProfileMinimal   then the profile likelihood ratios of θ determine
--                         Σx and Σx², at every size
--   GaussProfileSums      so an embedder that is profile sufficient at one
--                         size M ≥ 2m has the sums of x and x² in its sums,
--                         at every size
--   GaussProfileJoint     and it is sufficient for (θ , ψ), at every size
--   GaussProfileExample   the hypotheses can be met
--
-- Route to GaussProfileMinimal: with S(θ) = Σ(xᵢ − θ)² the likelihood is
-- e^{−S(θ) e^{−2b} − N b}.  Replacing b by b + d, where S(θ₀) = e^{2d} S(θ₁),
-- turns that at θ₁ into that at θ₀ times a constant, so the two suprema over
-- b differ by the factor e^{−N d}; no supremum is computed.  Where both
-- S(θ) are positive the suprema are positive and finite, and equal ratios
-- of profiles give S(θ₀) S′(θ₁) = S(θ₁) S′(θ₀).  Two quadratics in θ with
-- the same leading coefficient N ≥ 1 that satisfy this are equal.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussProfileStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _≤_; _+_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; signedRing)
open OmegaSemiring A using (0#; _≈_)
open SgLinAlg signedRing using (Vec)
open ExpWeight lem₁ using (atSg; expWT)
open SignedTest lem₁ using (SgT; FinT; _+T_; -T_; at⁺; at⁻)
open NuisanceStatements lem₁ using (Pt)
open Hom

open import Stats.Pairs.Affine lem₁ using (ChainConnected)
open import Stats.Pairs.CorollaryStatements lem₁ using (EverySize)
open import Stats.Pairs.GaussNuisanceStatements lem₁ using (module Family; Unbounded; powers)
open import Stats.Pairs.MarginalStatements lem₁ using (SumsDetermine)
open import Stats.Pairs.ProfileStatements lem₁ using (ProfileSufficientAt; ProfileMinimalAt)
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox)

module _ {Ψ : QBS S} where

  Tied : (rate base : SgT Ψ) → Set₁
  Tied rate base = ∀ ψ →
    (at⁺ {Ψ} rate ψ ≈ map (expWT {Ψ} (-T (base +T base))) ⟨$⟩ ψ) × (at⁻ {Ψ} rate ψ ≈ 0#)

  AllScales : (base : SgT Ψ) → FinT base → Set₁
  AllScales base finbase = ∀ (s : Sg) → Σ[ ψ ∈ Pt Ψ ] atSg base finbase ψ ≃ s

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) {e} {D : Set e} (value : D → Sg) where

  private
    module G = Family {Θ} {Ψ} loc rate base

    stat : D → Vec 2
    stat x = powers (value x)

    fη = G.finη finloc finrate finbase
    fA = G.finA finloc finrate finbase

  GaussProfileMinimal : Set (lsuc 0ℓ ⊔ˡ e)
  GaussProfileMinimal = Unbounded {Θ} loc finloc → Tied {Ψ} rate base → AllScales {Ψ} base finbase →
    ∀ N → ProfileMinimalAt {Θ} {Ψ} G.η G.A-stat fη fA stat stat N

  GaussProfileSums : ∀ {n} → ℕ → (D → Vec n) → Set (lsuc 0ℓ ⊔ˡ e)
  GaussProfileSums m tω = Unbounded {Θ} loc finloc → Tied {Ψ} rate base → AllScales {Ψ} base finbase →
    1 ≤ m → TupleBox m tω → ChainConnected tω → ∀ {M} → m + m ≤ M →
    ProfileSufficientAt {Θ} {Ψ} G.η G.A-stat fη fA stat tω M → SumsDetermine tω stat

  GaussProfileJoint : ∀ {n} → ℕ → (D → Vec n) → Set (lsuc 0ℓ ⊔ˡ e)
  GaussProfileJoint m tω = Unbounded {Θ} loc finloc → Tied {Ψ} rate base → AllScales {Ψ} base finbase →
    1 ≤ m → TupleBox m tω → ChainConnected tω → ∀ {M} → m + m ≤ M →
    ProfileSufficientAt {Θ} {Ψ} G.η G.A-stat fη fA stat tω M →
    EverySize {_×Q_ S Θ Ψ} G.η G.A-stat fη fA stat tω

-- The hypotheses can be met: a space of means, and one of nuisances.
GaussProfileExample : Set₂
GaussProfileExample =
  (Σ[ Θ ∈ QBS S ] Σ[ loc ∈ SgT Θ ] Σ[ finloc ∈ FinT {Θ} loc ] Unbounded {Θ} loc finloc) ×
  (Σ[ Ψ ∈ QBS S ] Σ[ rate ∈ SgT Ψ ] Σ[ finrate ∈ FinT {Ψ} rate ] Σ[ base ∈ SgT Ψ ] Σ[ finbase ∈ FinT {Ψ} base ]
    Tied {Ψ} rate base × AllScales {Ψ} base finbase)
