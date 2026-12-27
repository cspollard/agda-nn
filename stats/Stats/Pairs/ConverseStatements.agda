{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The "only if" direction of Corollary 2 of the PAIRS paper is false when a
-- nuisance is integrated out.  Statements, as types.
--
-- The model: the data x, given (θ , ψ), are Gaussian with mean θψ and
-- variance 1/2, so relative to e^{−x²} dx the density is
-- exp(2θψ x − θ²ψ²).  The nuisance ψ is a Boolean, meaning 1 or 2, with one
-- point mass at each.  The statistic of one datum is x itself.
--
--   Sufficient      Σx is sufficient for θ at every size
--   Minimal         and minimal, if θ takes values x₀ > 0 and x₁ ≥ 2 x₀
--   NoFamily        but at no size N ≥ 2 is the marginal likelihood an
--                   exponential family, with any statistic s, if there are
--                   data with the values 0, u and 2u
--   Counterexample  all three, for one closed model
--
-- The proofs are in Stats.Pairs.ConverseMinimal, ConverseFamily and
-- ConverseExample.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.ConverseStatements (lem₁ : LEM₁) where

open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

private
  A = Lebesgue.A (lemOf lem₁)

open OmegaSemiring A using (1#; _+_)
open Bounded A using (Sg; _≃_; _+S_; 0S; signedRing)
open SgLinAlg signedRing using (Vec)
open ExpWeight lem₁ using (atSg)
open Weights (lemOf lem₁) using (WQ)
open SignedOrderTotal lem₁ using (_<S_; _≤S_)
open SignedTest lem₁ using (SgT; FinT; FinTs; _+T_; _*T_; _∘T_; fromW; FinT-+T; FinT-∘T)
open NuisanceStatements lem₁ using (Pt)
open PosteriorContrast lem₁ using (pairPrior)
open BoolOn S using (BoolQ; trueQ; falseQ; ifQ)

open import Stats.Pairs.GaussNuisanceStatements lem₁ using (FinT-*T)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior; times; MarginalSufficientAt; MarginalMinimalAt)
open import Stats.Pairs.MinimalStatements lem₁ using (MarginalFamilyAt)

------------------------------------------------------------------------
-- The nuisance

-- 1 or 2
ψ-test : SgT BoolQ
ψ-test = fromW (ifQ {WQ} 1# (1# + 1#))

ψ-prior : Prior BoolQ
ψ-prior = pairPrior {BoolQ} trueQ falseQ

------------------------------------------------------------------------
-- The model

module Model {Θ : QBS S} (loc : SgT Θ) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ BoolQ

    θT ψT : SgT ΘΨ
    θT = loc ∘T fstQ S {Θ} {BoolQ}
    ψT = ψ-test ∘T sndQ S {Θ} {BoolQ}

  -- 2θψ
  η : Fin 1 → SgT ΘΨ
  η _ = (θT *T ψT) +T (θT *T ψT)

  -- θ²ψ²
  A-stat : SgT ΘΨ
  A-stat = (θT *T ψT) *T (θT *T ψT)

  module _ (finloc : FinT loc) (finψ : FinT ψ-test) where

    private
      finθψ : FinT (θT *T ψT)
      finθψ = FinT-*T {f = θT} {ψT} (FinT-∘T {f = loc} (fstQ S {Θ} {BoolQ}) finloc)
        (FinT-∘T {f = ψ-test} (sndQ S {Θ} {BoolQ}) finψ)

    finη : FinTs η
    finη _ = FinT-+T {f = θT *T ψT} {θT *T ψT} finθψ finθψ

    finA : FinT A-stat
    finA = FinT-*T {f = θT *T ψT} {θT *T ψT} finθψ finθψ

------------------------------------------------------------------------
-- The statements

module _ {Θ : QBS S} (loc : SgT Θ) (finloc : FinT loc) (finψ : FinT ψ-test)
  {e} {D : Set e} (value : D → Sg) where

  private
    module M = Model {Θ} loc

    fη = M.finη finloc finψ
    fA = M.finA finloc finψ

    x : Pt Θ → Sg
    x θ = atSg loc finloc θ

  stat : D → Vec 1
  stat d _ = value d

  -- two values of θ: x₀ > 0 and x₁ ≥ 2 x₀
  Spread₂ : Pt Θ → Pt Θ → Set₁
  Spread₂ θ₀ θ₁ = (0S <S x θ₀) × ((x θ₀ +S x θ₀) ≤S x θ₁)

  Sufficient : Set (lsuc 0ℓ ⊔ˡ e)
  Sufficient = ∀ N →
    MarginalSufficientAt {Θ} {BoolQ} M.η M.A-stat fη fA stat (times {Θ} {BoolQ} ψ-prior) stat N

  Minimal : Set (lsuc 0ℓ ⊔ˡ e)
  Minimal = ∀ θ₀ θ₁ → Spread₂ θ₀ θ₁ → ∀ N →
    MarginalMinimalAt {Θ} {BoolQ} M.η M.A-stat fη fA stat (times {Θ} {BoolQ} ψ-prior) stat N

  NoFamily : Set (lsuc 0ℓ ⊔ˡ e)
  NoFamily = ∀ θ₀ θ₁ → Spread₂ θ₀ θ₁ →
    ∀ (d₀ d₁ d₂ : D) (u : Sg) → 0S <S u → value d₀ ≃ 0S → value d₁ ≃ u → value d₂ ≃ (u +S u) →
    ∀ N → 2 ≤ N → ∀ (j : ℕ) (η′ : Pt Θ → Vec j) (s : D → Vec j) (A′ : Pt Θ → Sg) →
    MarginalFamilyAt {Θ} {BoolQ} M.η M.A-stat fη fA stat ψ-prior {j} η′ s A′ N → ⊥

------------------------------------------------------------------------
-- A closed example

Counterexample : Set₂
Counterexample =
  Σ[ Θ ∈ QBS S ] Σ[ loc ∈ SgT Θ ] Σ[ finloc ∈ FinT {Θ} loc ] Σ[ finψ ∈ FinT {BoolQ} ψ-test ]
  Σ[ D ∈ Set₁ ] Σ[ value ∈ (D → Sg) ]
    Sufficient {Θ} loc finloc finψ value ×
    (Σ[ θ₀ ∈ Pt Θ ] Σ[ θ₁ ∈ Pt Θ ] Spread₂ {Θ} loc finloc finψ value θ₀ θ₁) ×
    Minimal {Θ} loc finloc finψ value ×
    NoFamily {Θ} loc finloc finψ value ×
    (Σ[ d₀ ∈ D ] Σ[ d₁ ∈ D ] Σ[ d₂ ∈ D ] Σ[ u ∈ Sg ]
       (0S <S u) × (value d₀ ≃ 0S) × (value d₁ ≃ u) × (value d₂ ≃ (u +S u)))
