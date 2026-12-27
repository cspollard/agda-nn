{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The model of Stats.Pairs.ConverseStatements: at no size N ≥ 2 is the
-- marginal likelihood an exponential family, with any statistic.
--
--   no-family   : NoFamily
--
-- Route.  Take the data (x , y , d₀ , … , d₀), with x, y among d₀, d₁, d₂.
-- The sum of the data is value x + value y.  In a family the ratio of the
-- marginal likelihoods at θ₁ and θ₀ is e^{w x + w y + K}, with
-- w d = (η′ θ₁ − η′ θ₀) · s d and K the same for all x, y: h cancels.  In the
-- model it is G₁(S) / G₀(S) (Stats.Pairs.ConverseMinimal, marg-G).  no-ratio
-- (Stats.Pairs.ConverseAlg) excludes this.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.ConverseFamily (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; s≤s)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPostAlg using (module ExpFamilyPostAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open Bounded A using (Sg; ι; _≃_; _+S_; _*S_; -S_; 0S; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong)
open SgLinAlg signedRing using (Vec; _·_; _+V_; Σ; Σ-cong; Σ-0)
open ExpFamAlg signedRing using (sumV)
open ExpFamilyPostAlg signedRing using (·-+V)
open ExpWeight lem₁ using (atSg)
open SFinite lem using (TQ)
open SignedTest lem₁ using (FinT; SgT)
open NuisanceStatements lem₁ using (Pt; marg)
open PosteriorContrast lem₁ using (pairPrior)
open BoolOn S using (BoolQ; constQ)

open import Stats.Pairs.ConverseAlg lem₁
open import Stats.Pairs.ConverseMinimal lem₁ using (lik; Σx; φ; c; c′; marg-fin; marg-G)
open import Stats.Pairs.ConverseStatements lem₁
open import Stats.Pairs.MarginalStatements lem₁ using (Prior; times)

private
  module R = CommutativeRing signedRing

  +0 : ∀ a b → b ≃ 0S → (a +S b) ≃ a
  +0 a b h = ≃-trans (+S-cong (≃-refl {a}) h) (R.+-identityʳ a)

module _ {Θ : QBS S} (loc : SgT Θ) (finloc : FinT loc) (finψ : FinT ψ-test)
  {e} {D : Set e} (value : D → Sg) where

  private
    module M = Model {Θ} loc

    fη = M.finη finloc finψ
    fA = M.finA finloc finψ

    st : D → Vec 1
    st = stat {Θ} loc finloc finψ value

    κ : Hom S Θ (TQ BoolQ)
    κ = constQ {Θ} {TQ BoolQ} ψ-prior

  no-family : NoFamily {Θ} loc finloc finψ value
  no-family θ₀ θ₁ (0<x₀ , 2x₀≤x₁) d₀ d₁ d₂ u 0<u v₀ v₁ v₂ (suc (suc m)) (s≤s (s≤s _)) j η′ s A′ fam =
    no-ratio (ϕ θ₀) (ϕ θ₁) (proj₁ spread) (proj₂ spread)
      (c₀ θ₀) (c₁ θ₀) (c₀ θ₁) (c₁ θ₁) u 0<u (w d₀) (w d₁) (w d₂) K
      (pair d₀ d₀ 0S (≃-trans (+S-cong v₀ v₀) (+0 0S 0S ≃-refl)))
      (pair d₁ d₀ u (≃-trans (+S-cong v₁ v₀) (+0 u 0S ≃-refl)))
      (pair d₁ d₁ (u +S u) (+S-cong v₁ v₁))
      (pair d₂ d₀ (u +S u) (≃-trans (+S-cong v₂ v₀) (+0 (u +S u) 0S ≃-refl)))
      (pair d₂ d₁ ((u +S u) +S u) (+S-cong v₂ v₁))
    where
    N : ℕ
    N = suc (suc m)

    ϕ c₀ c₁ : Pt Θ → Sg
    ϕ = φ {Θ} loc finloc finψ value
    c₀ = c {Θ} loc finloc finψ value N
    c₁ = c′ {Θ} loc finloc finψ value N

    spread = doubled (atSg loc finloc θ₀) (atSg loc finloc θ₁) 0<x₀ 2x₀≤x₁

    μ : Prior (_×Q_ S Θ BoolQ)
    μ = times {Θ} {BoolQ} ψ-prior (pairPrior {Θ} θ₀ θ₁)

    -- η′ θ · v, additive in v
    l : Pt Θ → Vec j → Sg
    l θ v = v · η′ θ

    R : Vec j
    R i = Σ m (λ _ → s d₀ i)

    w : D → Sg
    w d = l θ₁ (s d) +S -S (l θ₀ (s d))

    K : Sg
    K = (l θ₁ R +S -S (l θ₀ R)) +S (A′ θ₀ +S -S (A′ θ₁))

    module _ (x y : D) where

      xs : Fin N → D
      xs zero          = x
      xs (suc zero)    = y
      xs (suc (suc _)) = d₀

      total : Σx {Θ} loc finloc finψ value xs ≃ (value x +S value y)
      total = +S-cong (≃-refl {value x}) (+0 (value y) _ (≃-trans (Σ-cong m (λ _ → v₀)) (Σ-0 m)))

      exponent : Pt Θ → Sg
      exponent θ = (η′ θ · sumV (λ i → s (xs i))) +S -S (A′ θ)

      apart : ∀ θ → exponent θ ≃ ((l θ (s x) +S (l θ (s y) +S l θ R)) +S -S (A′ θ))
      apart θ = +S-cong
        (≃-trans (Σ-cong j (λ i → R.*-comm (η′ θ i) (sumV (λ a → s (xs a)) i)))
          (≃-trans (·-+V (s x) (s y +V R) (η′ θ))
            (+S-cong (≃-refl {l θ (s x)}) (·-+V (s y) R (η′ θ)))))
        (≃-refl { -S (A′ θ)})

      h = proj₁ (fam xs)
      h-fin = proj₂ (proj₁ (proj₂ (fam xs)))

      scaled : ∀ θ → G (ϕ θ) (c₀ θ) (c₁ θ) (Σx {Θ} loc finloc finψ value xs) ≃ (ι h-fin *S _)
      scaled θ = ≃-trans (≃-sym (marg-G {Θ} loc finloc finψ value μ xs θ))
        (ι-scaled (marg {Θ} {BoolQ} κ (lik {Θ} loc finloc finψ value μ xs) θ)
          (marg-fin {Θ} loc finloc finψ value μ xs θ) h h-fin (exponent θ) (proj₂ (proj₂ (fam xs)) μ θ))

      pair : ∀ S → (value x +S value y) ≃ S →
        Ratio (ϕ θ₀) (ϕ θ₁) (c₀ θ₀) (c₁ θ₀) (c₀ θ₁) (c₁ θ₁) S ((w x +S w y) +S K)
      pair S eS = ≃-trans (≃-sym (G-cong (ϕ θ₁) (c₀ θ₁) (c₁ θ₁) at-S))
        (≃-trans at-data (R.*-congʳ (G-cong (ϕ θ₀) (c₀ θ₀) (c₁ θ₀) at-S)))
        where
        at-S : Σx {Θ} loc finloc finψ value xs ≃ S
        at-S = ≃-trans total eS

        difference : (exponent θ₁ +S -S (exponent θ₀)) ≃ ((w x +S w y) +S K)
        difference = ≃-trans (+S-cong (apart θ₁) (R.-‿cong (apart θ₀)))
          (split-data (l θ₁ (s x)) (l θ₁ (s y)) (l θ₁ R) (A′ θ₁) (l θ₀ (s x)) (l θ₀ (s y)) (l θ₀ R) (A′ θ₀))

        at-data = quotient _ _ _ (exponent θ₀) (exponent θ₁) ((w x +S w y) +S K) (scaled θ₀) (scaled θ₁) difference
