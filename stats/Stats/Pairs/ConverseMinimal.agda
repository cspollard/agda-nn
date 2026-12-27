{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The model of Stats.Pairs.ConverseStatements: Σx is sufficient and minimal
-- for θ at every size.
--
--   marg-pos    the marginal likelihood at θ is positive and finite
--   marg-G      and is G (2θ) c c′ (Σx) (Stats.Pairs.ConverseAlg), with
--               c = −Nθ² and c′ = −4Nθ²
--   sufficient  : Sufficient
--   minimal     : Minimal
--
-- Route.  sufficient: Σx is sufficient for (θ , ψ), hence for θ
-- (joint-marginals).  marg-G: the marginal likelihood is the sum of the
-- likelihoods at ψ = 1 and ψ = 2.  minimal: equal marginal posteriors under
-- the two-point priors give G₀(S) G₁(S′) = G₁(S) G₀(S′) (qbs's
-- posterior-ratio), and same-sum.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.ConverseMinimal (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (module _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Continuous.ExpFamilyPostAlg using (module ExpFamilyPostAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A using (_≈_; _*_; _+_; 0#; refl; sym; trans; +-identityʳ; ≤-+ʳ; ≤-trans; ≤-reflexive; +-cong)
open Bounded A using (Bnd; Sg; finite; ι; ι-*; _≃_; _+S_; _*S_; -S_; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans; mk≃)
open SubSemiring finite using (Is-0; Is-+; Is-*; Is-resp)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (sumV; scaleA)
open ExpFamilyPostAlg signedRing using (expo)
open ExpFamilyPost lem₁ using (module Posteriors)
open ExpWeight lem₁ using (expW; atSg; expW-cong; expW-pos; expW-fin)
open Weights lem using (WQ)
open SFinite lem using (TQ)
open SignedField lem₁ using (ι-cong)
open SignedLog lem₁ using (PosQ)
open SignedTest lem₁ using (FinT; SgT)
open Nuisance lem₁ using (marg-at; posterior-ratio)
open NuisanceStatements lem₁ using (Pt; Positive; marg)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior)
open BoolOn S using (BoolQ; trueQ; falseQ; constQ)
open Hom

open import Stats.Pairs.ConverseAlg lem₁
open import Stats.Pairs.ConverseStatements lem₁
open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.Example lem₁ using (sums-sufficient)
open import Stats.Pairs.Marginal lem₁ using (joint-marginals)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior; times)

module _ {Θ : QBS S} (loc : SgT Θ) (finloc : FinT loc) (finψ : FinT ψ-test)
  {e} {D : Set e} (value : D → Sg) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ BoolQ

    module M = Model {Θ} loc

    fη = M.finη finloc finψ
    fA = M.finA finloc finψ

    st : D → Vec 1
    st = stat {Θ} loc finloc finψ value

    κ : Hom S Θ (TQ BoolQ)
    κ = constQ {Θ} {TQ BoolQ} ψ-prior

    x : Pt Θ → Sg
    x θ = atSg loc finloc θ

    ψv : _ → Sg
    ψv ψ = atSg ψ-test finψ ψ

    n : ℕ → Sg
    n N = scaleA N 1S

  lik : Prior ΘΨ → ∀ {N} → (Fin N → D) → Hom S ΘΨ WQ
  lik μ xs = likelihood {ΘΨ} M.η M.A-stat fη fA st μ xs

  Σx : ∀ {N} → (Fin N → D) → Sg
  Σx xs = sumV (λ i → st (xs i)) zero

  φ : Pt Θ → Sg
  φ θ = x θ +S x θ

  c c′ : ℕ → Pt Θ → Sg
  c  N θ = -S (n N *S (x θ *S x θ))
  c′ N θ = -S (n N *S (φ θ *S φ θ))

  private
    -- the values of ψ, η and A (each is checked on its own: in the exponent
    -- as a whole the check unfolds the cuts)
    ψ-true : ψv trueQ ≃ 1S
    ψ-true = mk≃ 0# Is-0 refl

    ψ-false : ψv falseQ ≃ (1S +S 1S)
    ψ-false = mk≃ 0# Is-0 (+-cong (+-cong refl (+-identityʳ 0#)) refl)

    η-at : ∀ θ ψ → atSg (M.η zero) (fη zero) (θ , ψ) ≃ ((x θ *S ψv ψ) +S (x θ *S ψv ψ))
    η-at θ ψ = ≃-refl

    A-at : ∀ θ ψ → atSg M.A-stat fA (θ , ψ) ≃ ((x θ *S ψv ψ) *S (x θ *S ψv ψ))
    A-at θ ψ = ≃-refl

    module _ (μ : Prior ΘΨ) {N : ℕ} (xs : Fin N → D) (θ : Pt Θ) where

      a b : Sg
      a = (φ θ *S Σx xs) +S c N θ
      b = ((φ θ +S φ θ) *S Σx xs) +S c′ N θ

      module P = Posteriors {ΘΨ} μ M.η M.A-stat fη fA

      t : Fin N → Vec 1
      t i = st (xs i)

      lik-at : ∀ ψ → map (lik μ xs) ⟨$⟩ (θ , ψ) ≈
        expW (expo (sumV t) N (P.ηAt (θ , ψ)) (P.AAt (θ , ψ)))
      lik-at ψ = trans (P.likData-factor t (θ , ψ)) (P.priorWeight-at (sumV t) N (θ , ψ))

      at-true : map (lik μ xs) ⟨$⟩ (θ , trueQ) ≈ expW a
      at-true = trans (lik-at trueQ) (expW-cong {expo (sumV t) N (P.ηAt (θ , trueQ)) (P.AAt (θ , trueQ))} {a}
        (exponent₁ (Σx xs) (x θ) (n N) (ψv trueQ) (P.ηAt (θ , trueQ) zero) (P.AAt (θ , trueQ))
          ψ-true (η-at θ trueQ) (A-at θ trueQ)))

      at-false : map (lik μ xs) ⟨$⟩ (θ , falseQ) ≈ expW b
      at-false = trans (lik-at falseQ) (expW-cong {expo (sumV t) N (P.ηAt (θ , falseQ)) (P.AAt (θ , falseQ))} {b}
        (exponent₂ (Σx xs) (x θ) (n N) (ψv falseQ) (P.ηAt (θ , falseQ) zero) (P.AAt (θ , falseQ))
          ψ-false (η-at θ falseQ) (A-at θ falseQ)))

      marg-sum : marg {Θ} {BoolQ} κ (lik μ xs) θ ≈ expW a + expW b
      marg-sum = trans (marg-at {Θ} {BoolQ} κ (lik μ xs) θ)
        (trans (∫-pairPrior {BoolQ} trueQ falseQ _) (+-cong at-true at-false))

  abstract
    marg-fin : ∀ μ {N} (xs : Fin N → D) θ → Bnd (marg {Θ} {BoolQ} κ (lik μ xs) θ)
    marg-fin μ xs θ = Is-resp (sym (marg-sum μ xs θ)) (Is-+ (expW-fin (a μ xs θ)) (expW-fin (b μ xs θ)))

    marg-pos : ∀ μ {N} (xs : Fin N → D) θ → Positive (marg {Θ} {BoolQ} κ (lik μ xs) θ)
    marg-pos μ xs θ =
        (proj₁ pos , proj₁ (proj₂ pos) ,
          _⊑_.ap (≤-trans ≤-+ʳ (≤-reflexive (sym (marg-sum μ xs θ)))) (proj₁ pos) (proj₂ (proj₂ pos)))
      , marg-fin μ xs θ
      where
      pos : PosQ (expW (a μ xs θ))
      pos = expW-pos (a μ xs θ)

    marg-G : ∀ μ {N} (xs : Fin N → D) θ → ι (marg-fin μ xs θ) ≃ G (φ θ) (c N θ) (c′ N θ) (Σx xs)
    marg-G μ {N} xs θ = ι-G (marg {Θ} {BoolQ} κ (lik μ xs) θ) (marg-fin μ xs θ)
      (φ θ) (c N θ) (c′ N θ) (Σx xs) (marg-sum μ xs θ)

  sufficient : Sufficient {Θ} loc finloc finψ value
  sufficient N = joint-marginals {Θ} {BoolQ} M.η M.A-stat fη fA st st
    (λ M′ xs ys equal → sums-sufficient {ΘΨ} M.η M.A-stat fη fA (λ i → st (xs i)) (λ i → st (ys i)) equal)
    (times {Θ} {BoolQ} ψ-prior) N

  minimal : Minimal {Θ} loc finloc finψ value
  minimal θ₀ θ₁ (0<x₀ , 2x₀≤x₁) N xs ys same = λ { zero → sums }
    where
    μ : Prior ΘΨ
    μ = times {Θ} {BoolQ} ψ-prior (pairPrior {Θ} θ₀ θ₁)

    fin = marg-fin μ {N}

    ratio : marg {Θ} {BoolQ} κ (lik μ xs) θ₀ * marg {Θ} {BoolQ} κ (lik μ ys) θ₁ ≈
      marg {Θ} {BoolQ} κ (lik μ xs) θ₁ * marg {Θ} {BoolQ} κ (lik μ ys) θ₀
    ratio = posterior-ratio {Θ} {BoolQ} κ (lik μ xs) (lik μ ys) (marg-pos μ xs) (marg-pos μ ys)
      (λ φ₀ φ₁ → same (pairPrior {Θ} φ₀ φ₁)) θ₀ θ₁

    product : ∀ θ θ′ → ι (Is-* (fin xs θ) (fin ys θ′)) ≃
      (G (φ θ) (c N θ) (c′ N θ) (Σx xs) *S G (φ θ′) (c N θ′) (c′ N θ′) (Σx ys))
    product θ θ′ = ≃-trans (ι-* (fin xs θ) (fin ys θ′))
      (Bounded.*S-cong A (marg-G μ xs θ) (marg-G μ ys θ′))

    equal : (G (φ θ₀) (c N θ₀) (c′ N θ₀) (Σx xs) *S G (φ θ₁) (c N θ₁) (c′ N θ₁) (Σx ys)) ≃
      (G (φ θ₁) (c N θ₁) (c′ N θ₁) (Σx xs) *S G (φ θ₀) (c N θ₀) (c′ N θ₀) (Σx ys))
    equal = ≃-trans (≃-sym (product θ₀ θ₁)) (≃-trans
      (ι-cong (Is-* (fin xs θ₀) (fin ys θ₁)) (Is-* (fin xs θ₁) (fin ys θ₀)) ratio) (product θ₁ θ₀))

    spread = doubled (x θ₀) (x θ₁) 0<x₀ 2x₀≤x₁

    sums : Σx xs ≃ Σx ys
    sums = same-sum (φ θ₀) (φ θ₁) (proj₁ spread) (proj₂ spread)
      (c N θ₀) (c′ N θ₀) (c N θ₁) (c′ N θ₁) (Σx xs) (Σx ys) equal
