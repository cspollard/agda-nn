{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of part B of Stats.Pairs.MinimalStatements can be met: a
-- Gaussian with known variance.  Each proof has the type of the same name
-- there:
--
--   known-variance-family, known-variance-consequences   with the prior δ_ψ₀
--                 the marginal likelihood of the Gaussian is an exponential
--                 family in 2θτ with the statistic x, so if the means are
--                 unbounded and τ ≠ 0, the posteriors of θ determine Σx, and
--                 are determined by it, at every size
--
-- Route.  Under δ_ψ₀ the marginal likelihood is the likelihood at (θ , ψ₀),
-- whose exponent splits as −τ Σx² + 2θτ Σx − N(θ²τ + b).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.KnownVariance (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring as RingProperties
open import Data.Bool.Base using (Bool)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Continuous.ExpFamilyPostAlg using (module ExpFamilyPostAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A using (refl; trans)
open Bounded A
  using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open SgLinAlg signedRing using (Vec; _·_)
open ExpFamAlg signedRing using (sumV; scaleA)
open ExpFamilyPostAlg signedRing using (expo)
open ExpFamilyPost lem₁ using (module Posteriors)
open ExpWeight lem₁ using (expW; atSg; expW-cong; expW-+; expW-pos; expW-fin)
open SFinite lem using (TQ; ∫ᴹ-η)
open SignedTest lem₁ using (SgT; FinT)
open Nuisance lem₁ using (marg-at)
open NuisanceStatements lem₁ using (Pt)
open PosteriorContrast lem₁ using (ηAt)
open BoolOn S using (BoolQ; constQ)
open Hom

open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.GaussNuisanceStatements lem₁ using (module Family; powers)
open import Stats.Pairs.MarginalFamily lem₁ using (marginal-spans-separates; family-minimal; family-sufficient)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.MinimalStatements lem₁

open import Stats.Pairs.MinimalFacts lem₁

private
  module R = CommutativeRing signedRing
  module F = Facts signedRing

------------------------------------------------------------------------
-- Known variance

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) {e} {D : Set e} (value : D → Sg) (ψ₀ : Pt Ψ) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

    module G = Family {Θ} {Ψ} loc rate base

    stat : D → Vec 2
    stat d = powers (value d)

    ends : D → Vec 1
    ends d _ = value d

    fη = G.finη finloc finrate finbase
    fA = G.finA finloc finrate finbase

    x : Pt Θ → Sg
    x θ = atSg loc finloc θ

    u b : Sg
    u = atSg rate finrate ψ₀
    b = atSg base finbase ψ₀

    ρ : Prior Ψ
    ρ = dirac {Ψ} ψ₀

    η′ : Pt Θ → Vec 1
    η′ = known-η {Θ} {Ψ} loc rate base finloc finrate finbase value ψ₀

    A′ : ℕ → Pt Θ → Sg
    A′ N θ = scaleA N 1S *S (((x θ *S x θ) *S u) +S b)

    -- (each on its own: in the exponent as a whole the check unfolds the cuts)
    η₀-at : ∀ θ → atSg (G.η zero) (fη zero) (θ , ψ₀) ≃ ((x θ *S u) +S (x θ *S u))
    η₀-at θ = ≃-refl

    η₁-at : ∀ θ → atSg (G.η (suc zero)) (fη (suc zero)) (θ , ψ₀) ≃ (-S u)
    η₁-at θ = ≃-refl

    η′-at : ∀ θ → η′ θ zero ≃ ((x θ *S u) +S (x θ *S u))
    η′-at θ = ≃-refl

    A-at : ∀ θ → atSg G.A-stat fA (θ , ψ₀) ≃ (((x θ *S x θ) *S u) +S b)
    A-at θ = ≃-refl

  known-variance-family : KnownVarianceFamily {Θ} {Ψ} loc rate base finloc finrate finbase value ψ₀
  known-variance-family = A′ , family
    where
    family : ∀ N → MarginalFamilyAt {Θ} {Ψ} G.η G.A-stat fη fA stat ρ η′ ends (A′ N) N
    family N xs = h , (expW-pos c , expW-fin c) , equal
      where
      a q c : Sg
      a = sumV (λ i → stat (xs i)) zero
      q = sumV (λ i → stat (xs i)) (suc zero)
      c = -S (u *S q)

      h = expW c

      equal : ∀ (μ : Prior ΘΨ) θ → _
      equal μ θ = trans (marg-at {Θ} {Ψ} κ lik θ)
        (trans (∫ᴹ-η {Ψ} ψ₀ _) (trans (P.likData-factor t (θ , ψ₀))
          (trans (P.priorWeight-at (sumV t) N (θ , ψ₀))
            (trans (expW-cong {expo (sumV t) N (P.ηAt (θ , ψ₀)) (P.AAt (θ , ψ₀))} {c +S rest} exponent)
              (expW-+ c rest)))))
        where
        module P = Posteriors {ΘΨ} μ G.η G.A-stat fη fA

        t : Fin N → Vec 2
        t i = stat (xs i)

        κ = constQ {Θ} {TQ Ψ} ρ

        lik = likelihood {ΘΨ} G.η G.A-stat fη fA stat μ xs

        rest : Sg
        rest = (η′ θ · sumV (λ i → ends (xs i))) +S -S (A′ N θ)

        exponent : expo (sumV t) N (P.ηAt (θ , ψ₀)) (P.AAt (θ , ψ₀)) ≃ (c +S rest)
        exponent = F.split a q (x θ) u (scaleA N 1S) (η₀-at θ) (η₁-at θ) (η′-at θ) (A-at θ)

  known-variance-consequences :
    KnownVarianceConsequences {Θ} {Ψ} loc rate base finloc finrate finbase value ψ₀
  known-variance-consequences unbounded known =
    spans , λ N → family-sufficient {Θ} {Ψ} G.η G.A-stat fη fA stat ρ η′ ends (proj₁ known-variance-family N) N
                    (proj₂ known-variance-family N) ,
                  family-minimal {Θ} {Ψ} G.η G.A-stat fη fA stat ρ η′ ends (marginal-spans-separates {Θ} η′ spans)
                    (proj₁ known-variance-family N) N (proj₂ known-variance-family N)
    where
    θ₀ = proj₁ (proj₁ (unbounded 0S))
    θ₁ = proj₁ (proj₂ (unbounded 0S))

    m : Sg
    m = η′ θ₁ zero +S -S (η′ θ₀ zero)

    nonzero : m ≃ 0S → ⊥
    nonzero e = means-differ (F.divide ((1S +S 1S) *S u) (proj₁ i₂ *S proj₁ iu) (x θ₀) (x θ₁)
      (F.product (1S +S 1S) (proj₁ i₂) u (proj₁ iu) (proj₂ i₂) (proj₂ iu))
      (≃-sym (RingProperties.x∙y⁻¹≈ε⇒x≈y R.ring _ _ (≃-trans (R.+-cong (twice (x θ₁)) (R.-‿cong (twice (x θ₀)))) e))))
      where
      i₂ = invertible (1S +S 1S) two-nonzero
      iu = invertible u known

      means-differ : x θ₀ ≃ x θ₁ → ⊥
      means-differ = apart (proj₂ (proj₁ (unbounded 0S))) (proj₂ (proj₂ (unbounded 0S)))

      twice : ∀ y → (((1S +S 1S) *S u) *S y) ≃ ((y *S u) +S (y *S u))
      twice y = ≃-trans (R.*-cong (≃-trans (R.distribʳ u 1S 1S) (R.+-cong (R.*-identityˡ u) (R.*-identityˡ u)))
        (R.refl {y})) (≃-trans (R.distribʳ y u u) (R.+-cong (R.*-comm u y) (R.*-comm u y)))

    spans : MarginalSpans {Θ} η′
    spans c = 1 , (λ _ → c zero *S proj₁ im) , (λ _ → θ₁) , (λ _ → θ₀) ,
      λ { zero → F.scale (c zero) m (proj₁ im) (proj₂ im) }
      where
      im = invertible m nonzero
