{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A head that reads the log marginal likelihood off another data set with
-- the same sum of statistics is right:
--
--   right-from-sums   if L is a log marginal likelihood for data with the
--                     statistic s, and q at the pool of xs is L at a data
--                     set ys with Σ s ys = Σ tstar xs, then RightAt π xs,
--                     for every prior π
--
-- Used by Stats.Pairs.AlmostMarginalExample, over variables so that no
-- instance is unfolded.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AlmostMarginalRight (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; _+S_; -S_; signedRing; ≃-refl; +S-cong)
open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; trans; *-cong; *-identityˡ)
open SgLinAlg signedRing using (Vec; _≈V_; Σ-cong)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; atSg; expW-cong)
open SFinite (lemOf lem₁) using (TQ; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_)
open SFiniteReweight (lemOf lem₁) using (reweightPre; mulH; ∫ᴹ-reweight)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Nuisance lem₁ using (marg-at; marginal-density)
open NuisanceStatements lem₁ using (Pt; Lik; marginalLik; marginalPosterior)
open Weights (lemOf lem₁) using (WQ)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open PosteriorContrast lem₁ using (norm-scale)
open Hom

open import Algebra.Bundles using (CommutativeRing)
open import Stats.Pairs.AlmostMarginalStatements lem₁
open import Stats.Pairs.ProperPriors lem₁ using (exponent; likelihood-at)

private
  module R = CommutativeRing signedRing

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  (ρ : Hom S Θ (TQ Ψ)) {e} {D : Set e} (tstar : D → Vec k) (M : ℕ)
  {n : ℕ} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z))
  {e′} {D′ : Set e′} (s : D′ → Vec k) (marginal : ContinuousMarginal {Θ} {Ψ} η A-stat finη finA ρ s M)
  (as : (Fin M → D) → (Fin M → D′)) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

  abstract
    right-from-sums :
      (∀ xs θ → atSg (q (sumV (λ i → tω (xs i)))) (finq (sumV (λ i → tω (xs i)))) θ ≃ proj₁ marginal (as xs) θ) →
      (∀ xs → sumV (λ i → s (as xs i)) ≈V sumV (λ i → tstar (xs i))) →
      ∀ π xs → RightAt {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq π xs
    right-from-sums head same-sum π xs c c′ hc hc′ = norm-scale {Θ} 1# p r agree c c′ hc hc′
      where
      l l′ : Lik {Θ} {Ψ}
      l = lik {Θ} {Ψ} η A-stat finη finA ρ tstar M π xs
      l′ = lik {Θ} {Ψ} η A-stat finη finA ρ s M π (as xs)

      v w : Hom S Θ WQ
      v = headWeight {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq xs
      w = marginalLik {Θ} {Ψ} ρ l

      p r : Prior Θ
      p = reweightPre {Θ} v π
      r = marginalPosterior {Θ} {Ψ} (joint {Θ} {Ψ} η A-stat finη finA ρ tstar M π) l

      exponents : ∀ x → exponent {ΘΨ} η A-stat finη finA s (as xs) x ≃ exponent {ΘΨ} η A-stat finη finA tstar xs x
      exponents x = +S-cong (Σ-cong k (λ j → R.*-cong (same-sum xs j) R.refl)) ≃-refl

      same : ∀ x → (map l′ ⟨$⟩ x) ≈ (map l ⟨$⟩ x)
      same x = trans (likelihood-at {ΘΨ} η A-stat finη finA s (joint {Θ} {Ψ} η A-stat finη finA ρ s M π) (as xs) x)
        (trans (expW-cong {exponent {ΘΨ} η A-stat finη finA s (as xs) x}
                          {exponent {ΘΨ} η A-stat finη finA tstar xs x} (exponents x))
          (sym (likelihood-at {ΘΨ} η A-stat finη finA tstar
            (joint {Θ} {Ψ} η A-stat finη finA ρ tstar M π) xs x)))

      weights : ∀ θ → (map v ⟨$⟩ θ) ≈ (map w ⟨$⟩ θ)
      weights θ = trans (expW-cong {atSg (q (sumV (λ i → tω (xs i)))) (finq (sumV (λ i → tω (xs i)))) θ}
                                   {proj₁ marginal (as xs) θ} (head xs θ))
        (trans (sym (proj₁ (proj₂ marginal) π (as xs) θ))
        (trans (marg-at {Θ} {Ψ} ρ l′ θ)
        (trans (∫ᴹ-cong {Ψ} (map ρ ⟨$⟩ θ) {fixH {Θ} {Ψ} θ l′} {fixH {Θ} {Ψ} θ l} (λ ψ → same (θ , ψ)))
          (sym (marg-at {Θ} {Ψ} ρ l θ)))))

      agree : _≈ᴹ_ {Θ} p (scalePre {Θ} 1# r)
      agree f = trans (∫ᴹ-reweight {Θ} v π f)
        (trans (∫ᴹ-cong {Θ} π {mulH {Θ} v f} {mulH {Θ} w f} (λ θ → *-cong (weights θ) refl))
        (trans (sym (∫ᴹ-reweight {Θ} w π f))
        (trans (sym (marginal-density {Θ} {Ψ} π ρ l f))
        (trans (sym (*-identityˡ _)) (sym (∫ᴹ-scale {Θ} 1# r f))))))
