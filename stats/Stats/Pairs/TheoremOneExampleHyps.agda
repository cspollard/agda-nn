{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of theorem-1 on the model, statistic and continuity, for
-- the example of Stats.Pairs.TheoremOneExample: the model, data and head
-- of Stats.Pairs.AlmostMarginalExample, θ, ψ ∈ {1 , 2}, with
--
--   L-lik x      the likelihood of one datum of that model
--   s = tω = t   the statistic t x = min (x , 1) is the embedder
--   Near n x y   t x and t y are within 1/(n+1)
--   π            the prior of θ with a point mass at 1 and at 2
--   sizes, continuity   the hypotheses, with M = 2 and m = 1
--
-- L-lik is the family's likelihood of one datum, so the product over a
-- data set is the family's likelihood of it (same-lik); the hypotheses
-- proved for the family carry over.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TheoremOneExampleHyps (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (tabulate)
open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
import Level

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Inference.HeadsPrior using (module HeadsPrior)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; _+S_; -S_; 0S; 1S; signedRing)
open OmegaSemiring A using (_≈_; 0#; 1#; _*_; _+_; refl; sym; trans; *-cong; +-comm; *-identityˡ; *-identityʳ; zeroˡ; ≤-trans; ≤-reflexive; ≤-+ʳ)
open SgLinAlg signedRing using (Vec; _≈V_)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-pos; expW-fin)
open Product (lemOf lem₁) using (cmul)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (TQ; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_)
open SFiniteIncl (lemOf lem₁) using (ιPre)
open SFiniteNorm (lemOf lem₁) using (massP; normPre; ∫-normPre; inv-resp)
open SFiniteReweight (lemOf lem₁) using (reweightPre; mulH; ∫ᴹ-reweight)
open SignedLog lem₁ using (PosQ; PosQ-one)
open HeadsPrior lem₁ using (atom-seen)
open HeadsStatements lem₁ using (lik; Normalisable; SamePosterior; Atom; Seen)
open Nuisance lem₁ using (marg-at; marginal-density)
open NuisanceStatements lem₁ using (Pt; Lik; marginalPosterior; marginalLik; marg; SameMarginal)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior; sum-inverse)
open BoolOn S using (BoolQ; trueQ; falseQ)
open Hom
open ExpFamilyPost lem₁ using (module Posteriors)
open ExpFamilyPostAux lem₁ using (prodW-zero; prodW-suc)

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (≤-trans to ≤F-trans)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])
open import Data.Real.Abstract.Field.Modulus F using (1/[1+]-anti)
open import UAT.Pairs.SumsArithmetic F L using (unit-bound)

open import Stats.Pairs.Affine lem₁ using (_≤1/_)
open import Stats.Pairs.AlmostLimit lem₁ using (sum-near)
open import Stats.Pairs.AlmostAny lem₁ using (right⇒same; density)
import Stats.Pairs.AlmostMarginalExample lem₁ as Ex
import Stats.Pairs.AlmostMarginalStatements lem₁ as Fam
open import Stats.Pairs.ConverseMinimal lem₁ using (sufficient; marg-pos)
open import Stats.Pairs.ConverseStatements lem₁ using (ψ-test)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.PerfectExample lem₁ using (t; 𝒳; sets; ν²; support)
open import Stats.Pairs.TheoremOneStatements lem₁
open import Stats.Pairs.TupleStatements lem₁ using (tuple-sum)

ΘΨ : QBS S
ΘΨ = _×Q_ S BoolQ BoolQ

Data : Set₁
Data = Pt WQ

π : Prior BoolQ
π = pairPrior {BoolQ} trueQ falseQ

module P = Posteriors {ΘΨ} (Fam.joint {BoolQ} {BoolQ} Ex.η Ex.A-stat Ex.finη Ex.finA Ex.ρ t 2 π)
  Ex.η Ex.A-stat Ex.finη Ex.finA

-- the likelihood of one datum
L-lik : Data → Lik {BoolQ} {BoolQ}
L-lik x = expWT (P.drawTest (t x))

set : ∀ {N} → (Fin N → Data) → Lik {BoolQ} {BoolQ}
set = setLik {BoolQ} {BoolQ} L-lik Ex.ρ

family : Prior BoolQ → ∀ {N} → (Fin N → Data) → Lik {BoolQ} {BoolQ}
family μ {N} xs = P.likData (λ i → t (xs i))

jointπ : Prior BoolQ → Prior ΘΨ
jointπ = joint {BoolQ} {BoolQ} L-lik Ex.ρ

abstract
  -- the product of the data's likelihoods is the family's
  same-lik : ∀ {N} (xs : Fin N → Data) p → (map (set xs) ⟨$⟩ p) ≈ (map (P.likData (λ i → t (xs i))) ⟨$⟩ p)
  same-lik {zero}  xs p = sym (prodW-zero (λ i → expWT (P.drawTest (t (xs i)))) p)
  same-lik {suc N} xs p = trans (*-cong (refl {map (L-lik (xs zero)) ⟨$⟩ p}) (same-lik (λ i → xs (suc i)) p))
    (sym (prodW-suc N (λ i → expWT (P.drawTest (t (xs i)))) p))

  same-marg : ∀ {N} (xs : Fin N → Data) θ →
    marg {BoolQ} {BoolQ} Ex.ρ (set xs) θ ≈ marg {BoolQ} {BoolQ} Ex.ρ (P.likData (λ i → t (xs i))) θ
  same-marg xs θ = trans (marg-at {BoolQ} {BoolQ} Ex.ρ (set xs) θ)
    (trans (∫ᴹ-cong {BoolQ} (map Ex.ρ ⟨$⟩ θ) (λ ψ → same-lik xs (θ , ψ)))
      (sym (marg-at {BoolQ} {BoolQ} Ex.ρ (P.likData (λ i → t (xs i))) θ)))

  same-posterior : ∀ μ {N} (xs : Fin N → Data) →
    _≈ᴹ_ {BoolQ} (marginalPosterior {BoolQ} {BoolQ} (jointπ μ) (set xs))
                  (marginalPosterior {BoolQ} {BoolQ} (jointπ μ) (P.likData (λ i → t (xs i))))
  same-posterior μ xs f = trans (marginal-density {BoolQ} {BoolQ} μ Ex.ρ (set xs) f)
    (trans (∫ᴹ-reweight {BoolQ} (marginalLik {BoolQ} {BoolQ} Ex.ρ (set xs)) μ f)
    (trans (∫ᴹ-cong {BoolQ} μ (λ θ → *-cong (same-marg xs θ) (refl {map f ⟨$⟩ θ})))
    (trans (sym (∫ᴹ-reweight {BoolQ} (marginalLik {BoolQ} {BoolQ} Ex.ρ (P.likData (λ i → t (xs i)))) μ f))
      (sym (marginal-density {BoolQ} {BoolQ} μ Ex.ρ (P.likData (λ i → t (xs i))) f)))))

-- equal marginal posteriors, for measures that agree
transfer : ∀ (p p′ q q′ : Prior BoolQ) → _≈ᴹ_ {BoolQ} p q → _≈ᴹ_ {BoolQ} p′ q′ →
  (∀ n n′ (hn : massP {BoolQ} p * n ≈ 1#) (hn′ : massP {BoolQ} p′ * n′ ≈ 1#) f →
    ∫ᴹ {BoolQ} (ιPre {BoolQ} (normPre {BoolQ} p n hn)) f ≈ ∫ᴹ {BoolQ} (ιPre {BoolQ} (normPre {BoolQ} p′ n′ hn′)) f) →
  ∀ n n′ (hn : massP {BoolQ} q * n ≈ 1#) (hn′ : massP {BoolQ} q′ * n′ ≈ 1#) f →
    ∫ᴹ {BoolQ} (ιPre {BoolQ} (normPre {BoolQ} q n hn)) f ≈ ∫ᴹ {BoolQ} (ιPre {BoolQ} (normPre {BoolQ} q′ n′ hn′)) f
transfer p p′ q q′ e e′ same n n′ hn hn′ f =
  trans (∫-normPre {BoolQ} q n hn f) (trans (*-cong (refl {n}) (sym (e f)))
    (trans (sym (∫-normPre {BoolQ} p n hp f))
    (trans (same n n′ hp hp′ f) (trans (∫-normPre {BoolQ} p′ n′ hp′ f)
    (trans (*-cong (refl {n′}) (e′ f)) (sym (∫-normPre {BoolQ} q′ n′ hn′ f)))))))
  where
  hp : massP {BoolQ} p * n ≈ 1#
  hp = trans (*-cong (e (constW {BoolQ} 1#)) (refl {n})) hn

  hp′ : massP {BoolQ} p′ * n′ ≈ 1#
  hp′ = trans (*-cong (e′ (constW {BoolQ} 1#)) (refl {n′})) hn′

------------------------------------------------------------------------
-- The hypotheses on s

Near : ℕ → Data → Data → Set (Level.suc Level.zero)
Near n x y = ∀ i → (t y i +S -S t x i) ≤1/ n

abstract
  minimal : MarginalMinimal {BoolQ} {BoolQ} L-lik Ex.ρ t 2
  minimal xs ys same = Ex.t-minimal xs ys (λ μ → transfer
    (marginalPosterior {BoolQ} {BoolQ} (jointπ μ) (set xs)) (marginalPosterior {BoolQ} {BoolQ} (jointπ μ) (set ys))
    (marginalPosterior {BoolQ} {BoolQ} (jointπ μ) (family μ xs))
    (marginalPosterior {BoolQ} {BoolQ} (jointπ μ) (family μ ys))
    (same-posterior μ xs) (same-posterior μ ys) (same μ))

  s-sufficient : ∀ N → MarginalSufficient {BoolQ} {BoolQ} L-lik Ex.ρ t N
  s-sufficient N xs ys equal μ = transfer
    (marginalPosterior {BoolQ} {BoolQ} (jointπ μ) (family μ xs))
    (marginalPosterior {BoolQ} {BoolQ} (jointπ μ) (family μ ys))
    (marginalPosterior {BoolQ} {BoolQ} (jointπ μ) (set xs)) (marginalPosterior {BoolQ} {BoolQ} (jointπ μ) (set ys))
    (λ f → sym (same-posterior μ xs f)) (λ f → sym (same-posterior μ ys f))
    (sufficient {BoolQ} ψ-test Ex.finψ Ex.finψ (λ x → t x zero) N xs ys equal μ)

bounded : BoundedOnBox 1 t t Ex.t-box
bounded = 1 , λ v inside → λ { zero → unit-bound (inside zero) }

sizes : Sizes {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq Near 𝒳 sets t 1
sizes = s≤s z≤n , (Ex.t-box , bounded) , Ex.t-connected , s≤s (s≤s z≤n) , minimal , s-sufficient

------------------------------------------------------------------------
-- The continuity

ℓ : (Fin 2 → Data) → Pt BoolQ → Sg
ℓ = proj₁ Ex.marginal-continuous

abstract
  log-marginal : LogMarginal {BoolQ} {BoolQ} L-lik Ex.ρ 2 ℓ
  log-marginal xs θ = trans (same-marg xs θ) (proj₁ (proj₂ Ex.marginal-continuous) π xs θ)

  log-continuous : LogContinuous {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq Near ℓ
  log-continuous θ xs n =
    let cont = proj₂ (proj₂ Ex.marginal-continuous) θ xs n
        sums = sum-near {1} 2 (proj₁ cont)
    in proj₁ sums , λ ys near → proj₂ cont ys (proj₂ sums (λ i → t (ys i)) (λ i → t (xs i)) near)

continuity : Continuity {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq Near
continuity = (λ le x y near i → ≤F-trans (near i) (1/[1+]-anti le)) , (λ x n → n , λ y near → near) ,
  (ℓ , log-marginal , log-continuous) , Ex.head-continuous

------------------------------------------------------------------------
-- A head right for the family is right for the sets' likelihoods

abstract
  transfer-right : ∀ (xs : Fin 2 → Data) →
    Fam.RightAt {BoolQ} {BoolQ} Ex.η Ex.A-stat Ex.finη Ex.finA Ex.ρ t 2 t Ex.q Ex.finq π xs →
    RightAt {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq π xs
  transfer-right xs h c c′ hc hc′ f = trans (h c c′ hc hf f)
    (trans (∫-normPre {BoolQ} fam c′ hf f) (trans (*-cong (refl {c′}) (sym (same-posterior π xs f)))
      (sym (∫-normPre {BoolQ} mine c′ hc′ f))))
    where
    mine fam : Prior BoolQ
    mine = marginalPosterior {BoolQ} {BoolQ} (jointπ π) (set xs)
    fam = marginalPosterior {BoolQ} {BoolQ} (jointπ π) (family π xs)

    hf : massP {BoolQ} fam * c′ ≈ 1#
    hf = trans (*-cong (sym (same-posterior π xs (constW {BoolQ} 1#))) (refl {c′})) hc′

