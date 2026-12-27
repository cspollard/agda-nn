{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Examples for the "if" direction of Corollary 2 of the PAIRS paper.  Each
-- proof has the type of the same name in Stats.Pairs.MinimalStatements:
--
--   identifiable-not-enough   on two points, η = (φ , φ) with φ the
--                 indicator of one is injective, but the data sets (1 , 0),
--                 …, (1 , 0) and (0 , 1), (1 , 0), …, have the same posterior
--   gauss-spans   a Gaussian family whose mean and rate take two values each
--                 spans
--   gauss-parabola-example    so part A applies to the means of
--                 Stats.Pairs.GaussExample, the rates 1 and 2, and the
--                 embedder x ↦ (x , x²) of Stats.Pairs.Parabola
--
-- An example for part B is in Stats.Pairs.KnownVariance.
--
-- Route.  For gauss-spans: two means at one nonzero rate give a difference of
-- natural parameters (2τ(a − b) , 0), and two rates at one mean a difference
-- with second coordinate τ′ − τ ≠ 0; so they separate, and hence span.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.MinimalExample (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring as RingProperties
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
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
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A using (_≈_; 0#; 1#; refl)
open Bounded A
  using (Sg; finite; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open SubSemiring finite using (Is-0; Is-1)
open SgLinAlg signedRing using (Vec; _≈V_; _·_; Σ)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (atSg)
open Weights lem using (WQ)
open SignedOrderTotal lem₁
  using (_≃S?_)
open SignedTest lem₁ using (SgT; FinT; FinTs; _+T_; FinT-+T)
open NuisanceStatements lem₁ using (Pt)
open PosteriorContrast lem₁ using (ηAt; Δη; Δη⇒same; contrast⇒posterior; pairPrior)
open BoolOn S using (BoolQ; trueQ; falseQ; constQ; ifQ)
open Hom

open import Stats.Pairs.GaussExample lem₁ using (gauss-example)
open import Stats.Pairs.GaussNuisanceStatements lem₁ using (module Family)
open import Stats.Pairs.Minimal lem₁ using (separates-spans; corollary-2-if)
open import Stats.Pairs.MinimalStatements lem₁
open import Stats.Pairs.Parabola lem₁ using (parabola; parabola-box)

open import Stats.Pairs.MinimalFacts lem₁

private
  module R = CommutativeRing signedRing
  module F = Facts signedRing

  ----------------------------------------------------------------------
  -- The indicator of true, and zero

  indicator : SgT BoolQ
  indicator = ifQ {WQ} 1# 0# , constQ {BoolQ} {WQ} 0#

  finindicator : FinT indicator
  finindicator (inj₁ _) = Is-1 , Is-0
  finindicator (inj₂ _) = Is-0 , Is-0

  nothing′ : ∀ {X : QBS S} → SgT X
  nothing′ {X} = constQ {X} {WQ} 0# , constQ {X} {WQ} 0#

  finnothing : ∀ {X : QBS S} → FinT (nothing′ {X})
  finnothing _ = Is-0 , Is-0

  one : SgT BoolQ
  one = constQ {BoolQ} {WQ} 1# , constQ {BoolQ} {WQ} 0#

  finone : FinT one
  finone _ = Is-1 , Is-0

------------------------------------------------------------------------
-- Identifiable is not enough

identifiable-not-enough : IdentifiableNotEnough
identifiable-not-enough =
  BoolQ , η , nothing′ , finη , finnothing , injective , not-minimal
  where
  η : Fin 2 → SgT BoolQ
  η _ = indicator

  finη : FinTs η
  finη _ = finindicator

  at : Pt BoolQ → Vec 2
  at = ηAt {BoolQ} η nothing′ finη finnothing

  different : at trueQ zero ≃ at falseQ zero → ⊥
  different e = 0≄1 (≃-sym e)

  injective : ∀ θ θ′ → at θ ≈V at θ′ → Setoid._≈_ (QBS.Carrier BoolQ) θ θ′
  injective (inj₁ _) (inj₁ _) _ = Setoid.refl (QBS.Carrier BoolQ) {trueQ}
  injective (inj₂ _) (inj₂ _) _ = Setoid.refl (QBS.Carrier BoolQ) {falseQ}
  injective (inj₁ _) (inj₂ _) e = ⊥-elim (different (e zero))
  injective (inj₂ _) (inj₁ _) e = ⊥-elim (different (≃-sym (e zero)))

  not-minimal : ∀ N → MinimalAt {BoolQ} η nothing′ finη finnothing corner (suc N) → ⊥
  not-minimal N minimal = 0≄1 (F.zero-one (Σ N (λ _ → 0S)) (equal (suc zero)))
    where
    xs ys : Fin (suc N) → Bool
    xs _ = true
    ys zero    = false
    ys (suc _) = true

    s s′ : Fin (suc N) → Vec 2
    s i = corner (xs i)
    s′ i = corner (ys i)

    contrast : ∀ θ₀ θ₁ → Δη {BoolQ} η nothing′ finη finnothing θ₀ θ₁ · sumV s
      ≃ Δη {BoolQ} η nothing′ finη finnothing θ₀ θ₁ · sumV s′
    contrast θ₀ θ₁ = F.moved (Δη {BoolQ} η nothing′ finη finnothing θ₀ θ₁ zero) (Σ N (λ _ → 1S)) (Σ N (λ _ → 0S))

    equal : sumV s ≈V sumV s′
    equal = minimal xs ys (λ θ₀ θ₁ → contrast⇒posterior {BoolQ} η nothing′ finη finnothing s s′
      (Δη⇒same {BoolQ} η nothing′ finη finnothing s s′ contrast) (pairPrior {BoolQ} θ₀ θ₁))

------------------------------------------------------------------------
-- The Gaussian family

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

    module G = Family {Θ} {Ψ} loc rate base

    fη = G.finη finloc finrate finbase
    fA = G.finA finloc finrate finbase

    x : Pt Θ → Sg
    x θ = atSg loc finloc θ

    t : Pt Ψ → Sg
    t ψ = atSg rate finrate ψ

    -- (each on its own: in a product with v the check unfolds the cuts)
    η₀-at : ∀ θ ψ → atSg (G.η zero) (fη zero) (θ , ψ) ≃ ((x θ *S t ψ) +S (x θ *S t ψ))
    η₀-at θ ψ = ≃-refl

    η₁-at : ∀ θ ψ → atSg (G.η (suc zero)) (fη (suc zero)) (θ , ψ) ≃ (-S (t ψ))
    η₁-at θ ψ = ≃-refl

  gauss-spans : GaussSpans {Θ} {Ψ} loc rate base finloc finrate finbase
  gauss-spans θ₀ θ₁ ψ₀ ψ₁ means-differ rates-differ =
    separates-spans {ΘΨ} G.η G.A-stat fη fA (λ (v : Vec 2) → v) separates
    where
    Δ : Pt ΘΨ → Pt ΘΨ → Vec 2
    Δ = Δη {ΘΨ} G.η G.A-stat fη fA

    nonzero-rate : Σ[ ψ ∈ Pt Ψ ] (t ψ ≃ 0S → ⊥)
    nonzero-rate = pick (t ψ₀ ≃S? 0S)
      where
      pick : Dec (t ψ₀ ≃ 0S) → Σ[ ψ ∈ Pt Ψ ] (t ψ ≃ 0S → ⊥)
      pick (no ne) = ψ₀ , ne
      pick (yes e) = ψ₁ , λ e′ → rates-differ (≃-trans e (≃-sym e′))

    separates : ∀ (v w : Vec 2) → (∀ φ₀ φ₁ → Δ φ₀ φ₁ · v ≃ Δ φ₀ φ₁ · w) → v ≈V w
    separates v w same = result
      where
      ψ = proj₁ nonzero-rate
      a = x θ₀
      b = x θ₁

      gap : (a +S -S b) ≃ 0S → ⊥
      gap e = means-differ (≃-trans (≃-sym (R.+-identityʳ a)) (≃-trans
        (R.+-cong (R.refl {a}) (≃-sym (R.-‿inverseˡ b))) (≃-trans (≃-sym (R.+-assoc a (-S b) b))
          (≃-trans (R.+-cong e (R.refl {b})) (R.+-identityˡ b)))))

      i₂ = invertible (1S +S 1S) two-nonzero
      iτ = invertible (t ψ) (proj₂ nonzero-rate)
      ig = invertible (a +S -S b) gap

      m : Sg
      m = ((1S +S 1S) *S t ψ) *S (a +S -S b)

      reduced : ∀ (z : Vec 2) → Δ (θ₀ , ψ) (θ₁ , ψ) · z ≃ (m *S z zero)
      reduced z = F.means a b (t ψ) (z zero) (z (suc zero))
        (η₀-at θ₀ ψ) (η₁-at θ₀ ψ) (η₀-at θ₁ ψ) (η₁-at θ₁ ψ)

      first : v zero ≃ w zero
      first = F.divide m ((proj₁ i₂ *S proj₁ iτ) *S proj₁ ig) (v zero) (w zero)
        (F.product ((1S +S 1S) *S t ψ) (proj₁ i₂ *S proj₁ iτ) (a +S -S b) (proj₁ ig)
          (F.product (1S +S 1S) (proj₁ i₂) (t ψ) (proj₁ iτ) (proj₂ i₂) (proj₂ iτ)) (proj₂ ig))
        (≃-trans (≃-sym (reduced v)) (≃-trans (same (θ₀ , ψ) (θ₁ , ψ)) (reduced w)))

      q : Sg
      q = (-S (t ψ₀)) +S (-S (-S (t ψ₁)))

      iq = invertible q (λ e → rates-differ (F.difference (t ψ₀) (t ψ₁) e))

      second : v (suc zero) ≃ w (suc zero)
      second = F.divide q (proj₁ iq) (v (suc zero)) (w (suc zero)) (proj₂ iq)
        (F.rates _ q (v zero) (v (suc zero)) (w zero) (w (suc zero)) first (same (θ₀ , ψ₀) (θ₀ , ψ₁)))

      result : v ≈V w
      result zero       = first
      result (suc zero) = second

------------------------------------------------------------------------
-- Unbounded means, the rates 1 and 2, and the parabola

gauss-parabola-example : GaussParabolaExample
gauss-parabola-example =
  Θ , loc , finloc , BoolQ , rate , finrate , nothing′ , finnothing , unbounded , spans , parabola-box , minimal
  where
  Θ = proj₁ (proj₁ gauss-example)
  loc = proj₁ (proj₂ (proj₁ gauss-example))
  finloc = proj₁ (proj₂ (proj₂ (proj₁ gauss-example)))
  unbounded = proj₂ (proj₂ (proj₂ (proj₁ gauss-example)))

  rate : SgT BoolQ
  rate = one +T indicator

  finrate : FinT rate
  finrate = FinT-+T {f = one} {indicator} finone finindicator

  module G = Family {Θ} {BoolQ} loc rate nothing′

  fη = G.finη finloc finrate finnothing
  fA = G.finA finloc finrate finnothing

  below = proj₁ (unbounded 0S)
  above = proj₂ (unbounded 0S)

  rates-differ : atSg rate finrate trueQ ≃ atSg rate finrate falseQ → ⊥
  rates-differ e = 0≄1 (≃-sym (RingProperties.+-cancelˡ R.ring 1S 1S 0S e))

  spans : Spans {_×Q_ S Θ BoolQ} G.η G.A-stat fη fA
  spans = gauss-spans {Θ} {BoolQ} loc rate nothing′ finloc finrate finnothing
    (proj₁ below) (proj₁ above) trueQ falseQ (apart (proj₂ below) (proj₂ above)) rates-differ

  minimal = corollary-2-if {_×Q_ S Θ BoolQ} G.η G.A-stat fη fA parabola spans
