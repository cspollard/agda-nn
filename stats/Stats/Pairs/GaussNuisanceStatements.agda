{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A Gaussian with unknown mean θ, and its unknown variance integrated out:
-- statements, as types, for Stats.Pairs.MarginalStatements.  In terms of the
-- rate τ = 1/(2σ²) the density of x is e^{−τ(x − θ)² − b} (b depends on ψ
-- only), an exponential family with the statistic (x , x²).  The space Ψ of
-- the nuisance, τ ≥ 0 and b are arbitrary; so is the prior ρ of ψ, but for
--
--   Moment    ∫ e^{−N b} dρ < ∞, at the size N of the data sets
--   Spread    τ is not almost surely constant: for some s < t it is ≤ s with
--             positive mass, and ≥ t with positive mass
--
--   GaussMinimal   then the posteriors of θ determine Σx and Σx²: the pair is
--                  minimal, although the posterior is that of the mean only
--   GaussKnown     Spread is needed: with τ constant, Σx is enough
--   GaussMarginal  so an embedder that is sufficient for the mean at one size
--                  M ≥ 2m has the sums of x and x² in its sums, at every size
--   GaussExample   the hypotheses can be met: two variances, and all θ
--
-- Route to GaussMinimal: the marginal likelihood is G(S(θ)), with
-- G(s) = ∫ e^{−τ s − N b} dρ and S(θ) = Σ(xᵢ − θ)², a quadratic in θ with leading
-- coefficient N.  For two data sets S − S′ is affine in θ.  If it takes both
-- signs, the ratios G(S)/G(S′) lie on both sides of 1.  If it is a constant
-- δ > 0, G(u + δ)/G(u) is the same at two u, which Chebyshev's inequality for
-- the integrals of e^{−τ δ} and e^{−τ (v − u)} excludes, given Spread.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussNuisanceStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; _≤_; _+_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; _*S_; 0S; signedRing; Bnd; finite)
open SubSemiring finite using (Is-+; Is-*)
open OmegaSemiring A using (0#; 1#; _≈_) renaming (_≤_ to _≤ᶜ_)
open SgLinAlg signedRing using (Vec; _≈V_)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (atSg; expWT)
open SFinite (lemOf lem₁) using (∫ᴹ)
open SignedLog lem₁ using (PosQ)
open SignedOrderTotal lem₁ using (_<S_; _≤S_)
open SignedTest lem₁ using (SgT; FinT; FinTs; _+T_; _*T_; -T_; _∘T_; at⁺; at⁻; FinT-+T; FinT-negT; FinT-∘T)
open Weights (lemOf lem₁) using (WQ)
open NuisanceStatements lem₁ using (Pt; pow)
open Hom

open import Stats.Pairs.Affine lem₁ using (ChainConnected)
open import Stats.Pairs.MarginalStatements lem₁
  using (Prior; times; SumsDetermine; SameMarginals; MarginalSufficientAt; MarginalMinimalAt)
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox)

-- Products of finite tests are finite.
FinT-*T : ∀ {X : QBS S} {f g : SgT X} → FinT f → FinT g → FinT (f *T g)
FinT-*T ff fg x =
    Is-+ (Is-* (proj₁ (ff x)) (proj₁ (fg x))) (Is-* (proj₂ (ff x)) (proj₂ (fg x)))
  , Is-+ (Is-* (proj₁ (ff x)) (proj₂ (fg x))) (Is-* (proj₂ (ff x)) (proj₁ (fg x)))

-- (x , x²)
powers : Sg → Vec 2
powers x zero    = x
powers x (suc _) = x *S x

-- The mean takes values below and above every number.
Unbounded : ∀ {Θ : QBS S} (loc : SgT Θ) → FinT loc → Set₁
Unbounded {Θ} loc finloc = ∀ s →
  (Σ[ θ ∈ Pt Θ ] atSg loc finloc θ <S s) × (Σ[ θ ∈ Pt Θ ] s <S atSg loc finloc θ)

module Family {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

    θT τT : SgT ΘΨ
    θT = loc ∘T fstQ S {Θ} {Ψ}
    τT = rate ∘T sndQ S {Θ} {Ψ}

  -- −τ(x − θ)² − b = 2θτ x − τ x² − (θ²τ + b)
  η : Fin 2 → SgT ΘΨ
  η zero    = (θT *T τT) +T (θT *T τT)
  η (suc _) = -T τT

  A-stat : SgT ΘΨ
  A-stat = ((θT *T θT) *T τT) +T (base ∘T sndQ S {Θ} {Ψ})

  module _ (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) where

    private
      finθ : FinT θT
      finθ = FinT-∘T {f = loc} (fstQ S {Θ} {Ψ}) finloc

      finτ : FinT τT
      finτ = FinT-∘T {f = rate} (sndQ S {Θ} {Ψ}) finrate

      finθτ : FinT (θT *T τT)
      finθτ = FinT-*T {f = θT} {τT} finθ finτ

    finη : FinTs η
    finη zero    = FinT-+T {f = θT *T τT} {θT *T τT} finθτ finθτ
    finη (suc _) = FinT-negT {f = τT} finτ

    finA : FinT A-stat
    finA = FinT-+T {f = (θT *T θT) *T τT} {base ∘T sndQ S {Θ} {Ψ}}
      (FinT-*T {f = θT *T θT} {τT} (FinT-*T {f = θT} {θT} finθ finθ) finτ)
      (FinT-∘T {f = base} (sndQ S {Θ} {Ψ}) finbase)

module _ {Ψ : QBS S} where

  Moment : SgT Ψ → Prior Ψ → ℕ → Set₁
  Moment base ρ N = Bnd (∫ᴹ {Ψ} ρ (pow {Ψ} N (expWT (-T base))))

  Nonnegative : (rate : SgT Ψ) → FinT rate → Set₁
  Nonnegative rate finrate = ∀ ψ → 0S ≤S atSg rate finrate ψ

  Spread : (rate : SgT Ψ) → FinT rate → Prior Ψ → Set₁
  Spread rate finrate ρ = Σ[ s ∈ Sg ] Σ[ t ∈ Sg ] (s <S t) ×
    (Σ[ U ∈ Hom S Ψ WQ ] (∀ ψ → map U ⟨$⟩ ψ ≤ᶜ 1#) × (∀ ψ → PosQ (map U ⟨$⟩ ψ) → atSg rate finrate ψ ≤S s) ×
      PosQ (∫ᴹ {Ψ} ρ U)) ×
    (Σ[ V ∈ Hom S Ψ WQ ] (∀ ψ → map V ⟨$⟩ ψ ≤ᶜ 1#) × (∀ ψ → PosQ (map V ⟨$⟩ ψ) → t ≤S atSg rate finrate ψ) ×
      PosQ (∫ᴹ {Ψ} ρ V))

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) {e} {D : Set e} (value : D → Sg) where

  private
    module G = Family {Θ} {Ψ} loc rate base

    stat : D → Vec 2
    stat x = powers (value x)

    ends : D → Vec 1
    ends x _ = value x

    fη = G.finη finloc finrate finbase
    fA = G.finA finloc finrate finbase

  -- The priors are π(dθ) ρ(dψ), for all π.
  GaussMinimal : Set (lsuc 0ℓ ⊔ˡ e)
  GaussMinimal = Unbounded {Θ} loc finloc → Nonnegative {Ψ} rate finrate →
    ∀ ρ → Spread {Ψ} rate finrate ρ → ∀ N → Moment {Ψ} base ρ N →
    MarginalMinimalAt {Θ} {Ψ} G.η G.A-stat fη fA stat (times {Θ} {Ψ} ρ) stat N

  GaussKnown : Set (lsuc 0ℓ ⊔ˡ e)
  GaussKnown = ∀ t → (∀ ψ → atSg rate finrate ψ ≃ t) →
    ∀ ρ N → MarginalSufficientAt {Θ} {Ψ} G.η G.A-stat fη fA stat (times {Θ} {Ψ} ρ) ends N

  GaussMarginal : ∀ {n} → ℕ → (D → Vec n) → Set (lsuc 0ℓ ⊔ˡ e)
  GaussMarginal m tω = Unbounded {Θ} loc finloc → Nonnegative {Ψ} rate finrate →
    ∀ ρ → Spread {Ψ} rate finrate ρ → 1 ≤ m → TupleBox m tω → ChainConnected tω →
    ∀ {M} → m + m ≤ M → Moment {Ψ} base ρ M →
    MarginalSufficientAt {Θ} {Ψ} G.η G.A-stat fη fA stat (times {Θ} {Ψ} ρ) tω M → SumsDetermine tω stat

-- The hypotheses can be met: a space of means, and one of nuisances with a
-- prior, with finite moments of all orders.  Here e^{−2b} = τ, so e^{−b} is
-- σ⁻¹ but for a constant factor, as in the Gaussian density.
GaussExample : Set₂
GaussExample =
  (Σ[ Θ ∈ QBS S ] Σ[ loc ∈ SgT Θ ] Σ[ finloc ∈ FinT {Θ} loc ] Unbounded {Θ} loc finloc) ×
  (Σ[ Ψ ∈ QBS S ] Σ[ rate ∈ SgT Ψ ] Σ[ finrate ∈ FinT {Ψ} rate ] Σ[ base ∈ SgT Ψ ] Σ[ finbase ∈ FinT {Ψ} base ]
    Σ[ ρ ∈ Prior Ψ ] Nonnegative {Ψ} rate finrate × Spread {Ψ} rate finrate ρ × (∀ N → Moment {Ψ} base ρ N) ×
    (∀ ψ → (at⁺ {Ψ} rate ψ ≈ map (expWT {Ψ} (-T (base +T base))) ⟨$⟩ ψ) × (at⁻ {Ψ} rate ψ ≈ 0#)))
