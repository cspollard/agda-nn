{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The "if" direction of Corollary 2 of the PAIRS paper: for an exponential
-- family with the per-datum statistic s, the sum of s is minimal sufficient
-- at every size.  Statements, as types; the proofs are in
-- Stats.Pairs.Minimal (part A), Stats.Pairs.MarginalFamily (part B) and
-- Stats.Pairs.MinimalExample and Stats.Pairs.KnownVariance (the examples).
--
-- The paper asks that the natural parameter η is identifiable (injective).
-- That is not enough (IdentifiableNotEnough): the differences η(θ₀) − η(θ₁)
-- must span all vectors (Spans).
--
-- Part A, the family of Stats.Pairs.Theorem (no nuisance):
--   SpansSeparates, SeparatesSpans   spanning is the same as separating
--                   (Separates, of Stats.Pairs.Theorem)
--   MinimalAt N     data sets of size N with the same posterior under all
--                   two-point priors have equal sums of the statistic
--   MinimalUnderAllAt N   the same from all priors, which is weaker
--   Corollary2If    if the family spans, the statistic is sufficient and
--                   minimal at every size
--   SpanningNeeded  conversely, if the sums of N statistics contain a box
--                   and are minimal, then the family separates
--
-- Part B, a nuisance ψ with a fixed prior ρ: the marginal likelihood is an
-- exponential family in η′ with the statistic s.
--   MarginalFamilyAt N   for data sets of size N
--   FamilyMinimal, FamilySufficient   then the sum of s is minimal, and
--                   sufficient, for the posterior of θ at size N
--   FamilySumsDetermine, FamilyEverySize   so an embedder that is
--                   marginally sufficient at one size M ≥ 2m determines the
--                   sum of s, and is sufficient at every size
--
-- Examples:
--   IdentifiableNotEnough   an injective η = (φ , φ), and a statistic that is
--                   not minimal
--   GaussSpans      a Gaussian family with unknown mean and rate spans, if
--                   each takes two values
--   GaussParabolaExample   so part A applies to unbounded means, two rates and
--                   the embedder x ↦ (x , x²), whose sums contain a box
--   KnownVarianceFamily, KnownVarianceConsequences   part B's hypotheses hold
--                   for a Gaussian with known variance, with s x = x
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.MinimalStatements (lem₁ : LEM₁) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _+_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open OmegaSemiring A using (_≈_; _*_; 1#)
open SgLinAlg signedRing using (Vec; _≈V_; _·_; Σ)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; atSg)
open SFinite (lemOf lem₁) using (module C; XW; TQ)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open BoolOn S using (BoolQ; constQ)
open NuisanceStatements lem₁ using (Pt; Positive; marg)
open PosteriorContrast lem₁ using (SamePosterior; Δη; ηAt; pairPrior)

open import Stats.Pairs.Affine lem₁ using (ChainConnected)
open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.GaussNuisanceStatements lem₁ using (module Family; Unbounded; powers)
open import Stats.Pairs.MarginalStatements lem₁
  using (Prior; times; SumsDetermine; MarginalSufficientAt; MarginalMinimalAt)
open import Stats.Pairs.Parabola lem₁ using (parabola)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt; Separates)
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox)

------------------------------------------------------------------------
-- Part A

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) where

  private
    Δ : Pt Θ → Pt Θ → Vec k
    Δ = Δη {Θ} η A-stat finη finA

  -- Every vector is a finite linear combination of differences of natural
  -- parameters.
  Spans : Set₁
  Spans = ∀ (c : Vec k) → Σ[ n ∈ ℕ ] Σ[ r ∈ Vec n ] Σ[ θ₀ ∈ (Fin n → Pt Θ) ] Σ[ θ₁ ∈ (Fin n → Pt Θ) ]
    c ≈V (λ j → Σ n (λ i → r i *S Δ (θ₀ i) (θ₁ i) j))

  module _ {e} {D : Set e} (tstar : D → Vec k) where

    private
      SumsEqual : ∀ {N} → (Fin N → D) → (Fin N → D) → Set₁
      SumsEqual xs ys = sumV (λ i → tstar (xs i)) ≈V sumV (λ i → tstar (ys i))

      Same : ∀ {N} → Prior Θ → (Fin N → D) → (Fin N → D) → Set₁
      Same μ xs ys = SamePosterior {Θ} η A-stat finη finA μ (λ i → tstar (xs i)) (λ i → tstar (ys i))

    SpansSeparates : Set₁
    SpansSeparates = Spans → Separates {Θ} η A-stat finη finA tstar tstar

    SeparatesSpans : Set₁
    SeparatesSpans = Separates {Θ} η A-stat finη finA tstar tstar → Spans

    MinimalAt : ℕ → Set (lsuc 0ℓ ⊔ˡ e)
    MinimalAt N = ∀ (xs ys : Fin N → D) → (∀ θ₀ θ₁ → Same (pairPrior {Θ} θ₀ θ₁) xs ys) → SumsEqual xs ys

    MinimalUnderAllAt : ℕ → Set (lsuc 0ℓ ⊔ˡ e)
    MinimalUnderAllAt N = ∀ (xs ys : Fin N → D) → (∀ μ → Same μ xs ys) → SumsEqual xs ys

    MinimalUnderAll : Set (lsuc 0ℓ ⊔ˡ e)
    MinimalUnderAll = ∀ N → MinimalAt N → MinimalUnderAllAt N

    Corollary2Separates : Set (lsuc 0ℓ ⊔ˡ e)
    Corollary2Separates = Separates {Θ} η A-stat finη finA tstar tstar →
      ∀ N → SufficientAt {Θ} η A-stat finη finA tstar tstar N × MinimalAt N

    Corollary2If : Set (lsuc 0ℓ ⊔ˡ e)
    Corollary2If = Spans → ∀ N → SufficientAt {Θ} η A-stat finη finA tstar tstar N × MinimalAt N

    SpanningNeeded : Set (lsuc 0ℓ ⊔ˡ e)
    SpanningNeeded = ∀ N → TupleBox N tstar → MinimalAt N → Separates {Θ} η A-stat finη finA tstar tstar

------------------------------------------------------------------------
-- Part B

module _ {Θ : QBS S} {j : ℕ} (η′ : Pt Θ → Vec j) where

  private
    Δ′ : Pt Θ → Pt Θ → Vec j
    Δ′ θ₀ θ₁ i = η′ θ₀ i +S -S η′ θ₁ i

  MarginalSeparates : Set₁
  MarginalSeparates = ∀ (v w : Vec j) → (∀ θ₀ θ₁ → Δ′ θ₀ θ₁ · v ≃ Δ′ θ₀ θ₁ · w) → v ≈V w

  MarginalSpans : Set₁
  MarginalSpans = ∀ (c : Vec j) → Σ[ n ∈ ℕ ] Σ[ r ∈ Vec n ] Σ[ θ₀ ∈ (Fin n → Pt Θ) ] Σ[ θ₁ ∈ (Fin n → Pt Θ) ]
    c ≈V (λ l → Σ n (λ i → r i *S Δ′ (θ₀ i) (θ₁ i) l))

-- The model is the family on Θ × Ψ with the statistic tstar; the marginal
-- family has the statistic s and the natural parameter η′.
module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  {e} {D : Set e} (tstar : D → Vec k) (ρ : Prior Ψ) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

  module _ {j : ℕ} (η′ : Pt Θ → Vec j) (s : D → Vec j) where

    -- (The likelihood does not depend on μ.)
    MarginalFamilyAt : (Pt Θ → Sg) → ℕ → Set (lsuc 0ℓ ⊔ˡ e)
    MarginalFamilyAt A′ N = ∀ (xs : Fin N → D) → Σ[ h ∈ Cut ] Positive h ×
      (∀ (μ : Prior ΘΨ) θ →
        marg {Θ} {Ψ} (constQ {Θ} {TQ Ψ} ρ) (likelihood {ΘΨ} η A-stat finη finA tstar μ xs) θ
          ≈ h * expW ((η′ θ · sumV (λ i → s (xs i))) +S -S (A′ θ)))

    FamilyMinimal : Set (lsuc 0ℓ ⊔ˡ e)
    FamilyMinimal = MarginalSeparates {Θ} η′ → ∀ A′ N → MarginalFamilyAt A′ N →
      MarginalMinimalAt {Θ} {Ψ} η A-stat finη finA tstar (times {Θ} {Ψ} ρ) s N

    FamilySufficient : Set (lsuc 0ℓ ⊔ˡ e)
    FamilySufficient = ∀ A′ N → MarginalFamilyAt A′ N →
      MarginalSufficientAt {Θ} {Ψ} η A-stat finη finA tstar (times {Θ} {Ψ} ρ) s N

    module _ {d : ℕ} (m : ℕ) (tω : D → Vec d) where

      FamilySumsDetermine : Set (lsuc 0ℓ ⊔ˡ e)
      FamilySumsDetermine = MarginalSpans {Θ} η′ → 1 ≤ m → TupleBox m tω → ChainConnected tω →
        ∀ {M} → m + m ≤ M → ∀ A′ → MarginalFamilyAt A′ M →
        MarginalSufficientAt {Θ} {Ψ} η A-stat finη finA tstar (times {Θ} {Ψ} ρ) tω M → SumsDetermine tω s

      FamilyEverySize : Set (lsuc 0ℓ ⊔ˡ e)
      FamilyEverySize = MarginalSpans {Θ} η′ → 1 ≤ m → TupleBox m tω → ChainConnected tω →
        ∀ {M} → m + m ≤ M → ∀ (A′ : ℕ → Pt Θ → Sg) → (∀ N → MarginalFamilyAt (A′ N) N) →
        MarginalSufficientAt {Θ} {Ψ} η A-stat finη finA tstar (times {Θ} {Ψ} ρ) tω M →
        ∀ N → MarginalSufficientAt {Θ} {Ψ} η A-stat finη finA tstar (times {Θ} {Ψ} ρ) tω N

------------------------------------------------------------------------
-- Examples

-- (1 , 0) for true, (0 , 1) for false
corner : Bool → Vec 2
corner true  zero    = 1S
corner true  (suc _) = 0S
corner false zero    = 0S
corner false (suc _) = 1S

-- η is injective and two coordinates of it are equal.
IdentifiableNotEnough : Set₂
IdentifiableNotEnough =
  Σ[ Θ ∈ QBS S ] Σ[ η ∈ (Fin 2 → SgT Θ) ] Σ[ A-stat ∈ SgT Θ ] Σ[ finη ∈ FinTs η ] Σ[ finA ∈ FinT {Θ} A-stat ]
    (∀ θ θ′ → ηAt {Θ} η A-stat finη finA θ ≈V ηAt {Θ} η A-stat finη finA θ′ → Setoid._≈_ (QBS.Carrier Θ) θ θ′) ×
    (∀ N → MinimalAt {Θ} η A-stat finη finA corner (suc N) → ⊥)

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) where

  private
    module G = Family {Θ} {Ψ} loc rate base

  -- The parameter is (θ , ψ), with nothing integrated out.
  GaussSpans : Set₁
  GaussSpans = ∀ θ₀ θ₁ ψ₀ ψ₁ → (atSg loc finloc θ₀ ≃ atSg loc finloc θ₁ → ⊥) →
    (atSg rate finrate ψ₀ ≃ atSg rate finrate ψ₁ → ⊥) →
    Spans {_×Q_ S Θ Ψ} G.η G.A-stat (G.finη finloc finrate finbase) (G.finA finloc finrate finbase)

GaussParabolaExample : Set₂
GaussParabolaExample =
  Σ[ Θ ∈ QBS S ] Σ[ loc ∈ SgT Θ ] Σ[ finloc ∈ FinT {Θ} loc ] Σ[ Ψ ∈ QBS S ]
  Σ[ rate ∈ SgT Ψ ] Σ[ finrate ∈ FinT {Ψ} rate ] Σ[ base ∈ SgT Ψ ] Σ[ finbase ∈ FinT {Ψ} base ]
    let module G = Family {Θ} {Ψ} loc rate base
        fη = G.finη finloc finrate finbase
        fA = G.finA finloc finrate finbase
    in Unbounded {Θ} loc finloc ×
       Spans {_×Q_ S Θ Ψ} G.η G.A-stat fη fA ×
       TupleBox 2 parabola ×
       (∀ N → SufficientAt {_×Q_ S Θ Ψ} G.η G.A-stat fη fA parabola parabola N ×
              MinimalAt {_×Q_ S Θ Ψ} G.η G.A-stat fη fA parabola N)

-- The prior δ_ψ₀: the variance is known.
dirac : ∀ {Ψ : QBS S} → Pt Ψ → Prior Ψ
dirac {Ψ} ψ₀ = C.ηPre {XW Ψ} (1# , ψ₀)

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) {e} {D : Set e} (value : D → Sg) (ψ₀ : Pt Ψ) where

  private
    module G = Family {Θ} {Ψ} loc rate base

    stat : D → Vec 2
    stat x = powers (value x)

    ends : D → Vec 1
    ends x _ = value x

    fη = G.finη finloc finrate finbase
    fA = G.finA finloc finrate finbase

  -- 2θτ
  known-η : Pt Θ → Vec 1
  known-η θ _ = (atSg loc finloc θ *S atSg rate finrate ψ₀) +S (atSg loc finloc θ *S atSg rate finrate ψ₀)

  KnownVarianceFamily : Set (lsuc 0ℓ ⊔ˡ e)
  KnownVarianceFamily = Σ[ A′ ∈ (ℕ → Pt Θ → Sg) ] ∀ N →
    MarginalFamilyAt {Θ} {Ψ} G.η G.A-stat fη fA stat (dirac {Ψ} ψ₀) known-η ends (A′ N) N

  KnownVarianceConsequences : Set (lsuc 0ℓ ⊔ˡ e)
  KnownVarianceConsequences = Unbounded {Θ} loc finloc → (atSg rate finrate ψ₀ ≃ 0S → ⊥) →
    MarginalSpans {Θ} known-η ×
    (∀ N → MarginalSufficientAt {Θ} {Ψ} G.η G.A-stat fη fA stat (times {Θ} {Ψ} (dirac {Ψ} ψ₀)) ends N ×
           MarginalMinimalAt {Θ} {Ψ} G.η G.A-stat fη fA stat (times {Θ} {Ψ} (dirac {Ψ} ψ₀)) ends N)
