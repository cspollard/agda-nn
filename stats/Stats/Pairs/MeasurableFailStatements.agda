{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A head that is only measurable is not enough for theorem-1-right
-- (UAT.md, B24d): statements, as types, about the model of
-- Stats.Pairs.MeasurableFailModel, for every function A on Θ.  The proofs
-- have the same names in Stats.Pairs.MeasurableFail*.
--
--   HypothesesAtTwo   every hypothesis of TheoremOneRight at M = 2 and
--                     m = 1 but the continuity of the head, for a prior π
--                     with an atom at both θ; the head is right at every
--                     pair of atoms, under every prior
--   Further           the paper's further hypotheses: s is sufficient and
--                     minimal at every size, and the head head₁ is right
--                     at every atom at size 1, under every prior
--   Failure           the conclusions fail: tω is not sufficient at size 3,
--                     and s is not an affine function of tω
--   ContinuityNeeded  so TheoremOneRight without HeadContinuous is false,
--                     and this head is not continuous
--   HeadMeasurable    the heads are measurable functions of the pool z,
--                     given as a difference of two points of [0, ∞], and θ
--   Normalised        e^{θ x² − A θ} is a density against the law ν of an
--                     atom (Stats.Pairs.MeasurableFailNormal finds such A)
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import Relation.Binary.Bundles using (Setoid)

module Stats.Pairs.MeasurableFailStatements (lem₁ : LEM₁)
  (A : Setoid.Carrier (QBS.Carrier (BoolOn.BoolQ S)) → Bounded.Sg (Lebesgue.A (lemOf lem₁))) where

open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Lift; lower)

open import QBS.Limits using (_×Q_; 1Q)
open import QBS.Complete using (copairΣ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PairsTheorem using (module PairsTheorem)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

private
  Leb = Lebesgue.A (lemOf lem₁)

open Bounded Leb using (Sg; _≃_; signedRing)
open OmegaSemiring Leb using (_≈_; 1#)
open SgLinAlg signedRing using (Vec; Mat)
open ExpWeight lem₁ using (expW; atSg)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (TQ; ∫ᴹ)
open SignedTest lem₁ using (SgT; FinT)
open HeadsStatements lem₁ using (Atom)
open NuisanceStatements lem₁ using (Lik; Pt)
open PairsTheorem lem₁ using (Affine)
open PosteriorContrast lem₁ using (pairPrior)
open BoolOn S using (BoolQ; trueQ; falseQ)

open import Stats.Pairs.AlmostStatements lem₁ using (HeadContinuous)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.TheoremOneStatements lem₁
open import Stats.Pairs.MeasurableFailModel lem₁ A

π : Prior BoolQ
π = pairPrior {BoolQ} trueQ falseQ

HypothesesAtTwo : Set₁
HypothesesAtTwo =
  Sizes {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near 𝒳 sets s 1 ×
  Law {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near 𝒳 sets P bad ×
  Decreasing {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near ×
  EmbedderContinuous {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near ×
  ContinuousMarginal {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near ×
  (∀ θ → Atom {BoolQ} (∫ᴹ {BoolQ} π) θ) ×
  Proper {BoolQ} {BoolQ} L-lik ρ 2 tω q finq
    (GoodOff {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near 𝒳 sets bad) π ×
  (∀ π′ → RightOff {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near 𝒳 sets bad π′)

Further : Set₁
Further =
  (∀ N → MarginalSufficient {BoolQ} {BoolQ} L-lik ρ s N) ×
  (∀ N → MarginalMinimal {BoolQ} {BoolQ} L-lik ρ s N) ×
  (∀ π′ a → RightAt {BoolQ} {BoolQ} L-lik ρ 1 tω q₁ finq₁ π′ (λ _ → datum a))

Failure : Set₁
Failure =
  (MarginalSufficient {BoolQ} {BoolQ} L-lik ρ tω 3 → ⊥) ×
  ((Σ[ W ∈ Mat 1 1 ] Σ[ b ∈ Vec 1 ] Affine s tω W b) → ⊥)

-- theorem-1-right with no continuity asked of the head
TheoremOneRightAnyHead : Set₂
TheoremOneRightAnyHead =
  ∀ {Θ Ψ : QBS S} {D : Set₁} (L : D → Lik {Θ} {Ψ}) (ρ′ : Hom S Θ (TQ Ψ)) (M : ℕ)
    {n} (t : D → Vec n) (head : Vec n → SgT Θ) (fin : ∀ z → FinT (head z))
    (near : ℕ → D → D → Set₁) (𝒴 : QBS S) (pick : Pt 𝒴 → (Fin M → D)) {j} (stat : D → Vec j) (m : ℕ) →
  Sizes {Θ} {Ψ} L ρ′ M t head fin near 𝒴 pick stat m →
  ∀ law bad′ → Law {Θ} {Ψ} L ρ′ M t head fin near 𝒴 pick law bad′ →
  ∀ π′ → Decreasing {Θ} {Ψ} L ρ′ M t head fin near × EmbedderContinuous {Θ} {Ψ} L ρ′ M t head fin near ×
    ContinuousMarginal {Θ} {Ψ} L ρ′ M t head fin near →
  Proper {Θ} {Ψ} L ρ′ M t head fin (GoodOff {Θ} {Ψ} L ρ′ M t head fin near 𝒴 pick bad′) π′ →
  RightOff {Θ} {Ψ} L ρ′ M t head fin near 𝒴 pick bad′ π′ →
  Everything {Θ} {Ψ} L ρ′ M t head fin near 𝒴 pick stat m

ContinuityNeeded : Set₂
ContinuityNeeded = (TheoremOneRightAnyHead → ⊥) × (HeadContinuous q finq → ⊥)

-- a test on (pool⁺ , pool⁻) and θ with the values of the head at pool⁺ − pool⁻
HeadMeasurable : (head : Vec 1 → SgT BoolQ) → (∀ z → FinT (head z)) → Set₁
HeadMeasurable head fin =
  Σ[ Q ∈ SgT (_×Q_ S (_×Q_ S WQ WQ) BoolQ) ] Σ[ finQ ∈ FinT Q ]
    (∀ (z : Vec 1) θ → atSg Q finQ ((Sg.pos (z zero) , Sg.neg (z zero)) , θ) ≃ atSg (head z) (fin z) θ)

-- the density of an atom at θ, as a function of its number
density : Pt BoolQ → Hom S ℕQ WQ
density θ = copairΣ S {I = Lift _ ℕ} (λ _ → 1Q S) (λ n → constW {1Q S}
  (expW (atSg (datumTest (datum (decode (lower n)))) (datumTest-fin (datum (decode (lower n)))) θ)))

Normalised : Set₁
Normalised = ∀ θ → ∫ᴹ {ℕQ} ν (density θ) ≈ 1#
