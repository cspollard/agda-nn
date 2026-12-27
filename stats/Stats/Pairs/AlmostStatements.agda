{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem from a head that is right for almost every data set:
-- statements, as types.  The proofs are in Stats.Pairs.Almost (dense
-- good sets) and Stats.Pairs.AlmostNull (null sets).
--
-- The model, tstar, tω and SufficientAt are those of
-- Stats.Pairs.Theorem.  A head q takes the pooled embedding z and gives
-- a log-weight on Θ; its posterior under μ is μ reweighted by e^{q z}
-- (headWeight) and normalised.
--
--   HeadContinuous q   z ↦ q z θ is continuous, at every θ and z
--   RightAt μ xs       the head's posterior at the pool of xs is the true
--                      posterior of xs, whatever the normalisers
--   HeadRightOn Good μ, HeadRightPairs Good   RightAt for every good xs,
--                      under μ, or under every prior δ_θ₀ + δ_θ₁
--   Dense Good         every data set is approximated, in tω and tstar,
--                      by good ones
--   OneProper Good μ   under μ both posteriors of a good set are defined,
--                      and μ sees every parameter (qbs's Seen)
--
--   DenseSufficient    HeadContinuous, Dense and HeadRightPairs give
--                      SufficientAt M
--   DenseHead          and the head is then right for every data set of
--                      size M under every prior
--   DensePairs         and, with Regular tω and M ≥ 2, SufficientAt N
--                      for every N
--   OnePriorSufficient, OnePriorHead, OnePriorPairs   the same from
--                      HeadRightOn under one prior μ with OneProper
--
-- Without continuity of the head the first is false for good sets that
-- are only dense: a dense set of pairs may hold no two with equal sums.
--
-- Null sets.  𝒳 is a space of data sets, sets x the data set of x, P a
-- measure on 𝒳 and bad a measurable function with ∫ bad dP = 0.
--
--   GoodOff bad        xs is sets x for some x with bad x = 0
--   FullSupport P      every data set has, at every precision, a
--                      measurable U with ∫ U dP > 0, positive only on
--                      data sets near it
--   NullDense          then GoodOff bad is Dense
--   AlmostSufficient, AlmostHead, AlmostPairs, and AlmostOnePrior*   the
--                      conclusions above from a head that is right off a
--                      P-null set
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AlmostStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (_+S_; -S_; signedRing)
open OmegaSemiring A using (_≈_; 0#)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expWT; atSg)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SFiniteReweight (lemOf lem₁) using (reweightPre)
open SignedLog lem₁ using (PosQ)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open HeadsStatements lem₁ using (SamePosterior; Normalisable; Seen)
open PosteriorContrast lem₁ using (pairPrior)
open Hom

open import Stats.Pairs.Affine lem₁ using (_≤1/_)
open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood; Regular)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt)

-- The head's log-weight is continuous in the pooled embedding.
HeadContinuous : ∀ {Θ : QBS S} {m : ℕ} (q : Vec m → SgT Θ) → (∀ z → FinT (q z)) → Set (lsuc 0ℓ)
HeadContinuous {Θ} {m} q finq = ∀ (θ : Setoid.Carrier (QBS.Carrier Θ)) (z : Vec m) n → Σ[ δ ∈ ℕ ] (∀ z′ →
  (∀ j → (z′ j +S -S z j) ≤1/ δ) → (atSg (q z′) (finq z′) θ +S -S atSg (q z) (finq z) θ) ≤1/ n)

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
         {e} {D : Set e} {m : ℕ} (tstar : D → Vec k) (tω : D → Vec m) (M : ℕ)
         (q : Vec m → SgT Θ) (finq : ∀ z → FinT (q z)) where

  private
    Point : Set₁
    Point = Setoid.Carrier (QBS.Carrier Θ)

    Prior : Set₁
    Prior = C.Pre (XW Θ)

    Data : Set e
    Data = Fin M → D

    Suff : ℕ → Set (lsuc 0ℓ ⊔ˡ e)
    Suff = SufficientAt {Θ} η A-stat finη finA tstar tω

  pool : Data → Vec m
  pool xs = sumV (λ i → tω (xs i))

  headWeight : Vec m → Hom S Θ WQ
  headWeight z = expWT (q z)

  trueWeight : Prior → Data → Hom S Θ WQ
  trueWeight μ xs = likelihood {Θ} η A-stat finη finA tstar μ xs

  RightAt : Prior → Data → Set₁
  RightAt μ xs = SamePosterior {Θ} μ (headWeight (pool xs)) (trueWeight μ xs)

  Close : ℕ → Data → Data → Set (lsuc 0ℓ)
  Close n xs ys = (∀ i j → (tω (ys i) j +S -S tω (xs i) j) ≤1/ n) ×
                  (∀ i j → (tstar (ys i) j +S -S tstar (xs i) j) ≤1/ n)

  EverywhereRight : Set (lsuc 0ℓ ⊔ˡ e)
  EverywhereRight = ∀ (μ : Prior) (xs : Data) → RightAt μ xs

  EverySizeSufficient : Set (lsuc 0ℓ ⊔ˡ e)
  EverySizeSufficient = ∀ N → Suff N

  ----------------------------------------------------------------------
  -- good data sets

  module _ {g} (Good : Data → Set g) where

    HeadRightOn : Prior → Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
    HeadRightOn μ = ∀ xs → Good xs → RightAt μ xs

    HeadRightPairs : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
    HeadRightPairs = ∀ θ₀ θ₁ → HeadRightOn (pairPrior {Θ} θ₀ θ₁)

    Dense : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
    Dense = ∀ xs n → Σ[ ys ∈ Data ] (Good ys × Close n xs ys)

    OneProper : Prior → Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
    OneProper μ = ∀ xs → Good xs →
      (Normalisable {Θ} (reweightPre {Θ} (headWeight (pool xs)) μ) ×
       Normalisable {Θ} (reweightPre {Θ} (trueWeight μ xs) μ)) ×
      (∀ θ → Seen {Θ} μ (headWeight (pool xs)) (trueWeight μ xs) θ ×
             Seen {Θ} μ (trueWeight μ xs) (headWeight (pool xs)) θ)

    DenseSufficient : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
    DenseSufficient = HeadContinuous q finq → Dense → HeadRightPairs → Suff M

    DenseHead : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
    DenseHead = HeadContinuous q finq → Dense → HeadRightPairs → EverywhereRight

    DensePairs : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
    DensePairs = HeadContinuous q finq → Dense → HeadRightPairs → Regular tω → 2 ≤ M → EverySizeSufficient

    OnePriorSufficient : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
    OnePriorSufficient = ∀ μ → HeadContinuous q finq → Dense → OneProper μ → HeadRightOn μ → Suff M

    OnePriorHead : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
    OnePriorHead = ∀ μ → HeadContinuous q finq → Dense → OneProper μ → HeadRightOn μ → EverywhereRight

    OnePriorPairs : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
    OnePriorPairs = ∀ μ → HeadContinuous q finq → Dense → OneProper μ → HeadRightOn μ →
      Regular tω → 2 ≤ M → EverySizeSufficient

  ----------------------------------------------------------------------
  -- null sets

  module _ (𝒳 : QBS S) (sets : Setoid.Carrier (QBS.Carrier 𝒳) → Data) where

    private
      Measure : Set₁
      Measure = C.Pre (XW 𝒳)

      Fn : Set₁
      Fn = Hom S 𝒳 WQ

    GoodOff : Fn → Data → Set (lsuc 0ℓ ⊔ˡ e)
    GoodOff bad xs = Σ[ x ∈ Setoid.Carrier (QBS.Carrier 𝒳) ] ((map bad ⟨$⟩ x) ≈ 0# × sets x ≡ xs)

    HeadRightOff : Fn → Prior → Set₁
    HeadRightOff bad μ = ∀ x → (map bad ⟨$⟩ x) ≈ 0# → RightAt μ (sets x)

    HeadRightPairsOff : Fn → Set₁
    HeadRightPairsOff bad = ∀ θ₀ θ₁ → HeadRightOff bad (pairPrior {Θ} θ₀ θ₁)

    Null : Measure → Fn → Set₁
    Null P bad = ∫ᴹ {𝒳} P bad ≈ 0#

    FullSupport : Measure → Set (lsuc 0ℓ ⊔ˡ e)
    FullSupport P = ∀ (xs : Data) n → Σ[ U ∈ Fn ]
      (PosQ (∫ᴹ {𝒳} P U) × (∀ x → PosQ (map U ⟨$⟩ x) → Close n xs (sets x)))

    NullDense : Set (lsuc 0ℓ ⊔ˡ e)
    NullDense = ∀ P bad → Null P bad → FullSupport P → Dense (GoodOff bad)

    AlmostSufficient : Set (lsuc 0ℓ ⊔ˡ e)
    AlmostSufficient = ∀ P bad → Null P bad → FullSupport P → HeadContinuous q finq →
      HeadRightPairsOff bad → Suff M

    AlmostHead : Set (lsuc 0ℓ ⊔ˡ e)
    AlmostHead = ∀ P bad → Null P bad → FullSupport P → HeadContinuous q finq →
      HeadRightPairsOff bad → EverywhereRight

    AlmostPairs : Set (lsuc 0ℓ ⊔ˡ e)
    AlmostPairs = ∀ P bad → Null P bad → FullSupport P → HeadContinuous q finq →
      HeadRightPairsOff bad → Regular tω → 2 ≤ M → EverySizeSufficient

    AlmostOnePriorSufficient : Set (lsuc 0ℓ ⊔ˡ e)
    AlmostOnePriorSufficient = ∀ P bad → Null P bad → FullSupport P → ∀ μ → HeadContinuous q finq →
      OneProper (GoodOff bad) μ → HeadRightOff bad μ → Suff M

    AlmostOnePriorHead : Set (lsuc 0ℓ ⊔ˡ e)
    AlmostOnePriorHead = ∀ P bad → Null P bad → FullSupport P → ∀ μ → HeadContinuous q finq →
      OneProper (GoodOff bad) μ → HeadRightOff bad μ → EverywhereRight

    AlmostOnePriorPairs : Set (lsuc 0ℓ ⊔ˡ e)
    AlmostOnePriorPairs = ∀ P bad → Null P bad → FullSupport P → ∀ μ → HeadContinuous q finq →
      OneProper (GoodOff bad) μ → HeadRightOff bad μ → Regular tω → 2 ≤ M → EverySizeSufficient
