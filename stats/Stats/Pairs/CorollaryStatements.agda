{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Corollaries of the PAIRS theorem, for exponential families:
-- statements, as types.  The proofs are in Stats.Pairs.Corollaries and,
-- for networks, Stats.Pairs.NetworkCorollaries.
--
-- The model, the statistic tstar and the embedder tω are those of
-- Stats.Pairs.Theorem, and so is SufficientAt N (under every prior).
--
--   Regular          the hypotheses of joined-pairs-theorem on tω, in one type
--   RegularContinuous   with tstar uniformly continuous in tω on the data
--                    sent into the box, as joined-statistic-affine asks
--   SufficientUnder μ N   sufficient at size N under the one prior μ
--   Proper μ N       under μ the posterior is defined for data sets of size N,
--                    and μ sees every parameter (Seen, from qbs)
--   Charges μ θ      μ charges every neighbourhood of θ, as seen by η and A
--
-- One training size (Corollary 3 of the paper):
--   SmallerSize      sufficient at M is sufficient at every N ≤ M
--   OneSize          sufficient at one size M ≥ 2 is sufficient at every
--                    size
--   OneSizeAffine    and with the continuity, the statistic is affine in the
--                    embedding if the family is minimal (Separates)
--   SameClass        for a minimal family, tstar is an affine function of
--                    each of two such embedders; and the first is an affine
--                    function of the second if its matrix has a left inverse
-- Two such embedders need not be affine functions of each other if they have
-- more outputs than tstar: for tstar = x₁, take (x₁ , x₂) and (x₁ , x₂³).
-- Hence the left inverse.  It exists only if the first embedder has at most
-- as many outputs as tstar; for a larger one that clause says nothing.
--
-- One prior:
--   OnePrior         sufficient at N under one proper prior is sufficient at
--                    N under every prior
--   ChargesSeen, AtomsSeen   a prior that charges every neighbourhood of
--                    every θ, or has an atom at every θ, sees every θ
--   PairProper       if Θ has two points, δ_θ₀ + δ_θ₁ is proper
--   OneSizeOnePrior, OneSizeOnePriorAffine   the conclusions of OneSize and
--                    OneSizeAffine, from one size M ≥ 2 and one proper prior
--
-- Networks:
--   NetworkRegular   a network with a PairsBox is Regular
--   NetworkRegularContinuous   and RegularContinuous, if the statistic is
--                    uniformly continuous in it on the box
--   NetworkOneSizeOnePrior, NetworkOneSizeOnePriorAffine   so
--                    OneSizeOnePrior and OneSizeOnePriorAffine hold for it
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.CorollaryStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ-syntax; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.PairsTheorem using (module PairsTheorem)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _+S_; -S_; signedRing)
open OmegaSemiring A using (1#) renaming (_≤_ to _≤ᶜ_)
open SgLinAlg signedRing using (Vec; Mat; _≈V_; _≈M_; _*M_; idM)
open ExpFamAlg signedRing using (sumV)
open ExpFamilyPost lem₁ using (module Posteriors)
open ExpWeight lem₁ using (atSg)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SFiniteReweight (lemOf lem₁) using (reweightPre)
open SignedLog lem₁ using (PosQ)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open HeadsStatements lem₁ using (Normalisable; Seen; Atom)
open PairsTheorem lem₁ using (Affine)
open PosteriorContrast lem₁ using (SamePosterior; pairPrior; ηAt)
open SignedInstance lem₁
  using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Continuity F L using (LocallyUC)
open import UAT.Net.Deep F L using (Deep)

open import Stats.Pairs.Affine lem₁ using (ContainsBox; JoinedToBox; ContinuousOn; _≤1/_)
open import Stats.Pairs.Network lem₁ using (Input; embed; PairsBox)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt; Separates)

------------------------------------------------------------------------
-- The hypotheses on an embedder

-- (As a record it takes minutes to check, for the reason given at
-- DatumContinuous in Stats.Pairs.Affine.)
Regular : ∀ {e} {D : Set e} {m : ℕ} → (D → Vec m) → Set (lsuc 0ℓ ⊔ˡ e)
Regular {m = m} tω = Σ[ l ∈ Vec m ] Σ[ u ∈ Vec m ] (∀ i → l i <S u i) × ContainsBox tω l u × JoinedToBox tω l u

-- The affine form of the statistic asks this of tstar too.
RegularContinuous : ∀ {e} {D : Set e} {k m : ℕ} → (D → Vec k) → (D → Vec m) → Set (lsuc 0ℓ ⊔ˡ e)
RegularContinuous tstar tω = Σ[ reg ∈ Regular tω ] Σ[ ω ∈ (ℕ → ℕ) ]
  ContinuousOn tω (proj₁ reg) (proj₁ (proj₂ reg)) tstar ω

------------------------------------------------------------------------
-- Exponential families

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) where

  private
    Point : Set₁
    Point = Setoid.Carrier (QBS.Carrier Θ)

    Prior : Set₁
    Prior = C.Pre (XW Θ)

    diff : Sg → Sg → Sg
    diff x y = x +S -S y

  -- Some U ≤ 1 with ∫ U dμ > 0 vanishes at all θ′ with η or A further than
  -- 1/(n+1) from its value at θ.  True at every θ if μ has full support and η
  -- and A are continuous.
  Charges : Prior → Point → Set₁
  Charges μ θ = ∀ n → Σ[ U ∈ Hom S Θ WQ ] ((∀ θ′ → map U ⟨$⟩ θ′ ≤ᶜ 1#) ×
    (∀ θ′ → PosQ (map U ⟨$⟩ θ′) →
      (∀ j → diff (ηAt {Θ} η A-stat finη finA θ′ j) (ηAt {Θ} η A-stat finη finA θ j) ≤1/ n) ×
      diff (atSg A-stat finA θ′) (atSg A-stat finA θ) ≤1/ n) ×
    PosQ (∫ᴹ {Θ} μ U))

  module _ {e} {D : Set e} (tstar : D → Vec k) where

    -- The likelihood of a data set.  (It does not depend on μ, which is a
    -- parameter of qbs's module.)
    likelihood : Prior → ∀ {N} → (Fin N → D) → Hom S Θ WQ
    likelihood μ xs = Posteriors.likData {Θ} μ η A-stat finη finA (λ i → tstar (xs i))

    SeesAll : Prior → ℕ → Set (lsuc 0ℓ ⊔ˡ e)
    SeesAll μ N = ∀ (xs ys : Fin N → D) θ → Seen {Θ} μ (likelihood μ xs) (likelihood μ ys) θ

    Proper : Prior → ℕ → Set (lsuc 0ℓ ⊔ˡ e)
    Proper μ N = (∀ (xs : Fin N → D) → Normalisable {Θ} (reweightPre {Θ} (likelihood μ xs) μ)) × SeesAll μ N

    ChargesSeen : Set (lsuc 0ℓ ⊔ˡ e)
    ChargesSeen = ∀ μ → (∀ θ → Charges μ θ) → ∀ N → SeesAll μ N

    AtomsSeen : Set (lsuc 0ℓ ⊔ˡ e)
    AtomsSeen = ∀ μ → (∀ θ → Atom {Θ} (∫ᴹ {Θ} μ) θ) → ∀ N → SeesAll μ N

    PairProper : Set (lsuc 0ℓ ⊔ˡ e)
    PairProper = ∀ θ₀ θ₁ → (∀ θ → Setoid._≈_ (QBS.Carrier Θ) θ θ₀ ⊎ Setoid._≈_ (QBS.Carrier Θ) θ θ₁) →
      ∀ N → Proper (pairPrior {Θ} θ₀ θ₁) N

    module _ {m : ℕ} (tω : D → Vec m) where

      private
        Suff : ℕ → Set (lsuc 0ℓ ⊔ˡ e)
        Suff = SufficientAt {Θ} η A-stat finη finA tstar tω

      SufficientUnder : Prior → ℕ → Set (lsuc 0ℓ ⊔ˡ e)
      SufficientUnder μ N = ∀ (xs ys : Fin N → D) → sumV (λ i → tω (xs i)) ≈V sumV (λ i → tω (ys i)) →
        SamePosterior {Θ} η A-stat finη finA μ (λ i → tstar (xs i)) (λ i → tstar (ys i))

      EverySize : Set (lsuc 0ℓ ⊔ˡ e)
      EverySize = ∀ N → Suff N

      -- The affine form of the statistic, for a minimal family.
      AffineStatistic : Set (lsuc 0ℓ ⊔ˡ e)
      AffineStatistic = Separates {Θ} η A-stat finη finA tstar tω →
        Σ[ M ∈ Mat k m ] Σ[ b ∈ Vec k ] Affine tstar tω M b

      SmallerSize : Set (lsuc 0ℓ ⊔ˡ e)
      SmallerSize = ∀ {N M} → N ≤ M → Suff M → Suff N

      OneSize : Set (lsuc 0ℓ ⊔ˡ e)
      OneSize = Regular tω → ∀ {M} → 2 ≤ M → Suff M → EverySize

      OneSizeAffine : Set (lsuc 0ℓ ⊔ˡ e)
      OneSizeAffine = RegularContinuous tstar tω → ∀ {M} → 2 ≤ M → Suff M → AffineStatistic

      OnePrior : Set (lsuc 0ℓ ⊔ˡ e)
      OnePrior = ∀ μ N → Proper μ N → SufficientUnder μ N → Suff N

      OneSizeOnePrior : Set (lsuc 0ℓ ⊔ˡ e)
      OneSizeOnePrior = Regular tω → ∀ {M} → 2 ≤ M → ∀ μ → Proper μ M → SufficientUnder μ M → EverySize

      OneSizeOnePriorAffine : Set (lsuc 0ℓ ⊔ˡ e)
      OneSizeOnePriorAffine = RegularContinuous tstar tω → ∀ {M} → 2 ≤ M → ∀ μ → Proper μ M →
        SufficientUnder μ M → AffineStatistic

    module _ {m₁ m₂ : ℕ} (t₁ : D → Vec m₁) (t₂ : D → Vec m₂) where

      SameClass : Set (lsuc 0ℓ ⊔ˡ e)
      SameClass = RegularContinuous tstar t₁ → RegularContinuous tstar t₂ → Separates {Θ} η A-stat finη finA tstar t₁ →
        ∀ {M₁ M₂} → 2 ≤ M₁ → 2 ≤ M₂ →
        SufficientAt {Θ} η A-stat finη finA tstar t₁ M₁ → SufficientAt {Θ} η A-stat finη finA tstar t₂ M₂ →
        Σ[ A₁ ∈ Mat k m₁ ] Σ[ b₁ ∈ Vec k ] Σ[ A₂ ∈ Mat k m₂ ] Σ[ b₂ ∈ Vec k ]
          (Affine tstar t₁ A₁ b₁ × Affine tstar t₂ A₂ b₂ ×
           (∀ (R : Mat m₁ k) → R *M A₁ ≈M idM → Σ[ B ∈ Mat m₁ m₂ ] Σ[ c ∈ Vec m₁ ] Affine t₁ t₂ B c))

------------------------------------------------------------------------
-- Networks

module _ {p D d : ℕ} (N : Deep p D d) {a b : Vec p} (σ : Sg → Sg) where

  private
    net : Input a b → Vec d
    net = embed ⟦ N ⟧ᵈ⟨ σ ⟩

  -- The box is the one of jacobian-pairs, continuous-pairs, etc.
  NetworkRegular : Set₂
  NetworkRegular = LocallyUC σ → PairsBox net → Regular net

  NetworkRegularContinuous : Set₂
  NetworkRegularContinuous = LocallyUC σ → (box : PairsBox net) → ∀ {k} (tstar : Input a b → Vec k) {ω} →
    ContinuousOn net (proj₁ box) (proj₁ (proj₂ box)) tstar ω → RegularContinuous tstar net

  NetworkOneSizeOnePrior : Set₂
  NetworkOneSizeOnePrior = LocallyUC σ → PairsBox net →
    ∀ {Θ : QBS S} {k} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
    (tstar : Input a b → Vec k) →
    ∀ {M} → 2 ≤ M → ∀ μ → Proper {Θ} η A-stat finη finA tstar μ M →
    SufficientUnder {Θ} η A-stat finη finA tstar net μ M → EverySize {Θ} η A-stat finη finA tstar net

  NetworkOneSizeOnePriorAffine : Set₂
  NetworkOneSizeOnePriorAffine = LocallyUC σ → (box : PairsBox net) →
    ∀ {Θ : QBS S} {k} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
    (tstar : Input a b → Vec k) {ω} → ContinuousOn net (proj₁ box) (proj₁ (proj₂ box)) tstar ω →
    ∀ {M} → 2 ≤ M → ∀ μ → Proper {Θ} η A-stat finη finA tstar μ M →
    SufficientUnder {Θ} η A-stat finη finA tstar net μ M → AffineStatistic {Θ} η A-stat finη finA tstar net
