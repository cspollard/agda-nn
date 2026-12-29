{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A nuisance whose natural parameters may be unbounded (UAT.md, B24e):
-- statements, as types.
--
-- The family has parameters (θ , ψ), natural parameters η, log-partition
-- A and ρ θ is the law of ψ given θ.  Z M θ T is the integral of
-- e^{⟨η(θ,ψ), T⟩ − M A(θ,ψ)} over ψ: at T the sum of the statistic over M
-- data it is their marginal likelihood (L-lik is the likelihood of one
-- datum).  shift T R σ is a corner of the box of half width R around T.
--
--   CornerContinuous   if Z is finite at the corners and positive at T,
--                      its logarithm is continuous at T
--   CornerMarginal     so if every θ and data set have such a box (R may
--                      depend on both), ContinuousMarginal of
--                      Stats.Pairs.TheoremOneStatements holds
--   TheoremOneUnbounded  theorem-1 with that condition in place of
--                      ContinuousMarginal
--   BoundedCorner      a bounded nuisance with finite marginal
--                      likelihoods satisfies the condition
--
-- The proofs are in Stats.Pairs.UnboundedContinuous, UnboundedMarginal
-- and UnboundedTheorem.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.UnboundedStatements (lem₁ : LEM₁) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; Bnd; _≃_; mk≃; finite; _+S_; -S_; 0S; 1S; signedRing)
open OmegaSemiring A using (_≈_; 0#)
open SubSemiring finite using (Is-0)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (sumV; scaleA)
open ExpFamily lem₁ using (dotT)
open ExpWeight lem₁ using (expW; expWT)
open ExpFamilyKL lem₁ using (expW-logS)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open SFinite (lemOf lem₁) using (TQ)
open SFiniteNorm (lemOf lem₁) using (massP)
open SignedLog lem₁ using (PosQ; logS)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs; _+T_; -T_; scaleT)
open NuisanceStatements lem₁ using (Pt; Positive; Lik; marg)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)

open import Stats.Pairs.Affine lem₁ using (_≤1/_)
open import Stats.Pairs.AlmostMarginalStatements lem₁ using (BoundedNuisance)
import Stats.Pairs.AlmostStatements lem₁ as Almost
open import Stats.Pairs.TheoremOneStatements lem₁

-- the logarithm of a value in (0, ∞).  abstract: unfolding it in a type
-- exhausts the heap
abstract
  logOf : (c : Cut) → Positive c → Sg
  logOf c p = logS c (proj₁ p) (bnd-rat c (proj₂ p))

  exp-logOf : ∀ (c : Cut) (p : Positive c) → expW (logOf c p) ≈ c
  exp-logOf c p = expW-logS c (proj₁ p) (bnd-rat c (proj₂ p))

  logOf-irr : ∀ (c : Cut) (p p′ : Positive c) → logOf c p ≃ logOf c p′
  logOf-irr c p p′ = mk≃ 0# Is-0 (OmegaSemiring.refl A)

sign : Bool → Sg → Sg
sign true  R = R
sign false R = -S R

shift : ∀ {k} → Vec k → Sg → (Fin k → Bool) → Vec k
shift T R σ j = T j +S sign (σ j) R

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  (ρ : Hom S Θ (TQ Ψ)) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

  -- ⟨η, T⟩ − M A, and its exponential
  test : ℕ → Vec k → SgT ΘΨ
  test M T = dotT k T η +T (-T (scaleT (scaleA M 1S) A-stat))

  weight : ℕ → Vec k → Lik {Θ} {Ψ}
  weight M T = expWT (test M T)

  -- the integral over ψ
  Z : ℕ → Vec k → Pt Θ → Cut
  Z M T θ = marg {Θ} {Ψ} ρ (weight M T) θ

  CornerFinite : ℕ → Pt Θ → Vec k → Sg → Set₁
  CornerFinite M θ T R = ∀ (σ : Fin k → Bool) → Bnd (Z M (shift T R σ) θ)

  -- every T′ within 1/(δ+1) of T has Z in (0, ∞), with logarithm within
  -- 1/(n+1) of that at T
  Within : ∀ M θ (T : Vec k) → Positive (Z M T θ) → ℕ → ℕ → Set₁
  Within M θ T p n δ = ∀ (T′ : Vec k) → (∀ j → (T′ j +S -S T j) ≤1/ δ) →
    Σ[ p′ ∈ Positive (Z M T′ θ) ] ((logOf (Z M T′ θ) p′ +S -S logOf (Z M T θ) p) ≤1/ n)

  CornerContinuous : Set₁
  CornerContinuous = ∀ M θ (T : Vec k) R → 0S <S R → CornerFinite M θ T R → (pos : PosQ (Z M T θ)) →
    Σ[ fin ∈ Bnd (Z M T θ) ] (∀ n → Σ[ δ ∈ ℕ ] Within M θ T (pos , fin) n δ)
  PositiveMass : Set₁
  PositiveMass = ∀ (θ : Pt Θ) → PosQ (massP {Ψ} (map ρ ⟨$⟩ θ))

  module _ {e} {D : Set e} (t : D → Vec k) where

    -- the likelihood of one datum
    L-lik : D → Lik {Θ} {Ψ}
    L-lik x = weight 1 (t x)

    module _ (M : ℕ) where

      private
        Data : Set e
        Data = Fin M → D

      CornerCondition : Set (lsuc 0ℓ ⊔ˡ e)
      CornerCondition = ∀ θ (xs : Data) → Σ[ R ∈ Sg ] (0S <S R × CornerFinite M θ (sumV (λ i → t (xs i))) R)

      BoundedCorner : Set (lsuc 0ℓ ⊔ˡ e)
      BoundedCorner = BoundedNuisance {Θ} {Ψ} η A-stat finη finA ρ →
        (∀ θ (xs : Data) → Bnd (Z M (sumV (λ i → t (xs i))) θ)) → CornerCondition

      module _ {r} (Near : ℕ → D → D → Set r) where

        StatisticContinuous : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
        StatisticContinuous = ∀ x n → Σ[ δ ∈ ℕ ] (∀ y → Near δ x y → ∀ j → (t y j +S -S t x j) ≤1/ n)

        CornerMarginal : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
        CornerMarginal = PositiveMass →
          (∀ {n n′} → n ≤ n′ → ∀ x y → Near n′ x y → Near n x y) →
          StatisticContinuous → CornerCondition →
          ∀ {n} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z)) →
          ContinuousMarginal {Θ} {Ψ} L-lik ρ M tω q finq Near

        module _ {n : ℕ} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z))
          (𝒳 : QBS S) (sets : Pt 𝒳 → Data) {j : ℕ} (s : D → Vec j) (m : ℕ) where

          TheoremOneUnbounded : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
          TheoremOneUnbounded =
            Sizes {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets s m →
            ∀ P loss → Law {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets P loss → ∀ π →
            Decreasing {Θ} {Ψ} L-lik ρ M tω q finq Near → EmbedderContinuous {Θ} {Ψ} L-lik ρ M tω q finq Near →
            Almost.HeadContinuous q finq →
            PositiveMass → StatisticContinuous → CornerCondition →
            LossIsKL {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets s m loss π →
            SeesOff {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets s m loss π →
            Everything {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets s m
