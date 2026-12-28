{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem from almost every data set, with a nuisance ψ that is
-- never shown to the head (UAT.md, B23): statements, as types.
--
-- The model is that of Stats.Pairs.MarginalStatements: a family with
-- parameters (θ , ψ), natural parameters η and statistic tstar.  ρ θ is the
-- law of ψ given θ, any s-finite measure.  Training sees θ and the pool z
-- of a data set of size M.  The head q z is a log-weight on Θ alone.
--
--   RightAt π xs      under the prior π of θ, the head's posterior at the
--                     pool of xs is the marginal posterior of θ given xs,
--                     with ψ integrated out, whatever the normalisers
--   LogMarginal L     e^{L xs θ} is the marginal likelihood of xs at θ
--   LogContinuous L   L xs θ is continuous in Σ tstar, at every θ
--   BoundedNuisance   ∣η j (θ , ψ)∣ ≤ H θ for every ψ and j
--   BoundedContinuous such a model with marginal likelihoods in (0, ∞) has
--                     a continuous L
--
-- Good data sets, Dense and FullSupport are those of
-- Stats.Pairs.AlmostStatements; they do not mention the head.
--
--   DenseMarginal        head continuous in the pool, L continuous, the
--                        good sets dense, the head right on them for every
--                        δ_θ₀ + δ_θ₁: tω is marginally sufficient at M, for
--                        every prior of θ, and the head is right everywhere
--   OnePriorMarginal     the same from one prior π that sees every θ
--   AlmostMarginal, AlmostOnePriorMarginal   and from a head right off a
--                        null set of a law of full support
--   AlmostMarginalPairs, AlmostOnePriorMarginalPairs   so, if tstar is
--                        marginally minimal at M ≥ 2m, tω is sufficient at
--                        every size, for (θ , ψ) and so for θ
--
-- The proofs are in Stats.Pairs.AlmostMarginal and AlmostMarginalBounded.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AlmostMarginalStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _+_; _≤_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _+S_; -S_; signedRing)
open OmegaSemiring A using (_≈_; _*_; 0#; 1#)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; expWT; atSg)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (XW; TQ; _≈ᴹ_)
open SFiniteIncl (lemOf lem₁) using (ιPre)
open SFiniteNorm (lemOf lem₁) using (massP; normPre)
open SFiniteReweight (lemOf lem₁) using (reweightPre)
open SignedTest lem₁ using (SgT; FinT; FinTs; _∘T_; FinT-∘T)
open CondIID lem₁ using (jointM)
open HeadsStatements lem₁ using (Normalisable; Seen)
open NuisanceStatements lem₁ using (Pt; Positive; Lik; marginalPosterior; marginalLik; marg)
open PosteriorContrast lem₁ using (pairPrior)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

open import Stats.Pairs.Affine lem₁ using (_≤1/_; ChainConnected)
import Stats.Pairs.AlmostStatements lem₁ as Almost
open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood; EverySize)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior; MarginalSufficientAt; MarginalMinimalAt)
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox)

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  (ρ : Hom S Θ (TQ Ψ)) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

  BoundedNuisance : Set₁
  BoundedNuisance = ∀ (θ : Pt Θ) → Σ[ H ∈ ℕ ] (∀ (ψ : Pt Ψ) j → ∣ atSg (η j) (finη j) (θ , ψ) ∣ ≤F fromℕ H)

  module _ {e} {D : Set e} (tstar : D → Vec k) (M : ℕ) where

    private
      Data : Set e
      Data = Fin M → D

    -- the joint prior π(dθ) ρ(θ)(dψ)
    joint : Prior Θ → Prior ΘΨ
    joint π = jointM {Θ} {Ψ} π ρ

    lik : Prior Θ → Data → Lik {Θ} {Ψ}
    lik π xs = likelihood {ΘΨ} η A-stat finη finA tstar (joint π) xs

    PositiveMarginals : Set (lsuc 0ℓ ⊔ˡ e)
    PositiveMarginals = ∀ π xs θ → Positive (marg {Θ} {Ψ} ρ (lik π xs) θ)

    LogMarginal : (Data → Pt Θ → Sg) → Set (lsuc 0ℓ ⊔ˡ e)
    LogMarginal ℓ = ∀ π xs θ → marg {Θ} {Ψ} ρ (lik π xs) θ ≈ expW (ℓ xs θ)

    LogContinuous : (Data → Pt Θ → Sg) → Set (lsuc 0ℓ ⊔ˡ e)
    LogContinuous ℓ = ∀ θ xs n → Σ[ δ ∈ ℕ ] (∀ ys →
      (∀ j → (sumV (λ i → tstar (ys i)) j +S -S sumV (λ i → tstar (xs i)) j) ≤1/ δ) →
      (ℓ ys θ +S -S ℓ xs θ) ≤1/ n)

    ContinuousMarginal : Set (lsuc 0ℓ ⊔ˡ e)
    ContinuousMarginal = Σ[ ℓ ∈ (Data → Pt Θ → Sg) ] (LogMarginal ℓ × LogContinuous ℓ)

    BoundedContinuous : Set (lsuc 0ℓ ⊔ˡ e)
    BoundedContinuous = BoundedNuisance → PositiveMarginals → ContinuousMarginal

    --------------------------------------------------------------------
    -- the head

    module _ {n : ℕ} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z)) where

      private
        -- the head as a function of (θ , ψ); only to name the notions of
        -- Stats.Pairs.AlmostStatements that do not depend on it
        q′ : Vec n → SgT ΘΨ
        q′ z = q z ∘T fstQ S {Θ} {Ψ}

        fq′ : ∀ z → FinT (q′ z)
        fq′ z = FinT-∘T {f = q z} (fstQ S {Θ} {Ψ}) (finq z)

      headWeight : Data → Hom S Θ WQ
      headWeight xs = expWT (q (sumV (λ i → tω (xs i))))

      RightAt : Prior Θ → Data → Set₁
      RightAt π xs = ∀ c c′ (hc : massP {Θ} (reweightPre {Θ} (headWeight xs) π) * c ≈ 1#)
        (hc′ : massP {Θ} (marginalPosterior {Θ} {Ψ} (joint π) (lik π xs)) * c′ ≈ 1#) →
        _≈ᴹ_ {Θ} (ιPre {Θ} (normPre {Θ} (reweightPre {Θ} (headWeight xs) π) c hc))
                 (ιPre {Θ} (normPre {Θ} (marginalPosterior {Θ} {Ψ} (joint π) (lik π xs)) c′ hc′))

      Conclusion : Set (lsuc 0ℓ ⊔ˡ e)
      Conclusion = MarginalSufficientAt {Θ} {Ψ} η A-stat finη finA tstar joint tω M × (∀ π xs → RightAt π xs)

      EveryPair : Set (lsuc 0ℓ ⊔ˡ e)
      EveryPair = EverySize {ΘΨ} η A-stat finη finA tstar tω ×
        (∀ N → MarginalSufficientAt {Θ} {Ψ} η A-stat finη finA tstar joint tω N)

      -- of a prior, at the good sets
      Proper : ∀ {g} → (Data → Set g) → Prior Θ → Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
      Proper Good π = ∀ xs → Good xs →
        (Normalisable {Θ} (reweightPre {Θ} (headWeight xs) π) ×
         Normalisable {Θ} (marginalPosterior {Θ} {Ψ} (joint π) (lik π xs))) ×
        (∀ θ → Seen {Θ} π (headWeight xs) (marginalLik {Θ} {Ψ} ρ (lik π xs)) θ ×
               Seen {Θ} π (marginalLik {Θ} {Ψ} ρ (lik π xs)) (headWeight xs) θ)

      Dense : ∀ {g} → (Data → Set g) → Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
      Dense Good = Almost.Dense {ΘΨ} η A-stat finη finA tstar tω M q′ fq′ Good

      DenseMarginal : ∀ {g} → (Data → Set g) → Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
      DenseMarginal Good = Almost.HeadContinuous q finq → ContinuousMarginal → Dense Good →
        (∀ θ₀ θ₁ xs → Good xs → RightAt (pairPrior {Θ} θ₀ θ₁) xs) → Conclusion

      OnePriorMarginal : ∀ {g} → (Data → Set g) → Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
      OnePriorMarginal Good = ∀ π → Almost.HeadContinuous q finq → ContinuousMarginal → Dense Good →
        Proper Good π → (∀ xs → Good xs → RightAt π xs) → Conclusion

      ------------------------------------------------------------------
      -- null sets

      module _ (𝒳 : QBS S) (sets : Pt 𝒳 → Data) where

        private
          Off : Hom S 𝒳 WQ → Data → Set (lsuc 0ℓ ⊔ˡ e)
          Off = Almost.GoodOff {ΘΨ} η A-stat finη finA tstar tω M q′ fq′ 𝒳 sets

        -- P has full support, and bad vanishes off a P-null set
        Law : Prior 𝒳 → Hom S 𝒳 WQ → Set (lsuc 0ℓ ⊔ˡ e)
        Law P bad = Almost.Null {ΘΨ} η A-stat finη finA tstar tω M q′ fq′ 𝒳 sets P bad ×
          Almost.FullSupport {ΘΨ} η A-stat finη finA tstar tω M q′ fq′ 𝒳 sets P

        RightOff : Hom S 𝒳 WQ → Prior Θ → Set₁
        RightOff bad π = ∀ x → (map bad ⟨$⟩ x) ≈ 0# → RightAt π (sets x)

        AlmostMarginal : Set (lsuc 0ℓ ⊔ˡ e)
        AlmostMarginal = ∀ P bad → Law P bad → Almost.HeadContinuous q finq → ContinuousMarginal →
          (∀ θ₀ θ₁ → RightOff bad (pairPrior {Θ} θ₀ θ₁)) → Conclusion

        AlmostOnePriorMarginal : Set (lsuc 0ℓ ⊔ˡ e)
        AlmostOnePriorMarginal = ∀ P bad → Law P bad → ∀ π → Almost.HeadContinuous q finq → ContinuousMarginal →
          Proper (Off bad) π → RightOff bad π → Conclusion

        module _ (m : ℕ) where

          -- the hypotheses of marginal-joint, but for sufficiency at M
          Pairs : Set (lsuc 0ℓ ⊔ˡ e)
          Pairs = 1 ≤ m × TupleBox m tω × ChainConnected tω × (m + m ≤ M) ×
            MarginalMinimalAt {Θ} {Ψ} η A-stat finη finA tstar joint tstar M

          AlmostMarginalPairs : Set (lsuc 0ℓ ⊔ˡ e)
          AlmostMarginalPairs = ∀ P bad → Law P bad → Almost.HeadContinuous q finq → ContinuousMarginal →
            (∀ θ₀ θ₁ → RightOff bad (pairPrior {Θ} θ₀ θ₁)) → Pairs → EveryPair

          AlmostOnePriorMarginalPairs : Set (lsuc 0ℓ ⊔ˡ e)
          AlmostOnePriorMarginalPairs = ∀ P bad → Law P bad → ∀ π → Almost.HeadContinuous q finq →
            ContinuousMarginal → Proper (Off bad) π → RightOff bad π → Pairs → EveryPair
