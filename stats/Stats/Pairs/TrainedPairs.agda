{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Approximate PAIRS for posteriors (Stats.Pairs.TrainedStatements, B5).
--
--   separated           Separated′: a and w from the box, within C_J η
--   approximate-pairs   ApproximatePairs: one head for all N, KL ≤ (N C_J η)²
--   nearly-sufficient-at   NearlySufficient: equal pools give posteriors
--                       within KL (2 N C_J η)²
--   trained-pairs       TrainedPairs: both, from a head within η on pairs
--   in-box-pairs        InBoxPairs: no chains, the constant is (2k − 1) η
--
-- Route.  UAT.Pairs.StableChain (or StableBox) bounds the residual of
-- each log-likelihood ratio; TrainedCoefficients makes the coefficients
-- tests; TrainedHead gives the head.  For two data sets, affine-defect
-- gives the defect at size N, and TrainedSufficient the KL bound.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TrainedPairs (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _+S_; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT)
open EmbeddingSizeStatements lem₁ using (at)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

open import UAT.Base F L using (Point)
open import UAT.Pairs.StableStatements F L using (Filled; InBox; residual)
open import UAT.Pairs.StableBox F L using (box-stable)
open import UAT.Pairs.StableChain F L using (uniform-stable)
open import UAT.Pairs.StableDefect F L using (affine-defect)

open import Stats.Pairs.TrainedStatements lem₁
open import Stats.Pairs.TrainedHead lem₁ using (linear-head; head-defect)
open import Stats.Pairs.TrainedCoefficients lem₁ using (separates)
open import Stats.Pairs.TrainedSufficient lem₁ using (sufficient)

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : QBS.∣_∣ Θ) where

  private
    d : ℕ
    d = suc d′

  module _ (l u : Point) (box : Box s fin d′ tω θ₀ l u) where

    open Box box

    private
      x₀ : D
      x₀ = Filled.section fill l

    -- Everything that follows from a uniform bound on the residuals.
    module _ (ε : Sg)
      (close : ∀ θ x → ∣ residual d (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ)
                   (interceptAt s fin d′ tω θ₀ l u box θ) (slopeAt s fin d′ tω θ₀ l u box θ) x ∣ ≤ ε) where

      private
        sep : Separates s fin d′ tω θ₀ l u box ε
        sep = separates s fin d′ tω θ₀ l u box ε close

      posteriors : Posteriors s fin tω ε
      posteriors = from sep
        where
        from : Separates s fin d′ tω θ₀ l u box ε → Posteriors s fin tω ε
        from (a , w , fa , fw , _ , _ , separated) =
          let G , finG , _ , kl = linear-head s fin w a fw fa
          in G , finG , λ xs μ pos bnd → kl tω (λ x → at s fin x θ₀) ε separated xs μ pos bnd

      sufficient-at : NearlySufficientAt s fin tω ε
      sufficient-at {N} = sufficient s fin d′ tω θ₀ (ε +S ε) {N} (λ θ →
        affine-defect d (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) ε
          (interceptAt s fin d′ tω θ₀ l u box θ , slopeAt s fin d′ tω θ₀ l u box θ , close θ) N) x₀

    private
      chain-close : ∀ η → PairsDefect s fin d′ tω θ₀ η → ∀ joined J → Short s fin d′ tω θ₀ l u box joined J →
        ∀ θ x → ∣ residual d (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ)
                   (interceptAt s fin d′ tω θ₀ l u box θ) (slopeAt s fin d′ tω θ₀ l u box θ) x ∣
                ≤ chainEps s fin d′ tω θ₀ l u box J η
      chain-close η defect joined J short θ x =
        uniform-stable d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) l u l<u (refill s fin d′ tω θ₀ l u box θ)
          isArchimedean η (defect θ) (proj₁ (bounded θ)) (proj₂ (bounded θ)) joined J short x

    separated : Separated′ s fin d′ tω θ₀ l u box
    separated η defect joined J short =
      separates s fin d′ tω θ₀ l u box _ (chain-close η defect joined J short)

    approximate-pairs : ApproximatePairs s fin d′ tω θ₀ l u box
    approximate-pairs η defect joined J short = posteriors _ (chain-close η defect joined J short)

    nearly-sufficient-at : NearlySufficient s fin d′ tω θ₀ l u box
    nearly-sufficient-at η defect joined J short = sufficient-at _ (chain-close η defect joined J short)

    trained-pairs : TrainedPairs s fin d′ tω θ₀ l u box
    trained-pairs η trained joined J short =
      approximate-pairs (η +S η) defect joined J short , nearly-sufficient-at (η +S η) defect joined J short
      where
      defect : PairsDefect s fin d′ tω θ₀ (η +S η)
      defect = head-defect s fin d′ tω θ₀ η trained

    in-box-pairs : InBoxPairs s fin d′ tω θ₀ l u box
    in-box-pairs η defect inside =
      separates s fin d′ tω θ₀ l u box _ close , posteriors _ close , sufficient-at _ close
      where
      close : ∀ θ x → ∣ residual d (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ)
                 (interceptAt s fin d′ tω θ₀ l u box θ) (slopeAt s fin d′ tω θ₀ l u box θ) x ∣
              ≤ boxEps s fin d′ tω θ₀ l u box η
      close θ x =
        box-stable d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) l u l<u (refill s fin d′ tω θ₀ l u box θ)
          isArchimedean η (defect θ) (proj₁ (bounded θ)) (proj₂ (bounded θ)) x (inside x)
