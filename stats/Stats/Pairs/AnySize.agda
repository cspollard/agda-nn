{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Approximate PAIRS for posteriors from training sets of size M ≥ m + 1
-- (Stats.Pairs.AnySizeStatements).
--
--   approximate-any  ApproximateAny
--   trained-any      TrainedAny
--
-- Route.  UAT.Pairs.AnySize bounds the residual of each ratio after
-- f x₀ − ⟨ w , tω x₀ ⟩ and ⟨ w , tω x ⟩, where w is the slope of the sum
-- of the ratio over the section.  That sum is the ratio of a tuple
-- problem whose data are the points, with their clamped coordinates as
-- embedding, so TrainedCoefficients makes w tests
-- (AnySizeTests.point-slopes).  The intercept is then one more
-- log-likelihood minus a combination of them, and
-- TuplesTrained.conclusions does the rest (AnySizeTests.anchored).
-- head-defects gives trained-any.
--
-- The bounds pass between the modules as records (Closeness): at the
-- signed reals Agda takes minutes to compare two inequalities that are
-- not written the same, and moments to compare the arguments of a record.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AnySize (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Nat.Base as ℕ using (ℕ; suc) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; signedRing)
open SgLinAlg signedRing using () renaming (Vec to Vecˢ)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open ExpWeight lem₁ using (atSg)
open SignedOrderTotal lem₁ using (_<S_)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; _-_; trans; sym; isCommutativeRing)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Pairs.StableStatements F L using (Defect)
open import UAT.Pairs.TuplesStable F L using (tuple-value)
open import UAT.Pairs.AnySizeStatements F L using (Setting; Bounds; oneMoreEps; module Steady)
open import UAT.Pairs.AnySize F L
  using (Closeness; anyClamp; anyClamp∈; anyClamp-fix; anySum; anySlope; near-affine-at;
         copy-slope; copy-affine)

open import Stats.Pairs.Coordinates lem₁ using (ext-toℕ; all-fin; ≡⇒≃)
open import Stats.Pairs.TrainedStatements lem₁
open import Stats.Pairs.AnySizeTests lem₁ using (point-slopes; anchored)
open import Stats.Pairs.TuplesTrainedStatements lem₁
open import Stats.Pairs.TuplesTrained lem₁ using (ratio-tuples; head-defects)
open import Stats.Pairs.AnySizeStatements lem₁

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- UAT.Pairs.AnySize bounds the residuals in records (Closeness): at the
-- signed reals Agda takes minutes to compare two such inequalities that
-- are not written the same, and moments to compare the arguments of a
-- record.

private
  module Generic {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
    (d′ : ℕ) (tω : D → Vecˢ (suc d′)) (θ₀ : QBS.∣_∣ Θ) (m′ : ℕ)
    (l u l₀ u₀ : Point) (J : ℕ) (setting : Setting d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀) θ₀ m′ l u l₀ u₀ J)
    (M : ℕ) (η : Sg) (large : suc (suc m′) ≤ℕ M)
    (defect : ∀ θ → Defect (suc d′) (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) M η) where

    open Setting setting

    private
      wide : ∀ i → i <ℕ suc d′ → l i <S u i
      wide = Steady.wide (box θ₀)

      sᵀ : Point → SgT Θ
      sᵀ y = tuple-s s fin d′ tω θ₀ m′ (Steady.section (box θ₀) (anyClamp l u y))

      finᵀ : ∀ y → FinT (sᵀ y)
      finᵀ y = tuple-fin s fin d′ tω θ₀ m′ (Steady.section (box θ₀) (anyClamp l u y))

      -- The one section of θ₀ serves every θ.
      sections : ∀ θ z → tuple-value (ratio s fin d′ tω θ₀ θ) (Steady.section (box θ₀) z)
                       ≡ tuple-value (ratio s fin d′ tω θ₀ θ) (Steady.section (box θ) z)
      sections θ z = ≡.cong (tuple-value (ratio s fin d′ tω θ₀ θ)) (≡.sym (same θ z))

      ratio-g : ∀ θ y → (atSg (sᵀ y) (finᵀ y) θ - atSg (sᵀ y) (finᵀ y) θ₀) ≃ anySum d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) m′ (box θ) y
      ratio-g θ y = trans
        (ratio-tuples s fin d′ tω θ₀ m′ θ (Steady.section (box θ₀) (anyClamp l u y)))
        (≡⇒≃ (sections θ (anyClamp l u y)))

      bound-g : ∀ θ y → ∣ anySum d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) m′ (box θ) y ∣ ≤ bounded θ
      bound-g θ y = ∣∣≤-resp-≈ (≡⇒≃ (sections θ (anyClamp l u y)))
        (bound θ (anyClamp l u y) (anyClamp∈ wide y))

      bnds : ∀ θ → Bounds d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) m′ (box θ) x₀ joined M J η
      bnds θ = record
        { large   = large
        ; defect  = defect θ
        ; bounded = bounded θ
        ; bound   = λ z z∈ → ∣∣≤-resp-≈ (≡⇒≃ (sections θ z)) (bound θ z z∈)
        ; short   = short
        }

      tωᵀ : Point → Vecˢ (suc d′)
      tωᵀ y j = anyClamp l u y (toℕ j)

      rᵀ : QBS.∣_∣ Θ → Point → Sg
      rᵀ = ratio sᵀ finᵀ d′ tωᵀ θ₀

      tᵀ : Point → Point
      tᵀ = tωᴾ sᵀ finᵀ d′ tωᵀ θ₀

      embed : ∀ y i → i <ℕ suc d′ → tᵀ y i ≃ anyClamp l u y i
      embed y = all-fin (λ i → tᵀ y i ≃ anyClamp l u y i) (λ j → ≡⇒≃ (ext-toℕ (tωᵀ y) j))

      boxᵀ : Box sᵀ finᵀ d′ tωᵀ θ₀ l u
      boxᵀ = record
        { l<u     = wide
        ; fill    = record
            { section = λ y → y
            ; attains = λ y y∈ i i<d → trans (embed y i i<d) (anyClamp-fix d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ₀) m′ (box θ₀) y y∈ i i<d)
            }
        ; bounded = λ θ → bounded θ , λ y _ → ∣∣≤-resp-≈ (sym (ratio-g θ y)) (bound-g θ y)
        }

      ε₀ : Sg
      ε₀ = fromℕ (2 ℕ.* d′ ℕ.+ 1) *S (fromℕ (suc m′) *S η)

      -- The bound on the points, for the intercept and slope of this problem.
      points : ∀ θ → Closeness (suc d′) tᵀ (rᵀ θ)
        (interceptAt sᵀ finᵀ d′ tωᵀ θ₀ l u boxᵀ θ) (slopeAt sᵀ finᵀ d′ tωᵀ θ₀ l u boxᵀ θ) ε₀
      points θ = copy-affine d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) m′ (box θ) x₀ joined isArchimedean M J η (bnds θ)
        tᵀ (rᵀ θ) wide (refill sᵀ finᵀ d′ tωᵀ θ₀ l u boxᵀ θ) (λ _ → ≡.refl) embed (ratio-g θ)

      slopes : ∀ θ j → slopeAt sᵀ finᵀ d′ tωᵀ θ₀ l u boxᵀ θ (toℕ j)
                       ≃ anySlope d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) m′ (box θ) (toℕ j)
      slopes θ j = copy-slope d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) m′ (box θ)
        x₀ joined isArchimedean M J η (bnds θ)
        tᵀ (rᵀ θ) wide (refill sᵀ finᵀ d′ tωᵀ θ₀ l u boxᵀ θ) (λ _ → ≡.refl) embed (ratio-g θ) (toℕ j) (toℕ<n j)

      close : ∀ θ → Closeness (suc d′) (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ)
        (ratio s fin d′ tω θ₀ θ x₀ - (Σ[< suc d′ ] (λ i → anySlope d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) m′ (box θ) i *S tωᴾ s fin d′ tω θ₀ x₀ i)))
        (anySlope d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) m′ (box θ)) (oneMoreEps d′ m′ J η)
      close θ = near-affine-at d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) m′ (box θ) x₀ joined isArchimedean M J η (bnds θ)

    approximate : Conclusions s fin d′ tω θ₀ m′ (oneMoreEps d′ m′ J η)
    approximate = from (point-slopes sᵀ finᵀ d′ tωᵀ θ₀ l u boxᵀ ε₀ points)
      where
      from : Σ[ w ∈ (Fin (suc d′) → SgT Θ) ] Σ[ fw ∈ FinTs w ]
               (∀ θ j → atSg (w j) (fw j) θ ≃ slopeAt sᵀ finᵀ d′ tωᵀ θ₀ l u boxᵀ θ (toℕ j)) →
             Conclusions s fin d′ tω θ₀ m′ (oneMoreEps d′ m′ J η)
      from (w , fw , w-at) = anchored s fin d′ tω θ₀ m′
        (λ θ → anySlope d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) m′ (box θ)) (oneMoreEps d′ m′ J η) x₀ close w fw (λ θ j → trans (w-at θ j) (slopes θ j))

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         (d′ : ℕ) (tω : D → Vecˢ (suc d′)) (θ₀ : QBS.∣_∣ Θ) (m′ : ℕ) where

  approximate-any : ApproximateAny s fin d′ tω θ₀ m′
  approximate-any l u l₀ u₀ J setting M η large defect =
    Generic.approximate s fin d′ tω θ₀ m′
      l u l₀ u₀ J setting M η large defect

  trained-any : TrainedAny s fin d′ tω θ₀ m′
  trained-any l u l₀ u₀ J setting M η large trained =
    approximate-any l u l₀ u₀ J setting M (η +S η) large (head-defects s fin d′ tω θ₀ m′ M η trained)
