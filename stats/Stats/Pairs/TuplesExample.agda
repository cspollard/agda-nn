{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An instance of the approximate theorem for training sets of size
-- M ≥ 2m (Stats.Pairs.TuplesTrained): the data are the inputs in [ −2 , 2 ],
-- the embedder is x ↦ (x , x²) and m = 2.  The embeddings contain no box
-- (parabola-no-box, Stats.Pairs.Parabola), so the theorems on pairs do
-- not apply; sums of two embeddings contain one (parabola-box).
--
--   parabola-stable    there is a number J of steps, from the box alone,
--                      such that for every Θ and log-likelihood whose
--                      ratios are bounded on the data: defect η at a size
--                      M ≥ 4 gives Conclusions (C_J η / 2), C_J = 3 + 7 J
--   parabola-trained   the same from a head within η at size M, with 2η
--
-- J is the same for all data and all Θ, but it is not a number one can
-- read off: it comes from the widths of the box of parabola-box (given by
-- the inverse function theorem) and the Archimedean property.  The bound
-- on the ratios (which may depend on θ) gives the bound on the box that
-- the theorem asks for.  The defect η must be uniform in θ.  By hand, not
-- proved here: ratios affine in (x , x²) have defect 0, and ratios
-- bounded by C uniformly in θ have defect 2 M C.
--
-- Route.  A tuple (a , b) is joined to the section of the box's lower
-- corner by moving both data along segments (UAT.Pairs.TuplesSegments),
-- in K + 3 steps with 32 / (K + 1) at most the widths of the box
-- (Stats.Pairs.TuplesExampleBox).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TuplesExample (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

------------------------------------------------------------------------
-- The instance

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeAux using (module EmbeddingSizeAux)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; 0S; signedRing)
open SgLinAlg signedRing using () renaming (Vec to Vecˢ)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT)
open EmbeddingSizeStatements lem₁ using (at)
open EmbeddingSizeAux lem₁ using (atSg-sumT)
open SignedInstance lem₁
  using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; trans; sym; refl; +-cong; -‿cong; isCommutativeRing)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣+∣≤)

open import UAT.Pairs.TuplesStable F L using (tupleEps)

open import Stats.Pairs.Affine lem₁ using (ContainsBox; ext-<)
open import Stats.Pairs.Coordinates lem₁ using (ext)
open import Stats.Pairs.Parabola lem₁ using (Interval; parabola; parabola-box)
open import Stats.Pairs.TupleStatements lem₁ using (tuple-sum)
open import Stats.Pairs.TrainedStatements lem₁ using (ratio; Box)
open import Stats.Pairs.TuplesTrainedStatements lem₁
open import Stats.Pairs.TuplesTrained lem₁ using (approximate-tuples; head-defects)
open import Stats.Pairs.TuplesExampleBox lem₁ using (embT; module Geometry)

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  module Instance (l u : Vecˢ 2) (l<u : ∀ i → l i <S u i)
    (box : ContainsBox (tuple-sum 2 parabola) l u) where

    open Geometry l u l<u box using (section₂; attains₂; J; joined; short)

    module _ {Θ : QBS S} (s : Interval → SgT Θ) (fin : ∀ x → FinT (s x)) (θ₀ : QBS.∣_∣ Θ)
      (bound : QBS.∣_∣ Θ → Sg) (bounded : ∀ x θ → ∣ ratio s fin 1 parabola θ₀ θ x ∣ ≤ bound θ) where

      private
        sᵀ : Vec Interval 2 → SgT Θ
        sᵀ = tuple-s s fin 1 parabola θ₀ 1

        finᵀ : ∀ v → FinT (sᵀ v)
        finᵀ = tuple-fin s fin 1 parabola θ₀ 1

        at-pair : ∀ a b θ → at sᵀ finᵀ (a ∷ b ∷ []) θ ≃ (at s fin a θ +S (at s fin b θ +S 0S))
        at-pair a b θ = atSg-sumT 2 (λ i → s (lookup (a ∷ b ∷ []) i)) (λ i → fin (lookup (a ∷ b ∷ []) i)) θ

        bounded₂ : ∀ θ v → ∣ ratio sᵀ finᵀ 1 embT θ₀ θ v ∣ ≤ (bound θ +S bound θ)
        bounded₂ θ (a ∷ b ∷ []) = ∣∣≤-resp-≈ (sym split) (∣+∣≤ (bounded a θ) (bounded b θ))
          where
          split : ratio sᵀ finᵀ 1 embT θ₀ θ (a ∷ b ∷ []) ≃
                  (ratio s fin 1 parabola θ₀ θ a +S ratio s fin 1 parabola θ₀ θ b)
          split = trans (+-cong (at-pair a b θ) (-‿cong (at-pair a b θ₀)))
            (solve 4 (λ p q p₀ q₀ → (p :+ (q :+ con (+ 0))) :- (p₀ :+ (q₀ :+ con (+ 0))) := (p :- p₀) :+ (q :- q₀))
               refl (at s fin a θ) (at s fin b θ) (at s fin a θ₀) (at s fin b θ₀))

      tuple-box : Box sᵀ finᵀ 1 embT θ₀ (ext l) (ext u)
      tuple-box = record
        { l<u     = ext-< l<u
        ; fill    = record { section = section₂ ; attains = attains₂ }
        ; bounded = λ θ → (bound θ +S bound θ) , (λ v _ → bounded₂ θ v)
        }

      conclude : ∀ M η → 4 ≤ℕ M → PairsDefectAt s fin 1 parabola θ₀ 1 M η →
        Conclusions s fin 1 parabola θ₀ 1 (tupleEps 1 1 J η)
      conclude M η large defect =
        approximate-tuples s fin 1 parabola θ₀ 1 (ext l) (ext u) tuple-box M η large defect joined J short

------------------------------------------------------------------------
-- Statements

ParabolaStable : Set (lsuc (lsuc 0ℓ))
ParabolaStable = Σ[ J ∈ ℕ ] (∀ {Θ : QBS S} (s : Interval → SgT Θ) (fin : ∀ x → FinT (s x)) (θ₀ : QBS.∣_∣ Θ)
  (bound : QBS.∣_∣ Θ → Sg) → (∀ x θ → ∣ ratio s fin 1 parabola θ₀ θ x ∣ ≤ bound θ) →
  ∀ M η → 4 ≤ℕ M → PairsDefectAt s fin 1 parabola θ₀ 1 M η → Conclusions s fin 1 parabola θ₀ 1 (tupleEps 1 1 J η))

ParabolaTrained : Set (lsuc (lsuc 0ℓ))
ParabolaTrained = Σ[ J ∈ ℕ ] (∀ {Θ : QBS S} (s : Interval → SgT Θ) (fin : ∀ x → FinT (s x)) (θ₀ : QBS.∣_∣ Θ)
  (bound : QBS.∣_∣ Θ → Sg) → (∀ x θ → ∣ ratio s fin 1 parabola θ₀ θ x ∣ ≤ bound θ) →
  ∀ M η → 4 ≤ℕ M → TrainedAt s fin 1 parabola θ₀ 1 M η →
  Conclusions s fin 1 parabola θ₀ 1 (tupleEps 1 1 J (η +S η)))

------------------------------------------------------------------------
-- Proofs

parabola-stable : ParabolaStable
parabola-stable =
  let l , u , l<u , box = parabola-box
  in Geometry.J l u l<u box , λ s fin θ₀ bound bounded → Instance.conclude l u l<u box s fin θ₀ bound bounded

parabola-trained : ParabolaTrained
parabola-trained =
  let J , stable = parabola-stable
  in J , λ s fin θ₀ bound bounded M η large trained →
       stable s fin θ₀ bound bounded M (η +S η) large (head-defects s fin 1 parabola θ₀ 1 M η trained)
