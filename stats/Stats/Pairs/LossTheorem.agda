{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- B9a: from the training loss on pairs to every size, for heads linear in
-- the pool (the statements are Stats.Pairs.LossStatements).
--
--   loss-finite   LossFinite: the loss on pairs is finite
--   all-sizes     AllSizes K C, for every K with ExpSquare K
--   exp-square    ExpSquare 4
--   loss-sizes    AllSizes 4 C: E KL ≤ N 4 (1 + C²) κ at every N
--
-- That the loss is the mean KL divergence of the posteriors at pairs is
-- Stats.Pairs.LossKL.
--
-- Route.  Step 1 is Stats.Pairs.LossPairs and LossSquare, step 4 is
-- LossCentre, steps 2 and 3 are LossMean, step 5 is LossNorm and
-- LossSizes.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.LossTheorem (lem₁ : LEM₁) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (0#; 1#; refl; _+_)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃)
open SubSemiring finite using (Is-0)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (XW; module C)
open SignedExpect lem₁ using (Int; Ex)
open SignedTest lem₁ using (SgT; FinT)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-stable; ≤S⇒≯S)
open EmbeddingSizeReals lem₁ using (expS)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageFreeBase lem₁ using (F; module Expect)
open import Stats.Pairs.LossStatements lem₁
open import Stats.Pairs.LossBase lem₁ using (four; exp-square-F)
open import Stats.Pairs.LossPairs lem₁
open import Stats.Pairs.LossSquare lem₁
open import Stats.Pairs.LossCentre lem₁
open import Stats.Pairs.LossMean lem₁
open import Stats.Pairs.LossNorm lem₁
open import Stats.Pairs.LossSizes lem₁

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (≤-respˡ-≈)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
         (r : SgT (_×Q_ S Θ D)) (fin : FinT r)
         (g : SgT (DN {Θ} {D} 2)) (fing : FinT g) where

  loss-finite : ∀ C → LossFinite π ν p r fin g fing C
  loss-finite C loss = Model.klC-int π ν p r fin g fing loss

  module _ (K : Sg) (expsq : ExpSquare K) (C : Cut) (loss : Loss π ν p r fin g fing C)
           (κ : Sg) (pl : PairLoss π ν p r fin g fing κ) where

    open Loss loss
    open Model π ν p r fin g fing loss hiding (K)
    open Centre π ν p r fin g fing loss
    private module E = Expect J J-mass

    private
      -- step 1: E λ² ≤ K E λ ≤ K κ
      le : El J J-mass lamC′ finc c-bounds c-bound λ-normal ≤S κ
      le = ≤S-stable (≤-respˡ-≈ (klC-E (proj₁ pl)) (≤S⇒≯S (proj₂ pl)))

      β : Cut
      β = Mean.M π ν p r fin g fing loss rt finrt shift rt-val rt-parts mean-zero

      β-fin = sq-fin J J-mass lamC′ finc c-bounds c-bound λ-normal

      β≤ = square-bound J J-mass lamC′ finc c-bounds c-bound λ-normal K expsq κ le

      -- steps 2 to 4: E rt² ≤ (1 + C²) E λ²
      mean = Mean.mean-square π ν p r fin g fing loss rt finrt shift rt-val rt-parts mean-zero

      -- step 5
      z : SgT Θ
      z = Norm.z π ν p p-mass rt finrt bounds

      finz : FinT z
      finz = Norm.finz π ν p p-mass rt finrt bounds

      normaliser = Norm.log-normaliser π ν p p-mass rt finrt bounds
      z-parts = Norm.z-parts π ν p p-mass rt finrt bounds

      module Z = Sizes′ π ν p r fin π-mass p-mass rt finrt shift rt-val rt-parts bounds z finz normaliser z-parts

    conclusion :
      Σ[ rt′ ∈ SgT (_×Q_ S Θ D) ] Σ[ finrt′ ∈ FinT rt′ ] Σ[ z′ ∈ SgT Θ ] Σ[ finz′ ∈ FinT z′ ]
        (Centred π ν p r fin g fing rt′ finrt′ z′ finz′ ×
         LogNormaliser π ν p r fin g fing rt′ finrt′ z′ finz′ ×
         Sizes π ν p r fin g fing rt′ finrt′ z′ finz′ K C κ ×
         LinearForm π ν p r fin g fing rt′ finrt′ z′ finz′)
    conclusion = rt , finrt , z , finz ,
      (bounds , (shift , rt-val) , mean-zero) ,
      normaliser ,
      (λ C-fin N → Z.normalised , Z.sizes β β-fin C C-fin mean K κ expsq β≤ N) ,
      Z.linear

  all-sizes : ∀ K → ExpSquare K → ∀ C → AllSizes π ν p r fin g fing K C
  all-sizes K expsq C loss κ pl = conclusion K expsq C loss κ pl

private
  0≤four : 0S ≤S four
  0≤four = ≤S-intro (≤-trans (≤-reflexive neg-zero) 0-least)
    where
    open OmegaSemiring A using (≤-trans; ≤-reflexive; 0-least; trans; +-cong; +-identityˡ)
    neg-zero : _
    neg-zero = trans (+-identityˡ _) (trans (+-cong (+-identityˡ 0#) (+-identityˡ 0#)) (+-identityˡ 0#))

-- t² + 4 ≤ 4 (e^{−t} + t) if t ≤ 1
exp-square : ExpSquare four
exp-square = 0≤four , λ t _ high → ≤S-stable (exp-square-F t high)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
         (r : SgT (_×Q_ S Θ D)) (fin : FinT r)
         (g : SgT (DN {Θ} {D} 2)) (fing : FinT g) where

  -- B9a
  loss-sizes : ∀ C → AllSizes π ν p r fin g fing four C
  loss-sizes = all-sizes π ν p r fin g fing four exp-square
