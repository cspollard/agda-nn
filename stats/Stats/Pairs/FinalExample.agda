{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of grid-final (Stats.Pairs.FinalStatements) can all be
-- met at once, at every N.
--
-- The model, the head h and the training pairs are those of
-- Stats.Pairs.SmallExample.  The parameter has one coordinate, 0 at true
-- and 1 at false, and the mesh is fine enough that 64 ((2 L h)² + κ) < c,
-- where κ bounds the mean training loss itself; every possible β is ≥ 0
-- (Gibbs), so the loss is NearLeast.  The coordinate and the mesh are in
-- Stats.Pairs.FinalExampleGrid and FinalExampleMesh; the N data, the pool
-- and the two heads of the pool in Stats.Pairs.FinalExampleData.
--
--   error-bound  E KL(p ‖ q) ≤ (N C_J 2)² + d²
--   positive     E KL(p ‖ q) is not ≤ 0
--   lossless     E KL(p ‖ r) = 0 (FinalExampleData)
--
-- What it does not show.  The embedder is sufficient, so the whole of
-- E KL(p ‖ q) is the head's, κN = d², and the term (N C_J 2)² is far above
-- the truth.  The grid is used only to make ε small: the embedder is not
-- compared with its 1 + m outputs.  The head h of the training loss is
-- chosen, not trained, its error is constant in the data, and the head q
-- used at size N is another one, also chosen.  κ is the loss of h, not its
-- excess over the least.  The law of the training pairs has the mass of
-- the prior, not 1, and is not related to P, the law of N data under
-- θ = true.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.FinalExample (lem₁ : LEM₁) where

open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n) renaming (_^_ to _^ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.Grid using (module Grid)
open import QBS.Inference.GridStatements using (module GridStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; +-identityʳ; sym; ≤-trans; ≤-reflexive)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; signedRing)
open Sg
open SubSemiring finite using (Is-0; Is-1)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-stable; ≤S⇒≯S)
open EmbeddingSizeStatements lem₁ using (at)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open Grid lem₁ using (fine-enough)
open GridStatements lem₁ using (InCube; Mesh; coords; LipschitzΘ)
open BoolOn S using (BoolQ; trueQ; falseQ; ifQ)
open SignedInstance lem₁ using (isArchimedean)
  renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; <⇒≤; 0<1) renaming (_≤_ to _≤F_; refl to refl-S; sym to sym-S;
  trans to trans-S; +-cong to +S-cong; -‿cong to -S-cong; *-cong to *S-cong;
  ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; ≤-trans to ≤F-trans; +-identityˡ to +S-identityˡ;
  zeroˡ to *S-zeroˡ; *-identityˡ to *S-identityˡ; distribʳ to *S-distribʳ)
open import Data.Real.Abstract.Field.Properties F using (0≤+0≤; square-nonneg; +-mono-≤ˡ; +-mono-≤)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Abs F L using (0≤*0≤)
open import Data.Real.Abstract.Exp.Cosh isNaturalExp isArchimedean using (cosh-square)

open import UAT.Pairs.SmallStatements F L isNaturalExp using (sumᶠ; sixtyfour; mean)
open import UAT.Pairs.SmallSquare F L isNaturalExp using (gibbs; posteriors)
open import UAT.Pairs.FinalArithmetic F L isNaturalExp using (mesh-bounds; fine-margin; lipschitz-two)

open import Stats.Pairs.LossBase lem₁ using (Val; val-le; nn; nn-val)
open import Stats.Pairs.SplitStatements lem₁
import Stats.Pairs.PerfectExample lem₁ as PE
open import Stats.Pairs.TrainedStatements lem₁
open import Stats.Pairs.SmallStatements lem₁ hiding (KLIs)
open import Stats.Pairs.FinalStatements lem₁
open import Stats.Pairs.FinalRates lem₁ using (grid-final)
open import Stats.Pairs.SmallExampleModel lem₁
open import Stats.Pairs.SmallExampleLoss lem₁ using (normaliser; kl; kl-is; mean-loss; almost; balls; 0≤one; κ)
  renaming (P to Q)
open import Stats.Pairs.SmallExample lem₁ using (l; u; box; joined; loss-small)
open import Stats.Pairs.FinalExampleData lem₁
open import Stats.Pairs.FinalExampleGrid lem₁

------------------------------------------------------------------------
-- the loss of h is near the least

near : NearLeast s fin θs α {PE.𝒳} Q (suc m ^ℕ 1) κ kl
near β (tω , g , possible) = ≤-trans (proj₂ mean-loss)
  (val-le {κ} {β +S κ} (nn-val κ (≤S-stable Ar.0≤κ)) (nn-val (β +S κ) (≤S-stable (0≤+0≤ 0≤β Ar.0≤κ)))
    (≤S-stable (≤F-respˡ (+S-identityˡ κ) (+-mono-≤ κ 0≤β))))
  where
  datum : Datum
  datum = 0#

  av bv′ : Fin 2 → Sg
  av i = α i +S (at s fin datum (θs i) +S at s fin datum (θs i))
  bv′ i = α i +S g (λ j → tω datum j +S tω datum j) i

  na = proj₂ (normaliser av)
  nb = proj₂ (normaliser bv′)

  0≤β : 0S ≤F β
  0≤β = ≤F-trans (gibbs _ _ (posteriors av bv′ _ _ na nb)) (possible datum datum _ _ na nb)

------------------------------------------------------------------------
-- the hypotheses of grid-final, together

training : PairTraining s fin θs α 0 PE.t trueQ h hfin PE.𝒳 x₁ x₂ Aᵗ Bᵗ finA finB Q c 1S 1S kl
training = cover , respects , measurable , Ar.0≤c , 0≤one , almost , kl-is , balls

module _ (N : ℕ) where

  open At N renaming (coords to pool-coords; posteriors to at-pool)

  private
    final = grid-final s fin θs α sets T P 0 PE.t trueQ h hfin PE.𝒳 x₁ x₂ Aᵗ Bᵗ finA finB
              Q cᵗ fc cube Lip lipschitz m mesh is-mesh

  -- C_J 2, the constant of the box and the chains of SmallExample
  C : Sg
  C = chainEps s fin 0 PE.t trueQ l u box 0 (1S +S 1S)

  private
    at-size : Final s fin θs α sets T P C
    at-size = final c 1S 1S κ kl training Ar.0≤κ near small pool-coords l u box joined 0 (λ _ → z≤n)

  error-bound : ∫ᴹ {𝒳} P k ≤ nn (square s fin θs α sets T P C +S (d *S d))
  error-bound = at-size zero mass≈1 p r at-pool q Dq k k-is (d *S d) (square-nonneg d) k-upper k k-is

  positive : ∫ᴹ {𝒳} P k ≤ 0# → ⊥
  positive = k-positive
