{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The example of Stats.Pairs.FinalExample: the coordinate of the
-- parameter, 0 at true and 1 at false, in which the log-likelihood is
-- (1 + a)-Lipschitz, and a mesh fine enough that
-- 64 ((2 L h)² + κ) < c.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.FinalExampleGrid (lem₁ : LEM₁) where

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
open import Stats.Pairs.SmallExample lem₁ using (loss-small)
open import Stats.Pairs.FinalExampleMesh lem₁ using (mesh-for)

------------------------------------------------------------------------
-- the coordinate of the parameter

cᵗ : Fin 1 → SgT BoolQ
cᵗ _ = ifQ {WQ} 0# 1# , ifQ {WQ} 0# 0#

fc : FinTs cᵗ
fc _ (inj₁ _) = Is-0 , Is-0
fc _ (inj₂ _) = Is-1 , Is-0

private
  at-true : ∀ i → coords {BoolQ} cᵗ fc trueQ i ≃ 0S
  at-true i = mk≃ 0# Is-0 (OmegaSemiring.refl A)

  at-false : ∀ i → coords {BoolQ} cᵗ fc falseQ i ≃ 1S
  at-false i = mk≃ 0# Is-0 (OmegaSemiring.refl A)

  0≤0 : 0S ≤F 0S
  0≤0 = IsOrderedHeytingField.≤-refl F

  1≤1 : 1S ≤F 1S
  1≤1 = IsOrderedHeytingField.≤-refl F

cube : InCube (coords {BoolQ} cᵗ fc)
cube (inj₁ _) i = ≤S-stable (≤F-respʳ (sym-S (at-true i)) 0≤0) ,
                  ≤S-stable (≤F-respˡ (sym-S (at-true i)) (<⇒≤ 0<1))
cube (inj₂ _) i = ≤S-stable (≤F-respʳ (sym-S (at-false i)) (<⇒≤ 0<1)) ,
                  ≤S-stable (≤F-respˡ (sym-S (at-false i)) 1≤1)

------------------------------------------------------------------------
-- the log-likelihood is (1 + a)-Lipschitz in it

Lip : Sg
Lip = 1S +S a

private
  0≤Lip : 0S ≤F Lip
  0≤Lip = 0≤+0≤ (<⇒≤ 0<1) 0≤a

lipschitz : LipschitzΘ s fin (coords {BoolQ} cᵗ fc) Lip
lipschitz (inj₁ _) (inj₁ _) e 0≤e close x = same trueQ e 0≤e x
  where
  same : ∀ θ e → 0S ≤S e → ∀ x → (at s fin x θ ≤S at s fin x θ +S (Lip *S e)) × (at s fin x θ ≤S at s fin x θ +S (Lip *S e))
  same θ e 0≤e x = le , le
    where
    le = ≤S-stable (≤F-respˡ (IsOrderedHeytingField.+-identityʳ F (at s fin x θ))
           (+-mono-≤ˡ (at s fin x θ)
             (0≤*0≤ 0≤Lip (≤S⇒≯S 0≤e))))
lipschitz (inj₂ _) (inj₂ _) e 0≤e close x = le , le
  where
  le = ≤S-stable (≤F-respˡ (IsOrderedHeytingField.+-identityʳ F (at s fin x falseQ))
         (+-mono-≤ˡ (at s fin x falseQ)
           (0≤*0≤ 0≤Lip (≤S⇒≯S 0≤e))))
lipschitz (inj₁ _) (inj₂ _) e 0≤e close x =
  ≤S-stable (≤F-respˡ (sym-S (sv-true x)) (≤F-respʳ (+S-cong (sym-S (sv-false x)) refl-S) (proj₁ both))) ,
  ≤S-stable (≤F-respˡ (sym-S (sv-false x)) (≤F-respʳ (+S-cong (sym-S (sv-true x)) refl-S) (proj₂ both)))
  where
  1≤e : 1S ≤F e
  1≤e = ≤F-respˡ (at-false zero) (≤F-respʳ (trans-S (+S-cong (at-true zero) refl-S) (+S-identityˡ e))
          (≤S⇒≯S (proj₂ (close zero))))

  both = lipschitz-two (tv x) a e (tv≥0 x) (tv≤1 x) 0≤a 1≤e
lipschitz (inj₂ _) (inj₁ _) e 0≤e close x =
  ≤S-stable (≤F-respˡ (sym-S (sv-false x)) (≤F-respʳ (+S-cong (sym-S (sv-true x)) refl-S) (proj₂ both))) ,
  ≤S-stable (≤F-respˡ (sym-S (sv-true x)) (≤F-respʳ (+S-cong (sym-S (sv-false x)) refl-S) (proj₁ both)))
  where
  1≤e : 1S ≤F e
  1≤e = ≤F-respˡ (at-false zero) (≤F-respʳ (trans-S (+S-cong (at-true zero) refl-S) (+S-identityˡ e))
          (≤S⇒≯S (proj₁ (close zero))))

  both = lipschitz-two (tv x) a e (tv≥0 x) (tv≤1 x) 0≤a 1≤e

------------------------------------------------------------------------
-- the mesh

abstract
  chosen : Σ[ m ∈ ℕ ] Σ[ e ∈ Sg ] (Mesh m e ×
    ((sixtyfour *S ((((Lip *S e) +S (Lip *S e)) *S ((Lip *S e) +S (Lip *S e))) +S κ)) <S (c *S ((1S *S 1S) *S 1S))))
  chosen = mesh-for Lip κ (c *S ((1S *S 1S) *S 1S)) loss-small

m : ℕ
m = proj₁ chosen

mesh : Sg
mesh = proj₁ (proj₂ chosen)

is-mesh : Mesh m mesh
is-mesh = proj₁ (proj₂ (proj₂ chosen))

small : (sixtyfour *S ((((Lip *S mesh) +S (Lip *S mesh)) *S ((Lip *S mesh) +S (Lip *S mesh))) +S κ))
          <S (c *S ((1S *S 1S) *S 1S))
small = proj₂ (proj₂ (proj₂ chosen))

