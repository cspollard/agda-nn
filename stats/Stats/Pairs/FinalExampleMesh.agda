{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The mesh of the example of Stats.Pairs.FinalExample: for a margin
-- 64 κ < w, one fine enough that 64 ((2 L h)² + κ) < w.  Over variables,
-- as at the terms of the example the heap is exhausted.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.FinalExampleMesh (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Inference.Grid using (module Grid)
open import QBS.Inference.GridStatements using (module GridStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; 0S; 1S; signedRing)
open ExpFamAlg signedRing using (scaleA)
open SignedOrderTotal lem₁ using (_<S_; ≤S-stable; ≤S⇒≯S)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open Grid lem₁ using (fine-enough)
open GridStatements lem₁ using (Mesh)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (trans to trans-S; +-cong to +S-cong; zeroˡ to *S-zeroˡ;
  *-identityˡ to *S-identityˡ; distribʳ to *S-distribʳ)
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import UAT.Pairs.SmallStatements F L isNaturalExp using (sixtyfour)
open import UAT.Pairs.FinalArithmetic F L isNaturalExp using (mesh-bounds; fine-margin)

private
  fromℕ-scale : ∀ n e → (fromℕ n *S e) ≃ scaleA n e
  fromℕ-scale zero    e = *S-zeroˡ e
  fromℕ-scale (suc n) e = trans-S (*S-distribʳ e 1S (fromℕ n)) (+S-cong (*S-identityˡ e) (fromℕ-scale n e))

mesh-for : ∀ (Lp k w : Sg) → (sixtyfour *S k) <S w → Σ[ m ∈ ℕ ] Σ[ e ∈ Sg ] (Mesh m e ×
    ((sixtyfour *S ((((Lp *S e) +S (Lp *S e)) *S ((Lp *S e) +S (Lp *S e))) +S k)) <S w))
mesh-for Lp k w room =
  let M , ε , 0≤M , 0<ε , tight = fine-margin Lp k w room
      m , e , is-mesh , le = fine-enough M ε (≤S-stable 0≤M) 0<ε
      0≤e , e≤1 = mesh-bounds m e (trans-S (fromℕ-scale (suc m) e) is-mesh)
  in m , e , is-mesh , tight e 0≤e e≤1 (≤S⇒≯S le)
