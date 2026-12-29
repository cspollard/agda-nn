{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- For Stats.Pairs.NearlyExample: the numbers ε > 0 and e of
-- UAT.Pairs.NearlyArithmetic.choose, at the signed values, with D = M ε
-- written out.  Not a record: checking that one with the number sixtyfour
-- in a field is positive exhausts the heap.  And the facts are kept as the
-- one product that choose gives, as restating each takes long.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearlyExampleNumbers (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Vec.Base using ([]; _∷_) renaming (Vec to Tuple)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; sym; trans; +-identityʳ; zeroˡ; ≤-trans; ≤-reflexive; 0-least)
  renaming (_*_ to _·ᶜ_)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_) renaming (Σ to ΣS)
open ExpFamAlg signedRing using (sumV; scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open ExpWeight lem₁ using (atSg)
open SignedOrderTotal lem₁ using (≤S-stable) renaming (_<S_ to _<F_)
open EmbeddingSizeReals lem₁ using (isNaturalExp) renaming (expS to exp)
open BoolOn S using (BoolQ; trueQ; falseQ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; 0<1; <⇒≤; *-pos; ≤-antisym; +-mono-<) renaming (_≤_ to _≤F_; ≤-refl to ≤F-refl;
  ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; <-respˡ-≈ to <-respˡ; <-respʳ-≈ to <-respʳ;
  ≤-<-trans to ≤<-trans)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; +-mono-<-≤; +-mono-<ˡ; -‿anti-<; 0≤+0≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; 0≤∣x∣; 0≤*0≤)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (isExp; exp-mono-<) renaming (exp-cong to exp-congˢ)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-mono-≤)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_)

open import UAT.Base F L using (Point)
open import UAT.Pairs.SmallStatements F L isNaturalExp using (Normalises; sixtyfour; mean; sumᶠ)
open import UAT.Pairs.StableStatements F L using (Filled)
open import UAT.Pairs.TuplesStable F L using (tupleEps)


open import Stats.Pairs.NearlyExampleBounds lem₁ using (γ; 0<γ; γ≤1)
open import UAT.Pairs.NearlyArithmetic F L isNaturalExp using (choose)


Facts : Sg → Sg → Sg → Set₁
Facts γ ε e = let D = ε +S (ε +S 0S) in
  (0S <F ε) × (0S <F e) × ((D +S D) ≤F 1S) ×
  ((((D +S D) +S (D +S D)) +S ((D +S D) +S (D +S D))) ≤F e) × ((e +S (D +S D)) ≤F 1S) ×
  ((sixtyfour *S (D *S D)) <F (γ *S ((e *S e) *S 1S)))

abstract
  numbers : Σ[ ε ∈ Sg ] Σ[ e ∈ Sg ] Facts γ ε e
  numbers = choose γ 0<γ γ≤1

ε e : Sg
ε = proj₁ numbers
e = proj₁ (proj₂ numbers)

facts : Facts γ ε e
facts = proj₂ (proj₂ numbers)
