{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- For Stats.Pairs.NearlyExample: the hypothesis SetTraining, on pairs, for
-- the true marginals of Stats.Pairs.NearlyExampleModel and the head of
-- Stats.Pairs.HiddenExample, which is the log marginal likelihood of the
-- unperturbed model at the pool.  The error of the head is at most 2 M ε
-- everywhere, so that the balls are the whole space.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearlyExampleTraining (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Vec.Base using ([]; _∷_) renaming (Vec to Tuple)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; sym; trans; +-identityʳ; zeroˡ; *-cong; *-identityʳ; ≤-trans; ≤-reflexive)
  renaming (_*_ to _·ᶜ_)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; finite; mk≃)
open SubSemiring finite using (Is-0)
open SgLinAlg signedRing using (Vec; _≈V_; Σ-cong) renaming (Σ to ΣS)
open ExpFamAlg signedRing using (sumV; scaleA)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open ExpWeight lem₁ using (atSg)
open FinProd lem₁ using (projQ)
open SignedTest lem₁ using (_∘T_)
open SignedOrderTotal lem₁ using (≤S-stable) renaming (_<S_ to _<F_)
open EmbeddingSizeReals lem₁ using (isNaturalExp) renaming (expS to exp)
open BoolOn S using (BoolQ; trueQ; falseQ)
open SignedInstance lem₁ using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; 0<1; <⇒≤; *-pos; ≤-antisym) renaming (_≤_ to _≤F_; ≤-refl to ≤F-refl;
  ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; <-respˡ-≈ to <-respˡ; <-respʳ-≈ to <-respʳ;
  ≤-<-trans to ≤<-trans)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-<-≤; +-mono-<ˡ; -‿anti-<; -‿anti-≤; 0≤+0≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-lower; ∣∣-cong; ∣+∣≤; ∣x-y∣≈∣y-x∣; ∣-x∣≈∣x∣; 0≤*0≤; -0≈0)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (isExp; exp-mono-<; exp-0; exp-+) renaming (exp-cong to exp-congˢ)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-mono-≤)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_)

open import UAT.Base F L using (Point)
open import UAT.Pairs.SmallStatements F L isNaturalExp using (Normalises; sixtyfour; mean; posterior; logodds; sumᶠ)
open import UAT.Pairs.StableStatements F L using (Filled)
open import UAT.Pairs.TuplesStable F L using (tupleEps)

open import Stats.Pairs.Affine lem₁ using (module ContainsBox; ext-<; res-in)
open import Stats.Pairs.Coordinates lem₁ using (ext; res)
open import Stats.Pairs.LossBase lem₁ using (Val; val-≃; nn; nn-val)
open import Stats.Pairs.SmallStatements lem₁ using (Ball)
import Stats.Pairs.PerfectExample lem₁ as PE
open import Stats.Pairs.HiddenStatements lem₁
open import Stats.Pairs.SmallExampleModel lem₁ using (Datum; tv; tv≥0; tv≤1)
open import Stats.Pairs.SmallExampleLoss lem₁ using (normaliser)
open import Stats.Pairs.HiddenExampleModel lem₁
open import Stats.Pairs.HiddenExampleMinimal lem₁ using (ℓ; marginals)

open import Stats.Pairs.FinalExampleData lem₁ using (module At)
open import Stats.Pairs.HiddenExampleBounds lem₁ using (h; respects; weights; c; 0<c; mass≥c)

open import Data.Real.Abstract.Exp.Cosh isNaturalExp isArchimedean using (cosh-square)
open import UAT.Pairs.FinalAlgebra F L isNaturalExp using (kl-normalised; cosh-four)
import UAT.Pairs.SplitStatements F L isNaturalExp as Alg
open import UAT.Pairs.SmallSquare F L isNaturalExp using (unique; sum-cong)
open import Stats.Pairs.LossBase lem₁ using (val-le)
open import Stats.Pairs.AverageFreeBase lem₁ using (FT; ft; val; _⊕ᵗ_; _⊗ᵗ_; κᵗ; Σᵗ; val-+; val-*; val-κ; val-Σ)
open import Stats.Pairs.SplitStatements lem₁ using (Logs)
open import Stats.Pairs.Split lem₁ using (normal-exists; kl-exists)
open import Stats.Pairs.NearlyStatements lem₁ using (TrueMarginals)
open import Stats.Pairs.NearlyMarginal lem₁ using (marginal-near)
open import Stats.Pairs.NearlyExampleModel lem₁
open import Stats.Pairs.NearlyExampleBounds lem₁
open import Stats.Pairs.NearlyExampleLogs lem₁
open import Stats.Pairs.NearlyExampleLoss lem₁
private
  module R = CommutativeRing signedRing

  0≤1 : 0S ≤F 1S
  0≤1 = <⇒≤ 0<1

  -‿anti : ∀ {x y : Sg} → x ≤F y → (-S y) ≤F (-S x)
  -‿anti = -‿anti-≤

private
  Q-zero : ∫ᴹ {𝒯} Q (constW {𝒯} 0#) ≈ 0#
  Q-zero = trans (∫ᴹ-cong {𝒯} Q {constW {𝒯} 0#} {mulH {𝒯} (constW {𝒯} 0#) (constW {𝒯} 0#)} (λ _ → sym (zeroˡ _)))
    (trans (cmul {𝒯} Q 0# (constW {𝒯} 0#)) (zeroˡ _))

module Trained (ε e : Sg) (0≤ε : 0S ≤F ε) (0<e : 0S <F e)
  (DD≤1 : (scaleA 2 ε +S scaleA 2 ε) ≤F 1S)
  (small : (((scaleA 2 ε +S scaleA 2 ε) +S (scaleA 2 ε +S scaleA 2 ε)) +S
            ((scaleA 2 ε +S scaleA 2 ε) +S (scaleA 2 ε +S scaleA 2 ε))) ≤F e) where

  open Perturbed ε 0≤ε
  open Pairs ε 0≤ε
  open Losses ε 0≤ε

  private
    abstract
      nn-1 : nn 1S ≈ 1#
      nn-1 = trans (sym (+-identityʳ _)) (sym (nn-val 1S (≤S-stable 0≤1)))

      -- the whole space is a ball
      ball : ∀ (f : Pt 𝒯 → Sg) (v B : Sg) → (∀ y → ∣ f y ∣ ≤F B) → ∣ v ∣ ≤F B →
        ((B +S B) +S (B +S B)) ≤F e → Ball {𝒯} Q f v e 1S (constW {𝒯} 1#)
      ball f v B f≤ v≤ le = (λ _ → ≤-reflexive (OmegaSemiring.refl A)) ,
        ≤-trans (≤-reflexive nn-1) (≤-reflexive (sym (At.mass≈1 2))) , λ y _ → close′ y
        where
        one′ : ∀ y → ∣ f y - v ∣ ≤F (B +S B)
        one′ y = ∣+∣≤ (f≤ y) (≤F-respˡ (R.sym (∣-x∣≈∣x∣ v)) v≤)

        close′ : ∀ y → (∣ f y - v ∣ +S ∣ f y - v ∣) ≤F e
        close′ y = ≤F-trans (≤F-trans (+-mono-≤ ∣ f y - v ∣ (one′ y)) (+-mono-≤ˡ (B +S B) (one′ y))) le

  balls : ∀ ys i j → Σ[ W ∈ Hom S 𝒯 WQ ] Ball {𝒯} Q
    (λ y → error η A-stat finη finA ρ α PE.t 0 PE.t (ℓ̃ {2}) h (draws y) i j)
    (error η A-stat finη finA ρ α PE.t 0 PE.t (ℓ̃ {2}) h ys i j) e 1S W
  balls ys i j = constW {𝒯} 1# , ball
    (λ y → error η A-stat finη finA ρ α PE.t 0 PE.t (ℓ̃ {2}) h (draws y) i j)
    (error η A-stat finη finA ρ α PE.t 0 PE.t (ℓ̃ {2}) h ys i j) (D +S D)
    (λ y → error-small (draws y) i j) (error-small ys i j) small

  training : SetTraining η A-stat finη finA ρ α PE.t 0 PE.t (ℓ̃ {2}) h 𝒯 draws Q γ e 1S kl
  training = respects , <⇒≤ 0<γ , 0≤1 ,
    (constW {𝒯} 0# , Q-zero , λ y _ → almost DD≤1 (draws y)) , kl-is , balls

