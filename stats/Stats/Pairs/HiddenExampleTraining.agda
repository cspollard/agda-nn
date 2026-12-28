{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- For Stats.Pairs.HiddenExample: the hypothesis SetTraining, on pairs,
-- with the loss 0.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HiddenExampleTraining (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using ([]; _∷_) renaming (Vec to Tuple)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε)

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
open ExpFamAlg signedRing using (sumV)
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
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; 0≤∣x∣; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (isExp; exp-mono-<) renaming (exp-cong to exp-congˢ)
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
open import Stats.Pairs.HiddenExampleMinimal lem₁ using (ℓ; marginals; minimal)

open import Stats.Pairs.FinalExampleData lem₁ using (module At)
open import Stats.Pairs.HiddenExampleBounds lem₁

private
  module R = CommutativeRing signedRing

------------------------------------------------------------------------
-- training on pairs

𝒯 : QBS S
𝒯 = At.𝒳 2

draws : Pt 𝒯 → Fin 2 → Datum
draws = At.sets 2

Q = At.P 2

kl : Hom S 𝒯 WQ
kl = constW {𝒯} 0#

private
  Q-zero : ∫ᴹ {𝒯} Q (constW {𝒯} 0#) ≈ 0#
  Q-zero = trans (∫ᴹ-cong {𝒯} Q {constW {𝒯} 0#} {mulH {𝒯} (constW {𝒯} 0#) (constW {𝒯} 0#)} (λ _ → sym (zeroˡ _)))
    (trans (cmul {𝒯} Q 0# (constW {𝒯} 0#)) (zeroˡ _))

  0#-val : Val 0S 0#
  0#-val = sym (+-identityʳ 0#)

  abstract
    -- over variables: at the posteriors of a pair the heap is exhausted
    zero-mean : ∀ (p l : Fin 2 → Sg) → (∀ i → l i ≃ 0S) → Val (mean p l) 0#
    zero-mean p l zeros = val-≃ {0S} {mean p l} (R.sym vanishes) 0#-val
      where
      term : ∀ i → (p i *S l i) ≃ 0S
      term i = R.trans (R.*-cong R.refl (zeros i)) (R.zeroʳ (p i))

      vanishes : mean p l ≃ 0S
      vanishes = R.trans (R.+-cong (term zero) (R.+-cong (term (suc zero)) R.refl))
        (R.trans (R.+-identityˡ _) (R.+-identityˡ _))

  abstract
    kl-is : KLAt η A-stat finη finA ρ α PE.t 0 PE.t (ℓ PE.t {2}) h 𝒯 draws Q kl
    kl-is y u v nu nv = zero-mean (posterior (weights (draws y)) u)
      (logodds (weights (draws y)) u (weights (draws y)) v) (odds≃0 (draws y) u v nu nv)

    almost : ∀ y → At η A-stat finη finA ρ α PE.t 0 PE.t (ℓ PE.t {2}) h c (draws y)
    almost y u v nu nv i = mass≥c (draws y) u nu i ,
      ≤F-respˡ (R.sym (odds≃0 (draws y) u v nu nv i)) (<⇒≤ 0<1)

    nn-1 : nn 1S ≈ 1#
    nn-1 = trans (sym (+-identityʳ _)) (sym (nn-val 1S (≤S-stable (<⇒≤ 0<1))))

  abstract
    -- over variables: at the errors of the head the check does not end
    ball-zero : ∀ (f : Pt 𝒯 → Sg) (v : Sg) → (∀ y → f y ≃ 0S) → v ≃ 0S → Ball {𝒯} Q f v 1S 1S (constW {𝒯} 1#)
    ball-zero f v f≃0 v≃0 = (λ _ → ≤-reflexive (OmegaSemiring.refl A)) ,
      ≤-trans (≤-reflexive nn-1) (≤-reflexive (sym (At.mass≈1 2))) , λ y _ → close y
      where
      none : ∀ y → ∣ f y - v ∣ ≤F 0S
      none y = ≈0⇒∣∣≤ (R.trans (R.+-cong (f≃0 y) (R.-‿cong v≃0)) (R.-‿inverseʳ 0S)) ≤F-refl

      close : ∀ y → (∣ f y - v ∣ +S ∣ f y - v ∣) ≤F 1S
      close y = ≤F-trans (+-mono-≤-≤ (none y) (none y)) (≤F-respˡ (R.sym (R.+-identityˡ 0S)) (<⇒≤ 0<1))

  abstract
    error≃0 : ∀ xs i j → error η A-stat finη finA ρ α PE.t 0 PE.t (ℓ PE.t {2}) h xs i j ≃ 0S
    error≃0 xs i j = R.-‿inverseʳ (ℓ PE.t xs i - ℓ PE.t xs j)

    balls : ∀ ys i j → Σ[ V ∈ Hom S 𝒯 WQ ] Ball {𝒯} Q
      (λ y → error η A-stat finη finA ρ α PE.t 0 PE.t (ℓ PE.t {2}) h (draws y) i j)
      (error η A-stat finη finA ρ α PE.t 0 PE.t (ℓ PE.t {2}) h ys i j) 1S 1S V
    balls ys i j = constW {𝒯} 1# , ball-zero
      (λ y → error η A-stat finη finA ρ α PE.t 0 PE.t (ℓ PE.t {2}) h (draws y) i j)
      (error η A-stat finη finA ρ α PE.t 0 PE.t (ℓ PE.t {2}) h ys i j)
      (λ y → error≃0 (draws y) i j) (error≃0 ys i j)

training : SetTraining η A-stat finη finA ρ α PE.t 0 PE.t (ℓ PE.t {2}) h 𝒯 draws Q c 1S 1S kl
training = respects , <⇒≤ 0<c , <⇒≤ 0<1 ,
  (constW {𝒯} 0# , Q-zero , λ y _ → almost y) , kl-is , balls

abstract
  mean-kl : ∫ᴹ {𝒯} Q kl ≤ nn 0S
  mean-kl = ≤-trans (≤-reflexive Q-zero) 0-least

  strict : (sixtyfour *S 0S) <F (c *S ((1S *S 1S) *S 1S))
  strict = <-respˡ (R.sym (R.zeroʳ sixtyfour)) (<-respʳ (R.sym (R.trans (R.*-cong R.refl
    (R.trans (R.*-identityʳ _) (R.*-identityʳ _))) (R.*-identityʳ c))) 0<c)
