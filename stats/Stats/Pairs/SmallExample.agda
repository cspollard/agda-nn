{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of Stats.Pairs.SmallStatements can be met, with a head
-- whose training loss is not 0.  The model and the head are in
-- SmallExampleModel, the loss in SmallExampleLoss.
--
--   loss-positive  the mean loss is not ≤ 0
--   mean-loss      it is at most κ = e e³ (SmallExampleLoss)
--   loss-small     and 64 κ < c (η = 1, m = 1)
--   trained        so small-loss gives TrainedHead 1
--   pairs          and small-loss-pairs gives trained-pairs' bound at
--                  every size
--
-- What it does not show: the error of this head is constant in the data,
-- so the balls are the whole space and the modulus is 0; step 3 is used
-- only in its trivial case.  The head is chosen, not trained.  The
-- conclusion η = 1 is far weaker than the truth (the error is e).  P has
-- the mass of the prior, not 1, so κ bounds the sum over the two
-- parameters of the mean loss.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.SmallExample (lem₁ : LEM₁) where

open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_) renaming (refl to ≡-refl)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; sym; trans; +-cong; *-cong; *-identityˡ; *-identityʳ; *-comm;
  +-identityʳ; *-mono; ≤-trans; ≤-reflexive; ≤-+ʳ)
  renaming (_+_ to _⊕_; _*_ to _·_; refl to ≈refl)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; signedRing)
open Sg
open SignedTest lem₁ using (_+T_; -T_; _*T_)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; 0<1S)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open BoolOn S using (BoolQ; trueQ; falseQ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; *-pos; <⇒≤; 0<1) renaming (_≤_ to _≤F_; refl to refl-S; sym to sym-S;
  trans to trans-S; +-cong to +S-cong; *-cong to *S-cong; -‿cong to -S-cong; -‿inverseʳ to -S-inverseʳ;
  ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; <-respʳ-≈ to <S-respʳ;
  <-respˡ-≈ to <S-respˡ; *-identityʳ to *S-identityʳ; *-identityˡ to *S-identityˡ; +-identityˡ to +S-identityˡ;
  +-identityʳ to +S-identityʳ; ≤-<-trans to ≤<S-trans; +-mono-< to +S-mono-<; *-comm to *S-comm)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (1+≤exp; isExp; exp-mono-<) renaming (exp-cong to expS-cong; exp-+ to expS-+; exp-0 to expS-0)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈; module _∈[_,_])

open import UAT.Base F L using (Point)
open import UAT.Pairs.StableStatements F L using (Filled)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.SmallStatements F L isNaturalExp
  using (sixtyfour)

open import Stats.Pairs.Affine lem₁ using (module ContainsBox)
open import Stats.Pairs.Coordinates lem₁ using (res)
import Stats.Pairs.PerfectExample lem₁ as PE
open import Stats.Pairs.TrainedStatements lem₁
open import Stats.Pairs.SmallStatements lem₁
open import Stats.Pairs.Small lem₁ using (small-loss; small-loss-pairs)

open import Stats.Pairs.SmallExampleModel lem₁
open import Stats.Pairs.SmallExampleLoss lem₁
open import Stats.Pairs.SmallExamplePair lem₁ using (two-box)

------------------------------------------------------------------------
-- 64 κ < c

loss-small : (sixtyfour *S κ) <S (c *S ((1S *S 1S) *S 1S))
loss-small = Ar.loss-small

------------------------------------------------------------------------
-- the conclusions

trained : TrainedHead s fin 0 PE.t trueQ 1S
trained = small-loss s fin 0 PE.t trueQ h hfin θs α PE.𝒳 x₁ x₂ Aᵗ Bᵗ finA finB P
  cover respects measurable c 1S 1S κ Ar.0≤c 0≤one almost kl kl-is mean-loss balls loss-small

l u : Point
l _ = 0S
u _ = 1S

in-box : ∀ x i → i ℕ.< 1 → PE.t x zero ∈[ 0S , 1S ]
in-box x i _ = mk∈ (tv≥0 x) (tv≤1 x)

contains = proj₁ (proj₂ (proj₂ (proj₂ PE.regular)))

two : ∀ (θ : Pt BoolQ) → (θ ≡ trueQ) ⊎ (θ ≡ falseQ)
two (inj₁ _) = inj₁ ≡-refl
two (inj₂ _) = inj₂ ≡-refl

box : Box s fin 0 PE.t trueQ l u
box = two-box s fin 0 PE.t trueQ falseQ two a 0≤a tv sv-false sv-true tv≥0 tv≤1 l u (λ _ _ → 0<1S) fill
  where
  fill : Filled 0 (tωᴾ s fin 0 PE.t trueQ) (ratio s fin 0 PE.t trueQ trueQ) l u
  fill = record
    { section = λ y → ContainsBox.section contains (res y)
    ; attains = λ y inside → λ { zero _ → ContainsBox.attains contains (res y) (λ { zero → inside 0 (s≤s z≤n) }) zero
                               ; (suc _) (s≤s ()) }
    }

joined : JoinedToBox 1 (tωᴾ s fin 0 PE.t trueQ) l u
joined x = x , (λ { zero _ → in-box x 0 (s≤s z≤n) ; (suc _) (s≤s ()) }) , ε

pairs : Posteriors s fin PE.t
          (chainEps s fin 0 PE.t trueQ l u box 0 (1S +S 1S)) ×
        NearlySufficientAt s fin PE.t (chainEps s fin 0 PE.t trueQ l u box 0 (1S +S 1S))
pairs = small-loss-pairs s fin 0 PE.t trueQ h hfin θs α PE.𝒳 x₁ x₂ Aᵗ Bᵗ finA finB P
  l u box cover respects measurable c 1S 1S κ Ar.0≤c 0≤one almost kl kl-is mean-loss balls loss-small
  joined 0 (λ _ → z≤n)
