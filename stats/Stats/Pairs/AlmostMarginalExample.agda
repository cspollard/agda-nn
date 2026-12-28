{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of almost-marginal-pairs
-- (Stats.Pairs.AlmostMarginalStatements) can be met, with a nuisance ψ
-- that changes the likelihood.
--
--   Θ , Ψ       two points each, meaning 1 and 2; ψ has a point mass at each
--   model       that of Stats.Pairs.ConverseStatements: exponent
--               2θψ t − θ²ψ² for one datum
--   data        x ∈ [0, ∞], with the statistic t x = min (x, 1)
--   embedder    tω = t, the statistic itself
--   head        q z θ = the log marginal likelihood of θ at the sum z, so
--               right at every data set under every prior
--   law         the product of two uniform measures on [0, 1), of full
--               support; bad = 0
--
--   example     almost-marginal-pairs applies: t is sufficient at every
--               size, for (θ , ψ) and for θ
--
-- The head is right by Stats.Pairs.AlmostMarginalRight; the minimality of
-- t for θ is Stats.Pairs.ConverseMinimal's.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AlmostMarginalExample (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero)
open import Data.Nat.Base using (ℕ; s≤s; z≤n)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; mk⊑)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; finite; _≃_; _+S_; -S_; 0S; 1S; signedRing; mk≃; ≃-refl; ≃-sym; ≃-trans; +S-cong)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; _*_; refl; sym; trans; +-cong; *-cong; +-identityˡ; +-identityʳ; *-identityˡ; zeroˡ; ≤-trans;
         ≤-reflexive; 0-least)
open SubSemiring finite using (Is-0; Is-1; Is-+)
open SgLinAlg signedRing using (Vec; _·_; _≈V_; Σ-cong)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; atSg; expW-cong)
open Product (lemOf lem₁) using (cmul)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (TQ; ∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SignedOrderTotal lem₁ using (_<S_; _≤S_; <S-resp-≃; ≃⇒≤S; 0<1S; ≤S-intro)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open NuisanceStatements lem₁ using (Pt)
open PosteriorContrast lem₁ using (pairPrior)
open BoolOn S using (BoolQ; trueQ; falseQ; ifQ; constQ)
open Hom

open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; 0≤∣x∣)
open import Data.Real.Abstract.Field.Modulus F using (bound-ℕ)

open import Stats.Pairs.Affine lem₁ using (_≤1/_; ContainsBox; ChainConnected; FromBox; DatumContinuous; from-box⇒connected)
open import Stats.Pairs.AlmostLimit lem₁ using (near-resp)
import Stats.Pairs.AlmostStatements lem₁ as Almost
open import Stats.Pairs.AlmostMarginalBounded lem₁ using (bounded-continuous)
open import Stats.Pairs.AlmostMarginalNull lem₁ using (almost-marginal-pairs)
open import Stats.Pairs.AlmostMarginalRight lem₁ using (right-from-sums)
open import Stats.Pairs.AlmostMarginalStatements lem₁
open import Stats.Pairs.ConverseMinimal lem₁ using (marg-pos; minimal)
open import Stats.Pairs.ConverseStatements lem₁
open import Stats.Pairs.MarginalStatements lem₁ using (Prior; MarginalMinimalAt)
open import Stats.Pairs.PerfectExample lem₁ using (t; clamp; 𝒳; sets; ν²; support; regular)
open import Stats.Pairs.Theorem lem₁ using (two)
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox)

private
  module R = CommutativeRing signedRing

------------------------------------------------------------------------
-- The model

finψ : FinT {BoolQ} ψ-test
finψ (inj₁ _) = Is-1 , Is-0
finψ (inj₂ _) = Is-+ Is-1 Is-1 , Is-0

private
  ΘΨ : QBS S
  ΘΨ = _×Q_ S BoolQ BoolQ

  module Mo = Model {BoolQ} ψ-test

η : Fin 1 → SgT ΘΨ
η = Mo.η

A-stat : SgT ΘΨ
A-stat = Mo.A-stat

finη : FinTs η
finη = Mo.finη finψ finψ

finA : FinT A-stat
finA = Mo.finA finψ finψ

ρ : Hom S BoolQ (TQ BoolQ)
ρ = constQ {BoolQ} {TQ BoolQ} ψ-prior

private
  Data : Set₁
  Data = Cut

  -- the data of the head: the values of the statistic themselves
  value : Sg → Sg
  value d = d

  sums : Sg → Vec 1
  sums = stat {BoolQ} ψ-test finψ finψ value

  abstract
    bounded : BoundedNuisance {BoolQ} {BoolQ} η A-stat finη finA ρ
    bounded θ = proj₁ big , λ { (inj₁ _) zero → ≤F-trans left (proj₂ big)
                              ; (inj₂ _) zero → ≤F-trans right (proj₂ big) }
      where
      a b : Sg
      a = ∣ atSg (η zero) (finη zero) (θ , trueQ) ∣
      b = ∣ atSg (η zero) (finη zero) (θ , falseQ) ∣

      big : Σ[ K ∈ ℕ ] ((a +S b) ≤F fromℕ K)
      big = bound-ℕ isArchimedean (a +S b)

      left : a ≤F (a +S b)
      left = ≤F-respˡ (R.+-identityʳ a) (+-mono-≤ˡ a (0≤∣x∣ (atSg (η zero) (finη zero) (θ , falseQ))))

      right : b ≤F (a +S b)
      right = ≤F-respˡ (R.+-identityʳ b) (≤F-respʳ (R.+-comm b a)
        (+-mono-≤ˡ b (0≤∣x∣ (atSg (η zero) (finη zero) (θ , trueQ)))))

    positive : PositiveMarginals {BoolQ} {BoolQ} η A-stat finη finA ρ t 2
    positive π xs θ = marg-pos {BoolQ} ψ-test finψ finψ (λ x → t x zero)
      (joint {BoolQ} {BoolQ} η A-stat finη finA ρ t 2 π) xs θ

    positive′ : PositiveMarginals {BoolQ} {BoolQ} η A-stat finη finA ρ sums 2
    positive′ π ys θ = marg-pos {BoolQ} ψ-test finψ finψ value
      (joint {BoolQ} {BoolQ} η A-stat finη finA ρ sums 2 π) ys θ

    continuousMarginal : ContinuousMarginal {BoolQ} {BoolQ} η A-stat finη finA ρ t 2
    continuousMarginal = bounded-continuous {BoolQ} {BoolQ} η A-stat finη finA ρ t 2 bounded positive

    of-sums : ContinuousMarginal {BoolQ} {BoolQ} η A-stat finη finA ρ sums 2
    of-sums = bounded-continuous {BoolQ} {BoolQ} η A-stat finη finA ρ sums 2 bounded positive′

------------------------------------------------------------------------
-- The head

private
  L′ : (Fin 2 → Sg) → Pt BoolQ → Sg
  L′ = proj₁ of-sums

  at-sum : Vec 1 → Fin 2 → Sg
  at-sum z = two (z zero) 0S

  H : Vec 1 → Pt BoolQ → Sg
  H z θ = L′ (at-sum z) θ

q : Vec 1 → SgT BoolQ
q z = ifQ {WQ} (Sg.pos (H z trueQ)) (Sg.pos (H z falseQ)) , ifQ {WQ} (Sg.neg (H z trueQ)) (Sg.neg (H z falseQ))

finq : ∀ z → FinT (q z)
finq z (inj₁ _) = Sg.pos-fin (H z trueQ) , Sg.neg-fin (H z trueQ)
finq z (inj₂ _) = Sg.pos-fin (H z falseQ) , Sg.neg-fin (H z falseQ)

private
  q-at : ∀ z θ → atSg (q z) (finq z) θ ≃ H z θ
  q-at z (inj₁ _) = mk≃ 0# Is-0 refl
  q-at z (inj₂ _) = mk≃ 0# Is-0 refl

  sum-at : ∀ w → sumV (λ i → sums (two w 0S i)) zero ≃ w
  sum-at w = R.trans (R.+-cong (R.refl {w}) (R.+-identityʳ 0S)) (R.+-identityʳ w)

  continuous : Almost.HeadContinuous {BoolQ} q finq
  continuous θ z n = proj₁ near , λ z′ close →
    near-resp (≃-sym (q-at z′ θ)) (≃-sym (q-at z θ))
      (proj₂ near (at-sum z′) (λ { zero →
        near-resp (≃-sym (sum-at (z′ zero))) (≃-sym (sum-at (z zero))) (close zero) }))
    where
    near = proj₂ (proj₂ of-sums) θ (at-sum z) n

------------------------------------------------------------------------
-- The head is right at every data set

private
  Z : (Fin 2 → Data) → Vec 1
  Z xs = sumV (λ i → t (xs i))

  as : (Fin 2 → Data) → Fin 2 → Sg
  as xs = at-sum (Z xs)

  abstract
    head-at : ∀ xs θ → atSg (q (Z xs)) (finq (Z xs)) θ ≃ L′ (as xs) θ
    head-at xs θ = q-at (Z xs) θ

    same-sum : ∀ xs → sumV (λ i → sums (as xs i)) ≈V sumV (λ i → t (xs i))
    same-sum xs zero = sum-at (Z xs zero)

    right : ∀ π xs → RightAt {BoolQ} {BoolQ} η A-stat finη finA ρ t 2 t q finq π xs
    right = right-from-sums {BoolQ} {BoolQ} η A-stat finη finA ρ t 2 t q finq sums of-sums as head-at same-sum

------------------------------------------------------------------------
-- The other hypotheses

private
  in-box : ∀ x i → t x i ∈[ 0S , 1S ]
  in-box x i = mk∈ (λ lt → lt (≤S-intro {0S} {t x i} (≤-trans (≤-reflexive (+-identityˡ 0#)) 0-least)))
                   (λ lt → lt (≤S-intro {t x i} {1S}
                     (≤-trans (≤-reflexive (+-identityʳ _)) (≤-trans (clamp≤1 x) (≤-reflexive (sym (+-identityʳ 1#)))))))
    where
    clamp≤1 : ∀ y → clamp y ≤ 1#
    clamp≤1 y = mk⊑ (λ _ m → proj₂ m)

  box = proj₁ (proj₂ (proj₂ (proj₂ regular)))

  tuple-box : TupleBox 1 t
  tuple-box = (λ _ → 0S) , (λ _ → 1S) , (λ _ → 0<1S) , record
    { section = λ y _ → ContainsBox.section box y
    ; attains = λ y y∈ i → R.trans (R.+-identityʳ _) (ContainsBox.attains box y y∈ i)
    }

  from-box : FromBox t (λ _ → 0S) (λ _ → 1S)
  from-box = record
    { datum = λ z _ → ContainsBox.section box z
    ; every = λ x → t x , in-box x , ContainsBox.attains box (t x) (in-box x)
    }

  from-box-continuous : DatumContinuous t from-box (λ n → n)
  from-box-continuous n z z′ z∈ z′∈ close i = near-resp (≃-sym (ContainsBox.attains box z z∈ i))
    (≃-sym (ContainsBox.attains box z′ z′∈ i)) (close i)

  connected : ChainConnected t
  connected = from-box⇒connected t from-box {λ n → n} from-box-continuous

  -- θ₀ = 1 and θ₁ = 2
  spread : Spread₂ {BoolQ} ψ-test finψ finψ value trueQ falseQ
  spread = proj₁ <S-resp-≃ (≃-sym one) 0<1S , ≃⇒≤S (≃-trans (+S-cong one one) (≃-sym twice))
    where
    one : atSg ψ-test finψ trueQ ≃ 1S
    one = mk≃ 0# Is-0 refl

    twice : atSg ψ-test finψ falseQ ≃ (1S +S 1S)
    twice = mk≃ 0# Is-0 (+-cong (+-cong refl (+-identityʳ 0#)) refl)

  pairs : Pairs {BoolQ} {BoolQ} η A-stat finη finA ρ t 2 t q finq 𝒳 sets 1
  pairs = s≤s z≤n , tuple-box , connected , s≤s (s≤s z≤n) ,
    minimal {BoolQ} ψ-test finψ finψ (λ x → t x zero) trueQ falseQ spread 2

------------------------------------------------------------------------
-- The law

private
  bad : Hom S 𝒳 WQ
  bad = constW {𝒳} 0#

  null : ∫ᴹ {𝒳} ν² bad ≈ 0#
  null = trans (∫ᴹ-cong {𝒳} ν² {bad} {mulH {𝒳} (constW {𝒳} 0#) bad} (λ _ → sym (zeroˡ _)))
    (trans (cmul {𝒳} ν² 0# bad) (zeroˡ _))

  law : Law {BoolQ} {BoolQ} η A-stat finη finA ρ t 2 t q finq 𝒳 sets ν² bad
  law = null , support

------------------------------------------------------------------------
-- The hypotheses, by name, for Stats.Pairs.TheoremOneExample

marginal-continuous : ContinuousMarginal {BoolQ} {BoolQ} η A-stat finη finA ρ t 2
marginal-continuous = continuousMarginal

head-continuous : Almost.HeadContinuous {BoolQ} q finq
head-continuous = continuous

head-right : ∀ π xs → RightAt {BoolQ} {BoolQ} η A-stat finη finA ρ t 2 t q finq π xs
head-right = right

t-box : TupleBox 1 t
t-box = tuple-box

t-connected : ChainConnected t
t-connected = connected

t-minimal : MarginalMinimalAt {BoolQ} {BoolQ} η A-stat finη finA t (joint {BoolQ} {BoolQ} η A-stat finη finA ρ t 2) t 2
t-minimal = minimal {BoolQ} ψ-test finψ finψ (λ x → t x zero) trueQ falseQ spread 2

------------------------------------------------------------------------
-- All together

example : EveryPair {BoolQ} {BoolQ} η A-stat finη finA ρ t 2 t q finq
example = almost-marginal-pairs {BoolQ} {BoolQ} η A-stat finη finA ρ t 2 t q finq 𝒳 sets 1 ν² bad law
  continuous continuousMarginal
  (λ θ₀ θ₁ x _ → right (pairPrior {BoolQ} θ₀ θ₁) (sets x)) pairs
