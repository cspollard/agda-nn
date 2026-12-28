{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A small example for Stats.Pairs.Random (UAT.md, B14): the hypotheses of
-- high-probability hold and its bound cannot be improved.
--
-- Two runs, with masses 3/4 (true) and 1/4 (false), excess 0 and 4, and
-- loss = excess.  β = 0, Good holds at every run (W₀ = 0, v = 0), K = 1,
-- τ = 4 and r = 1/4.
--
--   bounded          the theorem gives a weight W with ∫ W ≤ 1/4 and
--                    loss ≤ τ off W
--   large            the run with loss = β + τ has mass exactly 1/4, so
--                    no smaller bound holds for the runs with loss ≥ β + τ
--
-- This is the case of equality in Markov's inequality; loss ≤ β + τ itself
-- holds at both runs.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.RandomExample (lem₁ : LEM₁) where

open import Data.Integer.Base using (+_; +≤+)
open import Data.Nat.Base using (z≤n)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; mkℚᵘ; 0ℚᵘ; 1ℚᵘ; *≡*; *≤*) renaming (_≤_ to _≤ℚ_)
open import Data.Sum.Base using (inj₁)
open import Data.Unit.Base using (⊤; tt)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core using () renaming (refl to ≡-refl)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.RationalSigned using (module RationalSigned)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-identityʳ;
  zeroʳ; +-identityˡ; +-identityʳ; ≤-trans; ≤-reflexive; ≤-+ʳ; 0-least; +-mono)
open Bounded A using (Sg; _≃_; _+S_; _*S_; 0S; 1S; finite; mk≃; ≃-sym; ≃-trans)
open SubSemiring finite using (Is-0; Is-1)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
open SignedOrderTotal lem₁ using (_≤S_; ≃⇒≤S; ≤S-trans)
open RationalSigned (lemOf lem₁) using (ratS; ratS-+; ratS-*; ratS-1; ratS-0; ratS-cong; ratS-mono)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior)
open BoolOn S using (BoolQ; trueQ; falseQ; ifQ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open Hom using (map)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; trans to trans-S; +-cong to +S-cong;
  *-cong to *S-cong; refl to refl-S; *-identityʳ to *S-identityʳ)

open import Stats.Pairs.LossBase lem₁ using (nn; nn-val; val-ι; ι)
open import Stats.Pairs.RandomStatements lem₁
open import Stats.Pairs.Random lem₁ using (high-probability; val-eq; nn-*; nn-+)

private
  ¾ ¼ four : ℚᵘ
  ¾    = mkℚᵘ (+ 3) 3
  ¼    = mkℚᵘ (+ 1) 3
  four = mkℚᵘ (+ 4) 0

  a₃ a₁ b : Sg
  a₃ = ratS ¾
  a₁ = ratS ¼
  b  = ratS four

  nonneg : ∀ {q} → 0ℚᵘ ≤ℚ q → 0S ≤F ratS q
  nonneg {q} le = λ k → k (≤S-trans {0S} {ratS 0ℚᵘ} {ratS q}
    (≃⇒≤S {0S} {ratS 0ℚᵘ} (≃-sym ratS-0)) (ratS-mono le))

  0≤a₃ : 0S ≤F a₃
  0≤a₃ = nonneg (*≤* (+≤+ z≤n))
  0≤a₁ : 0S ≤F a₁
  0≤a₁ = nonneg (*≤* (+≤+ z≤n))
  0≤b : 0S ≤F b
  0≤b = nonneg (*≤* (+≤+ z≤n))
  0≤0 : 0S ≤F 0S
  0≤0 = λ k → k (≃⇒≤S {0S} {0S} refl-S)
  0≤1 : 0S ≤F 1S
  0≤1 = λ k → k (≤S-trans {0S} {ratS 1ℚᵘ} {1S}
    (≤S-trans {0S} {ratS 0ℚᵘ} {ratS 1ℚᵘ} (≃⇒≤S {0S} {ratS 0ℚᵘ} (≃-sym ratS-0))
      (ratS-mono (*≤* (+≤+ z≤n))))
    (≃⇒≤S {ratS 1ℚᵘ} {1S} ratS-1))

  -- the values of 0 and 1
  nn-0 : nn 0S ≈ 0#
  nn-0 = val-eq {0S} {ι 0# Is-0} (nn-val 0S (≃⇒≤S {0S} {0S} refl-S)) (val-ι 0# Is-0) (mk≃ 0# Is-0 refl)

  is-one : ∀ s → 0S ≤S s → s ≃ 1S → nn s ≈ 1#
  is-one s 0≤s e = val-eq {s} {ι 1# Is-1} (nn-val s 0≤s) (val-ι 1# Is-1)
    (trans-S e (mk≃ 0# Is-0 refl))

  -- the masses add to 1, and (1/4) · 4 = 1
  masses : (nn a₃ + nn a₁) ≈ 1#
  masses = trans (sym (nn-+ a₃ a₁ 0≤a₃ 0≤a₁)) (val-eq {a₃ +S a₁} {ι 1# Is-1}
    (nn-val (a₃ +S a₁) (≤S-trans {0S} {ratS 1ℚᵘ} {a₃ +S a₁}
      (≤S-trans {0S} {ratS 0ℚᵘ} {ratS 1ℚᵘ} (≃⇒≤S {0S} {ratS 0ℚᵘ} (≃-sym ratS-0)) (ratS-mono (*≤* (+≤+ z≤n))))
      (≃⇒≤S {ratS 1ℚᵘ} {a₃ +S a₁} (≃-sym sum))))
    (val-ι 1# Is-1) (trans-S sum (trans-S ratS-1 (mk≃ 0# Is-0 refl))))
    where
    sum : (a₃ +S a₁) ≃ ratS 1ℚᵘ
    sum = trans-S (≃-sym (ratS-+ ¾ ¼)) (ratS-cong (*≡* ≡-refl))

  product : (nn a₁ * nn b) ≈ 1#
  product = trans (sym (nn-* a₁ b 0≤a₁ 0≤b)) (val-eq {a₁ *S b} {ι 1# Is-1}
    (nn-val (a₁ *S b) (≤S-trans {0S} {ratS 1ℚᵘ} {a₁ *S b}
      (≤S-trans {0S} {ratS 0ℚᵘ} {ratS 1ℚᵘ} (≃⇒≤S {0S} {ratS 0ℚᵘ} (≃-sym ratS-0)) (ratS-mono (*≤* (+≤+ z≤n))))
      (≃⇒≤S {ratS 1ℚᵘ} {a₁ *S b} (≃-sym prod))))
    (val-ι 1# Is-1) (trans-S prod (trans-S ratS-1 (mk≃ 0# Is-0 refl))))
    where
    prod : (a₁ *S b) ≃ ratS 1ℚᵘ
    prod = trans-S (≃-sym (ratS-* ¼ four)) (ratS-cong (*≡* ≡-refl))

-- the law of the two runs
masses-of : Weight {BoolQ} (pairPrior {BoolQ} trueQ falseQ)
masses-of = ifQ {WQ} (nn a₃) (nn a₁)

R : C.Pre (XW BoolQ)
R = reweightPre {BoolQ} masses-of (pairPrior {BoolQ} trueQ falseQ)

∫R : ∀ (f : Weight {BoolQ} R) → ∫ᴹ {BoolQ} R f ≈ ((nn a₃ * (map f ⟨$⟩ trueQ)) + (nn a₁ * (map f ⟨$⟩ falseQ)))
∫R f = trans (∫ᴹ-reweight {BoolQ} masses-of (pairPrior {BoolQ} trueQ falseQ) f)
  (∫-pairPrior {BoolQ} trueQ falseQ (mulH {BoolQ} masses-of f))

total : Total {BoolQ} R
total = trans (∫R (constW {BoolQ} 1#)) (trans (+-cong (*-identityʳ (nn a₃)) (*-identityʳ (nn a₁))) masses)

-- excess (and loss): 0 and 4
excess : Weight {BoolQ} R
excess = ifQ {WQ} 0# (nn b)

private
  Good : QBS.∣_∣ BoolQ → Set
  Good _ = ⊤

  W₀ : Weight {BoolQ} R
  W₀ = constW {BoolQ} 0#

  rare₀ : Rare {BoolQ} R W₀ 0S
  rare₀ = ≤-trans (≤-reflexive (trans (∫R W₀)
    (trans (+-cong (zeroʳ (nn a₃)) (zeroʳ (nn a₁))) (+-identityˡ 0#)))) 0-least

  -- K = 1
  mean : ∫ᴹ {BoolQ} R excess ≈ 1#
  mean = trans (∫R excess) (trans (+-cong (zeroʳ (nn a₃)) product) (+-identityˡ 1#))

  rare : Rare {BoolQ} R excess 1S
  rare = ≤-reflexive (trans mean (sym (is-one 1S
    (≤S-trans {0S} {ratS 1ℚᵘ} {1S}
      (≤S-trans {0S} {ratS 0ℚᵘ} {ratS 1ℚᵘ} (≃⇒≤S {0S} {ratS 0ℚᵘ} (≃-sym ratS-0)) (ratS-mono (*≤* (+≤+ z≤n))))
      (≃⇒≤S {ratS 1ℚᵘ} {1S} ratS-1))
    refl-S)))

  bound : RunBound {BoolQ} R excess excess 0S Good
  bound ω _ x _ le = ≤-trans le (≤-trans ≤-+ʳ (≤-reflexive (+-comm (nn x) (nn 0S))))

bounded : Σ[ W ∈ Weight {BoolQ} R ] ((∫ᴹ {BoolQ} R W ≤ nn a₁) × Off {BoolQ} R W (Within {BoolQ} R excess excess 0S b))
bounded = sharpen (high-probability {BoolQ} R excess excess Good 0S 0S 1S a₁ b 0≤0 0≤1 0≤a₁ 0≤b
                    (≤-reflexive (sym product)) bound W₀ rare₀ (λ _ → inj₁ tt) rare)
  where
  same : (nn 0S + nn (a₁ *S 1S)) ≈ nn a₁
  same = trans (+-cong nn-0 (trans (nn-* a₁ 1S 0≤a₁ 0≤1) (trans (*-cong (refl {nn a₁}) (is-one 1S
      (≤S-trans {0S} {ratS 1ℚᵘ} {1S}
        (≤S-trans {0S} {ratS 0ℚᵘ} {ratS 1ℚᵘ} (≃⇒≤S {0S} {ratS 0ℚᵘ} (≃-sym ratS-0)) (ratS-mono (*≤* (+≤+ z≤n))))
        (≃⇒≤S {ratS 1ℚᵘ} {1S} ratS-1))
      refl-S)) (*-identityʳ (nn a₁))))) (+-identityˡ (nn a₁))

  sharpen : Σ[ W ∈ Weight {BoolQ} R ] ((∫ᴹ {BoolQ} R W ≤ (nn 0S + nn (a₁ *S 1S))) ×
              Off {BoolQ} R W (Within {BoolQ} R excess excess 0S b)) →
            Σ[ W ∈ Weight {BoolQ} R ] ((∫ᴹ {BoolQ} R W ≤ nn a₁) × Off {BoolQ} R W (Within {BoolQ} R excess excess 0S b))
  sharpen (W , le , off) = W , ≤-trans le (≤-reflexive same) , off

-- the indicator of the run whose loss is β + τ
atτ : Weight {BoolQ} R
atτ = ifQ {WQ} 0# 1#

large : (∫ᴹ {BoolQ} R atτ ≈ nn a₁) × ((map excess ⟨$⟩ falseQ) ≈ (nn 0S + nn b))
large = trans (∫R atτ) (trans (+-cong (zeroʳ (nn a₃)) (*-identityʳ (nn a₁))) (+-identityˡ (nn a₁))) ,
  sym (trans (+-cong nn-0 (refl {nn b})) (+-identityˡ (nn b)))
