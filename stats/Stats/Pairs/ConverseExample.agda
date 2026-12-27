{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A closed model for Stats.Pairs.ConverseStatements:
--
--   counterexample   : Counterexample
--
-- θ takes the values 1 and 2, so it is a Boolean, like the nuisance, and the
-- data are the signed values themselves.  Σx is minimal sufficient for θ at
-- every size, and at no size N ≥ 2 is the marginal likelihood an exponential
-- family.  So the "only if" direction of Corollary 2 of the PAIRS paper is
-- false when a nuisance is integrated out.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.ConverseExample (lem₁ : LEM₁) where

open import Data.Product.Base using (_,_; proj₁)
open import Data.Sum.Base using (inj₁; inj₂)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A using (0#; refl; +-cong; +-identityʳ)
open Bounded A using (Sg; finite; _≃_; _+S_; 0S; 1S; ≃-refl; ≃-sym; ≃-trans; +S-cong; mk≃)
open SubSemiring finite using (Is-0; Is-1; Is-+)
open ExpWeight lem₁ using (atSg)
open SignedOrderTotal lem₁ using (_<S_; _≤S_; <S-resp-≃; ≃⇒≤S; 0<1S)
open SignedTest lem₁ using (FinT)
open BoolOn S using (BoolQ; trueQ; falseQ)

open import Stats.Pairs.ConverseFamily lem₁ using (no-family)
open import Stats.Pairs.ConverseMinimal lem₁ using (sufficient; minimal)
open import Stats.Pairs.ConverseStatements lem₁

finψ : FinT {BoolQ} ψ-test
finψ (inj₁ _) = Is-1 , Is-0
finψ (inj₂ _) = Is-+ Is-1 Is-1 , Is-0

private
  x : _ → Sg
  x θ = atSg ψ-test finψ θ

  one : x trueQ ≃ 1S
  one = mk≃ 0# Is-0 refl

  two : x falseQ ≃ (1S +S 1S)
  two = mk≃ 0# Is-0 (+-cong (+-cong refl (+-identityʳ 0#)) refl)

  value : Sg → Sg
  value d = d

  spread : Spread₂ {BoolQ} ψ-test finψ finψ value trueQ falseQ
  spread = proj₁ <S-resp-≃ (≃-sym one) 0<1S , ≃⇒≤S (≃-trans (+S-cong one one) (≃-sym two))

counterexample : Counterexample
counterexample =
  BoolQ , ψ-test , finψ , finψ , Sg , value ,
  sufficient {BoolQ} ψ-test finψ finψ value ,
  (trueQ , falseQ , spread) ,
  minimal {BoolQ} ψ-test finψ finψ value ,
  no-family {BoolQ} ψ-test finψ finψ value ,
  (0S , 1S , 1S +S 1S , 1S , 0<1S , ≃-refl , ≃-refl , ≃-refl)
