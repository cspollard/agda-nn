{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Processing of Stats.Pairs.NearLinearHiddenStatements: a function g of
-- the parameter cannot increase the divergence,
--
--   KL (g P ‖ g Q) ≤ KL (P ‖ Q).
--
-- Idea.  Let w be the density of P by Q, v that of g P by g Q, and
-- u = v ∘ g.  Q u has mass 1.  Integrate the pointwise
-- x log x + u ≥ x + x log u (Stats.Pairs.ProcessingPoint) at x = w against
-- Q: since ∫ w = ∫ u = 1, what is left is E_P log w ≥ E_P log u, and the
-- right side is E_{g P} log v.  No null sets are needed, and Q need not
-- have mass 1.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Processing (lem₁ : LEM₁) where

open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-identityʳ;
  +-assoc; ≤-trans; ≤-reflexive)
open Bounded A using (finite)
open SubSemiring finite using (Is-1)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-map; _≈ᴹ_; mapM; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open Entropy lem₁ using (densPre; logPH; logNH; ∫-dens)
open KLDiv lem₁ using (KLInt; KL)
open SignedInf lem₁ using (_≤∞_; mk≤∞)
open Hom using (map)

open import Stats.Pairs.NearLinearHiddenStatements lem₁ using (Processing)
open import Stats.Pairs.ProcessingPoint lem₁ using (point)

module Step {X Y : QBS S} (g : Hom S X Y) (Q : C.Pre (XW X)) (w : Hom S X WQ) (v : Hom S Y WQ)
            (w1 : ∫ᴹ {X} Q w ≈ 1#)
            (e : _≈ᴹ_ {Y} (densPre {Y} (mapM {X} {Y} g Q) v) (mapM {X} {Y} g (densPre {X} Q w))) where

  u : Hom S X WQ
  u = _∘H_ S v g

  -- ∫ h d(g P) = ∫ w (h ∘ g) dQ
  push : ∀ (h : Hom S Y WQ) → ∫ᴹ {Y} (densPre {Y} (mapM {X} {Y} g Q) v) h ≈ ∫ᴹ {X} Q (mulH {X} w (_∘H_ S h g))
  push h = trans (e h) (trans (∫ᴹ-map {X} {Y} g (densPre {X} Q w) h) (∫-dens {X} Q w (_∘H_ S h g)))

  u-mass : ∫ᴹ {X} Q u ≈ 1#
  u-mass = trans (sym (∫ᴹ-map {X} {Y} g Q v))
    (trans (∫ᴹ-cong {Y} (mapM {X} {Y} g Q) {v} {mulH {Y} v (constW {Y} 1#)} (λ _ → sym (*-identityʳ _)))
    (trans (sym (∫-dens {Y} (mapM {X} {Y} g Q) v (constW {Y} 1#)))
    (trans (push (constW {Y} 1#))
    (trans (∫ᴹ-cong {X} Q {mulH {X} w (_∘H_ S (constW {Y} 1#) g)} {w} (λ _ → *-identityʳ _)) w1))))

  wPu wNu wPw wNw : Hom S X WQ
  wPu = mulH {X} w (_∘H_ S (_∘H_ S logPH v) g)
  wNu = mulH {X} w (_∘H_ S (_∘H_ S logNH v) g)
  wPw = mulH {X} w (_∘H_ S logPH w)
  wNw = mulH {X} w (_∘H_ S logNH w)

  abstract
    ineq : (1# + ∫ᴹ {X} Q wPu) + ∫ᴹ {X} Q wNw ≤ (∫ᴹ {X} Q wPw + ∫ᴹ {X} Q wNu) + 1#
    ineq = ≤-trans (≤-reflexive (sym (trans (∫ᴹ-addX {X} Q (addX {X} w wPu) wNw)
        (+-cong (trans (∫ᴹ-addX {X} Q w wPu) (+-cong w1 refl)) refl))))
      (≤-trans (∫ᴹ-monoX Q {addX {X} (addX {X} w wPu) wNw} {addX {X} (addX {X} wPw wNu) u}
          (λ x → point (map w ⟨$⟩ x) (map u ⟨$⟩ x)))
        (≤-reflexive (trans (∫ᴹ-addX {X} Q (addX {X} wPw wNu) u)
          (+-cong (∫ᴹ-addX {X} Q wPw wNu) u-mass))))

  result : ∀ (i : KLInt {X} Q w) (j : KLInt {Y} (mapM {X} {Y} g Q) v) →
           KL {Y} (mapM {X} {Y} g Q) v j ≤∞ KL {X} Q w i
  result i j = mk≤∞ 1# Is-1 (≤-trans (≤-reflexive (trans (+-comm _ 1#)
      (trans (sym (+-assoc _ _ _)) (+-cong (+-cong refl (push (_∘H_ S logPH v))) (∫-dens {X} Q w (_∘H_ S logNH w))))))
    (≤-trans ineq
      (≤-reflexive (+-cong (+-cong (sym (∫-dens {X} Q w (_∘H_ S logPH w))) (sym (push (_∘H_ S logNH v)))) refl))))

processing : Processing
processing {X} {Y} g Q w v _ w1 e i j = Step.result {X} {Y} g Q w v w1 e i j
