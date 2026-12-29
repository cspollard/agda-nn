{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An inequality that holds where good = 1, for good ≤ 1 of mass 1 under a
-- law L of mass 1, holds for the integrals: h = 1 − good has mass 0.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearLinearHiddenMeanAE (lem₁ : LEM₁) where

open import Data.Empty using (⊥)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_; mk⊑; infC)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.IntegrableFinite using (module IntegrableFinite)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  *-identityˡ; +-identityʳ; zeroˡ; zeroʳ; ≤-trans; ≤-reflexive; ≤-antisym; +-mono; *-mono; ≤-+ʳ; 0-least)
open Bounded A using (Bnd; finite)
open SubSemiring finite using (Is-0; Is-1)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX; monusH)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open IntegrableFinite lem₁ using (finχ; finχ-in; finχ-out; ∫-fin-cut; zero-of)
open MonusAlg lem₁ using (rat-bnd)
open Monus lem₁ using (monus-add)
open SignedLimitsAlg lem₁ using (cancel-le)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageLemmas lem₁ using (unit-bnd)
open import Stats.Pairs.NearLinearHiddenMeanData lem₁ using (unit-inv)

abstract
  ae-≤ : ∀ {X : QBS S} (L : C.Pre (XW X)) (good f g : Hom S X WQ) →
    ∫ᴹ {X} L (constW {X} 1#) ≈ 1# → (∀ x → map good ⟨$⟩ x ≤ 1#) → ∫ᴹ {X} L good ≈ 1# →
    (∀ x → map good ⟨$⟩ x ≈ 1# → map f ⟨$⟩ x ≤ map g ⟨$⟩ x) → ∫ᴹ {X} L f ≤ ∫ᴹ {X} L g
  ae-≤ {X} L good f g mass good≤1 full le =
    ≤-trans (≤-reflexive (sym (∫-fin-cut L G f bG))) (∫ᴹ-monoX L {mulH {X} (finχ G) f} {g} pointwise)
    where
    bnd1 : Bnd 1#
    bnd1 = Is-1′
      where
      Is-1′ : Bnd 1#
      Is-1′ = let k , h = Is-1 in k , ≤-trans (≤-reflexive refl) h

    one-bnd : BndQ 1#
    one-bnd = unit-bnd (unit-inv 1# 1# (*-identityˡ 1#))

    good-bnd : ∀ x → BndQ (map good ⟨$⟩ x)
    good-bnd x = let ρ , h = one-bnd in ρ , λ r m → h r (_⊑_.ap (good≤1 x) r m)

    h G : Hom S X WQ
    h = monusH (constW {X} 1#) good good-bnd
    G = mulH {X} (constW {X} infC) h

    split : ∀ x → (map h ⟨$⟩ x) + (map good ⟨$⟩ x) ≈ 1#
    split x = trans (+-comm _ _) (monus-add 1# (map good ⟨$⟩ x) (rat-bnd _ (good-bnd x)) (good≤1 x))

    h0 : ∫ᴹ {X} L h ≈ 0#
    h0 = ≤-antisym (cancel-le {1#} bnd1 (≤-reflexive (trans (+-comm _ _) (trans (+-cong refl (sym full))
           (trans (sym (∫ᴹ-addX {X} L h good)) (trans (∫ᴹ-cong {X} L {addX {X} h good} {constW {X} 1#} split)
             (trans mass (sym (+-identityʳ _))))))))) 0-least

    bG : Bnd (∫ᴹ {X} L G)
    bG = 0 , ≤-trans (≤-reflexive (trans (cmul L infC h) (trans (*-cong refl h0) (zeroʳ infC)))) 0-least

    pointwise : ∀ x → map (mulH {X} (finχ G) f) ⟨$⟩ x ≤ map g ⟨$⟩ x
    pointwise x = go (lemOf lem₁ (BndQ (map G ⟨$⟩ x)))
      where
      go : BndQ (map G ⟨$⟩ x) ⊎ (BndQ (map G ⟨$⟩ x) → ⊥) → map (mulH {X} (finχ G) f) ⟨$⟩ x ≤ map g ⟨$⟩ x
      go (inj₂ nb) = ≤-trans (≤-reflexive (trans (*-cong (finχ-out G x nb) refl) (zeroˡ _))) 0-least
      go (inj₁ b) = ≤-trans (≤-reflexive (trans (*-cong (finχ-in G x b) refl) (*-identityˡ _))) (le x one)
        where
        hx : map h ⟨$⟩ x ≈ 0#
        hx = let n , l = rat-bnd _ b
                 t = map h ⟨$⟩ x
             in zero-of t n (λ k → ≤-trans (≤-reflexive (*-comm _ t))
                  (≤-trans (*-mono t (mk⊑ (λ _ _ → tt))) (≤-trans (≤-reflexive (*-comm t infC)) l)))

        one : map good ⟨$⟩ x ≈ 1#
        one = trans (sym (trans (+-comm _ _) (+-identityʳ _)))
                (trans (+-cong (sym hx) refl) (split x))
