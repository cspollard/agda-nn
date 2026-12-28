{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A function that vanishes off a P-null set does so somewhere on every set
-- of positive measure:
--
--   off-null   if ∫ bad dP = 0 and ∫ U dP > 0, then U x > 0 and bad x = 0
--              at some x
--
-- So the data off a null set of a law of full support are dense.  Used by
-- Stats.Pairs.AlmostNull and Stats.Pairs.AlmostAny.
--
-- Route.  Suppose bad x = 0 at no x with U x > 0.  Then bad > 0 wherever
-- U > 0, so U ≤ ∞ · bad, and ∫ U dP ≤ ∞ · ∫ bad dP = 0.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.OffNull (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; _<_; _*_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; infC; mk⊑; module _⊑_)
open import QBS.Analysis.LowerInverse using (pos-of-inverse)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (<-irrefl; <-trans; <-≤; ≃-refl; *-pos; inv)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.Product using (module Product)
open import QBS.Inference.Nuisance using (module Nuisance)

private
  A = Lebesgue.A (lemOf lem₁)

open Cut using (mem; open′)
open _⊑_ using (ap)
open OmegaSemiring A using (_≈_; 0#; trans; *-cong; zeroʳ; ≤-trans; ≤-reflexive)
  renaming (_≤_ to _≤ᶜ_; _*_ to _*ᶜ_; refl to ≈refl)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SignedLog lem₁ using (PosQ)
open Weights (lemOf lem₁) using (WQ; constW)
open Product (lemOf lem₁) using (cmul)
open Nuisance lem₁ using (∫ᴹ-≤)
open Hom

private
  -- a value that is not positive is below every value
  zero-or-positive : ∀ (x : Cut) → (PosQ x → ⊥) → x ≤ᶜ 0#
  zero-or-positive x not = mk⊑ below
    where
    below : ∀ p → mem x p → p < 0ℚᵘ
    below p mp = decide (lemOf lem₁ _)
      where
      decide : _ → p < 0ℚᵘ
      decide (inj₁ p<0) = p<0
      decide (inj₂ p≮0) = ⊥-elim (positive (open′ x mp))
        where
        positive : Σ[ r ∈ ℚᵘ ] (p < r × mem x r) → ⊥
        positive (r , p<r , mr) = not (r , ℚP.≤-<-trans (ℚP.≮⇒≥ p≮0) p<r , mr)

  -- ∞ times a positive value is above every value
  below-infinity : ∀ (x y : Cut) → (PosQ x → PosQ y) → x ≤ᶜ (infC *ᶜ y)
  below-infinity x y positive = mk⊑ above
    where
    above : ∀ p → mem x p → mem (infC *ᶜ y) p
    above p mp = decide (open′ x mp) (lemOf lem₁ (p < 0ℚᵘ))
      where
      decide : Σ[ r ∈ ℚᵘ ] (p < r × mem x r) → _ → mem (infC *ᶜ y) p
      decide _ (inj₁ p<0) = inj₁ p<0
      decide (r , p<r , mr) (inj₂ p≮0) = product (positive (r , 0<r , mr))
        where
        0<r = ℚP.≤-<-trans (ℚP.≮⇒≥ p≮0) p<r

        product : PosQ y → mem (infC *ᶜ y) p
        product (s , 0<s , ms) = inj₂ (r * i , s , *-pos 0<r 0<i , 0<s , _ , ms , <-≤ (ℚP.<-≤-trans p<r
          (ℚP.≤-reflexive (ℚP.≃-sym whole))))
          where
          i = proj₁ (inv 0<s)
          0<i = pos-of-inverse 0<s (proj₂ (inv 0<s))
          whole = ℚP.≃-trans (ℚP.*-assoc r i s)
            (ℚP.≃-trans (ℚP.*-cong (≃-refl {r}) (proj₂ (inv 0<s))) (ℚP.*-identityʳ r))

off-null : ∀ {𝒳 : QBS S} (P : C.Pre (XW 𝒳)) (bad U : Hom S 𝒳 WQ) → ∫ᴹ {𝒳} P bad ≈ 0# → PosQ (∫ᴹ {𝒳} P U) →
  Σ[ x ∈ Setoid.Carrier (QBS.Carrier 𝒳) ] ((map bad ⟨$⟩ x) ≈ 0# × PosQ (map U ⟨$⟩ x))
off-null {𝒳} P bad U null positive = decide (lem₁ Goal)
  where
  Goal = Σ[ x ∈ Setoid.Carrier (QBS.Carrier 𝒳) ] ((map bad ⟨$⟩ x) ≈ 0# × PosQ (map U ⟨$⟩ x))

  decide : _ → Goal
  decide (inj₁ found) = found
  decide (inj₂ none) = ⊥-elim (vanishes positive)
    where
    bad-positive : ∀ x → PosQ (map U ⟨$⟩ x) → PosQ (map bad ⟨$⟩ x)
    bad-positive x there = choose (lemOf lem₁ (PosQ (map bad ⟨$⟩ x)))
      where
      choose : _ → PosQ (map bad ⟨$⟩ x)
      choose (inj₁ yes) = yes
      choose (inj₂ no) = ⊥-elim (none (x , (zero-or-positive _ no , mk⊑ (λ p p<0 → Cut.neg (map bad ⟨$⟩ x) p<0)) , there))

    bound : ∫ᴹ {𝒳} P U ≤ᶜ 0#
    bound = ≤-trans (∫ᴹ-≤ {𝒳} P U (mulH {𝒳} (constW {𝒳} infC) bad)
        (λ x → below-infinity (map U ⟨$⟩ x) (map bad ⟨$⟩ x) (bad-positive x)))
      (≤-reflexive (trans (cmul {𝒳} P infC bad) (trans (*-cong (≈refl {infC}) null) (zeroʳ infC))))

    vanishes : PosQ (∫ᴹ {𝒳} P U) → ⊥
    vanishes (r , 0<r , mr) = <-irrefl ≃-refl (<-trans 0<r (ap bound r mr))
