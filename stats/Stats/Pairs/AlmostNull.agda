{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem from a continuous head that is right off a P-null
-- set, for data of full support.  Each proof has the type of the same
-- name in Stats.Pairs.AlmostStatements:
--
--   null-dense          the data sets off a null set are dense
--   almost-sufficient, almost-head, almost-pairs   the conclusions of
--                       Stats.Pairs.Almost from a head right off a null
--                       set, under every δ_θ₀ + δ_θ₁
--   almost-one-prior-sufficient, almost-one-prior-head,
--   almost-one-prior-pairs   and under one prior
--
-- Route for null-dense.  Take U as FullSupport gives it at xs.  Suppose
-- bad x = 0 at no x with U x > 0.  Then bad > 0 wherever U > 0, so
-- U ≤ ∞ · bad, and ∫ U dP ≤ ∞ · ∫ bad dP = 0, which is not positive.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AlmostNull (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; _<_; _*_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; infC; mk⊑; module _⊑_)
open import QBS.Analysis.LowerInverse using (pos-of-inverse)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (<-irrefl; <-trans; <-≤; ≃-refl; *-pos; inv)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.Product using (module Product)
open import QBS.Inference.Nuisance using (module Nuisance)

private
  A = Lebesgue.A (lemOf lem₁)

open Cut using (mem; open′)
open _⊑_ using (ap)
open Bounded A using (signedRing)
open OmegaSemiring A using (_≈_; 0#; trans; *-cong; zeroʳ; ≤-trans; ≤-reflexive)
  renaming (_≤_ to _≤ᶜ_; _*_ to _*ᶜ_; refl to ≈refl)
open SgLinAlg signedRing using (Vec)
open SFinite (lemOf lem₁) using (∫ᴹ)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SignedLog lem₁ using (PosQ)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Weights (lemOf lem₁) using (constW)
open Product (lemOf lem₁) using (cmul)
open Nuisance lem₁ using (∫ᴹ-≤)
open Hom

open import Stats.Pairs.Almost lem₁
open import Stats.Pairs.AlmostStatements lem₁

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

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
         {e} {D : Set e} {m : ℕ} (tstar : D → Vec k) (tω : D → Vec m) (M : ℕ)
         (q : Vec m → SgT Θ) (finq : ∀ z → FinT (q z))
         (𝒳 : QBS S) (sets : Setoid.Carrier (QBS.Carrier 𝒳) → (Fin M → D)) where

  null-dense : NullDense {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  null-dense P bad null full xs n = decide (lem₁ (Σ[ x ∈ _ ]
      ((map bad ⟨$⟩ x) ≈ 0# × PosQ (map U ⟨$⟩ x))))
    where
    support = full xs n
    U = proj₁ support
    positive = proj₁ (proj₂ support)
    near = proj₂ (proj₂ support)

    Goal = Σ[ ys ∈ (Fin M → D) ] (GoodOff {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets bad ys ×
      Close {Θ} η A-stat finη finA tstar tω M q finq n xs ys)

    decide : _ → Goal
    decide (inj₁ (x , good , there)) = sets x , (x , good , refl) , near x there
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

  private
    good : ∀ bad μ → HeadRightOff {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets bad μ →
      HeadRightOn {Θ} η A-stat finη finA tstar tω M q finq
        (GoodOff {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets bad) μ
    good bad μ right xs (x , off , refl) = right x off

  almost-sufficient : AlmostSufficient {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  almost-sufficient P bad null full continuous right =
    dense-sufficient {Θ} η A-stat finη finA tstar tω M q finq _ continuous
      (null-dense P bad null full) (λ θ₀ θ₁ → good bad _ (right θ₀ θ₁))

  almost-head : AlmostHead {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  almost-head P bad null full continuous right =
    dense-head {Θ} η A-stat finη finA tstar tω M q finq _ continuous
      (null-dense P bad null full) (λ θ₀ θ₁ → good bad _ (right θ₀ θ₁))

  almost-pairs : AlmostPairs {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  almost-pairs P bad null full continuous right =
    dense-pairs {Θ} η A-stat finη finA tstar tω M q finq _ continuous
      (null-dense P bad null full) (λ θ₀ θ₁ → good bad _ (right θ₀ θ₁))

  almost-one-prior-sufficient : AlmostOnePriorSufficient {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  almost-one-prior-sufficient P bad null full μ continuous proper right =
    one-prior-sufficient {Θ} η A-stat finη finA tstar tω M q finq _ μ continuous
      (null-dense P bad null full) proper (good bad μ right)

  almost-one-prior-head : AlmostOnePriorHead {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  almost-one-prior-head P bad null full μ continuous proper right =
    one-prior-head {Θ} η A-stat finη finA tstar tω M q finq _ μ continuous
      (null-dense P bad null full) proper (good bad μ right)

  almost-one-prior-pairs : AlmostOnePriorPairs {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  almost-one-prior-pairs P bad null full μ continuous proper right =
    one-prior-pairs {Θ} η A-stat finη finA tstar tω M q finq _ μ continuous
      (null-dense P bad null full) proper (good bad μ right)
