{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of Stats.Pairs.GaussNuisance can be met:
--
--   gauss-example   has the type GaussExample of
--                   Stats.Pairs.GaussNuisanceStatements
--
-- The means are the whole numbers, of both signs, as a space of countably
-- many points.  The nuisance is a Boolean, with b = 0 or b = −1, so that
-- τ = e^{−2b} is 1 or e², and the prior is one point mass at each.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussExample (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring as RingProperties
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Lift; lift; lower)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Complete using (ΣQ; copairΣ)
open import QBS.Limits using (1Q)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (module _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A using (_≈_; _≤_; _+_; 0#; 1#; refl; sym; trans; ≤-trans; ≤-reflexive; ≤-+ʳ; 0-least; +-cong; +-identityʳ; +-comm)
open Bounded A using (Sg; Bnd; finite; nat; ι; ι-+; _≃_; -S_; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*; Is-resp)
open Weights lem using (WQ)
open SFinite lem using (∫ᴹ)
open ExpWeight lem₁ using (expWT; expW-fin)
open SignedLog lem₁ using (PosQ; PosQ-one)
open SignedField lem₁ using (ι-cong; fromℕS; archimedeanS)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-intro; ≤S-cancel; ≤S-refl; <S-resp-≃)
open SignedTest lem₁ using (SgT; FinT; _+T_; -T_; fromW; FinT-+T; FinT-negT)
open NuisanceStatements lem₁ using (pow)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior)
open BoolOn S using (BoolQ; trueQ; falseQ; constQ; ifQ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open import Data.Real.Abstract.Field.Properties F using (-‿anti-<)
open Hom

open import Stats.Pairs.GaussIntegral lem₁ using (pos≤0)
open import Stats.Pairs.GaussNuisanceStatements lem₁
open import Stats.Pairs.GaussWeight lem₁ using (e-strict)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)

private
  module R = CommutativeRing signedRing

  ----------------------------------------------------------------------
  -- The means

  Whole : Set
  Whole = ℕ × Bool

  Θ : QBS S
  Θ = ΣQ S {I = Lift _ Whole} (λ _ → 1Q S)

  meanQ : Whole → QBS.∣_∣ Θ
  meanQ i = lift i , tt

  table : (Whole → QBS.∣_∣ WQ) → Hom S Θ WQ
  table f = copairΣ S (λ _ → 1Q S) (λ i → constQ {1Q S} {WQ} (f (lower i)))

  up down : Whole → QBS.∣_∣ WQ
  up (k , true)  = nat k
  up (k , false) = 0#
  down (k , true)  = 0#
  down (k , false) = nat k

  loc : SgT Θ
  loc = table up , table down

  nat-bnd : ∀ k → Bnd (nat k)
  nat-bnd k = k , ≤-reflexive refl

  up-bnd : ∀ i → Bnd (up i)
  up-bnd (k , true)  = nat-bnd k
  up-bnd (k , false) = Is-0

  down-bnd : ∀ i → Bnd (down i)
  down-bnd (k , true)  = Is-0
  down-bnd (k , false) = nat-bnd k

  finloc : FinT loc
  finloc (i , _) = up-bnd (lower i) , down-bnd (lower i)

  whole : ∀ k → ι (nat-bnd k) ≃ fromℕS k
  whole zero    = ≃-refl
  whole (suc k) = ≃-trans (ι-cong (nat-bnd (suc k)) (Is-+ Is-1 (nat-bnd k)) refl)
    (≃-trans (ι-+ Is-1 (nat-bnd k)) (R.+-cong (R.refl {1S}) (whole k)))

  unbounded : Unbounded {Θ} loc finloc
  unbounded s = below , above
    where
    large : ∀ x → Σ[ k ∈ ℕ ] x <S ι (nat-bnd k)
    large x = proj₁ big , proj₁ <S-resp-≃ (≃-sym (whole (proj₁ big))) (proj₂ big)
      where big = archimedeanS x

    above = meanQ (proj₁ (large s) , true) , proj₂ (large s)

    below = meanQ (proj₁ (large (-S s)) , false) ,
      proj₁ <S-resp-≃ (RingProperties.-‿involutive R.ring s) (-‿anti-< (proj₂ (large (-S s))))

  ----------------------------------------------------------------------
  -- The nuisance

  base : SgT BoolQ
  base = constQ {BoolQ} {WQ} 0# , ifQ {WQ} 0# 1#

  finbase : FinT base
  finbase (inj₁ _) = Is-0 , Is-0
  finbase (inj₂ _) = Is-0 , Is-1

  twice : SgT BoolQ
  twice = -T (base +T base)

  fintwice : FinT twice
  fintwice = FinT-negT {f = base +T base} (FinT-+T {f = base} {base} finbase finbase)

  rate : SgT BoolQ
  rate = fromW (expWT twice)

  -- the exponent −2b of τ
  x : QBS.∣_∣ BoolQ → Sg
  x ψ = record
    { pos = SignedTest.at⁺ lem₁ twice ψ
    ; neg = SignedTest.at⁻ lem₁ twice ψ
    ; pos-fin = proj₁ (fintwice ψ)
    ; neg-fin = proj₂ (fintwice ψ)
    }

  finrate : FinT rate
  finrate ψ = expW-fin (x ψ) , Is-0

  nonneg : Nonnegative {BoolQ} rate finrate
  nonneg ψ = ≤S-intro (≤-trans (≤-reflexive (+-identityʳ 0#)) 0-least)

  ρ : Prior BoolQ
  ρ = pairPrior {BoolQ} trueQ falseQ

  sum : ∀ (f : Hom S BoolQ WQ) → ∫ᴹ {BoolQ} ρ f ≈ (map f ⟨$⟩ trueQ) + (map f ⟨$⟩ falseQ)
  sum f = ∫-pairPrior {BoolQ} trueQ falseQ f

  one : ∀ (f : Hom S BoolQ WQ) → (map f ⟨$⟩ trueQ) + (map f ⟨$⟩ falseQ) ≈ 1# → PosQ (∫ᴹ {BoolQ} ρ f)
  one f h = proj₁ PosQ-one , proj₁ (proj₂ PosQ-one) ,
    _⊑_.ap (proj₂ (trans (sum f) h)) (proj₁ PosQ-one) (proj₂ (proj₂ PosQ-one))

  x<x : x trueQ <S x falseQ
  x<x le = pos≤0 PosQ-one (≤-trans (≤-+ʳ {1#} {1#}) (≤-trans (≤-reflexive (sym (trans (+-cong refl zz) (+-identityʳ _))))
    (≤-trans (≤S-cancel le) (≤-reflexive (trans (+-cong zz zz) zz)))))
    where
    zz : 0# + 0# ≈ 0#
    zz = +-identityʳ 0#

  spread : Spread {BoolQ} rate finrate ρ
  spread = atSg-rate trueQ , atSg-rate falseQ , e-strict {x trueQ} {x falseQ} x<x ,
    (U , U≤1 , U-low , one U (+-identityʳ 1#)) ,
    (V , V≤1 , V-high , one V (trans (+-comm 0# 1#) (+-identityʳ 1#)))
    where
    atSg-rate : QBS.∣_∣ BoolQ → Sg
    atSg-rate ψ = ExpWeight.atSg lem₁ rate finrate ψ

    U V : Hom S BoolQ WQ
    U = ifQ {WQ} 1# 0#
    V = ifQ {WQ} 0# 1#

    U≤1 : ∀ ψ → map U ⟨$⟩ ψ ≤ 1#
    U≤1 (inj₁ _) = ≤-reflexive refl
    U≤1 (inj₂ _) = 0-least
    V≤1 : ∀ ψ → map V ⟨$⟩ ψ ≤ 1#
    V≤1 (inj₁ _) = 0-least
    V≤1 (inj₂ _) = ≤-reflexive refl

    U-low : ∀ ψ → PosQ (map U ⟨$⟩ ψ) → atSg-rate ψ ≤S atSg-rate trueQ
    U-low (inj₁ _) _ = ≤S-refl
    U-low (inj₂ _) p = ⊥-elim (pos≤0 p (≤-reflexive refl))
    V-high : ∀ ψ → PosQ (map V ⟨$⟩ ψ) → atSg-rate falseQ ≤S atSg-rate ψ
    V-high (inj₁ _) p = ⊥-elim (pos≤0 p (≤-reflexive refl))
    V-high (inj₂ _) _ = ≤S-refl

  power-bnd : ∀ N ψ → Bnd (map (pow {BoolQ} N (expWT (-T base))) ⟨$⟩ ψ)
  power-bnd zero    ψ = Is-1
  power-bnd (suc N) ψ = Is-* (expW-fin (value ψ)) (power-bnd N ψ)
    where
    value : QBS.∣_∣ BoolQ → Sg
    value ψ = ExpWeight.atSg lem₁ (-T base) (FinT-negT {f = base} finbase) ψ

  moment : ∀ N → Moment {BoolQ} base ρ N
  moment N = Is-resp (sym (sum (pow {BoolQ} N (expWT (-T base))))) (Is-+ (power-bnd N trueQ) (power-bnd N falseQ))

gauss-example : GaussExample
gauss-example =
  (Θ , loc , finloc , unbounded) ,
  (BoolQ , rate , finrate , base , finbase , ρ , nonneg , spread , moment , λ ψ → refl , refl)
