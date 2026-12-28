{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The model of Stats.Pairs.HiddenExample: the data x, given (θ , ψ), are
-- Gaussian with mean θψ and variance 1/2, so the exponent of one datum is
-- 2θψ t − θ²ψ².  The parameter i is θ = 1 or θ = 3, and ψ is 1 or 2, with
-- one point mass at each, and is integrated out.
--
--   ℓᶻ z i      the log marginal likelihood of i for N data with the sum
--               of statistics z
--
-- Stats.Pairs.HiddenExampleMinimal has the rest:
--
--   marginals   ℓᶻ at the pool is a log marginal likelihood (Marginals)
--   minimal     and, since 3 > 2 · 1, the ratio of the two marginal
--               likelihoods determines the sum: StrongMinimal ℓ (1 + 1) 1
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HiddenExampleModel (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; 0#; 1#; refl; sym; trans; +-cong; +-identityʳ; ≤-trans; ≤-reflexive; ≤-+ʳ; +-mono; distribˡ)
  renaming (_+_ to _⊕_; _*_ to _·ᶜ_; _≤_ to _≤ᶜ_)
open Bounded A using (Sg; finite; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; mk≃)
open SubSemiring finite using (Is-0; Is-1; Is-+)
open SgLinAlg signedRing using (Vec; _≈V_; _·_; Σ-cong)
open ExpFamAlg signedRing using (sumV; scaleA)
open ExpWeight lem₁ using (expW; atSg; expW-+; expW-cong; expW-pos; expW-fin)
open ExpSieve lem₁ using (expW-mono)
open ExpFamilyKL lem₁ using (expW-logS)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open SignedLog lem₁ using (PosQ; logS)
open SignedOrderTotal lem₁ using (≤S-stable) renaming (_<S_ to _<F_)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SignedTest lem₁ using (SgT; FinT; FinTs; _+T_; _*T_; fromW; FinT-+T)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior)
open BoolOn S using (BoolQ; trueQ; falseQ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open _⊑_ using (ap)
open IsOrderedHeytingField F using (0<1; <⇒≤; <-trans; +-mono-<; <-respˡ-≈; <-respʳ-≈) renaming (_≤_ to _≤F_; ≤-refl to ≤F-refl;
  ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; 0≤+0≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; ∣∣≤-upper; 0≤*0≤; ∣x-y∣≈∣y-x∣)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_)

open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.ConverseStatements lem₁ using (ψ-test)
open import Stats.Pairs.GaussNuisanceStatements lem₁ using (FinT-*T)
open import Stats.Pairs.ProperPriors lem₁ using (likelihood-at)
open import Stats.Pairs.HiddenStatements lem₁ using (Marginals; StrongMinimal)
open import Stats.Pairs.HiddenSums lem₁ using (exponent-is)
open import Stats.Pairs.AlmostMarginalBounded lem₁ using (logs-upper)

private
  module R = CommutativeRing signedRing

------------------------------------------------------------------------
-- the nuisance and the parameter

finψ : FinT {BoolQ} ψ-test
finψ (inj₁ _) = Is-1 , Is-0
finψ (inj₂ _) = Is-+ Is-1 Is-1 , Is-0

private
  -- θ as a constant function of ψ
  θT : Fin 2 → SgT BoolQ
  θT zero    = fromW (constW {BoolQ} 1#)
  θT (suc _) = fromW (constW {BoolQ} (1# ⊕ 1# ⊕ 1#))

  finθ : ∀ i → FinT (θT i)
  finθ zero    _ = Is-1 , Is-0
  finθ (suc _) _ = Is-+ (Is-+ Is-1 Is-1) Is-1 , Is-0

  θψ : Fin 2 → SgT BoolQ
  θψ i = θT i *T ψ-test

  finθψ : ∀ i → FinT (θψ i)
  finθψ i = FinT-*T {f = θT i} {ψ-test} (finθ i) finψ

η : Fin 2 → Fin 1 → SgT BoolQ
η i _ = θψ i +T θψ i

A-stat : Fin 2 → SgT BoolQ
A-stat i = θψ i *T θψ i

finη : ∀ i → FinTs (η i)
finη i _ = FinT-+T {f = θψ i} {θψ i} (finθψ i) (finθψ i)

finA : ∀ i → FinT (A-stat i)
finA i = FinT-*T {f = θψ i} {θψ i} (finθψ i) (finθψ i)

ρ : Fin 2 → C.Pre (XW BoolQ)
ρ _ = pairPrior {BoolQ} trueQ falseQ

α : Fin 2 → Sg
α _ = 0S

ηv : Fin 2 → Pt BoolQ → Sg
ηv i ψ = atSg (η i zero) (finη i zero) ψ

one two three : Sg
one = 1S
two = one +S one
three = two +S one

private
  p c : _
  p = λ (ψ : Pt BoolQ) → atSg ψ-test finψ ψ
  c = λ i → atSg (θT i) (finθ i) trueQ

  p-bounds : ∀ ψ → (one ≤F p ψ) × (p ψ ≤F two)
  p-bounds (inj₁ x) = ≤F-respʳ (R.sym is) ≤F-refl , ≤F-respˡ (R.sym is) one≤two
    where
    is : p (inj₁ x) ≃ one
    is = mk≃ 0# Is-0 refl

    one≤two : one ≤F two
    one≤two = ≤F-respˡ (R.+-identityʳ one) (+-mono-≤ˡ one (<⇒≤ 0<1))
  p-bounds (inj₂ x) = ≤F-respʳ (R.sym is) (≤F-respˡ (R.+-identityʳ one) (+-mono-≤ˡ one (<⇒≤ 0<1))) ,
    ≤F-respˡ (R.sym is) ≤F-refl
    where
    is : p (inj₂ x) ≃ two
    is = mk≃ 0# Is-0 (+-cong (+-cong refl (+-identityʳ 0#)) refl)

  c₀ : c zero ≃ one
  c₀ = mk≃ 0# Is-0 refl

  c₁ : c (suc zero) ≃ three
  c₁ = mk≃ 0# Is-0 (+-cong (+-cong refl (trans (+-cong (+-identityʳ 0#) refl) (+-identityʳ 0#))) refl)

  ηv-is : ∀ i ψ → ηv i ψ ≃ ((c i *S p ψ) +S (c i *S p ψ))
  ηv-is zero       ψ = mk≃ 0# Is-0 refl
  ηv-is (suc zero) ψ = mk≃ 0# Is-0 refl

  0≤two : 0S ≤F two
  0≤two = 0≤+0≤ (<⇒≤ 0<1) (<⇒≤ 0<1)

  0≤three : 0S ≤F three
  0≤three = 0≤+0≤ 0≤two (<⇒≤ 0<1)

  0≤p : ∀ ψ → 0S ≤F p ψ
  0≤p ψ = ≤F-trans (<⇒≤ 0<1) (proj₁ (p-bounds ψ))

  -- k p between k and 2 k
  times-p : ∀ k ψ → 0S ≤F k → (k *S one ≤F k *S p ψ) × (k *S p ψ ≤F k *S two)
  times-p k ψ 0≤k =
    ≤F-respˡ (R.*-comm one k) (≤F-respʳ (R.*-comm (p ψ) k) (*-mono-≤-nonneg 0≤k (proj₁ (p-bounds ψ)))) ,
    ≤F-respˡ (R.*-comm (p ψ) k) (≤F-respʳ (R.*-comm two k) (*-mono-≤-nonneg 0≤k (proj₂ (p-bounds ψ))))

abstract
  0≤η : ∀ i ψ → 0S ≤F ηv i ψ
  0≤η zero    ψ = 0≤+0≤ h h
    where
    h : 0S ≤F c zero *S p ψ
    h = 0≤*0≤ (≤F-respʳ (R.sym c₀) (<⇒≤ 0<1)) (0≤p ψ)
  0≤η (suc zero) ψ = 0≤+0≤ h h
    where
    h : 0S ≤F c (suc zero) *S p ψ
    h = 0≤*0≤ (≤F-respʳ (R.sym c₁) 0≤three) (0≤p ψ)

six four : Sg
six = three +S three
four = two +S two

abstract
  six≤η : ∀ ψ → six ≤F ηv (suc zero) ψ
  six≤η ψ = ≤F-respʳ (R.sym (R.trans (ηv-is (suc zero) ψ) (R.+-cong (R.*-cong c₁ R.refl) (R.*-cong c₁ R.refl))))
    (+-mono-≤-≤ h h)
    where
    h : three ≤F three *S p ψ
    h = ≤F-respˡ (R.*-identityʳ three) (proj₁ (times-p three ψ 0≤three))

  η≤four : ∀ ψ → ηv zero ψ ≤F four
  η≤four ψ = ≤F-respˡ (R.sym (R.trans (ηv-is zero ψ) (R.+-cong (R.*-cong c₀ R.refl) (R.*-cong c₀ R.refl))))
    (+-mono-≤-≤ h h)
    where
    h : one *S p ψ ≤F two
    h = ≤F-respʳ (R.*-identityˡ two) (proj₂ (times-p one ψ (<⇒≤ 0<1)))

------------------------------------------------------------------------
-- the exponent and the log marginal likelihood at a sum z of statistics

offs : ℕ → Fin 2 → Pt BoolQ → Sg
offs N i ψ = scaleA N 1S *S atSg (A-stat i) (finA i) ψ

abstract
  E : ℕ → Vec 1 → Fin 2 → Pt BoolQ → Sg
  E N z i ψ = (z · (λ a → atSg (η i a) (finη i a) ψ)) +S -S offs N i ψ

  E-is : ∀ N z i ψ → E N z i ψ ≃ (((z zero *S ηv i ψ) +S 0S) +S -S offs N i ψ)
  E-is N z i ψ = R.refl

  -- E is the exponent of the likelihood
  E-dot : ∀ N z i ψ → ((z · (λ a → atSg (η i a) (finη i a) ψ)) +S -S (scaleA N 1S *S atSg (A-stat i) (finA i) ψ))
    ≃ E N z i ψ
  E-dot N z i ψ = R.refl

private
  weight : ℕ → Vec 1 → Fin 2 → Cut
  weight N z i = expW (E N z i trueQ) ⊕ expW (E N z i falseQ)

  positive : ∀ N z i → PosQ (weight N z i)
  positive N z i = let r , 0<r , m = expW-pos (E N z i trueQ) in r , 0<r , ap (≤-+ʳ {expW (E N z i trueQ)} {expW (E N z i falseQ)}) r m

  bounded : ∀ N z i → BndQ (weight N z i)
  bounded N z i = bnd-rat (weight N z i) (Is-+ (expW-fin (E N z i trueQ)) (expW-fin (E N z i falseQ)))

abstract
  -- the log marginal likelihood at the sum z
  ℓᶻ : ℕ → Vec 1 → Fin 2 → Sg
  ℓᶻ N z i = logS (weight N z i) (positive N z i) (bounded N z i)

  ℓᶻ-at : ∀ N z i → expW (ℓᶻ N z i) ≈ (expW (E N z i trueQ) ⊕ expW (E N z i falseQ))
  ℓᶻ-at N z i = expW-logS (weight N z i) (positive N z i) (bounded N z i)

  -- exponents within a give logarithms within a
  ℓᶻ-close : ∀ N N′ z z′ i a → (∀ ψ → E N z i ψ ≤F (a +S E N′ z′ i ψ)) → (ℓᶻ N z i +S -S ℓᶻ N′ z′ i) ≤F a
  ℓᶻ-close N N′ z z′ i a le = logs-upper (weight N z i) (weight N′ z′ i) (ℓᶻ N z i) (ℓᶻ N′ z′ i) a
    (ℓᶻ-at N z i) (ℓᶻ-at N′ z′ i)
    (≤-trans (+-mono (term trueQ) (term falseQ)) (≤-reflexive (sym (distribˡ (expW a) (expW (E N′ z′ i trueQ)) (expW (E N′ z′ i falseQ))))))
    where
    term : ∀ ψ → expW (E N z i ψ) ≤ᶜ (expW a ·ᶜ expW (E N′ z′ i ψ))
    term ψ = ≤-trans (expW-mono (≤S-stable (le ψ))) (≤-reflexive (expW-+ a (E N′ z′ i ψ)))
