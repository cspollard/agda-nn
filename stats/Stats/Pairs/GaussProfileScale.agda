{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The profile likelihood of Stats.Pairs.GaussProfile as a function of one
-- number S = Σ(xᵢ − θ)²: the supremum over ψ of
--
--   e^{−S e^{−2b(ψ)} − N b(ψ)}
--
-- where b takes every value.  The module Scale has
--
--   sup-pos     it is positive
--   sup-fin     it is finite if S > 0
--   sup-scale   if S₀ = e^{2d} S₁, the supremum at S₀ is e^{−N d} times that
--               at S₁
--   sup-cross   if N > 0 and four such S are positive, equal ratios of the
--               suprema give S₀ S₁′ = S₁ S₀′
--
-- Route.  sup-scale: replacing b by b − d turns the value at S₁ into e^{N d}
-- times that at S₀; only the property of the supremum is used.  sup-fin: with
-- s = −b, the exponent N s − S e^{2s} is at most N c, where c = N / S, as
-- e^x ≥ 1 + x.  sup-cross: take logarithms of S, apply sup-scale twice,
-- cancel the positive finite suprema at S₁, and e^{−N d} determines d.
--
-- Here are the facts about e^s; the argument about suprema is in
-- Stats.Pairs.GaussProfileSup, for an abstract exponential (on qbs's own, the
-- check runs out of memory).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussProfileScale (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import QBS.Core
open import QBS.Analysis.ExpLower using (expC; 1+≤expC)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A
  using (_≈_; 1#; refl; sym; trans; ≤-trans; ≤-reflexive; ≤-antisym; *-cong; *-comm; *-identityˡ)
open Bounded A using (Sg; finite; ι; ι-+; ι-*; _≃_; _+S_; _*S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open SubSemiring finite using (Is-1; Is-+; Is-*)
open NegExp lem using (negExp-zero)
open LebesgueShiftAlg lem using (bnd-rat)
open ExpFamilyKL lem₁ using (expW-logS)
open ExpSieve lem₁ using (expW-mono)
open ExpWeight lem₁ using (expW; expW-cong; expW-+; expW-0; expW-pos; expW-fin)
open SignedField lem₁ using (ι-cong; ι-pos; nonneg-rep; pos-rep)
open SignedLog lem₁ using (logS)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-resp; ≤S-refl; ≤S-total)
open SignedTest lem₁ using (SgT; FinT)
open PosteriorContrast lem₁ using (expW-inj)
open Hom

open import Stats.Pairs.GaussIntegral lem₁ using (ι≤; ≤ι)
open import Stats.Pairs.GaussProfileArithmetic lem₁
open import Stats.Pairs.GaussProfileStatements lem₁ using (AllScales)
open import Stats.Pairs.GaussProfileSup lem₁ using (module Sups)
open import Stats.Pairs.GaussWeight lem₁ using (e)

private
  module R = CommutativeRing signedRing

----------------------------------------------------------------------
-- e^s as a signed value

e-cong : ∀ {s t} → s ≃ t → e s ≃ e t
e-cong {s} {t} h = ι-cong (expW-fin s) (expW-fin t) (expW-cong {s} {t} h)

e-+ : ∀ s t → e (s +S t) ≃ (e s *S e t)
e-+ s t = ≃-trans (ι-cong (expW-fin (s +S t)) (Is-* (expW-fin s) (expW-fin t)) (expW-+ s t))
  (ι-* (expW-fin s) (expW-fin t))

e-pos : ∀ s → 0S <S e s
e-pos s = ι-pos (expW-fin s) (expW-pos s)

-- a positive value is nonnegative
<⇒≤S : ∀ {x y} → x <S y → x ≤S y
<⇒≤S {x} {y} h = go (≤S-total x y)
  where
  go : x ≤S y ⊎ y ≤S x → x ≤S y
  go (inj₁ le) = le
  go (inj₂ ge) = ⊥-elim (h ge)

e-nonneg : ∀ s → 0S ≤S e s
e-nonneg s = <⇒≤S {0S} {e s} (e-pos s)

-- e^x ≥ 1 + x
e-above : ∀ {x} → 0S ≤S x → (1S +S x) ≤S e x
e-above {x} 0≤x = ≤S-resp (≃-sym (≃-trans (R.+-cong (R.refl {1S}) x≃) (≃-sym (ι-+ Is-1 bd))))
  (≃-sym (e-cong x≃))
  (ι≤ (Is-+ Is-1 bd) (expW-fin (ι bd)) below)
  where
  rep = nonneg-rep 0≤x
  d = proj₁ rep
  bd = proj₁ (proj₂ rep)
  x≃ = proj₂ (proj₂ rep)

  at-d : expW (ι bd) ≈ expC lem d
  at-d = trans (*-cong (refl {expC lem d}) negExp-zero) (trans (*-comm _ 1#) (*-identityˡ _))

  below = ≤-trans (1+≤expC lem d) (≤-reflexive (sym at-d))

e-inj : ∀ {s t} → e s ≃ e t → s ≃ t
e-inj {s} {t} h = expW-inj (≤-antisym
  (≤ι {ba = expW-fin s} {bb = expW-fin t} (≤S-resp ≃-refl h ≤S-refl))
  (≤ι {ba = expW-fin t} {bb = expW-fin s} (≤S-resp ≃-refl (≃-sym h) ≤S-refl)))

-- the logarithm of a positive signed value
logarithm : ∀ {x} → 0S <S x → Σ[ l ∈ Sg ] e l ≃ x
logarithm {x} 0<x = l , ≃-trans (ι-cong (expW-fin l) bκ (expW-logS κ pκ qκ)) (≃-sym x≃)
  where
  rep = pos-rep 0<x
  κ = proj₁ rep
  pκ = proj₁ (proj₂ rep)
  bκ = proj₁ (proj₂ (proj₂ rep))
  x≃ = proj₂ (proj₂ (proj₂ rep))
  qκ = bnd-rat κ bκ
  l = logS κ pκ qκ

----------------------------------------------------------------------
-- The suprema over ψ

module Scale {Ψ : QBS S} (base : SgT Ψ) (finbase : FinT base) (scales : AllScales {Ψ} base finbase) (N : ℕ) =
  Sups expW (λ {s} {t} h → expW-cong {s} {t} h) expW-+ expW-0 expW-pos expW-fin
    (λ {s} {t} h → expW-mono {s} {t} h) (λ {s} {t} h → e-inj {s} {t} h) (λ {x} h → e-above {x} h)
    (λ {x} h → logarithm {x} h) {Ψ} base finbase scales N
