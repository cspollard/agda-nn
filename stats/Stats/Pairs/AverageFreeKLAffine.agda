{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- B11b: E KL ≤ 2 N (1 + I R) κ for free heads.
--
--   free-kl   for every N; at each θ the data of B11b under p_θ, and
--             r θ the residual f − w*·T − c* of its affine function
--
-- affine-bound at each θ (Stats.Pairs.AverageFree), then uniform-sqr and
-- renormalised-bound (Stats.Pairs.AverageFreeKL).  I, R and κ are the
-- same for every θ.
--
-- Regular, one of the hypotheses of affine-bound, packs the identity
-- ∇G = V for the law of T x and the Poincaré inequality.  No law is
-- proved to satisfy it here.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageFreeKLAffine (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit.Base using (tt)
open import Function.Bundles using (_⟨$⟩_)
import Data.Rational.Unnormalised.Base as ℚ
import Data.Rational.Unnormalised.Properties as ℚP

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module Cut; _⊑_; module _⊑_; mk⊑; infC)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (0ℚᵘ; 0<1; <-irrefl) renaming (≃-refl to ≃ℚ-refl)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.IntegrableFinite using (module IntegrableFinite)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  +-assoc; *-assoc; *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ; ≤-refl; ≤-trans;
  ≤-reflexive; ≤-antisym; +-mono; *-mono; ≤-+ʳ; 0-least; commutativeSemiring; distribˡ)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; nat; mk≃; ≃-sym; ≃-trans; signedRing)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+)
open SgLinAlg signedRing using () renaming (Σ-+ to ΣS-+)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-prod′; cmul)
open SFiniteNorm (lemOf lem₁) using (inv-pos; inv-fin; inv-unique)
open MonusAlg lem₁ using (rat-bnd)
open FinProd lem₁ using (prodⁿ)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; _∘T_)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong; expW-pos; expW-bnd; log-expW)
open SignedLog lem₁ using (PosQ; logP; logN; logS; log-mul; logP-cong; logN-cong; PosQ-mul; BndQ-mul)
open Entropy lem₁ using (densPre; logT; logPH; logNH; ∫-dens)
open KLDiv lem₁ using (KLInt; KL; KLInt-fin; KL-nonneg; xlogN-le)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈)
open SignedInf lem₁ using (ι∞; _≃∞_; _≤∞_; mk≃∞; mk≤∞; fromPos)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-refl; ≤S-trans; ≃⇒≤S; +S-mono-≤; mk≤S)
open IntegrableFinite lem₁ using (finχ; finχ-in; finχ-out; fin⇒bnd; zero-of; ∫-fin-cut)
open Cut using (mem; down)
open Hom using (map)
open import Algebra.Structures using (module IsCommutativeRing)
open IsCommutativeRing (Bounded.isCommutativeRing A) using () renaming (+-identityʳ to +S-identityʳ; -‿inverseˡ to +S-inverseˡ)
open QBS using () renaming (∣_∣ to Pt)

open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)
open SignedLimitsAlg lem₁ using (cancel-le)
open SignedOrderTotal lem₁ using (≤S-stable)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (1+≤exp)

open import Stats.Pairs.AverageStatements lem₁
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
open import Stats.Pairs.AverageLemmas lem₁ using (le-square)
open import Stats.Pairs.AverageExp lem₁ as E using ()
open import Stats.Pairs.AverageKL lem₁ using (module Step)

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; ft; val; val-*; sqᵗ; module Expect; refl-S; sym-S; trans-S; *S-cong)
open import Stats.Pairs.AverageFreeStatements lem₁
open import Stats.Pairs.AverageFree lem₁ using (module Bound)
open import Stats.Pairs.AverageFreeKL lem₁
open SignedOrderTotal lem₁ using (_<S_)

private
  mono-N : ∀ N x y → x ≤S y → scaleA N x ≤S scaleA N y
  mono-N zero    x y le = ≤S-refl {0S}
  mono-N (suc N) x y le = +S-mono-≤ {x} {y} {scaleA N x} {scaleA N y} le (mono-N N x y le)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
         (r : SgT (_×Q_ S Θ D)) (fin : FinT r) (z : SgT Θ) (finz : FinT z)
         (norm : Normalised π ν p (r′ π ν p r fin z finz) (fin′ π ν p r fin z finz)) where

  open Normalised norm

  -- the mass of p_θ
  Pθ-mass : ∀ (θ : Pt Θ) → ∫ᴹ {D} (Pθ π ν p r fin θ) (constW {D} 1#) ≈ 1#
  Pθ-mass θ = trans (∫-dens {D} ν (fixH {Θ} {D} θ p) (constW {D} 1#))
    (trans (∫ᴹ-cong {D} ν {mulH {D} (fixH {Θ} {D} θ p) (constW {D} 1#)} {fixH {Θ} {D} θ p} (λ _ → *-identityʳ _))
      (p-mass θ))

  -- r (θ , ·)
  rθ : Pt Θ → FT D
  rθ θ = ft (atθ π ν p r fin θ r) (λ x → fin (θ , x))

  module _ {k : ℕ} (d : ∀ θ → Setting.Data (Pθ π ν p r fin θ) (Pθ-mass θ) k) (I R κ : Sg) where

    private
      module Sθ (θ : Pt Θ) = Setting (Pθ π ν p r fin θ) (Pθ-mass θ)
      module Oθ (θ : Pt Θ) = Setting.Of (Pθ π ν p r fin θ) (Pθ-mass θ) (d θ)
      module Eθ (θ : Pt Θ) = Expect {D} (Pθ π ν p r fin θ) (Pθ-mass θ)

    free-kl : 0S <S I → 0S ≤S R → LowerBounded π ν p r fin → Int {Θ} π z →
      (∀ θ → Oθ.Mean0 θ) → (∀ θ → Oθ.Info θ I) → (∀ θ → Oθ.Error θ κ) → (∀ θ → Oθ.Regular θ R) →
      (∀ θ x → atSg r fin (θ , x) ≃ val (Oθ.res θ (Oθ.w* θ) (Oθ.c* θ)) x) →
      (∀ θ → Eθ.SqInt θ (rθ θ)) →
      Int {_×Q_ S Θ D} (J1 π ν p r fin) (sqr π ν p r fin) → ∀ N →
      Σ[ s ∈ StepThree π ν p (r′ π ν p r fin z finz) (fin′ π ν p r fin z finz) N ]
        meanKL π ν p (r′ π ν p r fin z finz) (fin′ π ν p r fin z finz) N s
          ≤S scaleA N ((1S +S 1S) *S ((1S +S I *S R) *S κ))
    free-kl I>0 R≥0 low zint mean0 info error regular residual sq-r j N = s ,
        ≤S-trans {meanKL π ν p (r′ π ν p r fin z finz) (fin′ π ν p r fin z finz) N s}
          {scaleA N Er²} {scaleA N B} (proj₂ (renormalised-bound π ν p r fin z finz norm low zint j N))
          (mono-N N Er² B (uniform-sqr π ν p r fin π-mass B each j))
      where
      B Er² : Sg
      B = (1S +S 1S) *S ((1S +S I *S R) *S κ)
      Er² = Ex {_×Q_ S Θ D} (J1 π ν p r fin) (sqr π ν p r fin) j

      s : StepThree π ν p (r′ π ν p r fin z finz) (fin′ π ν p r fin z finz) N
      s = proj₁ (renormalised-bound π ν p r fin z finz norm low zint j N)

      each : ∀ θ → Σ[ jθ ∈ Int {D} (Pθ π ν p r fin θ) (atθ π ν p r fin θ (sqr π ν p r fin)) ]
               Ex {D} (Pθ π ν p r fin θ) (atθ π ν p r fin θ (sqr π ν p r fin)) jθ ≤S B
      each θ = jθ , ≤S-trans {Ex {D} P (atθ π ν p r fin θ (sqr π ν p r fin)) jθ}
          {Eθ.E θ (sqᵗ res*) (proj₁ affine)} {B}
          (≃⇒≤S {Ex {D} P (atθ π ν p r fin θ (sqr π ν p r fin)) jθ} {Eθ.E θ (sqᵗ res*) (proj₁ affine)}
            (Eθ.E-cong θ (sqᵗ (rθ θ)) (sqᵗ res*) jθ (proj₁ affine) pointwise))
          (proj₂ affine)
        where
        P : C.Pre (XW D)
        P = Pθ π ν p r fin θ
        res* : FT D
        res* = Oθ.res θ (Oθ.w* θ) (Oθ.c* θ)

        affine : Σ[ i ∈ Eθ.Intᵗ θ (sqᵗ res*) ] (Eθ.E θ (sqᵗ res*) i ≤S B)
        affine = Bound.affine-bound P (Pθ-mass θ) (d θ) I R κ I>0 R≥0 (mean0 θ) (info θ) (error θ) (regular θ)

        jθ : Eθ.Intᵗ θ (sqᵗ (rθ θ))
        jθ = Eθ.sq-neg-int θ (rθ θ) (sq-r θ)

        pointwise : ∀ x → val (sqᵗ (rθ θ)) x ≃ val (sqᵗ res*) x
        pointwise x = trans-S (val-* (rθ θ) (rθ θ) x)
          (trans-S (*S-cong (residual θ x) (residual θ x)) (sym-S (val-* res* res* x)))
