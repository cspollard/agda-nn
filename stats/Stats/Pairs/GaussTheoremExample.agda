{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses on ρ of Stats.Pairs.GaussTheorem can be met with the
-- precision unbounded:
--
--   gauss-unbounded-example   has the type GaussUnbounded of
--                             Stats.Pairs.GaussTheoremStatements
--
-- The nuisance, τ, b and the law ρ are in Stats.Pairs.GaussTheoremLaw:
-- τ = 1 + ψ with ψ exponential, and e^{−2b} = τ.  Here are the moments.
--
-- Route, with c = 1/4: log τ ≤ τ e^{−2M} + 2M − 1, from 1 + s ≤ e^{s} at
-- s = log τ − 2M (Stats.Pairs.GaussTheoremBound), so c τ − M b ≤ ψ/2 +
-- const, and ∫ e^{−ψ/2} dψ = 2.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussTheoremExample (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as ℕₚ
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (Func; _⟨$⟩_; module Equivalence)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.Construct.On as On

open import QBS.Core
import QBS.Probes as Probes
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Analysis.ExpLower using (expC; expC-zero)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Meas using (module Meas)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.SignedIntegral using (module SignedIntegral)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpWeightLower using (module ExpWeightLower)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.FairCoin using (module FairCoin)
open import QBS.Continuous.HalfLine using (module HalfLine)
open import QBS.Continuous.HalfLineNegExp using (module HalfLineNegExp)
open import QBS.Continuous.HalfLineNorm using (module HalfLineNorm)
open import QBS.Continuous.HalfLineRate using (module HalfLineRate)
open import QBS.Continuous.HalfLineScale using (module HalfLineScale)
open import QBS.Continuous.ExpDist using (module ExpDist)
open import QBS.Continuous.LebesgueDyadicAlg using (module LebesgueDyadicAlg)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.MonoTest using (module MonoTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)
open import QBS.Analysis.CoinIntegral using (module Daniell)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open Lebesgue lem using (J; J-mono)
open SignedIntegral lem using (J-const)
open OmegaSemiring A
  using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; ≤-trans; ≤-reflexive; ≤-refl; 0-least; ≤-antisym; +-mono; +-cong; +-identityʳ; +-comm; *-cong; *-mono; *-identityˡ; *-identityʳ; *-comm; *-assoc; zeroˡ)
open Bounded A using (Sg; Bnd; finite; nat; ι; ι-+; ι-*; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*; Is-resp)
open Exp A using (natE)
open Series A using (∑ᶠ; ∑ᶠ-cong; ≤-∑ᶠ)
open ExpFamAlg signedRing using (scaleA)
open Arch (lowerRealsArch lem) using (half) renaming (half+half to hh)
open LebesgueDyadicAlg lem using (natE≈nat)
open LebesgueShiftAlg lem using (bnd-rat)
open Weights lem using (WQ; constW)
open Meas lem using (Meas-const)
open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-cong; ψ; mψ)
open SFiniteNorm lem using (massP)
open SFiniteReweight lem using (mulH; reweightPre; ∫ᴹ-reweight)
open SFiniteSum lem using (sumPre; ∫ᴹ-sum)
open Product lem using (cmul)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-cong; expW-+; expW-0; expW-fin; expW-pos; negExp-pos)
open ExpWeightLower lem₁ using (1+≤expW; expW-inverse)
open ExpFamilyKL lem₁ using (expW-logS)
open ExpSieve lem₁ using (expW-mono)
open Entropy lem₁ using (logT)
open FairCoin lem₁ using (fairCoin)
open HalfLine lem₁ using (lebPre; shiftPt; shiftF; Meas-shift)
open HalfLineNegExp lem₁ using (negExpH; unit-bd; shift-bd)
open HalfLineNorm lem₁ using (∫ᴹ-leb-negExp-norm)
open HalfLineRate lem₁ using (scaleH)
open HalfLineScale lem₁ using (∫-half)
open ExpDist lem₁ using (idW)
open MonoTest lem₁ using (monoH; antiH)
open SignedLog lem₁ using (PosQ; PosQ-one; logS; logP-fin; logN-fin)
open SignedField lem₁ using (ι-cong)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-resp; ≤S-stable)
open SignedTest lem₁ using (SgT; FinT; _+T_; -T_; fromW; at⁺; at⁻; scaleT; FinT-scaleT)
open NuisanceStatements lem₁ using (pow)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Daniell lem₁ using (L-one)
open C using (Pre; mk)
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; <⇒≤ to <⇒≤F; 0<1 to 0<1F; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; ≤-trans to ≤F-trans; *-pos to *F-pos; <-respʳ-≈ to <F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; +-mono-≤; x<y⇔0<y-x)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; fromℕ-+)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_; con)

open import Stats.Pairs.GaussIntegral lem₁ using (pos≤0; ∫-mono; ι≤)
open import Stats.Pairs.GaussNuisanceStatements lem₁
open import Stats.Pairs.GaussTheoremMoments lem₁ using (integrand-at)
open import Stats.Pairs.GaussTheoremStatements lem₁
open import Data.Integer.Base using (+_)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)

open import Stats.Pairs.GaussTheoremBound lem₁ using (mm; K; exponent-≤)
open import Stats.Pairs.GaussTheoremLaw lem₁

private
  ----------------------------------------------------------------------
  -- the exponential moments

  e-neg : ∀ (a : Cut) (b : Bnd a) → expW (-S (ι b)) ≈ NegExp.negExp lem a
  e-neg a b = trans (*-cong (expC-zero lem) refl) (*-identityˡ _)

  abstract
    bound-var : ∀ {M} (t lv b p : Sg) → b ≃ ((-S h) *S lv) → ι (expW-fin lv) ≃ t → t ≃ (1S +S p) → 0S ≤F t →
      ((c *S t) +S (-S (mm M *S b))) ≤F (K h M +S (h *S p))
    bound-var {M} t lv b p eb el et 0≤t =
      ≤F-respˡ (R.+-cong (R.refl {c *S t}) (R.-‿cong (R.*-cong (R.refl {mm M}) (R.sym eb))))
        (exponent-≤ h t lv p M (fromS 0≤h) h+h 0≤t el et)

    moments : ∀ M → ExpMoment {Ψ} rate base ρ M
    moments M = c , 0<c , (proj₁ finite-bound , ≤-trans integral≤ (proj₂ finite-bound))
      where
      module _ (x : QBS.∣_∣ Ψ) where

        ψs : Sg
        ψs = ι (value-bnd x)

        τ≃ : τ x ≃ (1S +S ψs)
        τ≃ = ≃-trans (ι-cong (proj₁ (finrate x)) (Is-+ Is-1 (value-bnd x)) refl) (ι-+ Is-1 (value-bnd x))

        exponent : Sg
        exponent = (c *S τ x) +S (-S (mm M *S B x))

        at-t : ι (proj₁ (finrate x)) ≃ τ x
        at-t = ≃-refl

        at-l : ι (expW-fin (l x)) ≃ τ x
        at-l = ≃-trans (ι-cong (expW-fin (l x)) (proj₁ (finrate x)) (exp-l x)) at-t

        bound : exponent ≤F (K h M +S (h *S ψs))
        bound = bound-var (τ x) (l x) (B x) ψs (B-at x) at-l τ≃ (fromS (nonneg x))

        small : expW (h *S ψs) * expW (-S ψs) ≈ NegExp.negExp lem (half * value x)
        small = trans (sym (expW-+ (h *S ψs) (-S ψs)))
          (trans (expW-cong {(h *S ψs) +S (-S ψs)} { -S (ι (Is-* half-bnd (value-bnd x)))} difference)
            (e-neg (half * value x) (Is-* half-bnd (value-bnd x))))
          where
          difference : ((h *S ψs) +S (-S ψs)) ≃ (-S (ι (Is-* half-bnd (value-bnd x))))
          difference = ≃-trans (R.+-cong (R.refl {h *S ψs}) (R.-‿cong (≃-trans (≃-sym (R.*-identityˡ ψs))
              (R.*-cong (R.sym h+h) (R.refl {ψs})))))
            (≃-trans (solve 2 (λ a p → a :* p :+ (:- ((a :+ a) :* p)) := :- (a :* p)) R.refl h ψs)
              (R.-‿cong (≃-sym (ι-* half-bnd (value-bnd x)))))

        pointwise : (map negΨ ⟨$⟩ x) * (map (expIntegrand {Ψ} rate base c M) ⟨$⟩ x)
          ≤ expW (K h M) * NegExp.negExp lem (half * value x)
        pointwise = ≤-trans (*-mono′ (≤-reflexive (sym (e-neg (value x) (value-bnd x))))
            (≤-trans (≤-reflexive (integrand-at rate base finrate finbase c M x))
              (≤-trans (expW-mono {exponent} {K h M +S (h *S ψs)} (≤S-stable bound))
                (≤-reflexive (expW-+ (K h M) (h *S ψs))))))
          (≤-reflexive (trans (*-comm _ _) (trans (*-assoc _ _ _) (*-cong refl small))))

      g : Hom S WQ WQ
      g = _∘H_ S negExpH (scaleH half idW)

      majorant : Hom S Ψ WQ
      majorant = mulH {Ψ} (constW {Ψ} (expW (K h M))) (_∘H_ S g incl)

      finite-bound : Bnd (expW (K h M) * ((1# + 1#) * 1#))
      finite-bound = Is-* (expW-fin (K h M)) (Is-* (Is-+ Is-1 Is-1) Is-1)

      integral≤ : ∫ᴹ {Ψ} ρ (expIntegrand {Ψ} rate base c M) ≤ expW (K h M) * ((1# + 1#) * 1#)
      integral≤ = ≤-trans (≤-reflexive (∫ᴹ-reweight {Ψ} negΨ ρ₀ (expIntegrand {Ψ} rate base c M)))
        (≤-trans (∫-mono ρ₀ {mulH {Ψ} negΨ (expIntegrand {Ψ} rate base c M)} {majorant} pointwise)
          (≤-reflexive (trans (cmul {Ψ} ρ₀ (expW (K h M)) (_∘H_ S g incl))
            (*-cong refl (trans (lebesgue g) (trans (∫-half negExpH) (*-cong refl ∫ᴹ-leb-negExp-norm)))))))

gauss-unbounded-example : GaussUnbounded
gauss-unbounded-example =
  Ψ , rate , finrate , base , finbase , ρ , mass , nonneg , spread , moments , tie , unbounded
