{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- B11b, the last step: B11a without a normalised surrogate.
--
-- The surrogate is p e^{−r−z}, with z θ the log of the normaliser
-- E_θ e^{−r}; r itself only has to be at least −1.
--
--   renormalised-bound   E KL ≤ N E r², at every size N
--   uniform-sqr          E_θ r² ≤ B for every θ gives E r² ≤ B
--
-- Route.  At each θ, E e^{−r} = e^{z}, 1 + z ≤ e^{z} and
-- e^{−r} + r ≤ 1 + r² give z + E r ≤ E r².  Then step three of B11a.
-- That z has an integral against π is a hypothesis.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageFreeKL (lem₁ : LEM₁) where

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
open Bounded A using (Bnd; Sg; _≃_; _+S_; -S_; 0S; 1S; finite; nat; mk≃; ≃-sym; ≃-trans; signedRing)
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

private
  -- KL (marginals) ≥ 0
  drop : ∀ a b c → 0S ≤S b → (a +S b) ≃ c → a ≤S c
  drop a b c b≥0 e = ≤S-trans {a} {a +S 0S} {c} (≃⇒≤S {a} {a +S 0S} (≃-sym {a +S 0S} {a} (+S-identityʳ a)))
    (≤S-trans {a +S 0S} {a +S b} {c} (+S-mono-≤ {a} {a} {0S} {b} (≤S-refl {a}) b≥0) (≃⇒≤S {a +S b} {c} e))

  scale-mono : ∀ N x y → x ≤S y → scaleA N x ≤S scaleA N y
  scale-mono zero    x y le = ≤S-refl {0S}
  scale-mono (suc N) x y le = +S-mono-≤ {x} {y} {scaleA N x} {scaleA N y} le (scale-mono N x y le)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
         (r : SgT (_×Q_ S Θ D)) (fin : FinT r) (z : SgT Θ) (finz : FinT z) where

  -- r + z
  r′ : SgT (_×Q_ S Θ D)
  r′ = r +T (z ∘T fstQ S)

  fin′ : FinT r′
  fin′ x = Is-+ (proj₁ (fin x)) (proj₁ (finz (proj₁ x))) , Is-+ (proj₂ (fin x)) (proj₂ (finz (proj₁ x)))

  private
    X : QBS S
    X = _×Q_ S Θ D

    one : Hom S X WQ
    one = constW {X} 1#

    J₁ : C.Pre (XW X)
    J₁ = J1 π ν p r fin

    rP rN SP SN : Hom S X WQ
    rP = posT r
    rN = negT r
    SP = posT (sqr π ν p r fin)
    SN = negT (sqr π ν p r fin)

    zP zN : Hom S Θ WQ
    zP = posT z
    zN = negT z

    E⁻ : Hom S X WQ
    E⁻ = expWT (-T r)

    -- θ ↦ ∫ p f dν
    mean : Hom S X WQ → Hom S Θ WQ
    mean f = intR {Θ} {D} ν (mulH {X} p f)

    at : Pt Θ → Hom S X WQ → Hom S D WQ
    at θ f = fixH {Θ} {D} θ f

    ∫θ : Pt Θ → Hom S X WQ → _
    ∫θ θ f = ∫ᴹ {D} ν (mulH {D} (at θ p) (at θ f))

    mean-pt : ∀ f (θ : Pt Θ) → map (mean f) ⟨$⟩ θ ≈ ∫θ θ f
    mean-pt f θ = trans (intR-pt {Θ} {D} ν (mulH {X} p f) θ)
      (∫ᴹ-cong {D} ν {fixH {Θ} {D} θ (mulH {X} p f)} {mulH {D} (at θ p) (at θ f)} (λ _ → refl))

    J1-int : ∀ f → ∫ᴹ {X} J₁ f ≈ ∫ᴹ {Θ} π (mean f)
    J1-int f = trans (∫-dens {X} (prodPre {Θ} {D} π ν) p f) (∫-prod′ {Θ} {D} π ν (mulH {X} p f))

    ∫θ-add : ∀ (θ : Pt Θ) f g → ∫θ θ (addX {X} f g) ≈ ∫θ θ f + ∫θ θ g
    ∫θ-add θ f g = trans (∫ᴹ-cong {D} ν {mulH {D} (at θ p) (at θ (addX {X} f g))}
        {addX {D} (mulH {D} (at θ p) (at θ f)) (mulH {D} (at θ p) (at θ g))} (λ _ → distribˡ _ _ _))
      (∫ᴹ-addX {D} ν (mulH {D} (at θ p) (at θ f)) (mulH {D} (at θ p) (at θ g)))

  module _ (norm : Normalised π ν p r′ fin′) (low : LowerBounded π ν p r fin)
           (zint : Int {Θ} π z) (j : Int {X} J₁ (sqr π ν p r fin)) where

    open Normalised norm

    private
      θ-one : ∀ (θ : Pt Θ) → ∫θ θ one ≈ 1#
      θ-one θ = trans (∫ᴹ-cong {D} ν {mulH {D} (at θ p) (at θ one)} {at θ p} (λ _ → *-identityʳ _)) (p-mass θ)

      mean-one : ∀ (θ : Pt Θ) → map (mean one) ⟨$⟩ θ ≈ 1#
      mean-one θ = trans (mean-pt one θ) (θ-one θ)

      -- a function of θ integrates against the joint law as against π
      J1-θ : ∀ (g : Hom S Θ WQ) → ∫ᴹ {X} J₁ (_∘H_ S g (fstQ S)) ≈ ∫ᴹ {Θ} π g
      J1-θ g = trans (J1-int (_∘H_ S g (fstQ S))) (∫ᴹ-cong {Θ} π {mean (_∘H_ S g (fstQ S))} {g} λ θ →
        trans (mean-pt (_∘H_ S g (fstQ S)) θ)
          (trans (∫ᴹ-cong {D} ν {mulH {D} (at θ p) (at θ (_∘H_ S g (fstQ S)))}
                    {mulH {D} (constW {D} (map g ⟨$⟩ θ)) (at θ p)} (λ _ → *-comm _ _))
            (trans (cmul ν (map g ⟨$⟩ θ) (at θ p)) (trans (*-cong refl (p-mass θ)) (*-identityʳ _)))))

      -- E_θ e^{−r} = e^{z θ}
      normaliser : ∀ (θ : Pt Θ) → ∫θ θ E⁻ ≈ expW (atSg z finz θ)
      normaliser θ = trans (sym (*-identityʳ _)) (trans (*-cong refl (sym cd))
          (trans (sym (*-assoc _ _ _)) (trans (*-cong (trans (*-comm _ _) cα) refl) (*-identityˡ _))))
        where
        ζ : Sg
        ζ = atSg z finz θ
        c d : _
        c = expW (-S ζ)
        d = expW ζ
        cd : c * d ≈ 1#
        cd = trans (sym (expW-+ (-S ζ) ζ)) (trans (expW-cong {(-S ζ) +S ζ} {0S} (+S-inverseˡ ζ)) expW-0)
        pE : Hom S D WQ
        pE = mulH {D} (at θ p) (at θ E⁻)
        pointwise : ∀ x → map (fixH {Θ} {D} θ (q π ν p r′ fin′)) ⟨$⟩ x ≈ c * (map pE ⟨$⟩ x)
        pointwise x = trans (*-cong refl (expW-+ (-S atSg r fin (θ , x)) (-S ζ)))
          (trans (sym (*-assoc _ _ _)) (*-comm _ _))
        cα : c * ∫θ θ E⁻ ≈ 1#
        cα = trans (sym (cmul ν c pE))
          (trans (∫ᴹ-cong {D} ν {mulH {D} (constW {D} c) pE} {fixH {Θ} {D} θ (q π ν p r′ fin′)}
                     (λ x → sym (pointwise x))) (q-mass θ))

      -- z + E_θ r ≤ E_θ r², on the parts
      θ-bound : ∀ (θ : Pt Θ) → (map zP ⟨$⟩ θ) + (∫θ θ rP + ∫θ θ SN) ≤ ∫θ θ SP + (∫θ θ rN + (map zN ⟨$⟩ θ))
      θ-bound θ = cancel-le (SubSemiring.Is-1 finite) both
        where
        ζ : Sg
        ζ = atSg z finz θ

        L R : Hom S X WQ
        L = addX {X} (addX {X} E⁻ rP) SN
        R = addX {X} (addX {X} one SP) rN

        pointwise : ∀ x → map L ⟨$⟩ (θ , x) ≤ map R ⟨$⟩ (θ , x)
        pointwise x =
          ≤-trans (≤-reflexive (+-cong refl (sym (+-identityˡ (map SN ⟨$⟩ (θ , x))))))
            (≤-trans (≤S-cancel (E.point (atSg r fin (θ , x)) (low (θ , x))))
              (≤-reflexive (+-cong refl (+-identityˡ (map rN ⟨$⟩ (θ , x))))))

        integrated : (expW ζ + ∫θ θ rP) + ∫θ θ SN ≤ (1# + ∫θ θ SP) + ∫θ θ rN
        integrated = ≤-trans (≤-reflexive (sym (trans (∫θ-add θ (addX {X} E⁻ rP) SN)
              (+-cong (trans (∫θ-add θ E⁻ rP) (+-cong (normaliser θ) refl)) refl))))
          (≤-trans (∫ᴹ-monoX ν {mulH {D} (at θ p) (at θ L)} {mulH {D} (at θ p) (at θ R)}
                      (λ x → *-mono (map (at θ p) ⟨$⟩ x) (pointwise x)))
            (≤-reflexive (trans (∫θ-add θ (addX {X} one SP) rN)
              (+-cong (trans (∫θ-add θ one SP) (+-cong (θ-one θ) refl)) refl))))

        -- 1 + z ≤ e^{z}
        tangent : 1# + (map zP ⟨$⟩ θ) ≤ expW ζ + (map zN ⟨$⟩ θ)
        tangent = ≤-trans (≤-reflexive (sym (+-identityʳ _)))
          (≤-trans (≤S-cancel {1S +S ζ} {expS ζ} (≤S-stable (1+≤exp ζ)))
            (≤-reflexive (+-cong refl (+-identityˡ _))))

        both : 1# + ((map zP ⟨$⟩ θ) + (∫θ θ rP + ∫θ θ SN)) ≤ 1# + (∫θ θ SP + (∫θ θ rN + (map zN ⟨$⟩ θ)))
        both = ≤-trans (≤-reflexive (sym (+-assoc _ _ _)))
          (≤-trans (+-mono tangent ≤-refl)
            (≤-trans (≤-reflexive (solve 4 (λ e n a s → (e :+ n) :+ (a :+ s) := ((e :+ a) :+ s) :+ n) refl
                        (expW ζ) (map zN ⟨$⟩ θ) (∫θ θ rP) (∫θ θ SN)))
              (≤-trans (+-mono integrated ≤-refl)
                (≤-reflexive (solve 4 (λ o s b n → ((o :+ s) :+ b) :+ n := o :+ (s :+ (b :+ n))) refl
                                1# (∫θ θ SP) (∫θ θ rN) (map zN ⟨$⟩ θ))))))

      -- the same, integrated against π
      lhs rhs : Hom S Θ WQ
      lhs = addX {Θ} zP (addX {Θ} (mean rP) (mean SN))
      rhs = addX {Θ} (mean SP) (addX {Θ} (mean rN) zN)

      mono : ∫ᴹ {Θ} π lhs ≤ ∫ᴹ {Θ} π rhs
      mono = ∫ᴹ-monoX π {lhs} {rhs} λ θ →
        ≤-trans (≤-reflexive (+-cong refl (+-cong (mean-pt rP θ) (mean-pt SN θ))))
          (≤-trans (θ-bound θ) (≤-reflexive (sym (+-cong (mean-pt SP θ) (+-cong (mean-pt rN θ) refl)))))

      ∫lhs : ∫ᴹ {Θ} π lhs ≈ ∫ᴹ {Θ} π zP + (∫ᴹ {X} J₁ rP + ∫ᴹ {X} J₁ SN)
      ∫lhs = trans (∫ᴹ-addX {Θ} π zP (addX {Θ} (mean rP) (mean SN)))
        (+-cong refl (trans (∫ᴹ-addX {Θ} π (mean rP) (mean SN)) (+-cong (sym (J1-int rP)) (sym (J1-int SN)))))

      ∫rhs : ∫ᴹ {Θ} π rhs ≈ ∫ᴹ {X} J₁ SP + (∫ᴹ {X} J₁ rN + ∫ᴹ {Θ} π zN)
      ∫rhs = trans (∫ᴹ-addX {Θ} π (mean SP) (addX {Θ} (mean rN) zN))
        (+-cong (sym (J1-int SP)) (trans (∫ᴹ-addX {Θ} π (mean rN) zN) (+-cong (sym (J1-int rN)) refl)))

      ∫r′⁺ : ∫ᴹ {X} J₁ (posT r′) ≈ ∫ᴹ {X} J₁ rP + ∫ᴹ {Θ} π zP
      ∫r′⁺ = trans (∫ᴹ-addX {X} J₁ rP (_∘H_ S zP (fstQ S))) (+-cong refl (J1-θ zP))

      ∫r′⁻ : ∫ᴹ {X} J₁ (negT r′) ≈ ∫ᴹ {X} J₁ rN + ∫ᴹ {Θ} π zN
      ∫r′⁻ = trans (∫ᴹ-addX {X} J₁ rN (_∘H_ S zN (fstQ S))) (+-cong refl (J1-θ zN))

      -- |r| ≤ r² + 1
      bound-r : Bnd (∫ᴹ {X} J₁ (addX {X} SP one))
      bound-r = bnd≤ {X} (≤-reflexive (∫ᴹ-addX {X} J₁ SP one)) (Is-+ {_} {_} (proj₁ j) (mass-bnd mass₁))
        where
        mass₁ : ∫ᴹ {X} J₁ one ≈ 1#
        mass₁ = trans (J1-int one) (trans (∫ᴹ-cong {Θ} π {mean one} {constW {Θ} 1#} mean-one) π-mass)
        mass-bnd : ∀ {m} → m ≈ 1# → Bnd m
        mass-bnd e = let n , h = SubSemiring.Is-1 finite in n , ≤-trans (≤-reflexive e) h

      int-rP : Bnd (∫ᴹ {X} J₁ rP)
      int-rP = bnd≤ {X} (∫ᴹ-monoX J₁ {rP} {addX {X} SP one} (λ x →
        ≤-trans (le-square (map rP ⟨$⟩ x)) (+-mono ≤-+ʳ ≤-refl))) bound-r

      int-rN : Bnd (∫ᴹ {X} J₁ rN)
      int-rN = bnd≤ {X} (∫ᴹ-monoX J₁ {rN} {addX {X} SP one} (λ x →
        ≤-trans (le-square (map rN ⟨$⟩ x)) (+-mono (≤-trans ≤-+ʳ (≤-reflexive (+-comm _ _))) ≤-refl))) bound-r

      int-r′ : Int {X} J₁ r′
      int-r′ = bnd≈ {X} ∫r′⁺ (Is-+ {_} {_} int-rP (proj₁ zint)) ,
               bnd≈ {X} ∫r′⁻ (Is-+ {_} {_} int-rN (proj₂ zint))

      -- E r + E z ≤ E r²
      r′≤sqr : Ex {X} J₁ r′ int-r′ ≤S Ex {X} J₁ (sqr π ν p r fin) j
      r′≤sqr = ≤S-intro
        (≤-trans (≤-reflexive (trans (+-cong ∫r′⁺ refl)
                    (trans (solve 3 (λ a b c → (a :+ b) :+ c := b :+ (a :+ c)) refl
                              (∫ᴹ {X} J₁ rP) (∫ᴹ {Θ} π zP) (∫ᴹ {X} J₁ SN)) (sym ∫lhs))))
          (≤-trans mono (≤-reflexive (trans ∫rhs (+-cong refl (sym ∫r′⁻))))))

    renormalised-bound : ∀ N →
      Σ[ s ∈ StepThree π ν p r′ fin′ N ]
        meanKL π ν p r′ fin′ N s ≤S scaleA N (Ex {X} J₁ (sqr π ν p r fin) j)
    renormalised-bound N = s ,
        ≤S-trans {meanKL π ν p r′ fin′ N s} {scaleA N Er} {scaleA N Er²}
          (drop (meanKL π ν p r′ fin′ N s) E-marg (scaleA N Er) nonneg chain) (scale-mono N Er Er² r′≤sqr)
      where
      s : StepThree π ν p r′ fin′ N
      s = Step.step π ν p r′ fin′ norm N int-r′

      Er Er² E-marg : Sg
      Er = Ex {X} J₁ r′ (proj₁ (proj₂ (proj₂ s)))
      Er² = Ex {X} J₁ (sqr π ν p r fin) j
      E-marg = Ex (lawp π ν p r′ fin′ N) (logT (ρm π ν p r′ fin′ N)) (proj₁ (proj₂ s))

      nonneg : 0S ≤S E-marg
      nonneg = proj₂ (proj₂ (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ s))))))

      chain : (meanKL π ν p r′ fin′ N s +S E-marg) ≃ scaleA N Er
      chain = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ s)))))

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
         (r : SgT (_×Q_ S Θ D)) (fin : FinT r)
         (π-mass : ∫ᴹ {Θ} π (constW {Θ} 1#) ≈ 1#) where

  private
    X : QBS S
    X = _×Q_ S Θ D

    ∫const : ∀ c → ∫ᴹ {Θ} π (constW {Θ} c) ≈ c
    ∫const c = trans (∫ᴹ-cong {Θ} π {constW {Θ} c} {mulH {Θ} (constW {Θ} c) (constW {Θ} 1#)} (λ _ → sym (*-identityʳ c)))
      (trans (cmul π c (constW {Θ} 1#)) (trans (*-cong refl π-mass) (*-identityʳ c)))

  -- E_θ r² ≤ B for every θ gives E r² ≤ B
  uniform-sqr : ∀ (B : Sg) →
    (∀ θ → Σ[ j ∈ Int {D} (Pθ π ν p r fin θ) (atθ π ν p r fin θ (sqr π ν p r fin)) ]
             Ex {D} (Pθ π ν p r fin θ) (atθ π ν p r fin θ (sqr π ν p r fin)) j ≤S B) →
    (j : Int {X} (J1 π ν p r fin) (sqr π ν p r fin)) →
    Ex {X} (J1 π ν p r fin) (sqr π ν p r fin) j ≤S B
  uniform-sqr B each j = ≤S-intro
    (≤-trans (≤-reflexive (sym (trans (∫ᴹ-addX {Θ} π (mean SP) (constW {Θ} (neg B)))
                (+-cong (sym (J1-int SP)) (∫const (neg B))))))
      (≤-trans (∫ᴹ-monoX π {addX {Θ} (mean SP) (constW {Θ} (neg B))} {addX {Θ} (constW {Θ} (pos B)) (mean SN)} pointwise)
        (≤-reflexive (trans (∫ᴹ-addX {Θ} π (constW {Θ} (pos B)) (mean SN))
          (+-cong (∫const (pos B)) (sym (J1-int SN)))))))
    where
    SP SN : Hom S X WQ
    SP = posT (sqr π ν p r fin)
    SN = negT (sqr π ν p r fin)

    mean : Hom S X WQ → Hom S Θ WQ
    mean f = intR {Θ} {D} ν (mulH {X} p f)

    J1-int : ∀ f → ∫ᴹ {X} (J1 π ν p r fin) f ≈ ∫ᴹ {Θ} π (mean f)
    J1-int f = trans (∫-dens {X} (prodPre {Θ} {D} π ν) p f) (∫-prod′ {Θ} {D} π ν (mulH {X} p f))

    mean-θ : ∀ f (θ : Pt Θ) → map (mean f) ⟨$⟩ θ ≈ ∫ᴹ {D} (Pθ π ν p r fin θ) (fixH {Θ} {D} θ f)
    mean-θ f θ = trans (intR-pt {Θ} {D} ν (mulH {X} p f) θ)
      (trans (∫ᴹ-cong {D} ν {fixH {Θ} {D} θ (mulH {X} p f)} {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ f)} (λ _ → refl))
        (sym (∫-dens {D} ν (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ f))))

    pointwise : ∀ (θ : Pt Θ) → map (addX {Θ} (mean SP) (constW {Θ} (neg B))) ⟨$⟩ θ
                      ≤ map (addX {Θ} (constW {Θ} (pos B)) (mean SN)) ⟨$⟩ θ
    pointwise θ = ≤-trans (≤-reflexive (+-cong (mean-θ SP θ) refl))
      (≤-trans (≤S-cancel (proj₂ (each θ))) (≤-reflexive (+-cong refl (sym (mean-θ SN θ)))))
