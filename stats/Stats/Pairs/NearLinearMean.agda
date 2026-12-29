{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The mean of the surrogate error of Stats.Pairs.NearLinearDensity under
-- the law of (θ , x):  E r² exists, and E r ≤ E e².
--
-- Route.  log Z ≤ Z − 1 at each θ, and e^{−t} + t ≤ 1 + t² at each (θ , x)
-- (Stats.Pairs.AverageExp).  Integrate both on their [0, ∞] parts, add,
-- and cancel the finite 1 + ∫ Z, so that nothing is subtracted.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearLinearMean (lem₁ : LEM₁) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#)
  renaming (refl to ≈-refl; sym to ≈-sym; trans to ≈-trans; *-cong to ⊗-cong′; +-cong to ⊕-cong′;
            *-identityʳ to ⊗-identityʳ; +-identityʳ to ⊕-identityʳ; +-identityˡ to ⊕-identityˡ;
            ≤-trans to ⊑-trans; ≤-reflexive to ⊑-reflexive; +-mono to ⊕-mono; ≤-refl to ⊑-refl;
            commutativeSemiring to CSR)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃)
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-prod′; cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; -T_; _*T_; _∘T_)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-cong; expW-pos; expW-bnd)
open SignedLog lem₁ using (logP; logN; logP-fin; logN-fin; logP-mono; logN-anti)
open Entropy lem₁ using (densPre; ∫-dens)
open SignedExpect lem₁ using (Int; Ex; bnd≤)
open SignedLimitsAlg lem₁ using (cancel-le)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-stable; ≤S-trans; ≃⇒≤S; ≤S-resp; ≤S-total)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (refl; sym; trans; +-cong; -‿cong; *-cong; isCommutativeRing)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (1+≤exp)

import Stats.Pairs.AverageExp lem₁ as Exp
open import Stats.Pairs.NearLinearDensity lem₁

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR
open import Data.Integer.Base using (+_)
import Algebra.Solver.Ring.NaturalCoefficients.Default CSR as N

atSg-*T : ∀ {Y : QBS S} (f g : SgT Y) (ff : FinT f) (fg : FinT g) (h : FinT (f *T g)) y →
  atSg (f *T g) h y ≃ (atSg f ff y *S atSg g fg y)
atSg-*T f g ff fg h y = mk≃ 0# Is-0 ≈-refl

FinT-*T : ∀ {Y : QBS S} (f g : SgT Y) → FinT f → FinT g → FinT (f *T g)
FinT-*T f g ff fg y =
  Is-+ (Is-* (proj₁ (ff y)) (proj₁ (fg y))) (Is-* (proj₂ (ff y)) (proj₂ (fg y))) ,
  Is-+ (Is-* (proj₁ (ff y)) (proj₂ (fg y))) (Is-* (proj₂ (ff y)) (proj₁ (fg y)))

private
  bnd1 : ∀ {m} → m ≈ 1# → Bnd m
  bnd1 h = let n , k = Is-1 in n , ⊑-trans (⊑-reflexive h) k

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (s : SgT (_×Q_ S Θ D))
         (π-mass : ∫ᴹ {Θ} π (constW {Θ} 1#) ≈ 1#)
         (p-mass : ∀ θ → ∫ᴹ {D} ν (fixH {Θ} {D} θ (expWT s)) ≈ 1#)
         (e : SgT (_×Q_ S Θ D)) (fe : FinT e) (ε : Sg) (small : (ε +S ε) ≤S 1S)
         (bnds : ∀ z → (atSg e fe z ≤S ε) × (0S ≤S (atSg e fe z +S ε))) where

  private
    X : QBS S
    X = _×Q_ S Θ D

    p E one : Hom S X WQ
    p = expWT s
    E = expWT (-T e)
    one = constW {X} 1#

    ev : Pt X → Sg
    ev = atSg e fe

    J : C.Pre (XW X)
    J = densPre (prodPre {Θ} {D} π ν) p

    eb : SgT X
    eb = ē ν s p-mass e fe ε small bnds

    feb : FinT eb
    feb = fē ν s p-mass e fe ε small bnds

    lz : SgT Θ
    lz = logZ ν s p-mass e fe ε small bnds

    flz : FinT lz
    flz = flogZ ν s p-mass e fe ε small bnds

    zz : Hom S Θ WQ
    zz = Z ν s p-mass e fe ε small bnds

    rr : SgT X
    rr = r ν s p-mass e fe ε small bnds

    frr : FinT rr
    frr = fr ν s p-mass e fe ε small bnds

    sq : SgT X
    sq = eb *T eb

    fsq : FinT sq
    fsq = FinT-*T eb eb feb feb

    mean : Hom S X WQ → Hom S Θ WQ
    mean f = intR {Θ} {D} ν (mulH {X} p f)

    J-int : ∀ f → ∫ᴹ {X} J f ≈ ∫ᴹ {Θ} π (mean f)
    J-int f = ≈-trans (∫-dens {X} (prodPre {Θ} {D} π ν) p f) (∫-prod′ {Θ} {D} π ν (mulH {X} p f))

    mean-pt : ∀ f θ → map (mean f) ⟨$⟩ θ ≈ ∫ᴹ {D} ν (mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ f))
    mean-pt f θ = ≈-trans (intR-pt {Θ} {D} ν (mulH {X} p f) θ)
      (∫ᴹ-cong {D} ν {fixH {Θ} {D} θ (mulH {X} p f)} {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ f)} (λ _ → ≈-refl))

    -- a function of θ alone
    J-fst : ∀ g → ∫ᴹ {X} J (_∘H_ S g (fstQ S)) ≈ ∫ᴹ {Θ} π g
    J-fst g = ≈-trans (J-int (_∘H_ S g (fstQ S))) (∫ᴹ-cong {Θ} π {mean (_∘H_ S g (fstQ S))} {g} at-θ)
      where
      at-θ : ∀ θ → map (mean (_∘H_ S g (fstQ S))) ⟨$⟩ θ ≈ map g ⟨$⟩ θ
      at-θ θ = ≈-trans (mean-pt (_∘H_ S g (fstQ S)) θ)
        (≈-trans (∫ᴹ-cong {D} ν {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ (_∘H_ S g (fstQ S)))}
                     {mulH {D} (constW {D} (map g ⟨$⟩ θ)) (fixH {Θ} {D} θ p)} (λ _ → OmegaSemiring.*-comm A _ _))
          (≈-trans (cmul ν (map g ⟨$⟩ θ) (fixH {Θ} {D} θ p))
            (≈-trans (⊗-cong′ ≈-refl (p-mass θ)) (⊗-identityʳ _))))

    mass : ∫ᴹ {X} J one ≈ 1#
    mass = ≈-trans (J-fst (constW {Θ} 1#)) π-mass

    ∫J-const : ∀ c → ∫ᴹ {X} J (mulH {X} (constW {X} c) one) ≈ c
    ∫J-const c = ≈-trans (cmul J c one) (≈-trans (⊗-cong′ ≈-refl mass) (⊗-identityʳ c))

    below-const : ∀ (f : Hom S X WQ) c → Bnd c → (∀ z → map f ⟨$⟩ z ≤ c) → Bnd (∫ᴹ {X} J f)
    below-const f c bc le = bnd≤ {X} (⊑-trans (∫ᴹ-monoX J {f} {mulH {X} (constW {X} c) one}
        (λ z → ⊑-trans (le z) (⊑-reflexive (≈-sym (⊗-identityʳ c))))) (⊑-reflexive (∫J-const c))) bc

    ----------------------------------------------------------------
    -- the parts of ē and of r are bounded

    P N : Cut
    P = logP (expW ε)
    N = logN (expW (-S ε))

    bP : Bnd P
    bP = logP-fin _ (expW-bnd ε)

    bN : Bnd N
    bN = logN-fin _ (expW-pos (-S ε))

    E-lo : ∀ z → expW (-S ε) ≤ expW (ev z)
    E-lo z = expW-mono (-S ε) (ev z) (e-lo ν s p-mass e fe ε small bnds z)

    E-hi : ∀ z → expW (ev z) ≤ expW ε
    E-hi z = expW-mono (ev z) ε (proj₁ (bnds z))

    eb⁺ : ∀ z → map (posT eb) ⟨$⟩ z ≤ P
    eb⁺ z = logP-mono (E-hi z)

    eb⁻ : ∀ z → map (negT eb) ⟨$⟩ z ≤ N
    eb⁻ z = logN-anti (E-lo z)

    lz⁺ : ∀ θ → map (posT lz) ⟨$⟩ θ ≤ P
    lz⁺ θ = logP-mono (Z-hi ν s p-mass e fe ε small bnds θ)

    lz⁻ : ∀ θ → map (negT lz) ⟨$⟩ θ ≤ N
    lz⁻ θ = logN-anti (Z-lo ν s p-mass e fe ε small bnds θ)

    r⁺ : ∀ z → map (posT rr) ⟨$⟩ z ≤ P + P
    r⁺ z = ⊕-mono (eb⁺ z) (lz⁺ (proj₁ z))

    r⁻ : ∀ z → map (negT rr) ⟨$⟩ z ≤ N + N
    r⁻ z = ⊕-mono (eb⁻ z) (lz⁻ (proj₁ z))

    product-bnd : ∀ (f g : SgT X) a b → Bnd a → Bnd b →
      (∀ z → map (posT f) ⟨$⟩ z ≤ a) → (∀ z → map (negT f) ⟨$⟩ z ≤ b) →
      (∀ z → map (posT g) ⟨$⟩ z ≤ a) → (∀ z → map (negT g) ⟨$⟩ z ≤ b) → Int {X} J (f *T g)
    product-bnd f g a b ba bb f⁺ f⁻ g⁺ g⁻ =
      below-const (posT (f *T g)) (a * a + b * b) (Is-+ (Is-* ba ba) (Is-* bb bb))
        (λ z → ⊕-mono (mono (f⁺ z) (g⁺ z)) (mono (f⁻ z) (g⁻ z))) ,
      below-const (negT (f *T g)) (a * b + b * a) (Is-+ (Is-* ba bb) (Is-* bb ba))
        (λ z → ⊕-mono (mono (f⁺ z) (g⁻ z)) (mono (f⁻ z) (g⁺ z)))
      where
      mono : ∀ {x x′ y y′} → x ≤ x′ → y ≤ y′ → x * y ≤ x′ * y′
      mono {x} {x′} {y} {y′} h k = ⊑-trans (OmegaSemiring.*-mono A x k)
        (⊑-trans (⊑-reflexive (OmegaSemiring.*-comm A x y′))
          (⊑-trans (OmegaSemiring.*-mono A y′ h) (⊑-reflexive (OmegaSemiring.*-comm A y′ x′))))

  r²-int : Int {X} J (rr *T rr)
  r²-int = product-bnd rr rr (P + P) (N + N) (Is-+ bP bP) (Is-+ bN bN) r⁺ r⁻ r⁺ r⁻

  r-int : Int {X} J rr
  r-int = below-const (posT rr) (P + P) (Is-+ bP bP) r⁺ , below-const (negT rr) (N + N) (Is-+ bN bN) r⁻

  sq-int : Int {X} J (ē ν s p-mass e fe ε small bnds *T ē ν s p-mass e fe ε small bnds)
  sq-int = product-bnd eb eb P N bP bN eb⁺ eb⁻ eb⁺ eb⁻

  private
    ----------------------------------------------------------------
    -- E ē² ≤ E e²

    sq-val : ∀ z → atSg sq fsq z ≃ atSg (e *T e) (FinT-*T e e fe fe) z
    sq-val z = trans (atSg-*T eb eb feb feb fsq z)
      (trans (*-cong (ē-val ν s p-mass e fe ε small bnds z) (ē-val ν s p-mass e fe ε small bnds z))
             (sym (atSg-*T e e fe fe (FinT-*T e e fe fe) z)))

  -- a bound of ē² at every point bounds its mean
  sq≤ : ∀ c → (∀ z → atSg (e *T e) (FinT-*T e e fe fe) z ≤S c) → Ex {X} J sq sq-int ≤S c
  sq≤ c le = ≤S-intro (⊑-trans (⊑-reflexive (≈-sym (≈-trans (∫ᴹ-addX {X} J (posT sq) (mulH {X} (constW {X} (Sg.neg c)) one))
                        (⊕-cong′ ≈-refl (∫J-const (Sg.neg c))))))
      (⊑-trans (∫ᴹ-monoX J {addX {X} (posT sq) (mulH {X} (constW {X} (Sg.neg c)) one)}
                           {addX {X} (mulH {X} (constW {X} (Sg.pos c)) one) (negT sq)} at-z)
        (⊑-reflexive (≈-trans (∫ᴹ-addX {X} J (mulH {X} (constW {X} (Sg.pos c)) one) (negT sq))
                              (⊕-cong′ (∫J-const (Sg.pos c)) ≈-refl)))))
    where
    at-z : ∀ (z : Pt X) → (map (posT sq) ⟨$⟩ z) + (Sg.neg c * 1#) ≤ (Sg.pos c * 1#) + (map (negT sq) ⟨$⟩ z)
    at-z z = ⊑-trans (⊑-reflexive (⊕-cong′ ≈-refl (⊗-identityʳ _)))
      (⊑-trans (≤S-cancel (≤S-trans {atSg sq fsq z} {atSg (e *T e) (FinT-*T e e fe fe) z} {c} (≃⇒≤S (sq-val z)) (le z)))
        (⊑-reflexive (⊕-cong′ (≈-sym (⊗-identityʳ _)) ≈-refl)))

  private
    ----------------------------------------------------------------
    -- E r ≤ E ē²

    ε≤1 : ∀ z → ε ≤S 1S
    ε≤1 z = ≤S-trans {ε} {ε +S ε} {1S}
      (move 0S ε ε (ε +S ε) (solve 1 (λ u → (u :+ u) :+ (:- u) := u :+ (:- con (+ 0))) refl ε) 0≤ε) small
      where
      -ε≤ε : (-S ε) ≤S ε
      -ε≤ε = ≤S-trans { -S ε} {ev z} {ε} (e-lo ν s p-mass e fe ε small bnds z) (proj₁ (bnds z))

      0≤ε : 0S ≤S ε
      0≤ε = [ (λ h → h) , nonpos ]′ (≤S-total 0S ε)
        where
        nonpos : ε ≤S 0S → 0S ≤S ε
        nonpos ε≤0 = ≤S-trans {0S} { -S ε} {ε}
          (≤S-resp { -S 0S} {0S} { -S ε} { -S ε} (solve 0 (:- con (+ 0) := con (+ 0)) refl) refl (neg-mono ε 0S ε≤0))
          -ε≤ε

    t : Pt X → Sg
    t = atSg eb feb

    t-lo : ∀ z → (-S 1S) ≤S t z
    t-lo z = ≤S-resp { -S 1S} { -S 1S} {ev z} {t z} refl (sym (ē-val ν s p-mass e fe ε small bnds z))
      (≤S-trans { -S 1S} { -S ε} {ev z} (neg-mono ε 1S (ε≤1 z)) (e-lo ν s p-mass e fe ε small bnds z))

    exp-t : ∀ z → expW (-S (t z)) ≈ map E ⟨$⟩ z
    exp-t z = expW-cong { -S (t z)} { -S (ev z)} (-‿cong (ē-val ν s p-mass e fe ε small bnds z))

    at-x : ∀ (z : Pt X) → ((map E ⟨$⟩ z) + (map (posT eb) ⟨$⟩ z)) + (map (negT sq) ⟨$⟩ z)
                 ≤ (1# + (map (posT sq) ⟨$⟩ z)) + (map (negT eb) ⟨$⟩ z)
    at-x z = ⊑-trans (⊑-reflexive (⊕-cong′ (⊕-cong′ (≈-sym (exp-t z)) ≈-refl) (≈-sym (⊕-identityˡ _))))
      (⊑-trans (≤S-cancel (Exp.point (t z) (t-lo z))) (⊑-reflexive (⊕-cong′ ≈-refl (⊕-identityˡ _))))

    at-θ : ∀ θ → 1# + (map (posT lz) ⟨$⟩ θ) ≤ (map zz ⟨$⟩ θ) + (map (negT lz) ⟨$⟩ θ)
    at-θ θ = ⊑-trans (⊑-reflexive (≈-sym (⊕-identityʳ _)))
      (⊑-trans (≤S-cancel (≤S-stable (1+≤exp (l ν s p-mass e fe ε small bnds θ))))
        (⊑-reflexive (⊕-cong′ (expW-l ν s p-mass e fe ε small bnds θ) (⊕-identityˡ _))))

    g lp ln ep en Sp Sn : Cut
    g  = ∫ᴹ {X} J E
    lp = ∫ᴹ {Θ} π (posT lz)
    ln = ∫ᴹ {Θ} π (negT lz)
    ep = ∫ᴹ {X} J (posT eb)
    en = ∫ᴹ {X} J (negT eb)
    Sp = ∫ᴹ {X} J (posT sq)
    Sn = ∫ᴹ {X} J (negT sq)

    g≈ : g ≈ ∫ᴹ {Θ} π zz
    g≈ = ≈-trans (J-int E) (∫ᴹ-cong {Θ} π {mean E} {zz} (λ θ →
           ≈-trans (mean-pt E θ) (≈-sym (Z-pt ν s p-mass e fe ε small bnds θ))))

    bg : Bnd g
    bg = below-const E (expW ε) (ExpWeight.expW-fin lem₁ ε)
           (λ z → expW-mono (-S (ev z)) ε (≤S-resp { -S (ev z)} { -S (ev z)} { -S (-S ε)} {ε} refl
                    (solve 1 (λ u → :- (:- u) := u) refl ε)
                    (neg-mono (-S ε) (ev z) (e-lo ν s p-mass e fe ε small bnds z))))

    int-θ : 1# + lp ≤ g + ln
    int-θ = ⊑-trans (⊑-reflexive (≈-sym (≈-trans (∫ᴹ-addX {Θ} π (constW {Θ} 1#) (posT lz))
                                                  (⊕-cong′ π-mass ≈-refl))))
      (⊑-trans (∫ᴹ-monoX π {addX {Θ} (constW {Θ} 1#) (posT lz)} {addX {Θ} zz (negT lz)} at-θ)
        (⊑-reflexive (≈-trans (∫ᴹ-addX {Θ} π zz (negT lz)) (⊕-cong′ (≈-sym g≈) ≈-refl))))

    int-x : (g + ep) + Sn ≤ (1# + Sp) + en
    int-x = ⊑-trans (⊑-reflexive (≈-sym (≈-trans (∫ᴹ-addX {X} J (addX {X} E (posT eb)) (negT sq))
                                            (⊕-cong′ (∫ᴹ-addX {X} J E (posT eb)) ≈-refl))))
      (⊑-trans (∫ᴹ-monoX J {addX {X} (addX {X} E (posT eb)) (negT sq)}
                           {addX {X} (addX {X} one (posT sq)) (negT eb)} at-x)
        (⊑-reflexive (≈-trans (∫ᴹ-addX {X} J (addX {X} one (posT sq)) (negT eb))
           (⊕-cong′ (≈-trans (∫ᴹ-addX {X} J one (posT sq)) (⊕-cong′ mass ≈-refl)) ≈-refl))))

    both : (ep + lp) + Sn ≤ Sp + (en + ln)
    both = cancel-le (Is-+ Is-1 bg)
      (⊑-trans (⊑-reflexive (N.solve 5 (λ o g lp ep Sn → (o N.:+ g) N.:+ ((ep N.:+ lp) N.:+ Sn)
                    N.:= (o N.:+ lp) N.:+ ((g N.:+ ep) N.:+ Sn)) ≈-refl 1# g lp ep Sn))
        (⊑-trans (⊕-mono int-θ int-x)
          (⊑-reflexive (N.solve 5 (λ o g ln Sp en → (g N.:+ ln) N.:+ ((o N.:+ Sp) N.:+ en)
                    N.:= (o N.:+ g) N.:+ (Sp N.:+ (en N.:+ ln))) ≈-refl 1# g ln Sp en))))

    r⁺-int : ∫ᴹ {X} J (posT rr) ≈ ep + lp
    r⁺-int = ≈-trans (∫ᴹ-addX {X} J (posT eb) (_∘H_ S (posT lz) (fstQ S))) (⊕-cong′ ≈-refl (J-fst (posT lz)))

    r⁻-int : ∫ᴹ {X} J (negT rr) ≈ en + ln
    r⁻-int = ≈-trans (∫ᴹ-addX {X} J (negT eb) (_∘H_ S (negT lz) (fstQ S))) (⊕-cong′ ≈-refl (J-fst (negT lz)))

    r≤sq : Ex {X} J rr r-int ≤S Ex {X} J sq sq-int
    r≤sq = ≤S-intro (⊑-trans (⊑-reflexive (⊕-cong′ r⁺-int ≈-refl))
             (⊑-trans both (⊑-reflexive (⊕-cong′ ≈-refl (≈-sym r⁻-int)))))

  r≤e² : (i : Int {X} J (e *T e)) → Ex {X} J rr r-int ≤S Ex {X} J (e *T e) i
  r≤e² i = ≤S-trans {Ex {X} J rr r-int} {Ex {X} J sq sq-int} {Ex {X} J (e *T e) i} r≤sq
    (≤S-intro (SignedExpect.Ex-mono lem₁ {X} J sq (e *T e) (λ z → ≤S-cancel (≃⇒≤S (sq-val z)))))
