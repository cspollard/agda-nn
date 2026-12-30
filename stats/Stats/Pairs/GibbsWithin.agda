{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- KLWithin of Stats.Pairs.QualityStatements: KL (P ‖ Q) ≤ k gives
-- exp (E_P f − k) ≤ E_Q (exp f) for every f (the Gibbs variational
-- inequality, one direction).
--
-- Idea.  Let t be the density of P by Q and u = e^{f − c} with
-- c = E_P f − k.  Integrate x log x + u ≥ x + x log u
-- (Stats.Pairs.GibbsPoint.tilt) at x = t against Q.  As ∫ t dQ = 1 and
-- E_P log u = E_P f − c = k ≥ KL, what is left is 1 ≤ ∫ u dQ, that is
-- e^c ≤ E_Q e^f.  Neither log E_Q e^f nor KL ≥ 0 is needed.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GibbsWithin (lem₁ : LEM₁) where

open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpWeightLower using (module ExpWeightLower)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-assoc;
  *-identityʳ; +-identityʳ; +-comm; ≤-trans; ≤-reflexive; ≤-antisym; ≤-+ʳ; +-mono; commutativeSemiring)
open Bounded A using (Sg; module Sg; _≃_; mk≃; Bnd; _+S_; -S_; 0S; 1S; finite; signedRing)
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open Entropy lem₁ using (densPre; logPH; logNH)
open ExpWeight lem₁ using (expW; expW-+; expW-cong; expW-0; expW-fin; expWT; atSg)
open KLDiv lem₁ using (KLInt; KL)
open ExpWeightLower lem₁ using (posS)
open OmegaSemiring A using () renaming (Carrier to ∣A∣)
open SignedExpect lem₁ using (Int; Ex; bnd≈; bnd≤)
open SignedInf lem₁ using (_≤∞_; mk≤∞; ι∞)
open SignedTest lem₁ using (SgT; FinT; posT; negT; _+T_; constT; FinT-+T; FinT-constT)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)

open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; sym to ≃F-sym; trans to ≃F-trans;
  ≤-trans to ≤F-trans; ≤-reflexive to ≤F-reflexive)
open IsNaturalExp isNaturalExp using (exp-cong)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.FeatureStatements F L using (Within)

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
open import Stats.Pairs.HeadAtNStatements lem₁ using (IsDensity; Mass₁)
open import Stats.Pairs.QualityStatements lem₁ using (KLWithin; Represents; Loss)
open import Stats.Pairs.GibbsPoint lem₁ using (tilt; cancel≤; ∫const; ∫P; ∫t; mean-cong)

-- what the integrals give, over variables
private
  numbers : ∀ {A⁺ A⁻ M⁺ M⁻ pk nk N Pp s κ U} → Bnd A⁺ → Bnd M⁻ → Bnd κ → Bnd s → Bnd pk → Bnd N →
    (1# + (A⁺ + (M⁻ + pk))) + N ≤ (Pp + U) + (A⁻ + (M⁺ + nk)) →
    M⁺ + A⁻ + κ ≈ A⁺ + M⁻ + κ →
    (Pp + nk) + s ≤ (pk + N) + s →
    1# ≤ U
  numbers {A⁺} {A⁻} {M⁺} {M⁻} {pk} {nk} {N} {Pp} {s} {κ} {U} fA fM fκ fs fp fN h1 h2 h3 =
    cancel≤ {(((A⁺ + M⁻) + κ) + s) + (pk + N)} (Is-+ (Is-+ (Is-+ (Is-+ fA fM) fκ) fs) (Is-+ fp fN))
      (≤-trans (≤-reflexive (solve 7 (λ a m p n k s o →
            (((a :+ m) :+ k) :+ s) :+ (p :+ n) :+ o := ((o :+ (a :+ (m :+ p))) :+ n) :+ (k :+ s))
          refl A⁺ M⁻ pk N κ s 1#))
      (≤-trans (+-mono h1 (≤-reflexive refl))
      (≤-trans (≤-reflexive (solve 7 (λ pp u a m nk k s →
            ((pp :+ u) :+ (a :+ (m :+ nk))) :+ (k :+ s) := (m :+ a :+ k) :+ ((pp :+ nk) :+ s) :+ u)
          refl Pp U A⁻ M⁺ nk κ s))
      (≤-trans (+-mono (+-mono (≤-reflexive h2) h3) (≤-reflexive refl))
        (≤-reflexive (solve 7 (λ a m p n k s u →
            (a :+ m :+ k) :+ ((p :+ n) :+ s) :+ u := (((a :+ m) :+ k) :+ s) :+ (p :+ n) :+ u)
          refl A⁺ M⁻ pk N κ s U))))))

module Step {Y : QBS S} (P Q : C.Pre (XW Y)) (mP : Mass₁ {Y} P) (t : Hom S Y WQ) (d : IsDensity {Y} P Q t)
            (f : SgT Y) (fin : FinT f) (iP : Int {Y} P f) (c : Sg) where

  -- y = f − c and u = e^y
  g : SgT Y
  g = f +T constT {Y} (-S c)

  gfin : FinT g
  gfin = FinT-+T {Y} {f} {constT {Y} (-S c)} fin (FinT-constT {Y} (-S c))

  a b u zh logPt logNt : Hom S Y WQ
  a = posT {Y} g
  b = negT {Y} g
  u = expWT g
  zh = _∘H_ S logNH u
  logPt = _∘H_ S logPH t
  logNt = _∘H_ S logNH t

  U V Z A⁺ A⁻ Pp N : ∣A∣
  U = ∫ᴹ {Y} Q u
  V = ∫ᴹ {Y} Q (expWT f)
  Z = ∫ᴹ {Y} Q (mulH {Y} t zh)
  A⁺ = ∫ᴹ {Y} P (posT {Y} f)
  A⁻ = ∫ᴹ {Y} P (negT {Y} f)
  Pp = ∫ᴹ {Y} (densPre {Y} Q t) logPt
  N = ∫ᴹ {Y} (densPre {Y} Q t) logNt

  abstract
    ∫a : ∫ᴹ {Y} Q (mulH {Y} t a) ≈ A⁺ + Sg.neg c
    ∫a = trans (sym (∫P P Q t d a)) (trans (∫ᴹ-addX {Y} P (posT {Y} f) (constW {Y} (Sg.neg c)))
      (+-cong refl (∫const P mP (Sg.neg c))))

    ∫b : ∫ᴹ {Y} Q (mulH {Y} t b) ≈ A⁻ + Sg.pos c
    ∫b = trans (sym (∫P P Q t d b)) (trans (∫ᴹ-addX {Y} P (negT {Y} f) (constW {Y} (Sg.pos c)))
      (+-cong refl (∫const P mP (Sg.pos c))))

    Z-fin : Bnd Z
    Z-fin = bnd≤ {Y} (∫ᴹ-monoX Q {mulH {Y} t zh} {mulH {Y} t b}
        (λ y → OmegaSemiring.*-mono A (map t ⟨$⟩ y) (proj₁ (tilt (map t ⟨$⟩ y) (atSg g gfin y)))))
      (bnd≈ {Y} ∫b (Is-+ (proj₂ iP) (Sg.pos-fin c)))

    integrated : (1# + (A⁺ + Sg.neg c)) + N ≤ (Pp + U) + (A⁻ + Sg.pos c)
    integrated = cancel≤ {Z} Z-fin (≤-trans (≤-reflexive (trans
        (solve 4 (λ o a n z → z :+ ((o :+ a) :+ n) := ((o :+ a) :+ n) :+ z) refl 1# (A⁺ + Sg.neg c) N Z)
        (sym lhs)))
      (≤-trans (∫ᴹ-monoX Q {Lm} {Rm} (λ y → proj₂ (tilt (map t ⟨$⟩ y) (atSg g gfin y))))
        (≤-reflexive (trans rhs (solve 4 (λ p u b z → ((p :+ u) :+ b) :+ z := z :+ ((p :+ u) :+ b))
          refl Pp U (A⁻ + Sg.pos c) Z)))))
      where
      Lm Rm : Hom S Y WQ
      Lm = addX (addX (addX t (mulH {Y} t a)) (mulH {Y} t logNt)) (mulH {Y} t zh)
      Rm = addX (addX (addX (mulH {Y} t logPt) u) (mulH {Y} t b)) (mulH {Y} t zh)
      lhs : ∫ᴹ {Y} Q Lm ≈ ((1# + (A⁺ + Sg.neg c)) + N) + Z
      lhs = trans (∫ᴹ-addX {Y} Q (addX (addX t (mulH {Y} t a)) (mulH {Y} t logNt)) (mulH {Y} t zh))
        (+-cong (trans (∫ᴹ-addX {Y} Q (addX t (mulH {Y} t a)) (mulH {Y} t logNt))
          (+-cong (trans (∫ᴹ-addX {Y} Q t (mulH {Y} t a)) (+-cong (∫t P Q t d mP) ∫a))
                  (sym (trans (d logNt) (∫P P Q t d logNt))))) refl)
      rhs : ∫ᴹ {Y} Q Rm ≈ ((Pp + U) + (A⁻ + Sg.pos c)) + Z
      rhs = trans (∫ᴹ-addX {Y} Q (addX (addX (mulH {Y} t logPt) u) (mulH {Y} t b)) (mulH {Y} t zh))
        (+-cong (trans (∫ᴹ-addX {Y} Q (addX (mulH {Y} t logPt) u) (mulH {Y} t b))
          (+-cong (trans (∫ᴹ-addX {Y} Q (mulH {Y} t logPt) u)
                    (+-cong (sym (trans (d logPt) (∫P P Q t d logPt))) refl))
                  ∫b)) refl)

    U-V : U ≈ expW (-S c) * V
    U-V = trans (∫ᴹ-cong {Y} Q {u} {mulH {Y} (constW {Y} (expW (-S c))) (expWT f)}
        (λ y → trans (expW-+ (atSg f fin y) (-S c)) (*-comm _ _)))
      (cmul Q (expW (-S c)) (expWT f))

    -- 1 ≤ ∫ e^{f − c} is e^c ≤ ∫ e^f
    expc : 1# ≤ U → expW c ≤ V
    expc h = ≤-trans (≤-reflexive (sym (*-identityʳ (expW c))))
      (≤-trans (OmegaSemiring.*-mono A (expW c) (≤-trans h (≤-reflexive U-V)))
        (≤-reflexive (trans (sym (*-assoc (expW c) (expW (-S c)) V))
          (trans (*-cong one refl) (OmegaSemiring.*-identityˡ A V)))))
      where
      one : expW c * expW (-S c) ≈ 1#
      one = trans (sym (expW-+ c (-S c)))
        (trans (expW-cong {c +S (-S c)} {0S} (Bounded.+S-inverseʳ A c)) expW-0)

kl-within : ∀ {Y : QBS S} → KLWithin {Y}
kl-within {Y} P Q mP mQ E E′ rP rQ k (t , d , i , mk≤∞ s fs le) f okf oke = result
  where
  module E = Expectation E
  module E′ = Expectation E′
  M c : Sg
  M = E.mean f
  c = M +S (-S k)
  oP = Represents.only rP f okf
  f0 : SgT Y
  f0 = proj₁ oP
  fin : FinT f0
  fin = proj₁ (proj₂ oP)
  iP : Int {Y} P f0
  iP = proj₁ (proj₂ (proj₂ oP))
  f≃ : ∀ y → atSg f0 fin y ≃ f y
  f≃ = proj₂ (proj₂ (proj₂ oP))
  oQ = Represents.only rQ (λ y → expS (f y)) oke
  h : SgT Y
  h = proj₁ oQ
  fh : FinT h
  fh = proj₁ (proj₂ oQ)
  iQ : Int {Y} Q h
  iQ = proj₁ (proj₂ (proj₂ oQ))
  h≃ : ∀ y → atSg h fh y ≃ expS (f y)
  h≃ = proj₂ (proj₂ (proj₂ oQ))
  module W = Step {Y} P Q mP t d f0 fin iP c

  abstract
    M≃ : M ≃ Ex {Y} P f0 iP
    M≃ = let into = Represents.into rP f0 fin iP
             okf0 = proj₁ into
         in ≃F-trans (mean-cong E (λ y → ≃F-sym (f≃ y)) okf okf0) (proj₂ into)

    one≤U : 1# ≤ W.U
    one≤U = numbers {W.A⁺} {W.A⁻} {Sg.pos M} {Sg.neg M} {Sg.pos k} {Sg.neg k} {W.N} {W.Pp} {s} {_≃_.k M≃} {W.U}
      (proj₁ iP) (Sg.neg-fin M) (_≃_.k-fin M≃) fs (Sg.pos-fin k) i W.integrated (_≃_.eq M≃) le

    -- h is e^{f0}
    h-is : ∀ y → (map (posT {Y} h) ⟨$⟩ y) + 0# ≈ (map (expWT f0) ⟨$⟩ y) + (map (negT {Y} h) ⟨$⟩ y)
    h-is y = ≤-antisym (cancel≤ (_≃_.k-fin e) (≤-trans (≤-reflexive (+-comm _ _))
        (≤-trans (≤-reflexive (_≃_.eq e)) (≤-reflexive (+-comm _ _)))))
      (cancel≤ (_≃_.k-fin e) (≤-trans (≤-reflexive (+-comm _ _))
        (≤-trans (≤-reflexive (sym (_≃_.eq e))) (≤-reflexive (+-comm _ _)))))
      where
      e : atSg h fh y ≃ expS (atSg f0 fin y)
      e = ≃F-trans (h≃ y) (exp-cong (≃F-sym (f≃ y)))

    ∫h : ∫ᴹ {Y} Q (posT {Y} h) + 0# ≈ W.V + ∫ᴹ {Y} Q (negT {Y} h)
    ∫h = trans (+-cong refl (sym (∫const Q mQ 0#)))
      (trans (sym (∫ᴹ-addX {Y} Q (posT {Y} h) (constW {Y} 0#)))
      (trans (∫ᴹ-cong {Y} Q {addX (posT {Y} h) (constW {Y} 0#)} {addX (expWT f0) (negT {Y} h)} h-is)
        (∫ᴹ-addX {Y} Q (expWT f0) (negT {Y} h))))

    V-fin : Bnd W.V
    V-fin = bnd≤ {Y} (≤-trans (≤-+ʳ {W.V} {∫ᴹ {Y} Q (negT {Y} h)})
      (≤-reflexive (trans (sym ∫h) (+-identityʳ _)))) (proj₁ iQ)

    mean≃V : E′.mean (λ y → expS (f y)) ≃ posS W.V V-fin
    mean≃V = let into = Represents.into rQ h fh iQ
                 okh = proj₁ into
             in ≃F-trans (mean-cong E′ (λ y → ≃F-sym (h≃ y)) oke okh)
                  (≃F-trans (proj₂ into) (mk≃ 0# Is-0 (+-cong ∫h refl)))

    result : expS c ≤F E′.mean (λ y → expS (f y))
    result = ≤F-trans {expS c} {posS W.V V-fin} {E′.mean (λ y → expS (f y))}
      (λ lt → lt (≤S-intro (+-mono (W.expc one≤U) (≤-reflexive refl))))
      (≤F-reflexive (≃F-sym mean≃V))
