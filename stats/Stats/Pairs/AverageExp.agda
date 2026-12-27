{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Step 2 of B11a for any measure M of mass 1 (used by
-- Stats.Pairs.AverageOne).  If g ≥ −1 is finite, E_M e^{−g} = 1 and
-- E_M g² is finite, then E_M g exists and E_M g ≤ E_M g².
--
--   point   e^{−t} + t ≤ 1 + t²  for t ≥ −1
--
-- Route.  For t ≥ 0: e^{−t} (1 + t) ≤ e^{−t} e^{t} = 1 ≤ 1 + t³
-- = (1 − t + t²)(1 + t).  For −1 ≤ t ≤ 0: e^{y} ≤ 1 + y + y² at y = −t
-- (qbs's expC≤quad).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageExp (lem₁ : LEM₁) where

open import Data.Integer.Base using (+_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Analysis.ExpLower using (expC; expC≤quad)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#)
  renaming (refl to ≈-refl; sym to ≈-sym; trans to ≈-trans; +-cong to ⊕-cong′; *-cong to ⊗-cong′;
            +-comm to ⊕-comm; +-assoc to ⊕-assoc; +-identityʳ to ⊕-identityʳ; +-identityˡ to ⊕-identityˡ;
            *-identityʳ to ⊗-identityʳ; ≤-trans to ⊑-trans; ≤-reflexive to ⊑-reflexive; +-mono to ⊕-mono;
            ≤-+ʳ to ≤-add; commutativeSemiring to CSR; ≤-refl to ⊑-refl)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃)
open Sg
open SubSemiring finite using (Is-0)
open NegExp (lemOf lem₁) using (negExp; negExp-zero)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open Hom using (map)
open SignedTest lem₁ using (SgT; posT; negT; FinT; -T_; _*T_)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-fin)
open SignedExpect lem₁ using (Int; Ex; bnd≤)
open SignedLimitsAlg lem₁ using (cancel-le)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-intro; ≤S-cancel; ≤S-stable; ≤S⇒≯S; ≤S-total)
open Monus lem₁ using (monus; monus-add)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_-_; <-≤-trans; refl; sym; trans; +-cong; -‿cong; *-cong; +-comm; *-comm; *-identityˡ; *-identityʳ; -‿inverseʳ; +-identityʳ; ≤-trans; ≤-respˡ-≈; ≤-respʳ-≈; 0<1;
         <⇒≤; isCommutativeRing)
  renaming (_≤_ to _≤F_)
open import Data.Real.Abstract.Field.Properties F
  using (*-mono-≤-nonneg; *-mono-<-pos; +-mono-≤ˡ; +-mono-≤; 0≤+0≤)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp; module Properties)
open IsNaturalExp isNaturalExp using (exp-cong; 1+≤exp)
open import Data.Real.Abstract.Exp.Properties (IsNaturalExp.isExp isNaturalExp) using (exp-pos; exp-neg-inverse)

open import Stats.Pairs.AverageLemmas lem₁ using (le-square)

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR
import Algebra.Solver.Ring.NaturalCoefficients.Default CSR as N

private
  -- t ≥ 0
  up : ∀ t → 0S ≤F t → expS (-S t) ≤F ((1S +S (-S t)) +S t *S t)
  up t 0≤t lt = e≤ low
    where
    e E c w : Sg
    e = expS (-S t)
    E = expS t
    c = 1S +S t
    w = (1S +S (-S t)) +S t *S t

    0<c : 0S <S c
    0<c = <-≤-trans 0<1 (≤-respˡ-≈ (solve 1 (λ o → o :+ con (+ 0) := o) refl 1S) (+-mono-≤ˡ 1S 0≤t))

    -- w c = 1 + t³ ≥ 1 ≥ e c
    ec≤1 : (c *S e) ≤F 1S
    ec≤1 = ≤-respʳ-≈ (exp-neg-inverse t) (*-mono-≤-nonneg (<⇒≤ (exp-pos (-S t))) (1+≤exp t))

    0≤t³ : 0S ≤F ((t *S t) *S t)
    0≤t³ = ≤-respˡ-≈ (solve 1 (λ t → con (+ 0) :* t := con (+ 0)) refl t)
             (*-mono-≤-nonneg 0≤t (≤-respˡ-≈ (solve 1 (λ t → con (+ 0) :* t := con (+ 0)) refl t)
               (*-mono-≤-nonneg 0≤t 0≤t)))

    1≤wc : 1S ≤F (w *S c)
    1≤wc = ≤-respˡ-≈ (solve 1 (λ o → o :+ con (+ 0) := o) refl 1S)
      (≤-respʳ-≈ (identity t) (+-mono-≤ˡ 1S 0≤t³))
      where
      identity : ∀ t → (1S +S (t *S t) *S t) ≃ (((1S +S (-S t)) +S t *S t) *S (1S +S t))
      identity t = sym (trans
        (solve 2 (λ o t → ((o :+ (:- t)) :+ t :* t) :* (o :+ t)
                          := (o :* o :+ ((t :* t) :* o :- t :* t)) :+ (t :* t) :* t) refl 1S t)
        (+-cong (trans (+-cong (*-identityˡ 1S) (trans (+-cong (*-identityʳ (t *S t)) (refl { -S (t *S t)}))
                                                       (-‿inverseʳ (t *S t))))
                       (+-identityʳ 1S))
                (refl {(t *S t) *S t})))

    low : (c *S e) ≤F (w *S c)
    low = ≤-trans ec≤1 1≤wc

    e≤ : (c *S e) ≤F (w *S c) → _
    e≤ le = le (IsOrderedHeytingField.<-respʳ-≈ F (*-comm e c) (*-mono-<-pos {c = c} 0<c lt))

  -- −1 ≤ t ≤ 0, at y = −t
  quad : ∀ y → 0S ≤S y → y ≤S 1S → expS y ≤F ((1S +S y) +S y *S y)
  quad y 0≤y y≤1 = ≤-respˡ-≈ (sym (exp-cong y≈v))
    (≤-respʳ-≈ (sym (+-cong (+-cong (refl {1S}) y≈v) (*-cong y≈v y≈v))) (≤S⇒≯S bound))
    where
    u : _
    u = monus (pos y) (neg y)

    y+ : neg y + u ≈ pos y
    y+ = monus-add (pos y) (neg y) (neg-fin y)
      (⊑-trans (⊑-reflexive (≈-sym (⊕-identityˡ (neg y))))
        (⊑-trans (≤S-cancel 0≤y) (⊑-reflexive (⊕-identityʳ (pos y)))))

    u≤1 : u ≤ 1#
    u≤1 = cancel-le (neg-fin y)
      (⊑-trans (⊑-reflexive (≈-trans y+ (≈-sym (⊕-identityʳ (pos y)))))
        (⊑-trans (≤S-cancel y≤1) (⊑-reflexive (⊕-comm 1# (neg y)))))

    v : Sg
    v = record { pos = u ; neg = 0# ; pos-fin = bnd≤₁ ; neg-fin = Is-0 }
      where
      bnd≤₁ : Bnd u
      bnd≤₁ = let n , h = SubSemiring.Is-1 finite in n , ⊑-trans u≤1 h

    y≈v : y ≃ v
    y≈v = mk≃ 0# Is-0 (⊕-cong′ (≈-trans (⊕-identityʳ (pos y)) (≈-trans (≈-sym y+) (⊕-comm (neg y) u))) ≈-refl)

    expv : expW v ≈ expC (lemOf lem₁) u
    expv = ≈-trans (⊗-cong′ ≈-refl negExp-zero) (⊗-identityʳ _)

    bound : expS v ≤S ((1S +S v) +S v *S v)
    bound = ≤S-intro
      (⊑-trans (⊑-reflexive (≈-trans (⊕-cong′ expv (N.solve 1 (λ u →
                    (N.con 0 N.:+ N.con 0) N.:+ (u N.:* N.con 0 N.:+ N.con 0 N.:* u) N.:= N.con 0) ≈-refl u))
                  (⊕-identityʳ _)))
        (⊑-trans (expC≤quad (lemOf lem₁) u≤1) (⊑-reflexive (N.solve 2 (λ o u →
           o N.:+ (u N.:+ u N.:* u) N.:= ((o N.:+ u) N.:+ (u N.:* u N.:+ N.con 0 N.:* N.con 0)) N.:+ N.con 0)
           ≈-refl 1# u))))

  down : ∀ t → (-S 1S) ≤S t → t ≤S 0S → expS (-S t) ≤F ((1S +S (-S t)) +S t *S t)
  down t low t≤0 = ≤-respʳ-≈ (solve 2 (λ o t → (o :+ (:- t)) :+ (:- t) :* (:- t) := (o :+ (:- t)) :+ t :* t)
                                refl 1S t)
                     (quad (-S t) 0≤y y≤1)
    where
    0≤y : 0S ≤S (-S t)
    0≤y = ≤S-intro (⊑-trans (⊑-reflexive (⊕-comm 0# (pos t)))
            (⊑-trans (≤S-cancel t≤0) (⊑-reflexive (⊕-comm 0# (neg t)))))

    y≤1 : (-S t) ≤S 1S
    y≤1 = ≤S-intro (⊑-trans (⊑-reflexive (⊕-comm (neg t) 0#))
            (⊑-trans (≤S-cancel low) (⊑-reflexive (⊕-comm (pos t) 1#))))

  point-F : ∀ t → (-S 1S) ≤S t → expS (-S t) ≤F ((1S +S (-S t)) +S t *S t)
  point-F t low = [ (λ 0≤t → up t (≤S⇒≯S 0≤t)) , down t low ]′ (≤S-total 0S t)

-- e^{−t} + t ≤ 1 + t², as an inequality of the parts
point : ∀ t → (-S 1S) ≤S t → (expS (-S t) +S t) ≤S (1S +S t *S t)
point t low = ≤S-stable (≤-respʳ-≈ (solve 2 (λ o t → ((o :+ (:- t)) :+ t :* t) :+ t := o :+ t :* t) refl 1S t)
                          (+-mono-≤ t (point-F t low)))

module _ {X : QBS S} (M : C.Pre (XW X)) (g : SgT X) (fin : FinT g)
         (mass : ∫ᴹ {X} M (constW {X} 1#) ≈ 1#) (normal : ∫ᴹ {X} M (expWT (-T g)) ≈ 1#)
         (low : ∀ x → (-S 1S) ≤S atSg g fin x) (j : Int {X} M (g *T g)) where

  private
    E P N SP SN one : _
    E   = expWT (-T g)
    P   = posT g
    N = negT g
    SP  = posT (g *T g)
    SN  = negT (g *T g)
    one = constW {X} 1#

  private
    pointwise : ∀ x → map (addX {X} (addX {X} E P) SN) ⟨$⟩ x ≤ map (addX {X} (addX {X} one SP) N) ⟨$⟩ x
    pointwise x =
      ⊑-trans (⊑-reflexive (⊕-cong′ ≈-refl (≈-sym (⊕-identityˡ (map SN ⟨$⟩ x)))))
        (⊑-trans (≤S-cancel (point (atSg g fin x) (low x)))
          (⊑-reflexive (⊕-cong′ ≈-refl (⊕-identityˡ (map N ⟨$⟩ x)))))

    ∫-sq+1 : Bnd (∫ᴹ {X} M (addX {X} SP one))
    ∫-sq+1 = bnd≤ {X} (⊑-reflexive (∫ᴹ-addX {X} M SP one))
               (SubSemiring.Is-+ finite {_} {_} (proj₁ j) (bnd-mass mass))
      where
      bnd-mass : ∀ {m} → m ≈ 1# → Bnd m
      bnd-mass e = let n , h = SubSemiring.Is-1 finite in n , ⊑-trans (⊑-reflexive e) h

  int : Int {X} M g
  int = bnd≤ {X} (∫ᴹ-monoX M {P} {addX {X} SP one} (λ x → ⊑-trans (le-square (map P ⟨$⟩ x))
                    (⊕-mono ≤-add ⊑-refl))) ∫-sq+1 ,
        bnd≤ {X} (∫ᴹ-monoX M {N} {addX {X} SP one} (λ x → ⊑-trans (le-square (map N ⟨$⟩ x))
                    (⊕-mono (⊑-trans ≤-add (⊑-reflexive (⊕-comm _ _))) ⊑-refl))) ∫-sq+1

  bound : Ex {X} M g int ≤S Ex {X} M (g *T g) j
  bound = ≤S-intro (cancel-le (SubSemiring.Is-1 finite) both)
    where
    both : 1# + (∫ᴹ {X} M P + ∫ᴹ {X} M SN) ≤ 1# + (∫ᴹ {X} M SP + ∫ᴹ {X} M N)
    both = ⊑-trans (⊑-reflexive (≈-sym (≈-trans (∫ᴹ-addX {X} M (addX {X} E P) SN)
                      (≈-trans (⊕-cong′ (≈-trans (∫ᴹ-addX {X} M E P) (⊕-cong′ normal ≈-refl)) ≈-refl)
                        (⊕-assoc _ _ _)))))
             (⊑-trans (∫ᴹ-monoX M {addX {X} (addX {X} E P) SN} {addX {X} (addX {X} one SP) N} pointwise)
               (⊑-reflexive (≈-trans (∫ᴹ-addX {X} M (addX {X} one SP) N)
                 (≈-trans (⊕-cong′ (≈-trans (∫ᴹ-addX {X} M one SP) (⊕-cong′ mass ≈-refl)) ≈-refl)
                   (⊕-assoc _ _ _)))))
