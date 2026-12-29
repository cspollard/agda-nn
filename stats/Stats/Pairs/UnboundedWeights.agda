{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The constants u = e^{1/(2n+2)} and v = e^{-(2n+2)} of
-- Stats.Pairs.UnboundedContinuous as weights in [0 , ∞], and what two
-- integrals x and y within them of each other satisfy
-- (UAT.Pairs.UnboundedArithmetic):
--
--   upper       x ≤ u y + v y             gives x ≤ u² y
--   lower-pos   y ≤ u x + v y, y in (0, ∞) gives x > 0
--   lower                                  and y ≤ u² x
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.UnboundedWeights (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (_,_)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpWeightLower using (module ExpWeightLower)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; finite; Bnd; mk≃; _−_[_,_]; ≃-sym; ≃-trans)
open OmegaSemiring A
  using (_≈_; _+_; _*_; 0#; 1#; sym; trans; +-cong; *-cong; +-identityʳ; +-identityˡ; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ;
         *-assoc; *-comm; distribˡ; distribʳ; ≤-refl; ≤-trans; ≤-reflexive; ≤-+ʳ)
  renaming (_≤_ to _≤ᶜ_)
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
open ExpWeight lem₁ using (expW; expW-+; expW-pos; expW-fin)
open ExpWeightLower lem₁ using (posS; 1+≤expW; expW-inverse)
open SignedLimitsAlg lem₁ using (cancel-le)
open SignedLog lem₁ using (PosQ; PosQ-mul)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-stable; ≤S-resp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-trans to ≤F-trans; ≤-refl to ≤F-refl; <⇒≤ to <⇒≤F; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg)

import UAT.Pairs.UnboundedArithmetic F L as Arith
open import Stats.Pairs.UnboundedStatements lem₁

private
  module R = CommutativeRing signedRing
  module RP = Algebra.Properties.Ring R.ring

  toS : ∀ {x y : Sg} → x ≤F y → x ≤S y
  toS = ≤S-stable

  ofS : ∀ {x y : Sg} → x ≤S y → x ≤F y
  ofS le lt = lt le

------------------------------------------------------------------------
-- The constants u = e^b and v = e^{-(2n+2)}, as weights

private
  val : Sg → Sg
  val s = posS (expW s) (expW-fin s)

  -- values of finite weights: order, sums and products
  val-le : ∀ (a b : Cut) (fa : Bnd a) (fb : Bnd b) → posS a fa ≤S posS b fb → a ≤ᶜ b
  val-le a b fa fb le = ≤-trans (≤-reflexive (sym (+-identityʳ a))) (≤-trans (≤S-cancel le) (≤-reflexive (+-identityʳ b)))

  val-+ : ∀ (a b : Cut) (fa : Bnd a) (fb : Bnd b) → posS (a + b) (Is-+ fa fb) ≃ posS a fa +S posS b fb
  val-+ a b fa fb = mk≃ 0# Is-0 (+-cong (+-cong refl′ (+-identityʳ 0#)) refl′)
    where
    refl′ : ∀ {x} → x ≈ x
    refl′ = OmegaSemiring.refl A

  val-* : ∀ (a b : Cut) (fa : Bnd a) (fb : Bnd b) → posS (a * b) (Is-* fa fb) ≃ posS a fa *S posS b fb
  val-* a b fa fb = mk≃ 0# Is-0 (+-cong (trans (+-cong (OmegaSemiring.refl A) zero₂)
      (trans (+-identityʳ _) (sym (trans (+-cong (trans (+-cong (OmegaSemiring.refl A) (zeroˡ 0#)) (+-identityʳ _))
        (OmegaSemiring.refl A)) (+-identityʳ _))))) (OmegaSemiring.refl A))
    where
    zero₂ : a * 0# + 0# * b ≈ 0#
    zero₂ = trans (+-cong (zeroʳ a) (zeroˡ b)) (+-identityʳ 0#)

  val-is-1 : ∀ (a : Cut) (fa : Bnd a) → a ≈ 1# → posS a fa ≃ 1S
  val-is-1 a fa e = mk≃ 0# Is-0 (+-cong (+-cong e (OmegaSemiring.refl A)) (OmegaSemiring.refl A))

  val-1 : posS 1# Is-1 ≃ 1S
  val-1 = val-is-1 1# Is-1 (OmegaSemiring.refl A)

------------------------------------------------------------------------
-- The same for any u and v with the values' bounds, so that nothing
-- unfolds the exponential

private
  times : ∀ {a b : Cut} → a ≤ᶜ b → ∀ y → (a * y) ≤ᶜ (b * y)
  times {a} {b} le y = ≤-trans (≤-reflexive (*-comm a y))
    (≤-trans (OmegaSemiring.*-mono A y le) (≤-reflexive (*-comm y b)))

  module Over (n : ℕ) (u v : Cut) (fu : Bnd u) (fv : Bnd v) (1+β≤U : (1S +S Arith.b n) ≤F posS u fu)
    (0≤V : 0S ≤F posS v fv) (small : (posS v fv *S (1S +S Arith.steps n)) ≤F 1S) where

    private
      U V : Sg
      U = posS u fu
      V = posS v fv

    cuts : ∀ (a b : Cut) (fa : Bnd a) (fb : Bnd b) (s t : Sg) → posS a fa ≃ s → posS b fb ≃ t → s ≤F t → a ≤ᶜ b
    cuts a b fa fb s t ea eb le = val-le a b fa fb (≤S-resp (≃-sym ea) (≃-sym eb) (toS le))

    sum-square : (u + v) ≤ᶜ (u * u)
    sum-square = cuts (u + v) (u * u) (Is-+ fu fv) (Is-* fu fu) (U +S V) (U *S U) (val-+ u v fu fv) (val-* u u fu fu)
      (Arith.sum-square n {U} {V} 1+β≤U 0≤V small)

    shrinks : (1# + (u * v)) ≤ᶜ u
    shrinks = cuts (1# + (u * v)) u (Is-+ Is-1 (Is-* fu fv)) fu (1S +S (U *S V)) U
      (≃-trans (val-+ 1# (u * v) Is-1 (Is-* fu fv)) (R.+-cong val-1 (val-* u v fu fv))) (R.refl {U})
      (Arith.shrinks n {U} {V} 1+β≤U 0≤V small)

    twice : (v + v) ≤ᶜ 1#
    twice = cuts (v + v) 1# (Is-+ fv fv) Is-1 (V +S V) 1S (val-+ v v fv fv) val-1
      (Arith.twice-small n {U} {V} 1+β≤U 0≤V small)

    upper : ∀ {x y : Cut} → x ≤ᶜ ((u * y) + (v * y)) → x ≤ᶜ ((u * u) * y)
    upper {x} {y} le = ≤-trans le (≤-trans (≤-reflexive (sym (distribʳ y u v))) (times sum-square y))

    -- y ≤ u x + v y, y in (0, ∞)
    module Lower (pv : PosQ v) (u⁻ : Cut) (pu : PosQ u⁻) (inverse : u⁻ * u ≈ 1#)
      {x y : Cut} (py : PosQ y) (fy : Bnd y) (le : y ≤ᶜ ((u * x) + (v * y))) where

      private
        fvy : Bnd (v * y)
        fvy = Is-* fv fy

        vy≤ux : (v * y) ≤ᶜ (u * x)
        vy≤ux = cancel-le {v * y} fvy (≤-trans (≤-reflexive (sym (distribʳ y v v)))
          (≤-trans (times twice y) (≤-trans (≤-reflexive (*-identityˡ y))
            (≤-trans le (≤-reflexive (OmegaSemiring.+-comm A _ _))))))

      lower-pos : PosQ x
      lower-pos =
        let q , 0<q , m = PosQ-mul {v} {y} pv py
            q′ , 0<q′ , m′ = PosQ-mul {u⁻} {u * x} pu (q , 0<q , _⊑_.ap vy≤ux q m)
        in q′ , 0<q′ , _⊑_.ap (≤-reflexive undo) q′ m′
        where
        undo : u⁻ * (u * x) ≈ x
        undo = trans (sym (*-assoc u⁻ u x)) (trans (*-cong inverse (OmegaSemiring.refl A)) (*-identityˡ x))

      lower : y ≤ᶜ ((u * u) * x)
      lower = cancel-le {u * (v * y)} (Is-* fu fvy) chain
        where
        left : u * (v * y) + y ≈ (1# + (u * v)) * y
        left = trans (OmegaSemiring.+-comm A _ _) (trans (+-cong (sym (*-identityˡ y)) (sym (*-assoc u v y)))
          (sym (distribʳ y 1# (u * v))))

        right : u * ((u * x) + (v * y)) ≈ u * (v * y) + ((u * u) * x)
        right = trans (distribˡ u (u * x) (v * y))
          (trans (OmegaSemiring.+-comm A _ _) (+-cong (OmegaSemiring.refl A) (sym (*-assoc u u x))))

        chain : (u * (v * y) + y) ≤ᶜ (u * (v * y) + ((u * u) * x))
        chain = ≤-trans (≤-reflexive left) (≤-trans (times shrinks y)
          (≤-trans (OmegaSemiring.*-mono A u le) (≤-reflexive right)))

module Constants (n : ℕ) where

  β : Sg
  β = Arith.b n

  u v : Cut
  u = expW β
  v = expW (-S (Arith.steps n))

  fu : Bnd u
  fu = expW-fin β

  fv : Bnd v
  fv = expW-fin (-S (Arith.steps n))

  private
    U V : Sg
    U = val β
    V = val (-S (Arith.steps n))

    1+β≤U : (1S +S β) ≤F U
    1+β≤U = ofS (1+≤expW β)

    0≤V : 0S ≤F V
    0≤V = ofS (≤S-intro (≤-trans (≤-reflexive (+-identityˡ 0#)) (OmegaSemiring.0-least A)))

    small : (V *S (1S +S Arith.steps n)) ≤F 1S
    small = ≤F-respˡ (R.*-comm (1S +S Arith.steps n) V) (≤F-respʳ (R.trans (R.*-comm (val (Arith.steps n)) V) inverse)
      (*-mono-≤-nonneg 0≤V (ofS (1+≤expW (Arith.steps n)))))
      where
      w : Cut
      w = expW (Arith.steps n)

      inverse : V *S val (Arith.steps n) ≃ 1S
      inverse = ≃-trans (≃-sym (val-* v w fv (expW-fin (Arith.steps n))))
        (val-is-1 (v * w) (Is-* fv (expW-fin (Arith.steps n))) (trans (*-comm v w) (expW-inverse (Arith.steps n))))

  private
    module O = Over n u v fu fv 1+β≤U 0≤V small

    double : u * u ≈ expW (β +S β)
    double = sym (expW-+ β β)

    inverse : expW (-S β) * u ≈ 1#
    inverse = trans (*-comm (expW (-S β)) u) (expW-inverse β)

  upper : ∀ {x y : Cut} → x ≤ᶜ ((u * y) + (v * y)) → x ≤ᶜ (expW (β +S β) * y)
  upper {x} {y} le = ≤-trans (O.upper le) (≤-reflexive (*-cong double (OmegaSemiring.refl A)))

  module _ {x y : Cut} (py : PosQ y) (fy : Bnd y) (le : y ≤ᶜ ((u * x) + (v * y))) where

    private
      module Lw = O.Lower (expW-pos (-S (Arith.steps n))) (expW (-S β)) (expW-pos (-S β)) inverse {x} {y} py fy le

    lower-pos : PosQ x
    lower-pos = Lw.lower-pos

    lower : y ≤ᶜ (expW (β +S β) * x)
    lower = ≤-trans Lw.lower (≤-reflexive (*-cong double (OmegaSemiring.refl A)))
