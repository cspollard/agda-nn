{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The likelihood e^{θ x² − A θ} of the model of
-- Stats.Pairs.MeasurableFailModel is a probability density against the law
-- ν of an atom, for a suitable A (UAT.md, B24d):
-- A θ = log Σₙ 2⁻⁽ⁿ⁺¹⁾ e^{θ xₙ²}.  The other results hold for every A.
--
--   normalised   some A meets Normalised A
--                (Stats.Pairs.MeasurableFailStatements)
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.MeasurableFailNormal (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Lift; lift; lower)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Limits using (1Q)
open import QBS.Complete using (copairΣ)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  Leb = Lebesgue.A (lemOf lem₁)

open Bounded Leb using (Bnd; finite; Sg; _≃_; _+S_; -S_; 0S; 1S; signedRing; ≃-refl)
open import QBS.Analysis.Signed using (SubSemiring)
open SubSemiring finite using (Is-0; Is-1; Is-*)
open OmegaSemiring Leb using (_≈_; _≤_; _*_; 0#; 1#; refl; sym; trans; *-cong; *-comm; *-identityʳ; *-mono;
  ≤-trans; ≤-reflexive)
open Series Leb using (∑ᶠ; ∑ᶠ-cong; ∑ᶠ-mono; ≤-∑ᶠ)
open ExpWeight lem₁ using (expW; atSg; expW-+; expW-0; expW-cong; expW-pos; expW-fin)
open ExpFamilyKL lem₁ using (expW-logS)
open ExpSieve lem₁ using (expW-mono)
open SignedOrderTotal lem₁ using (≤S-stable)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open Product (lemOf lem₁) using (cmul)
open Weights (lemOf lem₁) using (WQ; constW)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-η)
open SFiniteSum (lemOf lem₁) using (sumPre; ∫ᴹ-sum; scalePre; ∫ᴹ-scale)
open SignedLog lem₁ using (PosQ; logS; PosQ-mul)
open Arch (lowerRealsArch (lemOf lem₁)) using (half; ∑hp≤1) renaming (half+half to hh)
open import QBS.Analysis.Half using (module Half)
open Half Leb half hh using (hp)
open BoolOn S using (BoolQ)
open Hom using (map)

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-trans to ≤F-trans; ≤-refl to ≤F-refl; <⇒≤ to <⇒≤F;
  0<1 to 0<1S; *-identityˡ to *S-identityˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; :-_; _:=_; con)
open import Data.Integer.Base using (+_)
import Stats.Pairs.MeasurableFailStatements


------------------------------------------------------------------------
-- x² at θ = 1 and 0 at θ = 0, its sum Z against ν, and A = log Z

private
  open import Stats.Pairs.MeasurableFailModel lem₁ (λ _ → 0S)
    using (ℕQ; numQ; decode; datum; sq; value; atom-bounds; ν; pos-hp)

  Θ : Set₁
  Θ = Setoid.Carrier (QBS.Carrier BoolQ)

  exponent : Θ → ℕ → Sg
  exponent (inj₁ _) n = sq (decode n)
  exponent (inj₂ _) n = 0S

  0≤1 : 0S ≤F 1S
  0≤1 = <⇒≤F 0<1S

  exponent≤1 : ∀ θ n → exponent θ n ≤F 1S
  exponent≤1 (inj₁ _) n = ≤F-trans (≤F-respʳ (*S-identityˡ (value (datum (decode n))))
    (*-mono-≤-nonneg (proj₁ (atom-bounds (decode n))) (proj₂ (atom-bounds (decode n)))))
    (proj₂ (atom-bounds (decode n)))
  exponent≤1 (inj₂ _) n = 0≤1

  weight : Θ → Hom S ℕQ WQ
  weight θ = copairΣ S {I = Lift _ ℕ} (λ _ → 1Q S) (λ n → constW {1Q S} (expW (exponent θ (lower n))))

  Z : Θ → Cut
  Z θ = ∫ᴹ {ℕQ} ν (weight θ)

  -- ∫ f dν = Σ 2⁻⁽ⁿ⁺¹⁾ f n
  sum : ∀ (f : Hom S ℕQ WQ) → ∫ᴹ {ℕQ} ν f ≈ ∑ᶠ (λ n → hp (suc n) * (map f ⟨$⟩ numQ n))
  sum f = trans (∫ᴹ-sum {ℕQ} (λ n → scalePre {ℕQ} (hp (suc n)) (C.ηPre {XW ℕQ} (1# , numQ n))) f)
    (∑ᶠ-cong (λ n → trans (∫ᴹ-scale {ℕQ} (hp (suc n)) (C.ηPre {XW ℕQ} (1# , numQ n)) f)
      (*-cong (refl {hp (suc n)}) (∫ᴹ-η {ℕQ} (numQ n) f))))

  e₁ : Cut
  e₁ = expW 1S

  Z≤ : ∀ θ → Z θ ≤ e₁
  Z≤ θ = ≤-trans (≤-reflexive (sum (weight θ)))
    (≤-trans (∑ᶠ-mono (λ n → ≤-trans (*-mono (hp (suc n)) (expW-mono (≤S-stable (exponent≤1 θ n))))
        (≤-reflexive (*-comm (hp (suc n)) e₁))))
    (≤-trans (≤-reflexive (∑ᶠ-scaled e₁)) (≤-trans (*-mono e₁ ∑hp≤1) (≤-reflexive (*-identityʳ e₁)))))
    where
    ∑ᶠ-scaled : ∀ c → ∑ᶠ (λ n → c * hp (suc n)) ≈ c * ∑ᶠ (λ n → hp (suc n))
    ∑ᶠ-scaled c = sym (∑ᶠ-scale c (λ n → hp (suc n)))
      where open Series Leb using (∑ᶠ-scale)

  Z-pos : ∀ θ → PosQ (Z θ)
  Z-pos θ =
    let r , 0<r , m = PosQ-mul {hp 1} {expW (exponent θ 0)} (pos-hp 1) (expW-pos (exponent θ 0))
    in r , 0<r , ap (≤-trans (≤-∑ᶠ (λ n → hp (suc n) * expW (exponent θ n)) 0)
         (≤-reflexive (sym (sum (weight θ))))) r m
    where
    open import QBS.Analysis.LowerReals using (module _⊑_)
    open _⊑_ using (ap)

  Z-bnd : ∀ θ → BndQ (Z θ)
  Z-bnd θ = bnd-rat (Z θ) (let b , le = expW-fin 1S in b , ≤-trans (Z≤ θ) le)

abstract
  A : Setoid.Carrier (QBS.Carrier BoolQ) → Sg
  A θ = logS (Z θ) (Z-pos θ) (Z-bnd θ)

  private
    A-weight : ∀ θ → expW (A θ) ≈ Z θ
    A-weight θ = expW-logS (Z θ) (Z-pos θ) (Z-bnd θ)

private
  module At where
    open import Stats.Pairs.MeasurableFailModel lem₁ A using (datumTest; datumTest-fin)
    open import Stats.Pairs.MeasurableFailStatements lem₁ A using (density; Normalised)

    value-at : ∀ θ n → atSg (datumTest (datum (decode n))) (datumTest-fin (datum (decode n))) θ
      ≃ ((-S A θ) +S exponent θ n)
    value-at (inj₁ u) n = solve 2 (λ x a → x :+ :- a := (:- a) :+ x) ≃-refl (sq (decode n)) (A (inj₁ u))
    value-at (inj₂ u) n = solve 1 (λ a → :- a := (:- a) :+ con (+ 0)) ≃-refl (A (inj₂ u))

    normalised : Normalised
    normalised θ = trans (∫ᴹ-cong {ℕQ} ν {density θ} {mulH {ℕQ} (constW {ℕQ} (expW (-S A θ))) (weight θ)} pointwise)
      (trans (cmul {ℕQ} ν (expW (-S A θ)) (weight θ))
        (trans (*-cong (refl {expW (-S A θ)}) (sym (A-weight θ))) inverse))
      where
      pointwise : ∀ n → (map (density θ) ⟨$⟩ n) ≈ (map (mulH {ℕQ} (constW {ℕQ} (expW (-S A θ))) (weight θ)) ⟨$⟩ n)
      pointwise (lift n , _) = trans (expW-cong
          {atSg (datumTest (datum (decode n))) (datumTest-fin (datum (decode n))) θ} {(-S A θ) +S exponent θ n}
          (value-at θ n)) (expW-+ (-S A θ) (exponent θ n))

      inverse : expW (-S A θ) * expW (A θ) ≈ 1#
      inverse = trans (sym (expW-+ (-S A θ) (A θ)))
        (trans (expW-cong {(-S A θ) +S A θ} {0S} (solve 1 (λ a → (:- a) :+ a := con (+ 0)) ≃-refl (A θ))) expW-0)

normalised : Σ[ A ∈ (Setoid.Carrier (QBS.Carrier BoolQ) → Sg) ]
  Stats.Pairs.MeasurableFailStatements.Normalised lem₁ A
normalised = A , At.normalised
