{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The pair of data for B11b: E over the pair is E of E over the second
-- datum (fubini), E over the second datum keeps square-integrability
-- (sq-PI), and the error e = H − f x₁ − f x₂ is square-integrable.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageFreePair (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Func; _⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; +-cong; *-cong; *-identityʳ; zeroˡ; zeroʳ; ≤-reflexive; +-mono; ≤-+ʳ) renaming (≤-trans to ≤-transΩ; +-comm to +-commΩ;
  +-identityˡ to +-identityˡΩ; +-identityʳ to +-identityʳΩ; refl to reflΩ; sym to symΩ; trans to transΩ; *-identityˡ to *-identityˡΩ)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; signedRing)
open Sg
open SubSemiring finite using (Is-0; Is-+)
open SgLinAlg signedRing using (Vec; Σ-cong; Σ-+; Σ-scale) renaming (Σ to ΣS; _·_ to _∙_)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (posT; negT)
open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-prod′; ∫-rect)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-stable; ≤S⇒≯S; ≤S-cancel)
open Hom using (map)
open SignedExpect lem₁ using (Int-+; Int-scale; bnd≤; bnd≈)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageFreeBase lem₁
open import Stats.Pairs.AverageFreeStatements lem₁

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (≤-trans; ≤-respˡ-≈; ≤-respʳ-≈; 0<1; <⇒≤; +-identityˡ; +-identityʳ; +-comm;
  -‿inverseʳ; distribʳ; *-identityˡ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; *-mono-<-pos; *-mono-≤-nonneg)

open R using (solve; _:=_; _:+_; _:*_; :-_)

open import Stats.Pairs.AverageFreeOrder lem₁
open import Stats.Pairs.AverageFreeMoments lem₁

module Pair {D : QBS S} (P : C.Pre (XW D)) (mass : ∫ᴹ {D} P (constW {D} 1#) ≈ 1#)
             {k : ℕ} (d : Setting.Data P mass k) where

  open Setting P mass
  open Data d
  open Of d
  open Moments P mass
  open One

  -- E over the pair is E of E over the second datum
  fubini : ∀ (g : FT D²) (i : ∀ x → Intᵗ (slice g x)) (j : Two.Intᵗ g) (k′ : Intᵗ (PI g i)) →
    E (PI g i) k′ ≃ Two.E g j
  fubini g i j k′ = mk≃ 0# Is-0 (+-cong (+-cong (symΩ (∫-prod′ {D} {D} P P (posT (test g))))
                                            (∫-prod′ {D} {D} P P (negT (test g)))) reflΩ)

  int-PI : ∀ (g : FT D²) (i : ∀ x → Intᵗ (slice g x)) → Two.Intᵗ g → Intᵗ (PI g i)
  int-PI g i (p , n) = bnd≈ {D} (symΩ (∫-prod′ {D} {D} P P (posT (test g)))) p ,
                       bnd≈ {D} (symΩ (∫-prod′ {D} {D} P P (negT (test g)))) n

  PI-val : ∀ (g : FT D²) (i : ∀ x → Intᵗ (slice g x)) x → val (PI g i) x ≃ E (slice g x) (i x)
  PI-val g i x = mk≃ 0# Is-0 (+-cong (+-cong (intR-pt {D} {D} P (posT (test g)) x)
                                         (symΩ (intR-pt {D} {D} P (negT (test g)) x))) reflΩ)

  sq-PI : ∀ (g : FT D²) → Two.SqInt g → (∀ x → SqInt (slice g x)) → (i : ∀ x → Intᵗ (slice g x)) →
    SqInt (PI g i)
  sq-PI g l lx i = bnd≤ {D} (≤-transΩ (∫ᴹ-monoX P {posT (test (sqᵗ (PI g i)))} {intR {D} {D} P sq} pointwise)
                              (≤-reflexive (symΩ (∫-prod′ {D} {D} P P sq)))) l
    where
    sq : Hom S D² WQ
    sq = posT (test (sqᵗ g))

    pointwise : ∀ x → Func.to (map (posT (test (sqᵗ (PI g i))))) x ≤ Func.to (map (intR {D} {D} P sq)) x
    pointwise x = ≤-transΩ (+-mono (part (posT (test g)) (λ y → proj₁ (fin g (x , y))) (proj₁ (i x)) lp)
                                  (part (negT (test g)) (λ y → proj₂ (fin g (x , y))) (proj₂ (i x)) ln))
      (≤-reflexive (symΩ (transΩ (intR-pt {D} {D} P sq x)
        (transΩ (∫ᴹ-cong {D} P {fixH {D} {D} x sq}
                   {addX {D} (mulH {D} (fixH {D} {D} x (posT (test g))) (fixH {D} {D} x (posT (test g))))
                             (mulH {D} (fixH {D} {D} x (negT (test g))) (fixH {D} {D} x (negT (test g))))}
                   (λ _ → reflΩ))
                (∫ᴹ-addX {D} P _ _)))))
      where
      lp : Bnd (∫ᴹ {D} P (mulH {D} (fixH {D} {D} x (posT (test g))) (fixH {D} {D} x (posT (test g)))))
      lp = bnd≤ {D} (∫ᴹ-monoX P {_} {posT (test (sqᵗ (slice g x)))} (λ y → ≤-+ʳ)) (lx x)
      ln : Bnd (∫ᴹ {D} P (mulH {D} (fixH {D} {D} x (negT (test g))) (fixH {D} {D} x (negT (test g)))))
      ln = bnd≤ {D} (∫ᴹ-monoX P {_} {posT (test (sqᵗ (slice g x)))}
                      (λ y → ≤-transΩ ≤-+ʳ (≤-reflexive (+-commΩ _ _)))) (lx x)
      part : ∀ (u : Hom S D² WQ) (fu : ∀ y → Bnd (Func.to (map (fixH {D} {D} x u)) y)) →
        Bnd (∫ᴹ {D} P (fixH {D} {D} x u)) → Bnd (∫ᴹ {D} P (mulH {D} (fixH {D} {D} x u) (fixH {D} {D} x u))) →
        Func.to (map (intR {D} {D} P u)) x * Func.to (map (intR {D} {D} P u)) x
        ≤ ∫ᴹ {D} P (mulH {D} (fixH {D} {D} x u) (fixH {D} {D} x u))
      part u fu _ lu = ≤-transΩ (≤-reflexive (*-cong (intR-pt {D} {D} P u x) (intR-pt {D} {D} P u x)))
        (jensen⁺ (fixH {D} {D} x u) fu lu)

  sq-on : ∀ (h : Hom S D WQ) → ∫ᴹ {D²} P² (_∘H_ S h (fstQ S)) ≈ ∫ᴹ {D} P h
  sq-on h = transΩ (∫ᴹ-cong {D²} P² {_∘H_ S h (fstQ S)} {mulH {D²} (_∘H_ S h (fstQ S)) (_∘H_ S (constW {D} 1#) (sndQ S))}
                     (λ _ → symΩ (*-identityʳ _)))
    (transΩ (∫-rect {D} {D} P P h (constW {D} 1#)) (transΩ (*-cong reflΩ mass) (*-identityʳ _)))

  sq-on′ : ∀ (h : Hom S D WQ) → ∫ᴹ {D²} P² (_∘H_ S h (sndQ S)) ≈ ∫ᴹ {D} P h
  sq-on′ h = transΩ (∫ᴹ-cong {D²} P² {_∘H_ S h (sndQ S)} {mulH {D²} (_∘H_ S (constW {D} 1#) (fstQ S)) (_∘H_ S h (sndQ S))}
                     (λ _ → symΩ (*-identityˡΩ _)))
    (transΩ (∫-rect {D} {D} P P (constW {D} 1#) h) (transΩ (*-cong mass reflΩ) (*-identityˡΩ _)))

  -- the error
  sq-err : Two.SqInt err
  sq-err = Two.sqInt-+ H (negᵗ ((f ∘ᵗ fstQ S) ⊕ᵗ (f ∘ᵗ sndQ S))) sq-H
    (Two.sqInt-neg ((f ∘ᵗ fstQ S) ⊕ᵗ (f ∘ᵗ sndQ S)) (Two.sqInt-+ (f ∘ᵗ fstQ S) (f ∘ᵗ sndQ S)
      (bnd≈ {D²} (sq-on (posT (test (sqᵗ f)))) sq-f) (bnd≈ {D²} (sq-on′ (posT (test (sqᵗ f)))) sq-f)))

  -- e (x , ·) = H (x , ·) − (f x + f)
  ex : Pt D → FT D
  ex x = slice H x ⊖ᵗ (κᵗ (val f x) ⊕ᵗ f)

  sq-ex : ∀ x → SqInt (ex x)
  sq-ex x = sqInt-+ (slice H x) (negᵗ (κᵗ (val f x) ⊕ᵗ f)) (sq-Hx x)
    (sqInt-neg (κᵗ (val f x) ⊕ᵗ f) (sqInt-+ (κᵗ (val f x)) f (sqInt-κ (val f x)) sq-f))

  sq-errx : ∀ x → SqInt (slice err x)
  sq-errx x = sqInt-ext (ex x) (slice err x) (λ _ → reflΩ) (λ _ → reflΩ) (sq-ex x)

  int-err : ∀ x → Intᵗ (slice err x)
  int-err x = int (slice err x) (sq-errx x)

  int-err² : ∀ x → Intᵗ (slice (sqᵗ err) x)
  int-err² x = int-ext (sqᵗ (slice err x)) (slice (sqᵗ err) x) (λ _ → reflΩ) (λ _ → reflΩ)
                 (sq-neg-int (slice err x) (sq-errx x))

  j-err : Two.Intᵗ (sqᵗ err)
  j-err = Two.sq-neg-int err sq-err

  ae bb : FT D
  ae = PI (sqᵗ err) int-err²
  bb = PI err int-err

  int-s : ∀ i → Intᵗ (s i)
  int-s i = int (s i) (sq-s i)

  int-f : Intᵗ f
  int-f = int f sq-f

  Ef : Sg
  Ef = E f int-f

  double : ∀ x → (two *S x) ≃ (x +S x)
  double x = trans-S (distribʳ x 1S 1S) (+S-cong (*-identityˡ x) (*-identityˡ x))

  two-sq : ∀ a b → ((a +S (-S b)) *S (a +S (-S b))) ≤F (two *S (a *S a) +S two *S (b *S b))
  two-sq a b = ≤-respʳ-≈ (sym-S (+S-cong (double (a *S a)) (double (b *S b))))
    (move _ _ (≤-respʳ-≈ (solve 2 (λ a b →
      (a :+ b) :* (a :+ b)
      := ((a :* a :+ a :* a) :+ (b :* b :+ b :* b)) :+ (:- ((a :+ (:- b)) :* (a :+ (:- b)))))
      refl-S a b) (0≤square (a +S b))))
