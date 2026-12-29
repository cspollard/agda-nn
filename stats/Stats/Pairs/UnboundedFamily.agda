{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The integrand e^{⟨η, T⟩ − M A} of Stats.Pairs.UnboundedStatements:
--
--   weight-at   its value at (θ , ψ)
--   mix         a bound of integrands by two others bounds the integrals
--   box         in the box around T, Z is at most its sum over the
--               corners: pointwise, ⟨h , η⟩ is at most its value at the
--               corner with the signs of η
--   ratio       Z (T + r g) ≤ u Z T + e^{q − c} Z (T + g), by
--               e^{E + r d} ≤ u e^{E} + e^{q − c} e^{E + d}, split on d ≤ Y
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.UnboundedFamily (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import QBS.Core
open import QBS.Limits using (_×Q_)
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
open import QBS.Continuous.Sample using (S)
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

open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; finite; Bnd; _−_[_,_]; ≃-sym; ≃-trans)
open OmegaSemiring A
  using (_≈_; _+_; _*_; 0#; 1#; sym; trans; +-cong; *-cong; +-identityʳ; +-identityˡ; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ;
         *-assoc; *-comm; distribˡ; distribʳ; ≤-refl; ≤-trans; ≤-reflexive; ≤-+ʳ)
  renaming (_≤_ to _≤ᶜ_)
open SubSemiring finite using (Is-+)
open SgLinAlg signedRing using (Vec; _·_)
open ExpFamAlg signedRing using (scaleA)
open ExpFamily lem₁ using (FinT-dotT)
open ExpFamilyPostAux lem₁ using (expWT-at; atSg-+; atSg-neg; atSg-scale; atSg-dot; FinT-+T; FinT-negT; FinT-scaleT)
open ExpWeight lem₁ using (expW; atSg; expW-+; expW-cong)
open ExpSieve lem₁ using (expW-mono)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open Product (lemOf lem₁) using (cmul)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (TQ; ∫ᴹ)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-stable; ≤S-total)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Nuisance lem₁ using (∫ᴹ-≤; marg-at)
open NuisanceStatements lem₁ using (Pt; Lik)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-trans to ≤F-trans; ≤-refl to ≤F-refl; <⇒≤ to <⇒≤F; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; :-_; _:*_; _:=_)

import UAT.Pairs.UnboundedArithmetic F L as Arith
open import Stats.Pairs.UnboundedStatements lem₁
open import Stats.Pairs.UnboundedWeights lem₁

private
  module R = CommutativeRing signedRing
  module RP = Algebra.Properties.Ring R.ring

  toS : ∀ {x y : Sg} → x ≤F y → x ≤S y
  toS = ≤S-stable

  ofS : ∀ {x y : Sg} → x ≤S y → x ≤F y
  ofS le lt = lt le

------------------------------------------------------------------------
-- Dot products

private
  dot-le : ∀ k (a b c : Vec k) → (∀ j → (a j *S c j) ≤F (b j *S c j)) → (a · c) ≤F (b · c)
  dot-le zero a b c le = ≤F-refl
  dot-le (suc k) a b c le = +-mono-≤′ (le zero)
    (dot-le k (λ j → a (suc j)) (λ j → b (suc j)) (λ j → c (suc j)) (λ j → le (suc j)))
    where
    +-mono-≤′ : ∀ {w x y z : Sg} → w ≤F x → y ≤F z → (w +S y) ≤F (x +S z)
    +-mono-≤′ {w} {x} {y} {z} p q = ≤F-trans (+-mono-≤ˡ-right y p) (+-mono-≤ˡ x q)
      where
      +-mono-≤ˡ-right : ∀ t {p₁ q₁} → p₁ ≤F q₁ → (p₁ +S t) ≤F (q₁ +S t)
      +-mono-≤ˡ-right t {p₁} {q₁} h = ≤F-respˡ (R.+-comm t p₁) (≤F-respʳ (R.+-comm t q₁) (+-mono-≤ˡ t h))

  dot-line : ∀ k (a b d c : Vec k) r → (∀ j → a j ≃ b j +S (r *S d j)) → a · c ≃ (b · c) +S (r *S (d · c))
  dot-line zero a b d c r e = R.sym (R.trans (R.+-identityˡ _) (R.zeroʳ r))
  dot-line (suc k) a b d c r e = R.trans
    (R.+-cong (R.*-cong (e zero) R.refl)
      (dot-line k (λ j → a (suc j)) (λ j → b (suc j)) (λ j → d (suc j)) (λ j → c (suc j)) r (λ j → e (suc j))))
    (solve 6 (λ x y z u v r → (x :+ r :* y) :* z :+ (u :+ r :* v) := (x :* z :+ u) :+ r :* (y :* z :+ v)) R.refl
      (b zero) (d zero) (c zero) ((λ j → b (suc j)) · (λ j → c (suc j))) ((λ j → d (suc j)) · (λ j → c (suc j))) r)

------------------------------------------------------------------------
-- Sums over the 2^k corners

private
  cons : ∀ {k} → Bool → (Fin k → Bool) → Fin (suc k) → Bool
  cons b σ zero    = b
  cons b σ (suc j) = σ j

  sumB : ∀ k → ((Fin k → Bool) → Cut) → Cut
  sumB zero    g = g (λ ())
  sumB (suc k) g = sumB k (λ σ → g (cons true σ)) + sumB k (λ σ → g (cons false σ))

  sumB-bnd : ∀ k g → (∀ σ → Bnd (g σ)) → Bnd (sumB k g)
  sumB-bnd zero    g b = b (λ ())
  sumB-bnd (suc k) g b = Is-+ (sumB-bnd k _ (λ σ → b (cons true σ))) (sumB-bnd k _ (λ σ → b (cons false σ)))

  sumB-cong : ∀ k g h → (∀ σ → g σ ≈ h σ) → sumB k g ≈ sumB k h
  sumB-cong zero    g h e = e (λ ())
  sumB-cong (suc k) g h e = +-cong (sumB-cong k _ _ (λ σ → e (cons true σ))) (sumB-cong k _ _ (λ σ → e (cons false σ)))

  -- a term below every corner that agrees with σ₀ is below the sum
  pick : ∀ k g (x : Cut) (σ₀ : Fin k → Bool) → (∀ σ → (∀ j → σ j ≡ σ₀ j) → x ≤ᶜ g σ) → x ≤ᶜ sumB k g
  pick zero    g x σ₀ le = le (λ ()) (λ ())
  pick (suc k) g x σ₀ le = side (σ₀ zero) refl
    where
    half : ∀ b → σ₀ zero ≡ b → x ≤ᶜ sumB k (λ σ → g (cons b σ))
    half b e = pick k (λ σ → g (cons b σ)) x (λ j → σ₀ (suc j))
      (λ σ agree → le (cons b σ) (λ { zero → Relation.Binary.PropositionalEquality.Core.sym e ; (suc j) → agree j }))

    side : ∀ b → σ₀ zero ≡ b → x ≤ᶜ sumB (suc k) g
    side true  e = ≤-trans (half true e) ≤-+ʳ
    side false e = ≤-trans (half false e) (≤-trans ≤-+ʳ (≤-reflexive (OmegaSemiring.+-comm A _ _)))

  sumW : ∀ {X : QBS S} k → ((Fin k → Bool) → Hom S X WQ) → Hom S X WQ
  sumW zero    g = g (λ ())
  sumW (suc k) g = addX (sumW k (λ σ → g (cons true σ))) (sumW k (λ σ → g (cons false σ)))

  sumW-at : ∀ {X : QBS S} k (g : (Fin k → Bool) → Hom S X WQ) x →
    map (sumW k g) ⟨$⟩ x ≈ sumB k (λ σ → map (g σ) ⟨$⟩ x)
  sumW-at zero    g x = OmegaSemiring.refl A
  sumW-at (suc k) g x = +-cong (sumW-at k _ x) (sumW-at k _ x)

  ∫-sumW : ∀ {X : QBS S} k p (g : (Fin k → Bool) → Hom S X WQ) →
    ∫ᴹ {X} p (sumW k g) ≈ sumB k (λ σ → ∫ᴹ {X} p (g σ))
  ∫-sumW zero    p g = OmegaSemiring.refl A
  ∫-sumW (suc k) p g = trans (∫ᴹ-addX p _ _) (+-cong (∫-sumW k p _) (∫-sumW k p _))

------------------------------------------------------------------------
-- The family

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  (ρ : Hom S Θ (TQ Ψ)) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

    c : Pt ΘΨ → Vec k
    c p j = atSg (η j) (finη j) p

    am : ℕ → Pt ΘΨ → Sg
    am M p = scaleA M 1S *S atSg A-stat finA p

    ex : ℕ → Vec k → Pt ΘΨ → Sg
    ex M T p = (T · c p) +S -S am M p

    w : ℕ → Vec k → Lik {Θ} {Ψ}
    w M T = weight {Θ} {Ψ} η A-stat finη finA ρ M T

  weight-at : ∀ M T p → map (w M T) ⟨$⟩ p ≈ expW (ex M T p)
  weight-at M T p = trans (expWT-at (test {Θ} {Ψ} η A-stat finη finA ρ M T) finite-test p) (expW-cong value)
    where
    fd = FinT-dotT k T η finη
    fs = FinT-scaleT (scaleA M 1S) finA
    finite-test = FinT-+T fd (FinT-negT fs)

    value : atSg (test {Θ} {Ψ} η A-stat finη finA ρ M T) finite-test p ≃ ex M T p
    value = ≃-trans (atSg-+ fd (FinT-negT fs) p)
      (R.+-cong (atSg-dot k T finη p) (≃-trans (atSg-neg fs p) (R.-‿cong (atSg-scale (scaleA M 1S) finA p))))

  private
    at : ℕ → Pt Θ → Vec k → Hom S Ψ WQ
    at M θ T = fixH {Θ} {Ψ} θ (w M T)

    z-at : ∀ M T θ → Z {Θ} {Ψ} η A-stat finη finA ρ M T θ ≈ ∫ᴹ {Ψ} (map ρ ⟨$⟩ θ) (at M θ T)
    z-at M T θ = marg-at {Θ} {Ψ} ρ (w M T) θ

  -- a bound of the integrands is a bound of the integrals
  mix : ∀ M θ (a b : Cut) T₀ T₁ T₂ →
    (∀ ψ → (map (w M T₁) ⟨$⟩ (θ , ψ)) ≤ᶜ ((a * (map (w M T₀) ⟨$⟩ (θ , ψ))) + (b * (map (w M T₂) ⟨$⟩ (θ , ψ))))) →
    Z {Θ} {Ψ} η A-stat finη finA ρ M T₁ θ ≤ᶜ ((a * Z {Θ} {Ψ} η A-stat finη finA ρ M T₀ θ) + (b * Z {Θ} {Ψ} η A-stat finη finA ρ M T₂ θ))
  mix M θ a b T₀ T₁ T₂ le = ≤-trans (≤-reflexive (z-at M T₁ θ))
    (≤-trans (∫ᴹ-≤ {Ψ} p (at M θ T₁) (addX (mulH {Ψ} (constW {Ψ} a) (at M θ T₀)) (mulH {Ψ} (constW {Ψ} b) (at M θ T₂))) le)
      (≤-reflexive (trans (∫ᴹ-addX p _ _) (+-cong
        (trans (cmul {Ψ} p a (at M θ T₀)) (*-cong (OmegaSemiring.refl A) (sym (z-at M T₀ θ))))
        (trans (cmul {Ψ} p b (at M θ T₂)) (*-cong (OmegaSemiring.refl A) (sym (z-at M T₂ θ))))))))
    where
    p = map ρ ⟨$⟩ θ

  private
    corner-side : ∀ {x} → (0S ≤S x) ⊎ (x ≤S 0S) → Bool
    corner-side (inj₁ _) = true
    corner-side (inj₂ _) = false

    corner-le : ∀ {x T h R T′} (d : (0S ≤S x) ⊎ (x ≤S 0S)) → ∣ h ∣ ≤F R → T′ ≃ T +S h →
      (T′ *S x) ≤F ((T +S sign (corner-side d) R) *S x)
    corner-le (inj₁ 0≤x) h≤R e = ≤F-respˡ (R.*-cong (R.sym e) R.refl) (Arith.above (ofS 0≤x) h≤R)
    corner-le (inj₂ x≤0) h≤R e = ≤F-respˡ (R.*-cong (R.sym e) R.refl) (Arith.below (ofS x≤0) h≤R)

  corners : ℕ → Pt Θ → Vec k → Sg → Cut
  corners M θ T R = sumB k (λ σ → Z {Θ} {Ψ} η A-stat finη finA ρ M (shift T R σ) θ)

  corners-bnd : ∀ M θ T R → CornerFinite {Θ} {Ψ} η A-stat finη finA ρ M θ T R → Bnd (corners M θ T R)
  corners-bnd M θ T R = sumB-bnd k (λ σ → Z {Θ} {Ψ} η A-stat finη finA ρ M (shift T R σ) θ)

  -- every point of the box is below the corners
  box : ∀ M θ T R (h T′ : Vec k) → (∀ j → ∣ h j ∣ ≤F R) → (∀ j → T′ j ≃ T j +S h j) → Z {Θ} {Ψ} η A-stat finη finA ρ M T′ θ ≤ᶜ corners M θ T R
  box M θ T R h T′ small e = ≤-trans (≤-reflexive (z-at M T′ θ))
    (≤-trans (∫ᴹ-≤ {Ψ} p (at M θ T′) (sumW k (λ σ → at M θ (shift T R σ))) pointwise)
      (≤-reflexive (trans (∫-sumW k p (λ σ → at M θ (shift T R σ)))
        (sumB-cong k _ _ (λ σ → sym (z-at M (shift T R σ) θ))))))
    where
    p = map ρ ⟨$⟩ θ

    pointwise : ∀ ψ → (map (at M θ T′) ⟨$⟩ ψ) ≤ᶜ (map (sumW k (λ σ → at M θ (shift T R σ))) ⟨$⟩ ψ)
    pointwise ψ = ≤-trans (pick k (λ σ → map (w M (shift T R σ)) ⟨$⟩ (θ , ψ)) (map (w M T′) ⟨$⟩ (θ , ψ))
        (λ j → corner-side (side j)) below-corner)
      (≤-reflexive (sym (sumW-at k (λ σ → at M θ (shift T R σ)) ψ)))
      where
      side : ∀ j → (0S ≤S c (θ , ψ) j) ⊎ (c (θ , ψ) j ≤S 0S)
      side j = ≤S-total 0S (c (θ , ψ) j)

      below-corner : ∀ σ → (∀ j → σ j ≡ corner-side (side j)) →
        (map (w M T′) ⟨$⟩ (θ , ψ)) ≤ᶜ (map (w M (shift T R σ)) ⟨$⟩ (θ , ψ))
      below-corner σ agree = ≤-trans (≤-reflexive (weight-at M T′ (θ , ψ)))
        (≤-trans (expW-mono (toS exponents)) (≤-reflexive (sym (weight-at M (shift T R σ) (θ , ψ)))))
        where
        per : ∀ j → (T′ j *S c (θ , ψ) j) ≤F (shift T R σ j *S c (θ , ψ) j)
        per j = Relation.Binary.PropositionalEquality.Core.subst
          (λ b → (T′ j *S c (θ , ψ) j) ≤F ((T j +S sign b R) *S c (θ , ψ) j))
          (Relation.Binary.PropositionalEquality.Core.sym (agree j)) (corner-le (side j) (small j) (e j))

        exponents : ex M T′ (θ , ψ) ≤F ex M (shift T R σ) (θ , ψ)
        exponents = ≤F-respˡ (R.+-comm (-S am M (θ , ψ)) (T′ · c (θ , ψ)))
          (≤F-respʳ (R.+-comm (-S am M (θ , ψ)) (shift T R σ · c (θ , ψ)))
            (+-mono-≤ˡ (-S am M (θ , ψ)) (dot-le k T′ (shift T R σ) (c (θ , ψ)) per)))

  -- the integrand at T₀ + r g between those at T₀ and at T₀ + g
  module _ (M : ℕ) (θ : Pt Θ) (n : ℕ) (r Y q c₀ : Sg) (0≤r : 0S ≤F r) (r≤1 : r ≤F 1S)
    (rY : (r *S Y) ≤F Arith.b n) (reach : ((c₀ +S -S q) +S (r *S Y)) ≤F Y) where

    open Constants n using (β; u)

    ratio : ∀ (T₀ g T₁ T₂ : Vec k) → (∀ j → T₁ j ≃ T₀ j +S (r *S g j)) → (∀ j → T₂ j ≃ T₀ j +S g j) →
      Z {Θ} {Ψ} η A-stat finη finA ρ M T₁ θ ≤ᶜ ((u * Z {Θ} {Ψ} η A-stat finη finA ρ M T₀ θ) + (expW (q +S -S c₀) * Z {Θ} {Ψ} η A-stat finη finA ρ M T₂ θ))
    ratio T₀ g T₁ T₂ e₁ e₂ = mix M θ u (expW (q +S -S c₀)) T₀ T₁ T₂ pointwise
      where
      pointwise : ∀ ψ → (map (w M T₁) ⟨$⟩ (θ , ψ)) ≤ᶜ
        ((u * (map (w M T₀) ⟨$⟩ (θ , ψ))) + (expW (q +S -S c₀) * (map (w M T₂) ⟨$⟩ (θ , ψ))))
      pointwise ψ = cases (≤S-total d Y)
        where
        cp : Vec k
        cp = c (θ , ψ)

        d E₀ a : Sg
        d  = g · cp
        a  = am M (θ , ψ)
        E₀ = ex M T₀ (θ , ψ)

        near : ex M T₁ (θ , ψ) ≃ E₀ +S (r *S d)
        near = R.trans (R.+-cong (dot-line k T₁ T₀ g cp r e₁) R.refl)
          (solve 3 (λ x y a → (x :+ y) :+ (:- a) := (x :+ (:- a)) :+ y) R.refl (T₀ · cp) (r *S d) a)

        whole : ex M T₂ (θ , ψ) ≃ E₀ +S d
        whole = R.trans (R.+-cong (dot-line k T₂ T₀ g cp 1S (λ j → R.trans (e₂ j)
            (R.+-cong R.refl (R.sym (R.*-identityˡ (g j)))))) R.refl)
          (R.trans (R.+-cong (R.+-cong R.refl (R.*-identityˡ d)) R.refl)
            (solve 3 (λ x y a → (x :+ y) :+ (:- a) := (x :+ (:- a)) :+ y) R.refl (T₀ · cp) d a))

        step : ∀ s T E → ex M T (θ , ψ) ≃ E → ex M T₁ (θ , ψ) ≤F (s +S E) →
          (map (w M T₁) ⟨$⟩ (θ , ψ)) ≤ᶜ (expW s * (map (w M T) ⟨$⟩ (θ , ψ)))
        step s T E eq le = ≤-trans (≤-reflexive (weight-at M T₁ (θ , ψ)))
          (≤-trans (expW-mono (toS le)) (≤-reflexive (trans (expW-+ s E)
            (*-cong (OmegaSemiring.refl A) (trans (expW-cong (≃-sym eq)) (sym (weight-at M T (θ , ψ))))))))

        cases : (d ≤S Y) ⊎ (Y ≤S d) → (map (w M T₁) ⟨$⟩ (θ , ψ)) ≤ᶜ
          ((u * (map (w M T₀) ⟨$⟩ (θ , ψ))) + (expW (q +S -S c₀) * (map (w M T₂) ⟨$⟩ (θ , ψ))))
        cases (inj₁ d≤Y) = ≤-trans (step β T₀ E₀ R.refl
          (≤F-respˡ (R.sym near) (Arith.near-exponent 0≤r (ofS d≤Y) rY))) ≤-+ʳ
        cases (inj₂ Y≤d) = ≤-trans (step (q +S -S c₀) T₂ (E₀ +S d) whole
            (≤F-respˡ (R.sym near) (≤F-respʳ (R.+-cong flip R.refl) (Arith.far-exponent r≤1 (ofS Y≤d) reach))))
          (≤-trans ≤-+ʳ (≤-reflexive (OmegaSemiring.+-comm A _ _)))
          where
          flip : -S (c₀ +S -S q) ≃ q +S -S c₀
          flip = solve 2 (λ c q → :- (c :+ (:- q)) := q :+ (:- c)) R.refl c₀ q

