{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of B9a (Stats.Pairs.LossStatements) can be met.  Take
-- any prior π and base ν of mass 1, data independent of θ (p = 1,
-- C = 1), a head r θ x = b x for any b, and g = −(b x₁ + b x₂).
--
--   loss        Loss: e^{g} m_p = m_q, and λ = 0
--   pair-loss   PairLoss 0
--   sizes       the conclusion of B9a, with κ = 0
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.LossExample (lem₁ : LEM₁) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-identityˡ;
  *-identityʳ; ≤-refl; ≤-trans; ≤-reflexive; +-mono; 0-least; commutativeSemiring)
open Bounded A using (Sg; _≃_; _+S_; -S_; 0S; 1S; finite; ≃-sym)
open Sg
open SubSemiring finite using (Is-1; Is-+)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (intL-pt; cmul)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; _∘T_)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+)
open SignedExpect lem₁ using (Int; Ex)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-stable; ≤S⇒≯S)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageFreeBase lem₁ renaming (val-+ to valᵗ-+; val-* to valᵗ-*)
open import Stats.Pairs.LossStatements lem₁
open import Stats.Pairs.LossBase lem₁ using (four)
open import Stats.Pairs.LossPairs lem₁
open import Stats.Pairs.LossTheorem lem₁
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (≤-respˡ-≈; ≤-respʳ-≈; -‿inverseʳ)

private
  low : (-S 1S) ≤S 0S
  low = ≤S-intro (+-mono ≤-refl 0-least)

  high : 0S ≤S 1S
  high = ≤S-intro (+-mono 0-least ≤-refl)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D))
         (π-mass : ∫ᴹ {Θ} π (constW {Θ} 1#) ≈ 1#) (ν-mass : ∫ᴹ {D} ν (constW {D} 1#) ≈ 1#)
         (b : SgT D) (finb : FinT b) where

  private
    XD : QBS S
    XD = DN {Θ} {D} 2

  p : Hom S (_×Q_ S Θ D) WQ
  p = constW {_×Q_ S Θ D} 1#

  r : SgT (_×Q_ S Θ D)
  r = b ∘T sndQ S

  finr : FinT r
  finr (_ , x) = finb x

  g : SgT XD
  g = -T ((b ∘T fstQ S) +T (b ∘T (_∘H_ S (fstQ S) (sndQ S))))

  fing : FinT g
  fing (x₁ , x₂ , _) = Is-+ (proj₂ (finb x₁)) (proj₂ (finb x₂)) , Is-+ (proj₁ (finb x₁)) (proj₁ (finb x₂))

  private
    λ≃0 : ∀ θ x₁ x₂ → lam₂ π ν p r finr g fing θ x₁ x₂ ≃ 0S
    λ≃0 θ x₁ x₂ = -‿inverseʳ (atSg b finb x₁ +S atSg b finb x₂)

    evidence : ∀ (xs : Pt XD) → expW (atSg g fing xs) * (map (mp π ν p r finr 2) ⟨$⟩ xs)
                                  ≈ map (mq π ν p r finr 2) ⟨$⟩ xs
    evidence xs@(x₁ , x₂ , _) = trans (*-cong refl (intL-pt {Θ} {XD} π (tens p 2) xs))
      (trans (sym (cmul π (expW G) (fixH₂ {Θ} {XD} xs (tens p 2))))
        (trans (∫ᴹ-cong {Θ} π {mulH {Θ} (constW {Θ} (expW G)) (fixH₂ {Θ} {XD} xs (tens p 2))}
                  {fixH₂ {Θ} {XD} xs (tens (q π ν p r finr) 2)} pointwise)
          (sym (intL-pt {Θ} {XD} π (tens (q π ν p r finr) 2) xs))))
      where
      G a₁ a₂ : Sg
      G = atSg g fing xs
      a₁ = atSg b finb x₁
      a₂ = atSg b finb x₂

      split : expW G ≈ expW (-S a₁) * expW (-S a₂)
      split = trans (ExpWeight.expW-cong lem₁ {G} {(-S a₁) +S (-S a₂)}
                       (Bounded.mk≃ 0# (SubSemiring.Is-0 finite) refl))
                (expW-+ (-S a₁) (-S a₂))

      pointwise : ∀ θ → expW G * (1# * (1# * 1#)) ≈ (1# * expW (-S a₁)) * ((1# * expW (-S a₂)) * 1#)
      pointwise θ = trans (*-cong split refl)
        (solve 2 (λ u v → (u :* v) :* (con 1 :* (con 1 :* con 1)) := (con 1 :* u) :* ((con 1 :* v) :* con 1)) refl
           (expW (-S a₁)) (expW (-S a₂)))

  loss : Loss π ν p r finr g fing 1#
  loss = record
    { π-mass = π-mass
    ; p-mass = λ _ → ν-mass
    ; C-finite = Is-1
    ; dominated = λ _ _ _ → ≤-reflexive (sym (*-identityˡ 1#))
    ; evidence = evidence
    ; small = λ θ x₁ x₂ →
        ≤S-stable (≤-respʳ-≈ (≃-sym {lam₂ π ν p r finr g fing θ x₁ x₂} {0S} (λ≃0 θ x₁ x₂)) (≤S⇒≯S low)) ,
        ≤S-stable (≤-respˡ-≈ (≃-sym {lam₂ π ν p r finr g fing θ x₁ x₂} {0S} (λ≃0 θ x₁ x₂)) (≤S⇒≯S high))
    }

  pair-loss : PairLoss π ν p r finr g fing 0S
  pair-loss = klC-int , ≤S-stable (≤-respˡ-≈ (sym-S (klC-E klC-int)) below)
    where
    open Model π ν p r finr g fing loss using (J; J-mass; XN; Λ; Λ-int; klC-int; klC-E; c; c≃t; t; t-pt)
    open Expect J J-mass

    zero-pt : ∀ z → val Λ z ≤S val (κᵗ 0S) z
    zero-pt z@(θ , x₁ , x₂ , _) = ≤S-stable (≤-respˡ-≈ (sym-S left) (≤-respʳ-≈ (sym-S (val-κ 0S z)) (≤S⇒≯S zero≤)))
      where
      left : val Λ z ≃ 0S
      left = trans-S (trans-S {val Λ z} {c z} {t z} (Bounded.mk≃ 0# (SubSemiring.Is-0 finite) refl) (c≃t z))
               (trans-S (t-pt θ x₁ x₂) (λ≃0 θ x₁ x₂))
      zero≤ : 0S ≤S 0S
      zero≤ = ≤S-intro ≤-refl

    below : E Λ Λ-int ≤F 0S
    below = ≤-respʳ-≈ (E-κ 0S (int-κ 0S)) (≤S⇒≯S (E-mono Λ (κᵗ 0S) Λ-int (int-κ 0S) zero-pt))

  -- the conclusion of B9a here
  sizes = loss-sizes π ν p r finr g fing 1# loss 0S pair-loss
