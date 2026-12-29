{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The integral over an unbounded nuisance is continuous in T.  The proof
-- has the type of the same name in Stats.Pairs.UnboundedStatements:
--
--   corner-continuous   Z finite at the corners of a box around T and
--                       positive at T: log Z is continuous at T
--
-- No derivatives and no dominated convergence.  Write T′ = T + r h with
-- ∣h∣ ≤ R, v = e^{-(2n+2)} and u = e^{1/(2n+2)}.  Pointwise in ψ, with
-- d = ⟨h , η⟩ and any Y,
--
--   e^{E + r d} ≤ e^{rY} e^{E} + e^{-(1-r)Y} e^{E + d}
--
-- (split on d ≤ Y), and e^{E + d} is at most the sum of its values at
-- the corners, whose integrals sum to C.  With Y large and r small this
-- gives Z T′ ≤ u Z T + v Z T; the same from T′ back to T, the third
-- point T′ - h being in the box, gives Z T ≤ u Z T′ + v Z T.  Each makes
-- one Z at most u² times the other (UAT.Pairs.UnboundedArithmetic).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.UnboundedContinuous (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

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

open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; finite; Bnd; _−_[_,_])
open OmegaSemiring A
  using (_≈_; _+_; _*_; 0#; 1#; sym; trans; +-cong; *-cong; +-identityʳ; +-identityˡ; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ;
         *-assoc; *-comm; distribˡ; distribʳ; ≤-refl; ≤-trans; ≤-reflexive; ≤-+ʳ; +-mono; *-mono)
  renaming (_≤_ to _≤ᶜ_)
open SubSemiring finite using (Is-1; Is-+; Is-*)
open SgLinAlg signedRing using (Vec)
open ExpWeight lem₁ using (expW; expW-+; expW-cong; expW-fin)
open SFinite (lemOf lem₁) using (TQ)
open SignedLog lem₁ using (PosQ; PosQ-one)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open NuisanceStatements lem₁ using (Pt; Positive)
open SignedInstance lem₁ using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-trans to ≤F-trans; ≤-refl to ≤F-refl; <⇒≤ to <⇒≤F; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+]; 1/[1+]≤1)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; :-_; _:*_; _:=_)

import UAT.Pairs.UnboundedArithmetic F L as Arith
open import Stats.Pairs.Affine lem₁ using (_≤1/_)
open import Stats.Pairs.AlmostMarginalBounded lem₁ using (logs-within)
open import Stats.Pairs.UnboundedStatements lem₁
open import Stats.Pairs.UnboundedWeights lem₁
open import Stats.Pairs.UnboundedFamily lem₁

private
  module R = CommutativeRing signedRing
  module RP = Algebra.Properties.Ring R.ring

  minus-one : ∀ x → (-S 1S) *S x ≃ -S x
  minus-one x = R.trans (R.sym (RP.-‿distribˡ-* 1S x)) (R.-‿cong (R.*-identityˡ x))

  back : ∀ t t′ r h → t′ ≃ t +S (r *S h) → t ≃ t′ +S (r *S (-S h))
  back t t′ r h e = R.sym (R.trans (R.+-cong e R.refl)
    (solve 3 (λ t r h → (t :+ r :* h) :+ r :* (:- h) := t) R.refl t r h))

  third : ∀ t t′ r h → t′ ≃ t +S (r *S h) → t +S ((r +S -S 1S) *S h) ≃ t′ +S (-S h)
  third t t′ r h e = R.sym (R.trans (R.+-cong e R.refl)
    (R.trans (solve 3 (λ t r h → (t :+ r :* h) :+ (:- h) := t :+ (r :* h :+ (:- h))) R.refl t r h)
      (R.+-cong R.refl (R.sym (R.trans (R.distribʳ h r (-S 1S)) (R.+-cong R.refl (minus-one h)))))))

  opposite : ∀ r h R → 0S ≤F r → r ≤F 1S → ∣ h ∣ ≤F R → ∣ (r +S -S 1S) *S h ∣ ≤F R
  opposite r h R = Arith.opposite {r} {h} {R}

  restore : ∀ q c → (q +S -S c) +S c ≃ q
  restore q c = solve 2 (λ q c → (q :+ (:- c)) :+ c := q) R.refl q c

-- over variables, so that nothing unfolds the integrals
private
  chain : ∀ (d a : Sg) n → ∣ d ∣ ≤F a → a ≤F 1/[1+ n ] → d ≤1/ n
  chain d a n h s = ≤F-trans h s

  log-close : ∀ (x y : Cut) (px : Positive x) (py : Positive y) (a : Sg) n →
    x ≤ᶜ (expW a * y) → y ≤ᶜ (expW a * x) → a ≤F 1/[1+ n ] → (logOf x px +S -S logOf y py) ≤1/ n
  log-close x y px py a n up down small = chain (logOf x px +S -S logOf y py) a n
    (logs-within x y (logOf x px) (logOf y py) a (exp-logOf x px) (exp-logOf y py) up down) small

------------------------------------------------------------------------
-- The theorem

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  (ρ : Hom S Θ (TQ Ψ)) where

  private
    module At (M : ℕ) (θ : Pt Θ) (T : Vec k) (R : Sg) (0<R : 0S <S R)
      (corner-fin : CornerFinite {Θ} {Ψ} η A-stat finη finA ρ M θ T R) (pos : PosQ (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ)) where

      C : Cut
      C = corners η A-stat finη finA ρ M θ T R

      fC : Bnd C
      fC = corners-bnd η A-stat finη finA ρ M θ T R corner-fin

      below-C : ∀ {x} → x ≤ᶜ C → Bnd x
      below-C le = proj₁ fC , ≤-trans le (proj₂ fC)

      0≤R : 0S ≤F R
      0≤R = <⇒≤F 0<R

      zero-small : Fin k → ∣ 0S ∣ ≤F R
      zero-small j = ≈0⇒∣∣≤ R.refl 0≤R

      finT : Bnd (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ)
      finT = below-C (box η A-stat finη finA ρ M θ T R (λ _ → 0S) T zero-small (λ j → R.sym (R.+-identityʳ (T j))))

      l : Sg
      l = logOf (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ) (pos , finT)

      l-at : expW l ≈ (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ)
      l-at = exp-logOf (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ) (pos , finT)

      C+ : Cut
      C+ = C + 1#

      pC : PosQ C+
      pC = let q , 0<q , m = PosQ-one in
        q , 0<q , _⊑_.ap (≤-trans ≤-+ʳ (≤-reflexive (OmegaSemiring.+-comm A 1# C))) q m

      c₀ : Sg
      c₀ = logOf C+ (pC , Is-+ fC Is-1)

      c-at : expW c₀ ≈ C+
      c-at = exp-logOf C+ (pC , Is-+ fC Is-1)

      close : ∀ n → Σ[ δ ∈ ℕ ] Within {Θ} {Ψ} η A-stat finη finA ρ M θ T (pos , finT) n δ
      close n = δ , at-point
        where
        open Constants n using (β; u; v; fu; fv; upper; lower; lower-pos)

        q : Sg
        q = l +S -S (Arith.steps n)

        scale = Arith.scales isArchimedean n (c₀ +S -S q)

        Y : Sg
        Y = proj₁ scale

        m : ℕ
        m = proj₁ (proj₂ scale)

        r : Sg
        r = 1/[1+ m ]

        0≤r : 0S ≤F r
        0≤r = 0≤1/[1+] m

        r≤1 : r ≤F 1S
        r≤1 = 1/[1+]≤1 m

        within = Arith.reached isArchimedean R 0<R m

        δ : ℕ
        δ = proj₁ within

        -- the far term is at most v (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ)
        far : ∀ x → x ≤ᶜ C → (expW (q +S -S c₀) * x) ≤ᶜ (v * (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ))
        far x le = ≤-trans (*-mono (expW (q +S -S c₀)) (≤-trans le (≤-trans ≤-+ʳ (≤-reflexive (sym c-at)))))
          (≤-reflexive (trans (sym (expW-+ (q +S -S c₀) c₀))
            (trans (expW-cong {(q +S -S c₀) +S c₀} {q} (restore q c₀))
              (trans (expW-+ l (-S (Arith.steps n))) (trans (*-cong l-at (OmegaSemiring.refl A)) (*-comm (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ) v))))))

        -- from T₀ to T₁ = T₀ + r g, with the third point T₂ = T₀ + g in the box
        both : ∀ (T₀ g T₁ T₂ h′ : Vec k) → (∀ j → T₁ j ≃ T₀ j +S (r *S g j)) → (∀ j → T₂ j ≃ T₀ j +S g j) →
          (∀ j → ∣ h′ j ∣ ≤F R) → (∀ j → T₂ j ≃ T j +S h′ j) →
          Z {Θ} {Ψ} η A-stat finη finA ρ M T₁ θ ≤ᶜ ((u * Z {Θ} {Ψ} η A-stat finη finA ρ M T₀ θ) + (v * Z {Θ} {Ψ} η A-stat finη finA ρ M T θ))
        both T₀ g T₁ T₂ h′ e₁ e₂ small e = ≤-trans
          (ratio η A-stat finη finA ρ M θ n r Y q c₀ 0≤r r≤1 (proj₁ (proj₂ (proj₂ scale)))
            (proj₂ (proj₂ (proj₂ scale))) T₀ g T₁ T₂ e₁ e₂)
          (+-mono ≤-refl (far (Z {Θ} {Ψ} η A-stat finη finA ρ M T₂ θ) (box η A-stat finη finA ρ M θ T R h′ T₂ small e)))

        at-point : Within {Θ} {Ψ} η A-stat finη finA ρ M θ T (pos , finT) n δ
        at-point T′ nearby = p′ , log-close (Z {Θ} {Ψ} η A-stat finη finA ρ M T′ θ) (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ) p′ (pos , finT) (β +S β) n up down
          (Arith.halves n)
          where
          got : ∀ j → Σ[ h ∈ Sg ] ((∣ h ∣ ≤F R) × (r *S h ≃ T′ j +S -S T j))
          got j = proj₂ within (T′ j +S -S T j) (nearby j)

          h : Vec k
          h j = proj₁ (got j)

          h≤R : ∀ j → ∣ h j ∣ ≤F R
          h≤R j = proj₁ (proj₂ (got j))

          moved : ∀ j → T′ j ≃ T j +S (r *S h j)
          moved j = R.sym (R.trans (R.+-cong R.refl (proj₂ (proj₂ (got j))))
            (solve 2 (λ a b → a :+ (b :+ (:- a)) := b) R.refl (T j) (T′ j)))

          T+ T- : Vec k
          T+ j = T j +S h j
          T- j = T j +S ((r +S -S 1S) *S h j)

          up-v : Z {Θ} {Ψ} η A-stat finη finA ρ M T′ θ ≤ᶜ ((u * Z {Θ} {Ψ} η A-stat finη finA ρ M T θ) + (v * Z {Θ} {Ψ} η A-stat finη finA ρ M T θ))
          up-v = both T h T′ T+ h moved (λ _ → R.refl) h≤R (λ _ → R.refl)

          down-v : Z {Θ} {Ψ} η A-stat finη finA ρ M T θ ≤ᶜ ((u * Z {Θ} {Ψ} η A-stat finη finA ρ M T′ θ) + (v * Z {Θ} {Ψ} η A-stat finη finA ρ M T θ))
          down-v = both T′ (λ j → -S h j) T T- (λ j → (r +S -S 1S) *S h j)
            (λ j → back (T j) (T′ j) r (h j) (moved j)) (λ j → third (T j) (T′ j) r (h j) (moved j))
            (λ j → opposite r (h j) R 0≤r r≤1 (h≤R j)) (λ _ → R.refl)

          up : Z {Θ} {Ψ} η A-stat finη finA ρ M T′ θ ≤ᶜ (expW (β +S β) * (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ))
          up = upper up-v

          down : (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ) ≤ᶜ (expW (β +S β) * Z {Θ} {Ψ} η A-stat finη finA ρ M T′ θ)
          down = lower {Z {Θ} {Ψ} η A-stat finη finA ρ M T′ θ} {(Z {Θ} {Ψ} η A-stat finη finA ρ M T θ)} pos finT down-v

          p′ : Positive (Z {Θ} {Ψ} η A-stat finη finA ρ M T′ θ)
          p′ = lower-pos {Z {Θ} {Ψ} η A-stat finη finA ρ M T′ θ} {(Z {Θ} {Ψ} η A-stat finη finA ρ M T θ)} pos finT down-v ,
            (proj₁ ff , ≤-trans up (proj₂ ff))
            where
            ff : Bnd (expW (β +S β) * (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ))
            ff = Is-* (expW-fin (β +S β)) finT

  abstract
    corner-continuous : CornerContinuous {Θ} {Ψ} η A-stat finη finA ρ
    corner-continuous M θ T R 0<R corner-fin pos = A.finT , A.close
      where module A = At M θ T R 0<R corner-fin pos
