{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The model of Stats.Pairs.HiddenExampleModel, for data with a statistic t:
--
--   marginals   ℓᶻ at the pool is a log marginal likelihood (Marginals)
--   minimal     and, since 3 > 2 · 1, the ratio of the two marginal
--               likelihoods determines the sum: StrongMinimal ℓ (1 + 1) 1
--
-- Route for minimal.  With h more in the sum, the exponent at θ = 3 grows
-- by at least 6h at both ψ, and that at θ = 1 by at most 4h, so the log
-- ratio grows by at least 2h.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HiddenExampleMinimal (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; 0#; 1#; refl; sym; trans; +-cong; +-identityʳ; ≤-trans; ≤-reflexive; ≤-+ʳ; +-mono; distribˡ)
  renaming (_+_ to _⊕_; _*_ to _·ᶜ_; _≤_ to _≤ᶜ_)
open Bounded A using (Sg; finite; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; mk≃)
open SubSemiring finite using (Is-0; Is-1; Is-+)
open SgLinAlg signedRing using (Vec; _≈V_; _·_; Σ-cong)
open ExpFamAlg signedRing using (sumV; scaleA)
open ExpWeight lem₁ using (expW; atSg; expW-+; expW-cong; expW-pos; expW-fin)
open ExpSieve lem₁ using (expW-mono)
open ExpFamilyKL lem₁ using (expW-logS)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open SignedLog lem₁ using (PosQ; logS)
open SignedOrderTotal lem₁ using (≤S-stable) renaming (_<S_ to _<F_)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SignedTest lem₁ using (SgT; FinT; FinTs; _+T_; _*T_; fromW; FinT-+T)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior)
open BoolOn S using (BoolQ; trueQ; falseQ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open _⊑_ using (ap)
open IsOrderedHeytingField F using (0<1; <⇒≤; <-trans; +-mono-<; <-respˡ-≈; <-respʳ-≈) renaming (_≤_ to _≤F_; ≤-refl to ≤F-refl;
  ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; 0≤+0≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; ∣∣≤-upper; 0≤*0≤; ∣x-y∣≈∣y-x∣)
import Data.Real.Abstract.Solver.Ring
open Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_)

open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.ConverseStatements lem₁ using (ψ-test)
open import Stats.Pairs.GaussNuisanceStatements lem₁ using (FinT-*T)
open import Stats.Pairs.ProperPriors lem₁ using (likelihood-at)
open import Stats.Pairs.HiddenStatements lem₁ using (Marginals; StrongMinimal)
open import Stats.Pairs.HiddenSums lem₁ using (exponent-is)
open import Stats.Pairs.AlmostMarginalBounded lem₁ using (logs-upper)

private
  module R = CommutativeRing signedRing

open import Stats.Pairs.HiddenExampleModel lem₁

------------------------------------------------------------------------
-- h · 4 − h · 6 = −(h + h).  Over any ring: at signed values the solver
-- does not finish

module Identity {a ℓ₁} (K : CommutativeRing a ℓ₁) where

  private
    module K = CommutativeRing K
    module Sv = Data.Real.Abstract.Solver.Ring K
  open K using () renaming (_≈_ to _~_; _+_ to _⊞_; _*_ to _⊠_; -_ to ⊟_; 1# to u)

  private
    ring : ∀ h o →
      (⊟ (h ⊠ ((o ⊞ o ⊞ o) ⊞ (o ⊞ o ⊞ o))) ⊞ (h ⊠ ((o ⊞ o) ⊞ (o ⊞ o)))) ~ (⊟ (h ⊠ (o ⊞ o)))
    ring = Sv.solve 2 (λ h o → (Sv.:- (h Sv.:* ((o Sv.:+ o Sv.:+ o) Sv.:+ (o Sv.:+ o Sv.:+ o))))
      Sv.:+ (h Sv.:* ((o Sv.:+ o) Sv.:+ (o Sv.:+ o))) Sv.:= Sv.:- (h Sv.:* (o Sv.:+ o))) K.refl

  abstract
    two-h : ∀ h → (⊟ (h ⊠ ((u ⊞ u ⊞ u) ⊞ (u ⊞ u ⊞ u))) ⊞ (h ⊠ ((u ⊞ u) ⊞ (u ⊞ u)))) ~ (⊟ (h ⊞ h))
    two-h h = K.trans (ring h u) (K.-‿cong (K.trans (K.distribˡ h u u)
      (K.+-cong (K.*-identityʳ h) (K.*-identityʳ h))))

------------------------------------------------------------------------
-- for data with the statistic t

module _ {δ} {D : Set δ} (t : D → Vec 1) where

  private
    sum : ∀ {N} → (Fin N → D) → Vec 1
    sum xs = sumV (λ m → t (xs m))

  ℓ : ∀ {N} → (Fin N → D) → Fin 2 → Sg
  ℓ {N} xs i = ℓᶻ N (sum xs) i

  marginals : ∀ {N} → Marginals η A-stat finη finA ρ α t (ℓ {N})
  marginals {N} xs i = trans (∫-pairPrior {BoolQ} trueQ falseQ _)
    (trans (+-cong (at trueQ) (at falseQ)) (sym (ℓᶻ-at N (sum xs) i)))
    where
    at : ∀ ψ → map (likelihood {BoolQ} (η i) (A-stat i) (finη i) (finA i) t (ρ i) xs) ⟨$⟩ ψ ≈ expW (E N (sum xs) i ψ)
    at ψ = trans (likelihood-at {BoolQ} (η i) (A-stat i) (finη i) (finA i) t (ρ i) xs ψ)
      (expW-cong (E-dot N (sum xs) i ψ))

------------------------------------------------------------------------
-- minimality

  private
    module Shift (M : ℕ) (xs ys : Fin M → D) where

      zx zy : Vec 1
      zx = sum xs
      zy = sum ys

      h : Sg
      h = zy zero +S -S zx zero

      abstract
        shift : ∀ i ψ → E M zy i ψ ≃ (E M zx i ψ +S (h *S ηv i ψ))
        shift i ψ = R.trans (R.trans (E-is M zy i ψ) (R.+-cong (R.+-identityʳ _) R.refl)) (R.trans
          (solve 4 (λ u v e o → ((v :* e) :+ o) := (((u :* e) :+ o) :+ ((v :+ (:- u)) :* e)))
            R.refl (zx zero) (zy zero) (ηv i ψ) (-S offs M i ψ))
          (R.+-cong (R.sym (R.trans (E-is M zx i ψ) (R.+-cong (R.+-identityʳ _) R.refl))) R.refl))

        module _ (0≤h : 0S ≤F h) where

          -- at θ = 3 the exponent grows by at least 6h
          steep : ∀ ψ → E M zx (suc zero) ψ ≤F (-S (h *S six) +S E M zy (suc zero) ψ)
          steep ψ = ≤F-respˡ (solve 2 (λ e u → (e :+ (:- u)) :+ u := e) R.refl ex u)
            (≤F-respʳ (R.trans (solve 3 (λ e u v → (e :+ (:- u)) :+ v := (:- u) :+ (e :+ v)) R.refl ex u v)
                         (R.+-cong R.refl (R.sym (shift (suc zero) ψ))))
              (+-mono-≤ˡ (ex +S -S u) u≤v))
            where
            ex = E M zx (suc zero) ψ
            u = h *S six
            v = h *S ηv (suc zero) ψ

            u≤v : u ≤F v
            u≤v = ≤F-respˡ (R.*-comm six h) (≤F-respʳ (R.*-comm _ h) (*-mono-≤-nonneg 0≤h (six≤η ψ)))

          -- at θ = 1 by at most 4h
          shallow : ∀ ψ → E M zy zero ψ ≤F ((h *S four) +S E M zx zero ψ)
          shallow ψ = ≤F-respˡ (R.sym (shift zero ψ)) (≤F-respʳ (R.+-comm _ _) (+-mono-≤ˡ (E M zx zero ψ) v≤u))
            where
            v≤u : (h *S ηv zero ψ) ≤F (h *S four)
            v≤u = ≤F-respˡ (R.*-comm _ h) (≤F-respʳ (R.*-comm four h) (*-mono-≤-nonneg 0≤h (η≤four ψ)))

  private
    abstract
      -- the sum of ys exceeds that of xs by at most 1
      one-sided : ∀ {M} (xs ys : Fin M → D) →
        ∣ (ℓ xs (suc zero) +S -S ℓ xs zero) +S -S (ℓ ys (suc zero) +S -S ℓ ys zero) ∣ ≤F (1S +S 1S) →
        (sum ys zero +S -S sum xs zero) ≤F 1S
      one-sided {M} xs ys near 1<h = both (+-mono-<2 1<h)
        where
        open Shift M xs ys

        0≤h : 0S ≤F h
        0≤h = <⇒≤ (<-trans 0<1 1<h)

        a₁ a₀ : Sg
        a₁ = ℓ xs (suc zero) +S -S ℓ ys (suc zero)
        a₀ = ℓ ys zero +S -S ℓ xs zero

        sum≤ : (a₁ +S a₀) ≤F (-S (h +S h))
        sum≤ = ≤F-respʳ (Identity.two-h signedRing h) (+-mono-≤-≤
          (ℓᶻ-close M M zx zy (suc zero) _ (steep 0≤h)) (ℓᶻ-close M M zy zx zero _ (shallow 0≤h)))

        flip : (h +S h) ≤F (-S (a₁ +S a₀))
        flip = ≤F-respˡ (solve 2 (λ x y → x :+ (y :+ (:- x)) := y) R.refl (a₁ +S a₀) (h +S h))
          (≤F-respʳ (solve 2 (λ x y → (:- y) :+ (y :+ (:- x)) := :- x) R.refl (a₁ +S a₀) (h +S h))
            (+-mono-≤ ((h +S h) +S -S (a₁ +S a₀)) sum≤))

        same : (-S ((ℓ xs (suc zero) +S -S ℓ xs zero) +S -S (ℓ ys (suc zero) +S -S ℓ ys zero))) ≃ (-S (a₁ +S a₀))
        same = R.-‿cong (solve 4 (λ p q r s → (p :+ (:- q)) :+ (:- (r :+ (:- s))) := (p :+ (:- r)) :+ (s :+ (:- q)))
          R.refl (ℓ xs (suc zero)) (ℓ xs zero) (ℓ ys (suc zero)) (ℓ ys zero))

        both : (1S +S 1S) <F (h +S h) → ⊥
        both lt = ≤F-trans flip (≤F-respˡ same (∣∣≤-upper near)) lt

        +-mono-<2 : 1S <F h → (1S +S 1S) <F (h +S h)
        +-mono-<2 lt = <-trans (+-mono-< 1S lt) (<-respˡ-≈ (R.+-comm 1S h) (+-mono-< h lt))

  abstract
    minimal : ∀ {M} → StrongMinimal η A-stat finη finA ρ α t (ℓ {M}) (1S +S 1S) 1S
    minimal xs ys near zero = ∣∣≤-intro
      (≤F-respˡ R.refl (one-sided ys xs (≤F-respˡ (∣x-y∣≈∣y-x∣ _ _) (near (suc zero) zero))))
      (≤F-respˡ (solve 2 (λ x y → y :+ (:- x) := :- (x :+ (:- y))) R.refl (sum xs zero) (sum ys zero))
        (one-sided xs ys (near (suc zero) zero)))
