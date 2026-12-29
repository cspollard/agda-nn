{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The true model of Stats.Pairs.NearlyExample: that of
-- Stats.Pairs.HiddenExampleModel with the exponent of a datum x perturbed
-- by ε φ(i , ψ) (t x)², where t x = min (x , 1) and φ is 1 at θ = 3, ψ = 2
-- and 0 elsewhere.  So it is an exponential family with the two statistics
-- t and t², and its marginals are computed as such.
--
--   close         it is within ε of the model with the one statistic t
--   truly         ℓ̃ at the data is the log of its marginal likelihood
--   measured      a log marginal likelihood at pairs of data is a finite
--                 measurable function of the pair, with a surrogate
--                 Stats.Pairs.HiddenHead at the sum of the statistics
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearlyExampleModel (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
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
open SgLinAlg signedRing using (Vec; _≈V_; _·_; Σ-cong) renaming (Σ to ΣS)
open ExpFamAlg signedRing using (sumV; scaleA)
open ExpWeight lem₁ using (expW; atSg; expW-+; expW-cong; expW-pos; expW-fin)
open ExpFamilyKL lem₁ using (expW-logS)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open SignedLog lem₁ using (PosQ; logS)
open SignedOrderTotal lem₁ using (≤S-stable) renaming (_<S_ to _<F_)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SignedTest lem₁ using (SgT; FinT; FinTs; _+T_; _*T_; fromW; constT)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior)
open BoolOn S using (BoolQ; trueQ; falseQ; ifQ)
open ExpWeight lem₁ using (expWT)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open _⊑_ using (ap)
open IsOrderedHeytingField F using (_-_; 0<1; <⇒≤; ≤-antisym) renaming (_≤_ to _≤F_; ≤-refl to ≤F-refl;
  ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; 0≤+0≤; *-mono-≤-nonneg; -‿anti-≤)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper; 0≤∣x∣; x≤∣x∣; 0≤*0≤; ∣∣-cong; ≈0⇒∣∣≤)
open import QBS.Continuous.FinProd using (module FinProd)
open FinProd lem₁ using (projQ)
open SignedTest lem₁ using (_∘T_)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_; con)

open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.ConverseStatements lem₁ using (ψ-test)
open import Stats.Pairs.GaussNuisanceStatements lem₁ using (FinT-*T)
open import Stats.Pairs.ProperPriors lem₁ using (likelihood-at)
open import Stats.Pairs.HiddenStatements lem₁ using (Marginals)
open import Stats.Pairs.HiddenHead lem₁ using (module Head)
open import Stats.Pairs.FinalExampleData lem₁ using (module At)

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; ft; test; fin; val; _⊕ᵗ_; _⊗ᵗ_; negᵗ; κᵗ; Σᵗ;
  val-+; val-*; val--; val-κ; val-Σ)
import Stats.Pairs.PerfectExample lem₁ as PE
open import Stats.Pairs.SmallExampleModel lem₁ using (Datum; tv; tv≥0; tv≤1)
open import Stats.Pairs.NearlyStatements lem₁
open import Stats.Pairs.HiddenExampleModel lem₁ using (η; A-stat; finη; finA; ρ; α; ηv; offs)
open import Stats.Pairs.HiddenSums lem₁ using (abs-nonneg-sum)
open import Data.Integer.Base using (0ℤ; 1ℤ)
private
  module R = CommutativeRing signedRing

  -- between 0 and 1 times at most 1 times ε ≥ 0
  abstract
    small : ∀ (ε q s : Sg) → 0S ≤F ε → 0S ≤F q → q ≤F 1S → 0S ≤F s → s ≤F 1S →
      ∣ (s *S s) *S (ε *S q) ∣ ≤F ε
    small ε q s 0≤ε 0≤q q≤1 0≤s s≤1 = ∣∣≤-intro below
      (≤F-trans (neg≤0 0≤product) 0≤ε)
      where
      0≤ss : 0S ≤F (s *S s)
      0≤ss = 0≤*0≤ 0≤s 0≤s

      ss≤1 : (s *S s) ≤F 1S
      ss≤1 = ≤F-trans (≤F-respʳ (R.*-identityˡ s) (*-mono-≤-nonneg 0≤s s≤1)) s≤1

      0≤product : 0S ≤F ((s *S s) *S (ε *S q))
      0≤product = 0≤*0≤ 0≤ss (0≤*0≤ 0≤ε 0≤q)

      εq≤ε : (ε *S q) ≤F ε
      εq≤ε = ≤F-respˡ (R.*-comm q ε) (≤F-respʳ (R.*-identityˡ ε) (*-mono-≤-nonneg 0≤ε q≤1))

      below : ((s *S s) *S (ε *S q)) ≤F ε
      below = ≤F-trans (≤F-respʳ (R.*-identityˡ (ε *S q)) (*-mono-≤-nonneg (0≤*0≤ 0≤ε 0≤q) ss≤1)) εq≤ε

      neg≤0 : ∀ {y : Sg} → 0S ≤F y → (-S y) ≤F 0S
      neg≤0 {y} le = ≤F-respˡ (R.+-identityˡ _) (≤F-respʳ (R.-‿inverseʳ y) (+-mono-≤ (-S y) le))

------------------------------------------------------------------------
-- φ

φT : Fin 2 → SgT BoolQ
φT zero    = fromW (constW {BoolQ} 0#)
φT (suc _) = fromW (ifQ {WQ} 0# 1#)

finφ : ∀ i → FinT (φT i)
finφ zero       _        = Is-0 , Is-0
finφ (suc zero) (inj₁ _) = Is-0 , Is-0
finφ (suc zero) (inj₂ _) = Is-1 , Is-0

φ : Fin 2 → Pt BoolQ → Sg
φ i ψ = val {BoolQ} (ft (φT i) (finφ i)) ψ

abstract
  φ-range : ∀ i ψ → (0S ≤F φ i ψ) × (φ i ψ ≤F 1S)
  φ-range zero ψ = ≤F-respʳ (R.sym is) ≤F-refl , ≤F-respˡ (R.sym is) (<⇒≤ 0<1)
    where
    is : φ zero ψ ≃ 0S
    is = mk≃ 0# Is-0 refl
  φ-range (suc zero) (inj₁ x) = ≤F-respʳ (R.sym is) ≤F-refl , ≤F-respˡ (R.sym is) (<⇒≤ 0<1)
    where
    is : φ (suc zero) (inj₁ x) ≃ 0S
    is = mk≃ 0# Is-0 refl
  φ-range (suc zero) (inj₂ x) = ≤F-respʳ (R.sym is) (<⇒≤ 0<1) , ≤F-respˡ (R.sym is) ≤F-refl
    where
    is : φ (suc zero) (inj₂ x) ≃ 1S
    is = mk≃ 0# Is-0 refl

------------------------------------------------------------------------
-- a log marginal likelihood at pairs is measurable

module Measured {k : ℕ} (η′ : Fin 2 → Fin k → SgT BoolQ) (A′ : Fin 2 → SgT BoolQ)
         (finη′ : ∀ i → FinTs (η′ i)) (finA′ : ∀ i → FinT (A′ i))
         (t′ : Datum → Vec k) (ℓ′ : (Fin 2 → Datum) → Fin 2 → Sg)
         (marginals′ : Marginals η′ A′ finη′ finA′ ρ α t′ ℓ′)
         (Ŝ : Fin k → FT (At.𝒳 2))
         (Ŝ-is : ∀ a y → val (Ŝ a) y ≃ sumV (λ m → t′ (At.sets 2 y m)) a)
         (y₀ : Pt (At.𝒳 2)) where

  private
    abs-at : Fin 2 → Pt BoolQ → Sg
    abs-at i ψ = ΣS k (λ a → ∣ atSg (η′ i a) (finη′ i a) ψ ∣)

    pair : Fin 2 → Sg
    pair i = abs-at i trueQ +S abs-at i falseQ

    H : Sg
    H = pair zero +S pair (suc zero)

    abstract
      bound : ∀ i ψ → abs-at i ψ ≤F H
      bound i ψ = below i ψ
        where
        left : ∀ {x y : Sg} → 0S ≤F y → x ≤F (x +S y)
        left {x} le = ≤F-respˡ (R.+-identityʳ x) (+-mono-≤ˡ x le)

        right : ∀ {x y : Sg} → 0S ≤F x → y ≤F (x +S y)
        right {x} {y} le = ≤F-respˡ (R.+-identityˡ y) (+-mono-≤ y le)

        0≤abs : ∀ i ψ → 0S ≤F abs-at i ψ
        0≤abs i ψ = abs-nonneg-sum k (λ a → atSg (η′ i a) (finη′ i a) ψ)

        0≤pair : ∀ i → 0S ≤F pair i
        0≤pair i = 0≤+0≤ (0≤abs i trueQ) (0≤abs i falseQ)

        below : ∀ i ψ → abs-at i ψ ≤F H
        below zero (inj₁ _) = ≤F-trans (left (0≤abs zero falseQ)) (left (0≤pair (suc zero)))
        below zero (inj₂ _) = ≤F-trans (right (0≤abs zero trueQ)) (left (0≤pair (suc zero)))
        below (suc zero) (inj₁ _) = ≤F-trans (left (0≤abs (suc zero) falseQ)) (right (0≤pair zero))
        below (suc zero) (inj₂ _) = ≤F-trans (right (0≤abs (suc zero) trueQ)) (right (0≤pair zero))

  private
    module Hd = Head η′ A′ finη′ finA′ ρ α t′ ℓ′ marginals′ H bound Ŝ (At.sets 2 y₀)

  logm : Fin 2 → FT (At.𝒳 2)
  logm = Hd.logm

  abstract
    logm-is : ∀ i y → val (logm i) y ≃ ℓ′ (At.sets 2 y) i
    logm-is i y = same (ℓ′ (At.sets 2 y) i) (val (logm i) y) H
      (Hd.head-close i y (At.sets 2 y) 0S ≤F-refl (λ a → ≈0⇒∣∣≤
        (R.trans (R.+-cong (Ŝ-is a y) R.refl) (R.-‿inverseʳ _)) ≤F-refl))
      where
      same : ∀ (l v H : Sg) → ∣ l - v ∣ ≤F (0S *S H) → v ≃ l
      same l v H′ le = ≤-antisym
        (≤F-respˡ (R.+-identityˡ v) (≤F-respʳ (solve 2 (λ l v → (l :+ (:- v)) :+ v := l) R.refl l v)
          (+-mono-≤ v lower)))
        (≤F-respˡ (R.+-identityˡ l) (≤F-respʳ (solve 2 (λ v l → (v :+ (:- l)) :+ l := v) R.refl v l)
          (+-mono-≤ l upper)))
        where
        zero-bound : ∣ l - v ∣ ≤F 0S
        zero-bound = ≤F-respʳ (R.zeroˡ H′) le

        lower : 0S ≤F (l - v)
        lower = ≤F-respˡ (solve 0 (:- con 0ℤ := con 0ℤ) R.refl) (≤F-respʳ (solve 2 (λ l v → :- (:- (l :+ (:- v))) := l :+ (:- v)) R.refl l v)
          (-‿anti-≤ (∣∣≤-upper zero-bound)))

        upper : 0S ≤F (v - l)
        upper = ≤F-respˡ (solve 0 (:- con 0ℤ := con 0ℤ) R.refl) (≤F-respʳ (solve 2 (λ l v → :- (l :+ (:- v)) := v :+ (:- l)) R.refl l v)
          (-‿anti-≤ (∣∣≤-lower zero-bound)))

------------------------------------------------------------------------
-- the perturbed model

module Perturbed (ε : Sg) (0≤ε : 0S ≤F ε) where

  t̂ : Datum → Vec 2
  t̂ x zero    = tv x
  t̂ x (suc _) = tv x *S tv x

  private
    εT : SgT BoolQ
    εT = constT ε

    finε : FinT εT
    finε _ = Sg.pos-fin ε , Sg.neg-fin ε

  η̂ : Fin 2 → Fin 2 → SgT BoolQ
  η̂ i zero    = η i zero
  η̂ i (suc _) = εT *T φT i

  finη̂ : ∀ i → FinTs (η̂ i)
  finη̂ i zero    = finη i zero
  finη̂ i (suc _) = FinT-*T {f = εT} {φT i} finε (finφ i)

  private
    η̂v : Fin 2 → Pt BoolQ → Vec 2
    η̂v i ψ a = atSg (η̂ i a) (finη̂ i a) ψ

    Av : Fin 2 → Pt BoolQ → Sg
    Av i ψ = atSg (A-stat i) (finA i) ψ

    abstract
      second : ∀ i ψ → η̂v i ψ (suc zero) ≃ (ε *S φ i ψ)
      second i ψ = mk≃ 0# Is-0 refl

  -- the log-likelihood of one datum of the true model
  s̃ : Fin 2 → Datum → FT BoolQ
  s̃ i x = Σᵗ 2 (λ a → κᵗ (t̂ x a) ⊗ᵗ ft (η̂ i a) (finη̂ i a)) ⊕ᵗ negᵗ (ft (A-stat i) (finA i))

  private
    abstract
      s̃-val : ∀ i x ψ → val (s̃ i x) ψ ≃ ((t̂ x · η̂v i ψ) +S -S Av i ψ)
      s̃-val i x ψ = R.trans (val-+ {BoolQ} (Σᵗ 2 (λ a → κᵗ (t̂ x a) ⊗ᵗ ft (η̂ i a) (finη̂ i a)))
          (negᵗ (ft (A-stat i) (finA i))) ψ)
        (R.+-cong (R.trans (val-Σ {BoolQ} 2 (λ a → κᵗ (t̂ x a) ⊗ᵗ ft (η̂ i a) (finη̂ i a)) ψ)
            (Σ-cong 2 (λ a → R.trans (val-* {BoolQ} (κᵗ (t̂ x a)) (ft (η̂ i a) (finη̂ i a)) ψ)
              (R.*-cong (val-κ {BoolQ} (t̂ x a) ψ) R.refl))))
          (val-- {BoolQ} (ft (A-stat i) (finA i)) ψ))

  abstract
    close : Close η A-stat finη finA ρ α PE.t s̃ (λ _ → 0S) ε
    close i x ψ = ≤F-respˡ (∣∣-cong (R.sym same)) (small ε (φ i ψ) (tv x) 0≤ε (proj₁ (φ-range i ψ))
        (proj₂ (φ-range i ψ)) (tv≥0 x) (tv≤1 x))
      where
      same : (val (s̃ i x) ψ +S -S (((PE.t x · (λ a → atSg (η i a) (finη i a) ψ)) +S -S Av i ψ) +S 0S))
        ≃ ((tv x *S tv x) *S (ε *S φ i ψ))
      same = R.trans (R.+-cong (R.trans (s̃-val i x ψ) (R.+-cong (R.+-cong R.refl
          (R.+-cong (R.*-cong R.refl (second i ψ)) R.refl)) R.refl)) R.refl)
        (solve 4 (λ u v w a → (((u :* v) :+ (w :+ con 0ℤ)) :+ (:- a)) :+
            (:- ((((u :* v) :+ con 0ℤ) :+ (:- a)) :+ con 0ℤ)) := w)
          R.refl (tv x) (ηv i ψ) ((tv x *S tv x) *S (ε *S φ i ψ)) (Av i ψ))

  ----------------------------------------------------------------------
  -- its marginals

  private
    E : ℕ → Vec 2 → Fin 2 → Pt BoolQ → Sg
    E N z i ψ = (z · η̂v i ψ) +S -S offs N i ψ

    weight : ℕ → Vec 2 → Fin 2 → Cut
    weight N z i = expW (E N z i trueQ) ⊕ expW (E N z i falseQ)

    positive : ∀ N z i → PosQ (weight N z i)
    positive N z i = let r , 0<r , m = expW-pos (E N z i trueQ) in
      r , 0<r , ap (≤-+ʳ {expW (E N z i trueQ)} {expW (E N z i falseQ)}) r m

    bounded : ∀ N z i → BndQ (weight N z i)
    bounded N z i = bnd-rat (weight N z i) (Is-+ (expW-fin (E N z i trueQ)) (expW-fin (E N z i falseQ)))

  abstract
    ℓ̃ᶻ : ℕ → Vec 2 → Fin 2 → Sg
    ℓ̃ᶻ N z i = logS (weight N z i) (positive N z i) (bounded N z i)

    ℓ̃ᶻ-at : ∀ N z i → expW (ℓ̃ᶻ N z i) ≈ (expW (E N z i trueQ) ⊕ expW (E N z i falseQ))
    ℓ̃ᶻ-at N z i = expW-logS (weight N z i) (positive N z i) (bounded N z i)

  private
    sum : ∀ {N} → (Fin N → Datum) → Vec 2
    sum xs = sumV (λ m → t̂ (xs m))

  ℓ̃ : ∀ {N} → (Fin N → Datum) → Fin 2 → Sg
  ℓ̃ {N} xs i = ℓ̃ᶻ N (sum xs) i

  private
    integral : ∀ {N} (f : Hom S BoolQ WQ) (xs : Fin N → Datum) i →
      (∀ ψ → map f ⟨$⟩ ψ ≈ expW (E N (sum xs) i ψ)) → ∫ᴹ {BoolQ} (ρ i) f ≈ expW (ℓ̃ xs i)
    integral {N} f xs i at = trans (∫-pairPrior {BoolQ} trueQ falseQ _)
      (trans (+-cong (at trueQ) (at falseQ)) (sym (ℓ̃ᶻ-at N (sum xs) i)))

  marginals̃ : ∀ {N} → Marginals η̂ A-stat finη̂ finA ρ α t̂ (ℓ̃ {N})
  marginals̃ {N} xs i = integral (likelihood {BoolQ} (η̂ i) (A-stat i) (finη̂ i) (finA i) t̂ (ρ i) xs) xs i
    (λ ψ → likelihood-at {BoolQ} (η̂ i) (A-stat i) (finη̂ i) (finA i) t̂ (ρ i) xs ψ)

  private
    abstract
      -- the sum over the data is the exponent at the sum of the statistics
      summed : ∀ N (xs : Fin N → Datum) (v : Vec 2) a →
        ΣS N (λ m → (t̂ (xs m) · v) +S -S a) ≃ ((sum xs · v) +S -S (scaleA N 1S *S a))
      summed zero xs v a = solve 3 (λ x y b → con 0ℤ :=
          (((con 0ℤ :* x) :+ ((con 0ℤ :* y) :+ con 0ℤ)) :+ (:- (con 0ℤ :* b))))
        R.refl (v zero) (v (suc zero)) a
      summed (suc N) xs v a = R.trans (R.+-cong R.refl (summed N (λ m → xs (suc m)) v a))
        (solve 8 (λ p q x y P Q s b →
            (((p :* x :+ (q :* y :+ con 0ℤ)) :+ (:- b)) :+ ((P :* x :+ (Q :* y :+ con 0ℤ)) :+ (:- (s :* b)))) :=
            (((p :+ P) :* x :+ ((q :+ Q) :* y :+ con 0ℤ)) :+ (:- ((con 1ℤ :+ s) :* b))))
          R.refl (t̂ (xs zero) zero) (t̂ (xs zero) (suc zero)) (v zero) (v (suc zero))
          (sum (λ m → xs (suc m)) zero) (sum (λ m → xs (suc m)) (suc zero)) (scaleA N 1S) a)

  truly : ∀ {N} → TrueMarginals η A-stat finη finA ρ α PE.t s̃ (ℓ̃ {N})
  truly {N} xs i = integral (trueLik η A-stat finη finA ρ α PE.t s̃ i xs) xs i
    (λ ψ → expW-cong (R.trans (val-Σ {BoolQ} N (λ m → s̃ i (xs m)) ψ)
      (R.trans (Σ-cong N (λ m → s̃-val i (xs m) ψ)) (summed N xs (η̂v i ψ) (Av i ψ)))))
