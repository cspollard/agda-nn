{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Finite sums of signed values, for Stats.Pairs.Hidden.
--
--   sum-near      N terms each within ζ: the sums within N ζ
--   dot-near      ∣U·c − V·c∣ ≤ K Σ∣c∣ if every ∣U a − V a∣ ≤ K
--   expo-near     the same for two exponents with one offset, Σ∣c∣ ≤ H
--   exponent-is   the exponent of a likelihood, written out
--   square-le     (∣N ζ∣ H)² ≤ (N (H ζ))²
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HiddenSums (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _*_; 1#)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _·_; Σ-cong; Σ-+) renaming (Σ to ΣS)
open ExpFamAlg signedRing using (sumV; scaleA; ·-sumV)
open ExpWeight lem₁ using (expW; atSg)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_) renaming (_≤_ to _≤F_; ≤-refl to ≤F-refl; ≤-trans to ≤F-trans;
  ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; 0≤+0≤; square-nonneg; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; 0≤∣x∣; x≤∣x∣; ∣∣-cong; ∣+∣≤; ∣*∣≤; ≈0⇒∣∣≤; ∣∣≤-mono; ∣x*y∣≈∣x∣*∣y∣; 0≤⇒∣x∣≈x)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_; con)


open import Stats.Pairs.ProperPriors lem₁ using (exponent)

private
  module R = CommutativeRing signedRing


----------------------------------------------------------------------
-- finite sums, over variables

-- N terms, each within ζ
sum-near : ∀ N (u v : Fin N → Sg) ζ → (∀ m → ∣ u m - v m ∣ ≤F ζ) → ∣ ΣS N u - ΣS N v ∣ ≤F scaleA N ζ
sum-near zero u v ζ near = ≈0⇒∣∣≤ (R.-‿inverseʳ 0S) ≤F-refl
sum-near (suc N) u v ζ near = ≤F-respˡ (∣∣-cong (R.sym shape))
  (∣+∣≤ (near zero) (sum-near N (λ m → u (suc m)) (λ m → v (suc m)) ζ (λ m → near (suc m))))
  where
  shape = solve 4 (λ a b c d → (a :+ b) :+ (:- (c :+ d)) := (a :+ (:- c)) :+ (b :+ (:- d))) R.refl
    (u zero) (ΣS N (λ m → u (suc m))) (v zero) (ΣS N (λ m → v (suc m)))

scale-* : ∀ N x y → scaleA N (x *S y) ≃ (scaleA N y *S x)
scale-* zero x y = R.sym (R.zeroˡ x)
scale-* (suc N) x y = R.trans (R.+-cong (R.*-comm x y) (scale-* N x y))
  (R.sym (R.distribʳ x y (scaleA N y)))

abs-nonneg-sum : ∀ k (c : Fin k → Sg) → 0S ≤F ΣS k (λ a → ∣ c a ∣)
abs-nonneg-sum zero c = ≤F-refl
abs-nonneg-sum (suc k) c = 0≤+0≤ (0≤∣x∣ (c zero)) (abs-nonneg-sum k (λ a → c (suc a)))

abs-sum : ∀ k (d : Fin k → Sg) a → ∣ d a ∣ ≤F ΣS k (λ b → ∣ d b ∣)
abs-sum (suc k) d zero = ≤F-respˡ (R.+-identityʳ _)
  (+-mono-≤ˡ ∣ d zero ∣ (abs-nonneg-sum k (λ b → d (suc b))))
abs-sum (suc k) d (suc a) = ≤F-trans (abs-sum k (λ b → d (suc b)) a)
  (≤F-respˡ (R.+-identityˡ _) (+-mono-≤ (ΣS k (λ b → ∣ d (suc b) ∣)) (0≤∣x∣ (d zero))))

dot-near : ∀ k (U V c : Vec k) K → (∀ a → ∣ U a - V a ∣ ≤F K) → ∣ (U · c) - (V · c) ∣ ≤F (K *S ΣS k (λ a → ∣ c a ∣))
dot-near zero U V c K near = ≈0⇒∣∣≤ (R.-‿inverseʳ 0S) (≤F-respʳ (R.sym (R.zeroʳ K)) ≤F-refl)
dot-near (suc k) U V c K near = ≤F-respˡ (∣∣-cong (R.sym shape)) (≤F-respʳ (R.sym (R.distribˡ K _ _))
  (∣+∣≤ (∣*∣≤ (near zero) ≤F-refl)
    (dot-near k (λ a → U (suc a)) (λ a → V (suc a)) (λ a → c (suc a)) K (λ a → near (suc a)))))
  where
  shape = solve 5 (λ x y z u v → (x :* z :+ u) :+ (:- (y :* z :+ v)) := (x :+ (:- y)) :* z :+ (u :+ (:- v)))
    R.refl (U zero) (V zero) (c zero) ((λ a → U (suc a)) · (λ a → c (suc a)))
    ((λ a → V (suc a)) · (λ a → c (suc a)))

-- two exponents with the same offset, and Σ ∣c∣ ≤ H
expo-near : ∀ k (U V c : Vec k) (o x y K H : Sg) → x ≃ ((U · c) +S -S o) → y ≃ ((V · c) +S -S o) →
  0S ≤F K → (∀ a → ∣ U a - V a ∣ ≤F K) → ΣS k (λ a → ∣ c a ∣) ≤F H → ∣ x +S -S y ∣ ≤F (K *S H)
expo-near k U V c o x y K H x≃ y≃ 0≤K near bounded =
  ≤F-respˡ (∣∣-cong (R.sym same)) (≤F-trans (dot-near k U V c K near)
    (≤F-respˡ (R.*-comm _ K) (≤F-respʳ (R.*-comm H K) (*-mono-≤-nonneg 0≤K bounded))))
  where
  same : (x +S -S y) ≃ ((U · c) +S -S (V · c))
  same = R.trans (R.+-cong x≃ (R.-‿cong y≃))
    (solve 3 (λ u v o → (u :+ (:- o)) :+ (:- (v :+ (:- o))) := u :+ (:- v)) R.refl (U · c) (V · c) o)

-- (∣N ζ∣ H)² ≤ (N (H ζ))²
square-le : ∀ N H ζ → ((∣ scaleA N ζ ∣ *S H) *S (∣ scaleA N ζ ∣ *S H)) ≤F (scaleA N (H *S ζ) *S scaleA N (H *S ζ))
square-le N H ζ = ≤F-respˡ (swap ∣ x ∣ H) (≤F-respʳ (R.trans (swap x H) (R.sym (R.*-cong eq eq)))
  (*-mono-≤-nonneg (square-nonneg H) (abs-square x)))
  where
  x = scaleA N ζ

  eq : scaleA N (H *S ζ) ≃ (x *S H)
  eq = scale-* N H ζ

  swap : ∀ a b → ((a *S a) *S (b *S b)) ≃ ((a *S b) *S (a *S b))
  swap = solve 2 (λ a b → (a :* a) :* (b :* b) := (a :* b) :* (a :* b)) R.refl

  abs-square : ∀ y → (∣ y ∣ *S ∣ y ∣) ≤F (y *S y)
  abs-square y = ≤F-respˡ (R.trans (R.sym (0≤⇒∣x∣≈x (square-nonneg y))) (∣x*y∣≈∣x∣*∣y∣ y y)) ≤F-refl

-- the exponent of the likelihood of a data set, written out
abstract
  exponent-is : ∀ {Θ : QBS S} {k} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
    {δ} {D : Set δ} (t : D → Vec k) {N} (xs : Fin N → D) θ →
    exponent {Θ} η A-stat finη finA t xs θ ≃
      ((sumV (λ m → t (xs m)) · (λ a → atSg (η a) (finη a) θ)) +S -S (scaleA N 1S *S atSg A-stat finA θ))
  exponent-is η A-stat finη finA t xs θ = R.refl
