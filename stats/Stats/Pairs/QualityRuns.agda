{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The mean and the variance over training runs of the loss of PAIRS: goal 2 (the
-- statements are in Stats.Pairs.QualityRunsStatements).
--
--   loss-nonneg    the Gibbs form (kl-within) at the function 0: exp (− k) ≤ 1
--   loss-loosen    the same density, and ≤ is transitive in [−∞, ∞]
--   quality-runs   in each run quality-kl bounds the loss, hence the best loss on the
--                  embedder; then from-terms, runs-mean and runs-variance of
--                  UAT.Pairs.Runs
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁)

module Stats.Pairs.QualityRuns (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ) renaming (_*_ to _*ℕ_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ) renaming (suc to lsuc)
open import QBS.Classical using (lemOf)
open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S)
open SFinite (lemOf lem₁) using (XW; TQ; module C)
open SignedInf lem₁ using (_≤∞_; ι∞; mk≤∞; ≤∞-trans)
open SignedOrderTotal lem₁ using (_≤S_; mk≤S; ≤S-stable)
open SignedTest lem₁ using (SgT; FinT)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_; ≤-reflexive; ≤-trans; ≤-respˡ-≈; ≤-respʳ-≈; sym; trans;
  +-comm; +-cong; +-identityˡ; -‿inverseʳ) renaming (refl to refl-≃)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.RunsStatements F L using (module Terms)
open import UAT.Pairs.Runs F L using (from-terms; runs-mean; runs-variance)

open import Stats.Pairs.HeadAtNStatements lem₁ using (Mass₁)
open import Stats.Pairs.LawExpectation lem₁ using (exists)
open import Stats.Pairs.GibbsWithin lem₁ using (kl-within)
open import Stats.Pairs.QualityFloor lem₁ using (law-mass)
open import Stats.Pairs.QualityKL lem₁ using (quality-kl)
open import Stats.Pairs.QualityStatements lem₁
open import Stats.Pairs.QualityRunsStatements lem₁

------------------------------------------------------------------------
-- A loss as a number

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = IsOrderedHeytingField.isCommutativeRing F }

  module Sg-solver where
    open import Data.Real.Abstract.Solver.Ring CR public

  -- 1 − k ≤ 1
  drop-one : ∀ {k} → (1S +S (-S k)) ≤ 1S → 0S ≤ k
  drop-one {k} h = ≤-respˡ-≈ (none k 1S) (≤-respʳ-≈ (all k 1S) (+-mono-≤ˡ (k +S (-S 1S)) h))
    where
    swapped : ∀ k o → ((k +S (-S o)) +S (o +S (-S k))) ≃ ((k +S (-S k)) +S (o +S (-S o)))
    swapped = Sg-solver.solve 2 (λ k o → let open Sg-solver in
      (k :+ (:- o)) :+ (o :+ (:- k)) := (k :+ (:- k)) :+ (o :+ (:- o))) refl-≃
    none : ∀ k o → ((k +S (-S o)) +S (o +S (-S k))) ≃ 0S
    none k o = trans (swapped k o) (trans (+-cong (-‿inverseʳ k) (-‿inverseʳ o)) (+-identityˡ 0S))
    all : ∀ k o → ((k +S (-S o)) +S o) ≃ k
    all = Sg-solver.solve 2 (λ k o → let open Sg-solver in (k :+ (:- o)) :+ o := k) refl-≃

loss-nonneg : ∀ Y → LossNonneg Y
loss-nonneg Y P H mP mH k loss = drop-one low
  where
  open IsNaturalExp isNaturalExp using (1+≤exp; exp-cong; exp-0)
  eP = exists {Y} P mP
  eH = exists {Y} H mH
  module E = Expectation (proj₁ eP)
  module E′ = Expectation (proj₁ eH)
  at-zero : expS (E.mean (λ _ → 0S) +S (-S k)) ≤ E′.mean (λ _ → expS 0S)
  at-zero = kl-within {Y} P H mP mH (proj₁ eP) (proj₁ eH) (proj₂ eP) (proj₂ eH) k loss
    (λ _ → 0S) (E.ok-const 0S) (E′.ok-const (expS 0S))
  argument : (E.mean (λ _ → 0S) +S (-S k)) ≃ (-S k)
  argument = trans (+-cong (E.mean-const 0S) refl-≃) (+-identityˡ _)
  low : (1S +S (-S k)) ≤ 1S
  low = ≤-trans (1+≤exp (-S k))
    (≤-respˡ-≈ (exp-cong argument) (≤-respʳ-≈ (trans (E′.mean-const (expS 0S)) exp-0) at-zero))

loss-loosen : ∀ Y → LossLoosen Y
loss-loosen Y P H k k′ le (t , d , i , kl) = t , d , i , ≤∞-trans kl (ι-mono (≤S-stable le))
  where
  ι-mono : ∀ {x y} → x ≤S y → ι∞ x ≤∞ ι∞ y
  ι-mono (mk≤S n fn h) = mk≤∞ n fn h

------------------------------------------------------------------------
-- The runs

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  quality-runs : QualityRuns {Θ} {Ψ} {D} π ρ ν s fin
  quality-runs good {k} B M t size e₀ ε small near E prods e Q head-Q eφ trained H head-H loss best eN is-loss is-best
               R head-R E₁ Eᴮ rep₁ repᴮ Eq Er rep-Q rep-R S₀ Λ X G w w′ p q g terms =
    runs-mean E loss best eN eφ S₀ G _ Λ w w′ prods runs , runs-variance E loss best eN eφ S₀ G _ Λ w w′ prods runs
    where
    open Terms terms
    N : ℕ
    N = B *ℕ M
    Y : QBS S
    Y = At {Θ} {Ψ} {D} π ρ ν s fin N
    P : C.Pre (XW Y)
    P = law {Θ} {Ψ} {D} π ρ ν s fin N
    massP : Mass₁ {Y} P
    massP = law-mass π ρ ν s fin good N

    excess : ∀ r → ExcessKL {Y} P (Head {Θ} {Ψ} {D} π ρ ν s fin {k} N (e r)) (H r) (eN r)
    excess r U head-U c l = loss-loosen Y P (H r) _ _
      (≤-respˡ-≈ (sym (split r)) (≤-respˡ-≈ (+-comm _ _) (≤-respʳ-≈ (+-comm _ _)
        (+-mono-≤ˡ (eN r) (proj₁ (is-best r) U head-U c l)))))
      (proj₁ (is-loss r))

    runs = from-terms E loss best eN eφ S₀ G _ Λ w w′ _ _ p q g terms
      (λ r → proj₂ (is-best r) _ (λ U (_ , _ , _ , mU , _) c l → loss-nonneg Y P U massP mU c l))
      (λ r → proj₂ (is-loss r) _ (quality-kl π ρ ν s fin good B M t size e₀ ε small near (e r) (Q r) (head-Q r) (eφ r) (trained r)
        (H r) (head-H r) (eN r) (excess r) (R r) (head-R r) E₁ Eᴮ (Eq r) (Er r) rep₁ repᴮ (rep-Q r) (rep-R r) (S₀ r) Λ (X r)
        p (q r) (g r) 0≤p (0≤q r) (0≤g r) (mismatch r) (≤-reflexive (sym (root r))) (gap≤ r)))
