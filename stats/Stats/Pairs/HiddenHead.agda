{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The head of B22 at size N for a surrogate Ŝ : 𝒵 → Sgᵏ of Σ t: the log
-- of the marginal likelihood at Ŝ(z) (Stats.Pairs.HiddenMarginal), one
-- for each parameter.
--
--   logm         a finite measurable function of z
--   head-close   if Ŝ(z) is within K of Σ t at the data set xs, then logm
--                at z is within K H of ℓ at xs
--
-- One data set xs₀ is needed, to make the marginal weight positive and
-- finite at every z of 𝒵, attained pool or not.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HiddenHead (lem₁ : LEM₁) where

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

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; val; _⊕ᵗ_; _⊗ᵗ_; κᵗ; Σᵗ; val-+; val-*; val-κ; val-Σ)
open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.ProperPriors lem₁ using (exponent; likelihood-at)
open import Stats.Pairs.HiddenStatements lem₁
open import Stats.Pairs.HiddenMarginal lem₁ using (module Surrogate)

open import Stats.Pairs.HiddenSums lem₁

private
  module R = CommutativeRing signedRing

module Head {Ψ : QBS S} {n k : ℕ}
         (η : Fin n → Fin k → SgT Ψ) (A-stat : Fin n → SgT Ψ)
         (finη : ∀ i → FinTs (η i)) (finA : ∀ i → FinT (A-stat i))
         (ρ : Fin n → C.Pre (XW Ψ)) (α : Fin n → Sg)
         {δ} {D : Set δ} (t : D → Vec k) {N : ℕ} (ℓ : (Fin N → D) → Fin n → Sg)
         (marginals : Marginals η A-stat finη finA ρ α t ℓ)
         (H : Sg) (bound₁ : Bound₁ η A-stat finη finA ρ α t H)
         {𝒵 : QBS S} (Ŝ : Fin k → FT 𝒵) (xs₀ : Fin N → D) where

  Σt : (Fin N → D) → Vec k
  Σt xs = sumV (λ m → t (xs m))

  -- Surrogate and its Log are applied in full, with no module aliases: with
  -- them Agda compares copies by unfolding the integrals
  private
    lik : ∀ i → (Fin N → D) → Hom S Ψ WQ
    lik i xs = likelihood {Ψ} (η i) (A-stat i) (finη i) (finA i) t (ρ i) xs

    E₀ : Fin n → (Fin N → D) → Pt Ψ → Sg
    E₀ i xs = exponent {Ψ} (η i) (A-stat i) (finη i) (finA i) t xs

    lik-at : ∀ i xs ψ → (map (lik i xs) ⟨$⟩ ψ) ≈ expW (E₀ i xs ψ)
    lik-at i xs ψ = likelihood-at {Ψ} (η i) (A-stat i) (finη i) (finA i) t (ρ i) xs ψ

    abstract
      expo : ∀ i z xs ψ K → 0S ≤F K → (∀ a → ∣ val (Ŝ a) z - Σt xs a ∣ ≤F K) →
        ∣ val (Surrogate.exponentᵗ (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ) (z , ψ) - E₀ i xs ψ ∣ ≤F (K *S H)
      expo i z xs ψ K 0≤K close = expo-near k (λ a → val (Ŝ a) z) (Σt xs) (Surrogate.eta (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ ψ)
        (Surrogate.offset (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ ψ) (val (Surrogate.exponentᵗ (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ) (z , ψ)) (E₀ i xs ψ) K H
        (Surrogate.exponent-val (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ z ψ) (exponent-is (η i) (A-stat i) (finη i) (finA i) t xs ψ) 0≤K close
        (bound₁ i ψ)

      between : ∀ i z xs K → 0S ≤F K → (∀ a → ∣ val (Ŝ a) z - Σt xs a ∣ ≤F K) →
        Surrogate.Between (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ z (K *S H) (ℓ xs i)
      between i z xs K 0≤K close = Surrogate.within (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ z (lik i xs) (E₀ i xs) (K *S H) (ℓ xs i) (lik-at i xs)
        (marginals xs i) (λ ψ → expo i z xs ψ K 0≤K close)

    everywhere : ∀ i z → Σ[ a ∈ Sg ] Σ[ l ∈ Sg ] Surrogate.Between (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ z a l
    everywhere i z = K *S H , ℓ xs₀ i , between i z xs₀ K (abs-nonneg-sum k diff) (abs-sum k diff)
      where
      diff : Fin k → Sg
      diff a = val (Ŝ a) z - Σt xs₀ a

      K : Sg
      K = ΣS k (λ a → ∣ diff a ∣)

  logm : Fin n → FT 𝒵
  logm i = Surrogate.Log.logm (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ (everywhere i)

  abstract
    head-close : ∀ i z xs K → 0S ≤F K → (∀ a → ∣ val (Ŝ a) z - Σt xs a ∣ ≤F K) →
      ∣ ℓ xs i - val (logm i) z ∣ ≤F (K *S H)
    head-close i z xs K 0≤K close =
      Surrogate.Log.logm-close (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ (everywhere i) z (K *S H) (ℓ xs i) (between i z xs K 0≤K close)
