{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The statistic (x , x²) for the likelihoods of data sets, in the form
-- that theorem-1 uses.  Each proof has the type of the same name in
-- Stats.Pairs.GaussTheoremStatements:
--
--   gauss-marginal-min    it is minimal at size M
--   gauss-marginal-suff   it is sufficient at every size
--   value-continuity      x² is continuous when x is
--
-- Route.  The product of the likelihoods of the data is that of the family
-- (same-lik of Stats.Pairs.UnboundedMarginal), so minimality is
-- gauss-minimal, and equal sums give equal likelihoods.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussTheoremMarginal (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (tabulate)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Continuous.ExpFamilyPostAlg using (module ExpFamilyPostAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; signedRing; finite; ≃-refl)
open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; trans; *-cong; *-identityˡ)
open SubSemiring finite using (Is-1)
open SgLinAlg signedRing using (Vec; _≈V_)
open ExpFamAlg signedRing using (sumV)
open ExpFamilyPostAlg signedRing using (expo; expo-cong)
open ExpFamilyPost lem₁ using (module Posteriors)
open ExpWeight lem₁ using (expW; atSg; expW-cong)
open Weights lem using (WQ; constW)
open SFinite lem using (TQ; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_)
open SFiniteIncl lem using (ιPre)
open SFiniteNorm lem using (massP; normPre; ∫-normPre)
open SFiniteReweight lem using (∫ᴹ-reweight)
open SignedLog lem₁ using (PosQ-one)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT)
open Nuisance lem₁ using (marg-at; marginal-density; joint-marginal)
open NuisanceStatements lem₁ using (Lik; marginalPosterior; marginalLik; marg; SameMarginal)
open SignedInstance lem₁ using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (<⇒≤ to <⇒≤F)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

open import Stats.Pairs.Affine lem₁ using (_≤1/_)
open import Stats.Pairs.GaussNuisance lem₁ using (gauss-minimal)
open import Stats.Pairs.GaussNuisanceStatements lem₁
open import Stats.Pairs.GaussTheoremStatements lem₁
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.TheoremOneStatements lem₁
open import Stats.Pairs.UnboundedMarginal lem₁ using (same-lik)
open import Stats.Pairs.UnboundedStatements lem₁
open import UAT.Pairs.GaussCornerArithmetic F L using (square-near)

private
  module R = CommutativeRing signedRing

------------------------------------------------------------------------
-- likelihoods that agree at every (θ , ψ)

private
  module _ {Θ Ψ : QBS S} (ρ : Hom S Θ (TQ Ψ)) where

    -- the marginal posterior depends on the values of the likelihood only
    posterior-cong : ∀ (π : Prior Θ) (ℓ ℓ′ : Lik {Θ} {Ψ}) → (∀ p → (map ℓ ⟨$⟩ p) ≈ (map ℓ′ ⟨$⟩ p)) →
      _≈ᴹ_ {Θ} (marginalPosterior {Θ} {Ψ} (joint {Θ} {Ψ} (λ (u : Lik {Θ} {Ψ}) → u) ρ π) ℓ)
                (marginalPosterior {Θ} {Ψ} (joint {Θ} {Ψ} (λ (u : Lik {Θ} {Ψ}) → u) ρ π) ℓ′)
    posterior-cong π ℓ ℓ′ same f = trans (marginal-density {Θ} {Ψ} π ρ ℓ f)
      (trans (∫ᴹ-reweight {Θ} (marginalLik {Θ} {Ψ} ρ ℓ) π f)
      (trans (∫ᴹ-cong {Θ} π (λ θ → *-cong (same-marg θ) (refl {map f ⟨$⟩ θ})))
      (trans (sym (∫ᴹ-reweight {Θ} (marginalLik {Θ} {Ψ} ρ ℓ′) π f)) (sym (marginal-density {Θ} {Ψ} π ρ ℓ′ f)))))
      where
      same-marg : ∀ θ → marg {Θ} {Ψ} ρ ℓ θ ≈ marg {Θ} {Ψ} ρ ℓ′ θ
      same-marg θ = trans (marg-at {Θ} {Ψ} ρ ℓ θ) (trans (∫ᴹ-cong {Ψ} (map ρ ⟨$⟩ θ) (λ ψ → same (θ , ψ)))
        (sym (marg-at {Θ} {Ψ} ρ ℓ′ θ)))

  -- equal normalised measures, for measures that agree
  transfer : ∀ {Θ : QBS S} (p p′ q q′ : Prior Θ) → _≈ᴹ_ {Θ} p q → _≈ᴹ_ {Θ} p′ q′ →
    (∀ n n′ (hn : massP {Θ} p * n ≈ 1#) (hn′ : massP {Θ} p′ * n′ ≈ 1#) →
      _≈ᴹ_ {Θ} (ιPre {Θ} (normPre {Θ} p n hn)) (ιPre {Θ} (normPre {Θ} p′ n′ hn′))) →
    ∀ n n′ (hn : massP {Θ} q * n ≈ 1#) (hn′ : massP {Θ} q′ * n′ ≈ 1#) →
      _≈ᴹ_ {Θ} (ιPre {Θ} (normPre {Θ} q n hn)) (ιPre {Θ} (normPre {Θ} q′ n′ hn′))
  transfer {Θ} p p′ q q′ e e′ same n n′ hn hn′ f =
    trans (∫-normPre {Θ} q n hn f) (trans (*-cong (refl {n}) (sym (e f)))
      (trans (sym (∫-normPre {Θ} p n hp f))
      (trans (same n n′ hp hp′ f) (trans (∫-normPre {Θ} p′ n′ hp′ f)
      (trans (*-cong (refl {n′}) (e′ f)) (sym (∫-normPre {Θ} q′ n′ hn′ f)))))))
    where
    hp : massP {Θ} p * n ≈ 1#
    hp = trans (*-cong (e (constW {Θ} 1#)) (refl {n})) hn

    hp′ : massP {Θ} p′ * n′ ≈ 1#
    hp′ = trans (*-cong (e′ (constW {Θ} 1#)) (refl {n′})) hn′

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) (ρ : Prior Ψ)
  {e} {D : Set e} (value : D → Sg) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

    module G = Family {Θ} {Ψ} loc rate base

    fη = G.finη finloc finrate finbase
    fA = G.finA finloc finrate finbase

    κ : Hom S Θ (TQ Ψ)
    κ = kernel {Θ} {Ψ} ρ

    stat : D → Vec 2
    stat x = powers (value x)

    lik₁ : D → Lik {Θ} {Ψ}
    lik₁ = L-lik {Θ} {Ψ} G.η G.A-stat fη fA κ stat

    T : ∀ {N} → (Fin N → D) → Vec 2
    T xs = sumV (λ i → stat (xs i))

    sets : ∀ {N} → (Fin N → D) → Lik {Θ} {Ψ}
    sets xs = setLik {Θ} {Ψ} lik₁ κ xs

    fam : Prior ΘΨ → ∀ {N} → (Fin N → D) → Lik {Θ} {Ψ}
    fam μ xs = Posteriors.likData {ΘΨ} μ G.η G.A-stat fη fA (λ i → stat (xs i))

  abstract
    -- the product of the data's likelihoods is the family's
    set-fam : ∀ μ {N} (xs : Fin N → D) p → (map (sets xs) ⟨$⟩ p) ≈ (map (fam μ xs) ⟨$⟩ p)
    set-fam μ {N} xs p = trans (same-lik G.η G.A-stat fη fA κ stat xs p)
      (sym (trans (P.likData-factor (λ i → stat (xs i)) p) (P.priorWeight-at (T xs) N p)))
      where module P = Posteriors {ΘΨ} μ G.η G.A-stat fη fA

  module _ (M : ℕ) where

    abstract
      gauss-marginal-min : GaussMarginalMin {Θ} {Ψ} loc rate base finloc finrate finbase ρ value M
      gauss-marginal-min unbounded nonneg spread moment xs ys same =
        gauss-minimal {Θ} {Ψ} loc rate base finloc finrate finbase value unbounded nonneg ρ spread M moment xs ys
          (λ π → transfer {Θ} (mine π (sets xs)) (mine π (sets ys)) (mine π (fam (joint′ π) xs))
            (mine π (fam (joint′ π) ys))
            (posterior-cong κ π (sets xs) (fam (joint′ π) xs) (set-fam (joint′ π) xs))
            (posterior-cong κ π (sets ys) (fam (joint′ π) ys) (set-fam (joint′ π) ys))
            (same π))
        where
        joint′ : Prior Θ → Prior ΘΨ
        joint′ π = joint {Θ} {Ψ} lik₁ κ π
        mine : Prior Θ → Lik {Θ} {Ψ} → Prior Θ
        mine π ℓ = marginalPosterior {Θ} {Ψ} (joint′ π) ℓ

      gauss-marginal-suff : GaussMarginalSuff {Θ} {Ψ} loc rate base finloc finrate finbase ρ value M
      gauss-marginal-suff N xs ys equal π =
        joint-marginal {Θ} {Ψ} (sets xs) (sets ys) (1# , (PosQ-one , Is-1) , λ p → trans (agree p) (sym (*-identityˡ _)))
          (joint {Θ} {Ψ} lik₁ κ π)
        where
        agree : ∀ p → (map (sets xs) ⟨$⟩ p) ≈ (map (sets ys) ⟨$⟩ p)
        agree p = trans (same-lik G.η G.A-stat fη fA κ stat xs p) (trans
          (expW-cong {expo (T xs) N (λ j → atSg (G.η j) (fη j) p) (atSg G.A-stat fA p)}
                     {expo (T ys) N (λ j → atSg (G.η j) (fη j) p) (atSg G.A-stat fA p)}
            (expo-cong N (λ j → atSg (G.η j) (fη j) p) (atSg G.A-stat fA p) equal))
          (sym (same-lik G.η G.A-stat fη fA κ stat ys p)))

  module _ (M : ℕ) {r} (Near : ℕ → D → D → Set r) where

    abstract
      value-continuity : ValueContinuity {Θ} {Ψ} loc rate base finloc finrate finbase ρ value M Near
      value-continuity continuous x n = proj₁ d , λ y near → both y (proj₂ near-sq (value y) (proj₂ d y near))
        where
        bound : Σ[ H ∈ ℕ ] (∣ value x ∣ <S fromℕ H)
        bound = IsArchimedean.archimedean isArchimedean ∣ value x ∣

        near-sq : Σ[ δ ∈ ℕ ] (∀ (v : Sg) → (v +S -S value x) ≤1/ δ →
          ((v +S -S value x) ≤1/ n) × (((v *S v) +S -S (value x *S value x)) ≤1/ n))
        near-sq = square-near (value x) (proj₁ bound) (<⇒≤F (proj₂ bound)) n

        d : Σ[ δ ∈ ℕ ] (∀ y → Near δ x y → (value y +S -S value x) ≤1/ proj₁ near-sq)
        d = continuous x (proj₁ near-sq)

        both : ∀ y → ((value y +S -S value x) ≤1/ n) × (((value y *S value y) +S -S (value x *S value x)) ≤1/ n) →
          ∀ j → (stat y j +S -S stat x j) ≤1/ n
        both y (here , there) zero       = here
        both y (here , there) (suc zero) = there
