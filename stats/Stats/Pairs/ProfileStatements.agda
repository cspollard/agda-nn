{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem for the profile likelihood of the parameter of interest
-- θ alone, with a nuisance ψ maximised out: statements, as types.  The
-- proofs are in Stats.Pairs.Profile.  The family has parameters (θ , ψ).
-- No prior occurs in what a head learns.
--
--   likelihood          of a data set, on Θ × Ψ
--   LikelihoodAgrees    it is the one of CorollaryStatements, whatever prior
--                       that is given
--   SameProfiles        two data sets have the same profile likelihood
--                       ratios of θ
--   ProfileSufficientAt    equal sums of tω at size N give this
--   ProfileMinimalAt    this gives equal sums of s, at size M only
--
--   ProfileSums         if s is minimal at one size M ≥ 2m and tω is profile
--                       sufficient at M, sums of tω determine those of s at
--                       every size
--   ProfileEverySize    so tω is profile sufficient at every size if s is
--   ProfileJoint        if s is the statistic tstar of the family, tω is even
--                       sufficient for (θ , ψ) at every size, and so
--   JointProfiles       for the profile of θ
--   NetworkProfile      ProfileJoint for a deep network
--
-- As for the marginal posterior (Stats.Pairs.MarginalStatements), minimality
-- is what removing ψ can destroy.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.ProfileStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _≤_; _+_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; signedRing)
open OmegaSemiring (Lebesgue.A (lemOf lem₁)) using (_≈_)
open SgLinAlg signedRing using (Vec; _≈V_)
open ExpFamAlg signedRing using (sumV)
open Weights (lemOf lem₁) using (WQ)
open ExpFamily lem₁ using (dotT)
open ExpFamilyPostAux lem₁ using (prodW)
open ExpWeight lem₁ using (expWT)
open SignedTest lem₁ using (SgT; FinT; FinTs; _+T_; -T_)
open NuisanceStatements lem₁ using (SameProfile)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Continuity F L using (LocallyUC)
open import UAT.Net.Deep F L using (Deep)

open import Stats.Pairs.Affine lem₁ using (ChainConnected)
open import Stats.Pairs.CorollaryStatements lem₁ using (EverySize) renaming (likelihood to priorLikelihood)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior; SumsDetermine)
open import Stats.Pairs.Network lem₁ using (Input; embed)
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox)

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  {e} {D : Set e} (tstar : D → Vec k) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

  -- ∏ᵢ e^{⟨η, tstar xᵢ⟩ − A}: qbs's likData, which sits in a module over a
  -- base measure that it does not use.
  likelihood : ∀ {N} → (Fin N → D) → Hom S ΘΨ WQ
  likelihood {N} xs = prodW N (λ i → expWT (dotT k (tstar (xs i)) η +T (-T A-stat)))

  LikelihoodAgrees : Set (lsuc 0ℓ ⊔ˡ e)
  LikelihoodAgrees = ∀ (μ : Prior ΘΨ) {N} (xs : Fin N → D) p →
    map (likelihood xs) ⟨$⟩ p ≈ map (priorLikelihood {ΘΨ} η A-stat finη finA tstar μ xs) ⟨$⟩ p

  SameProfiles : ∀ {N} → (Fin N → D) → (Fin N → D) → Set₁
  SameProfiles xs ys = SameProfile {Θ} {Ψ} (likelihood xs) (likelihood ys)

  ProfileSufficientAt : ∀ {n} → (D → Vec n) → ℕ → Set (lsuc 0ℓ ⊔ˡ e)
  ProfileSufficientAt t N = ∀ (xs ys : Fin N → D) →
    sumV (λ i → t (xs i)) ≈V sumV (λ i → t (ys i)) → SameProfiles xs ys

  ProfileMinimalAt : ∀ {j} → (D → Vec j) → ℕ → Set (lsuc 0ℓ ⊔ˡ e)
  ProfileMinimalAt s M = ∀ (xs ys : Fin M → D) →
    SameProfiles xs ys → sumV (λ i → s (xs i)) ≈V sumV (λ i → s (ys i))

  module _ {n : ℕ} (m : ℕ) (tω : D → Vec n) where

    ProfileSums : ∀ {j} → (D → Vec j) → Set (lsuc 0ℓ ⊔ˡ e)
    ProfileSums s = 1 ≤ m → TupleBox m tω → ChainConnected tω → ∀ {M} → m + m ≤ M →
      ProfileMinimalAt s M → ProfileSufficientAt tω M → SumsDetermine tω s

    ProfileEverySize : ∀ {j} → (D → Vec j) → Set (lsuc 0ℓ ⊔ˡ e)
    ProfileEverySize s = 1 ≤ m → TupleBox m tω → ChainConnected tω → ∀ {M} → m + m ≤ M →
      ProfileMinimalAt s M → (∀ N → ProfileSufficientAt s N) →
      ProfileSufficientAt tω M → ∀ N → ProfileSufficientAt tω N

    ProfileJoint : Set (lsuc 0ℓ ⊔ˡ e)
    ProfileJoint = 1 ≤ m → TupleBox m tω → ChainConnected tω → ∀ {M} → m + m ≤ M →
      ProfileMinimalAt tstar M → ProfileSufficientAt tω M → EverySize {ΘΨ} η A-stat finη finA tstar tω

  -- Sufficient for (θ , ψ) is sufficient for the profile of θ.
  JointProfiles : ∀ {n} → (D → Vec n) → Set (lsuc 0ℓ ⊔ˡ e)
  JointProfiles tω = EverySize {ΘΨ} η A-stat finη finA tstar tω → ∀ N → ProfileSufficientAt tω N

module _ {p D d : ℕ} (N : Deep p D d) {a b : Vec p} (σ : Sg → Sg) (m : ℕ) where

  private
    net : Input a b → Vec d
    net = embed ⟦ N ⟧ᵈ⟨ σ ⟩

  NetworkProfile : Set₂
  NetworkProfile = LocallyUC σ → 1 ≤ m → TupleBox m net →
    ∀ {Θ Ψ : QBS S} {k} (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
    (tstar : Input a b → Vec k) → ∀ {M} → m + m ≤ M →
    ProfileMinimalAt {Θ} {Ψ} η A-stat finη finA tstar tstar M →
    ProfileSufficientAt {Θ} {Ψ} η A-stat finη finA tstar net M →
    EverySize {_×Q_ S Θ Ψ} η A-stat finη finA tstar net
