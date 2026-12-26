{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem for the posterior of the parameter of interest θ alone,
-- with a nuisance ψ integrated out: statements, as types.  The family has
-- parameters (θ , ψ); a family of joint priors μs i is given, which may be one
-- prior, or all π(dθ) ρ(dψ) for one ρ (`times ρ`), or all priors.
--
--   SameMarginals       two data sets have the same posterior of θ, for every
--                       prior of the family
--   MarginalSufficientAt   equal sums of tω at size N give this
--   MarginalMinimalAt   this gives equal sums of s, at size M only
--
--   MarginalSums        if s is minimal at one size M ≥ 2m and tω is marginally
--                       sufficient at M, sums of tω determine those of s at
--                       every size
--   MarginalEverySize   so tω is marginally sufficient at every size if s is
--   MarginalJoint       if s is the statistic tstar of the family, tω is even
--                       sufficient for (θ , ψ) at every size, and so
--   JointMarginals      for θ, under every joint prior
--   NetworkMarginal     MarginalJoint for a deep network
--
-- Minimality is what an integral can destroy: it holds for the example of
-- Stats.Pairs.GaussNuisanceStatements, and fails there for a known variance.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.MarginalStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _≤_; _+_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_)
open ExpFamAlg signedRing using (sumV)
open SFinite (lemOf lem₁) using (module C; XW; TQ)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open BoolOn S using (constQ)
open CondIID lem₁ using (jointM)
open NuisanceStatements lem₁ using (SameMarginal)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Continuity F L using (LocallyUC)
open import UAT.Net.Deep F L using (Deep)

open import Stats.Pairs.Affine lem₁ using (ChainConnected)
open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood; EverySize)
open import Stats.Pairs.Network lem₁ using (Input; embed)
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox)

Prior : QBS S → Set₁
Prior X = C.Pre (XW X)

-- The priors π(dθ) ρ(dψ), one for each π.
times : ∀ {Θ Ψ : QBS S} → Prior Ψ → Prior Θ → Prior (_×Q_ S Θ Ψ)
times {Θ} {Ψ} ρ π = jointM {Θ} {Ψ} π (constQ {Θ} {TQ Ψ} ρ)

-- Equal sums of t are equal sums of s, at every size.
SumsDetermine : ∀ {e} {D : Set e} {n j} → (D → Vec n) → (D → Vec j) → Set (lsuc 0ℓ ⊔ˡ e)
SumsDetermine {D = D} t s = ∀ N (xs ys : Fin N → D) →
  sumV (λ i → t (xs i)) ≈V sumV (λ i → t (ys i)) → sumV (λ i → s (xs i)) ≈V sumV (λ i → s (ys i))

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  {e} {D : Set e} (tstar : D → Vec k) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

  module _ {I : Set₁} (μs : I → Prior ΘΨ) where

    -- (Posteriors are compared as normalised; for a prior with an infinite
    -- evidence there is nothing to compare.)
    SameMarginals : ∀ {N} → (Fin N → D) → (Fin N → D) → Set₁
    SameMarginals xs ys = ∀ i → SameMarginal {Θ} {Ψ} (μs i)
      (likelihood {ΘΨ} η A-stat finη finA tstar (μs i) xs) (likelihood {ΘΨ} η A-stat finη finA tstar (μs i) ys)

    MarginalSufficientAt : ∀ {n} → (D → Vec n) → ℕ → Set (lsuc 0ℓ ⊔ˡ e)
    MarginalSufficientAt t N = ∀ (xs ys : Fin N → D) →
      sumV (λ i → t (xs i)) ≈V sumV (λ i → t (ys i)) → SameMarginals xs ys

    MarginalMinimalAt : ∀ {j} → (D → Vec j) → ℕ → Set (lsuc 0ℓ ⊔ˡ e)
    MarginalMinimalAt s M = ∀ (xs ys : Fin M → D) →
      SameMarginals xs ys → sumV (λ i → s (xs i)) ≈V sumV (λ i → s (ys i))

    module _ {n : ℕ} (m : ℕ) (tω : D → Vec n) where

      MarginalSums : ∀ {j} → (D → Vec j) → Set (lsuc 0ℓ ⊔ˡ e)
      MarginalSums s = 1 ≤ m → TupleBox m tω → ChainConnected tω → ∀ {M} → m + m ≤ M →
        MarginalMinimalAt s M → MarginalSufficientAt tω M → SumsDetermine tω s

      MarginalEverySize : ∀ {j} → (D → Vec j) → Set (lsuc 0ℓ ⊔ˡ e)
      MarginalEverySize s = 1 ≤ m → TupleBox m tω → ChainConnected tω → ∀ {M} → m + m ≤ M →
        MarginalMinimalAt s M → (∀ N → MarginalSufficientAt s N) →
        MarginalSufficientAt tω M → ∀ N → MarginalSufficientAt tω N

      MarginalJoint : Set (lsuc 0ℓ ⊔ˡ e)
      MarginalJoint = 1 ≤ m → TupleBox m tω → ChainConnected tω → ∀ {M} → m + m ≤ M →
        MarginalMinimalAt tstar M → MarginalSufficientAt tω M → EverySize {ΘΨ} η A-stat finη finA tstar tω

  -- Sufficient for (θ , ψ) is sufficient for θ, under any priors.
  JointMarginals : ∀ {n} → (D → Vec n) → Set (lsuc (lsuc 0ℓ) ⊔ˡ e)
  JointMarginals tω = EverySize {ΘΨ} η A-stat finη finA tstar tω →
    ∀ {I : Set₁} (μs : I → Prior ΘΨ) N → MarginalSufficientAt μs tω N

module _ {p D d : ℕ} (N : Deep p D d) {a b : Vec p} (σ : Sg → Sg) (m : ℕ) where

  private
    net : Input a b → Vec d
    net = embed ⟦ N ⟧ᵈ⟨ σ ⟩

  NetworkMarginal : Set₂
  NetworkMarginal = LocallyUC σ → 1 ≤ m → TupleBox m net →
    ∀ {Θ Ψ : QBS S} {k} (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
    (tstar : Input a b → Vec k) {I : Set₁} (μs : I → Prior (_×Q_ S Θ Ψ)) → ∀ {M} → m + m ≤ M →
    MarginalMinimalAt {Θ} {Ψ} η A-stat finη finA tstar μs tstar M →
    MarginalSufficientAt {Θ} {Ψ} η A-stat finη finA tstar μs net M →
    EverySize {_×Q_ S Θ Ψ} η A-stat finη finA tstar net
