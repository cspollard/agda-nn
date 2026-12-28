{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Stats.Pairs.AlmostMarginal from a head that is right off a null set of
-- a law of full support, and at every size.  Each proof has the type of
-- the same name in Stats.Pairs.AlmostMarginalStatements:
--
--   almost-marginal, almost-one-prior-marginal   marginal sufficiency at M
--                       and the head right everywhere
--   almost-marginal-pairs, almost-one-prior-marginal-pairs   so, if tstar
--                       is marginally minimal at M ≥ 2m, tω is sufficient
--                       at every size, for (θ , ψ) and for θ
--
-- Route.  The data sets off a null set are dense (Stats.Pairs.AlmostNull,
-- for the model on Θ × Ψ and the head pulled back along fst, which
-- density does not see).  Then Stats.Pairs.Marginal.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AlmostMarginalNull (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

open Bounded (Lebesgue.A (lemOf lem₁)) using (signedRing)
open SgLinAlg signedRing using (Vec)
open SFinite (lemOf lem₁) using (TQ)
open SignedTest lem₁ using (SgT; FinT; FinTs; _∘T_; FinT-∘T)
open NuisanceStatements lem₁ using (Pt)
open Hom

open import Stats.Pairs.AlmostMarginal lem₁ using (dense-marginal; one-prior-marginal)
open import Stats.Pairs.AlmostMarginalStatements lem₁
open import Stats.Pairs.AlmostNull lem₁ using (null-dense)
import Stats.Pairs.AlmostStatements lem₁ as Almost
open import Stats.Pairs.Marginal lem₁ using (marginal-joint; joint-marginals)

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  (ρ : Hom S Θ (TQ Ψ)) {e} {D : Set e} (tstar : D → Vec k) (M : ℕ)
  {n : ℕ} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z))
  (𝒳 : QBS S) (sets : Pt 𝒳 → (Fin M → D)) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

    q′ : Vec n → SgT ΘΨ
    q′ z = q z ∘T fstQ S {Θ} {Ψ}

    fq′ : ∀ z → FinT (q′ z)
    fq′ z = FinT-∘T {f = q z} (fstQ S {Θ} {Ψ}) (finq z)

  abstract
    almost-marginal : AlmostMarginal {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq 𝒳 sets
    almost-marginal P bad law continuous marginal right =
      dense-marginal {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq _ continuous marginal
        (null-dense {ΘΨ} η A-stat finη finA tstar tω M q′ fq′ 𝒳 sets P bad (proj₁ law) (proj₂ law))
        (λ { θ₀ θ₁ xs (x , off , refl) → right θ₀ θ₁ x off })

    almost-one-prior-marginal : AlmostOnePriorMarginal {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq 𝒳 sets
    almost-one-prior-marginal P bad law π continuous marginal proper right =
      one-prior-marginal {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq _ π continuous marginal
        (null-dense {ΘΨ} η A-stat finη finA tstar tω M q′ fq′ 𝒳 sets P bad (proj₁ law) (proj₂ law))
        proper (λ { xs (x , off , refl) → right x off })

  module _ (m : ℕ) where

    private
      every : Conclusion {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq →
        Pairs {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq 𝒳 sets m →
        EveryPair {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq
      every concl (1≤m , box , connected , m≤M , minimal) =
        pairs , λ N → joint-marginals {Θ} {Ψ} η A-stat finη finA tstar tω pairs
          (joint {Θ} {Ψ} η A-stat finη finA ρ tstar M) N
        where
        pairs = marginal-joint {Θ} {Ψ} η A-stat finη finA tstar (joint {Θ} {Ψ} η A-stat finη finA ρ tstar M) m tω
          1≤m box connected {M} m≤M minimal (proj₁ concl)

    abstract
      almost-marginal-pairs : AlmostMarginalPairs {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq 𝒳 sets m
      almost-marginal-pairs P bad law continuous marginal right hyp =
        every (almost-marginal P bad law continuous marginal right) hyp

      almost-one-prior-marginal-pairs :
        AlmostOnePriorMarginalPairs {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq 𝒳 sets m
      almost-one-prior-marginal-pairs P bad law π continuous marginal proper right hyp =
        every (almost-one-prior-marginal P bad law π continuous marginal proper right) hyp
