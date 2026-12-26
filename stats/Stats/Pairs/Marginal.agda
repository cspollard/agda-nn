{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem for the posterior of the parameter of interest θ alone,
-- with a nuisance ψ integrated out.  Each proof has the type of the same
-- name in Stats.Pairs.MarginalStatements:
--
--   marginal-sums        minimality of s at one size M ≥ 2m, and marginal
--                        sufficiency of tω at M: sums of tω determine those
--                        of s at every size
--   marginal-every-size  so tω is marginally sufficient at every size if s is
--   marginal-joint       if s is tstar, tω is sufficient for (θ , ψ)
--   joint-marginals      sufficient for (θ , ψ) is sufficient for θ
--   network-marginal     marginal-joint for a deep network
--
-- Route.  At size M, equal sums of tω give equal marginal posteriors, and by
-- minimality equal sums of s.  This is a statement about sums only, which
-- UAT.Pairs.Tuples carries to every size (Stats.Pairs.Tuples, tuple-sums).
-- Equal sums of tstar give equal posteriors of (θ , ψ); equal posteriors of
-- (θ , ψ) under all two-point priors give equal contrasts, and then the
-- likelihoods are proportional, so the marginals agree (qbs's
-- NuisanceExpFamily).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Marginal (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.NuisanceExpFamily using (module NuisanceExpFamily)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open NuisanceExpFamily lem₁ using (contrast-marginal)
open PosteriorContrast lem₁ using (pairPrior; posterior⇒contrast)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Continuity F L using (network-uc)
open import UAT.Net.Deep F L using (Deep)

open import Stats.Pairs.Affine lem₁ using (from-box⇒connected)
open import Stats.Pairs.Coordinates lem₁ using (ext)
open import Stats.Pairs.Example lem₁ using (sums-sufficient)
open import Stats.Pairs.MarginalStatements lem₁
open import Stats.Pairs.Network lem₁ using (Input; embed; inputs-from-box; inputs-continuous)
open import Stats.Pairs.Tuples lem₁ using (tuple-sums)

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  {e} {D : Set e} (tstar : D → Vec k) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

  module _ {I : Set₁} (μs : I → Prior ΘΨ) {n : ℕ} (m : ℕ) (tω : D → Vec n) where

    marginal-sums : ∀ {j} (s : D → Vec j) → MarginalSums {Θ} {Ψ} η A-stat finη finA tstar μs m tω s
    marginal-sums s 1≤m box conn {M} m≤M minimal suff =
      tuple-sums m tω 1≤m box conn s {M} m≤M (λ f g equal → minimal f g (suff f g equal))

    marginal-every-size : ∀ {j} (s : D → Vec j) → MarginalEverySize {Θ} {Ψ} η A-stat finη finA tstar μs m tω s
    marginal-every-size s 1≤m box conn {M} m≤M minimal every suff N xs ys equal =
      every N xs ys (marginal-sums s 1≤m box conn {M} m≤M minimal suff N xs ys equal)

    marginal-joint : MarginalJoint {Θ} {Ψ} η A-stat finη finA tstar μs m tω
    marginal-joint 1≤m box conn {M} m≤M minimal suff N xs ys equal =
      sums-sufficient {ΘΨ} η A-stat finη finA (λ i → tstar (xs i)) (λ i → tstar (ys i))
        (marginal-sums tstar 1≤m box conn {M} m≤M minimal suff N xs ys equal)

  joint-marginals : ∀ {n} (tω : D → Vec n) → JointMarginals {Θ} {Ψ} η A-stat finη finA tstar tω
  joint-marginals tω every μs N xs ys equal i =
    contrast-marginal {Θ} {Ψ} η A-stat finη finA (μs i) (λ a → tstar (xs a)) (λ a → tstar (ys a))
      (posterior⇒contrast {ΘΨ} η A-stat finη finA (λ a → tstar (xs a)) (λ a → tstar (ys a))
        (λ θ₀ θ₁ → every N xs ys equal (pairPrior {ΘΨ} θ₀ θ₁)))
      (μs i)

module _ {p D d : ℕ} (N : Deep p D d) {a b : Vec p} (σ : Sg → Sg) (m : ℕ) where

  network-marginal : NetworkMarginal N {a} {b} σ m
  network-marginal uc 1≤m box {Θ} {Ψ} η A-stat finη finA tstar μs {M} m≤M minimal suff =
    marginal-joint {Θ} {Ψ} η A-stat finη finA tstar μs m net 1≤m box connected {M} m≤M minimal suff
    where
    net : Input a b → Vec d
    net = embed ⟦ N ⟧ᵈ⟨ σ ⟩

    net-uc = network-uc isArchimedean uc N (ext a) (ext b)

    connected = from-box⇒connected net (inputs-from-box net-uc) (inputs-continuous net-uc)
