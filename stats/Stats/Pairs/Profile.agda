{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem for the profile likelihood of the parameter of interest
-- θ alone, with a nuisance ψ maximised out.  Each proof has the type of the
-- same name in Stats.Pairs.ProfileStatements:
--
--   likelihood-agrees   the likelihood is the one of CorollaryStatements
--   profile-sums        minimality of s at one size M ≥ 2m, and profile
--                       sufficiency of tω at M: sums of tω determine those
--                       of s at every size
--   profile-every-size  so tω is profile sufficient at every size if s is
--   profile-joint       if s is tstar, tω is sufficient for (θ , ψ)
--   joint-profiles      sufficient for (θ , ψ) is sufficient for the profile
--   network-profile     profile-joint for a deep network
--
-- Route.  As Stats.Pairs.Marginal: at size M equal sums of tω give equal
-- sums of s by minimality, a statement about sums only, which tuple-sums
-- carries to every size.  Equal sums of tstar give equal posteriors of
-- (θ , ψ).  For joint-profiles, equal posteriors under all two-point priors
-- give equal contrasts, and those give equal profile ratios (qbs's
-- contrast-profile).  It asks for a base measure, which only supplies a point
-- of Θ × Ψ; if Ψ has no point every profile is 0.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Profile (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.NuisanceExpFamily using (module NuisanceExpFamily)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; signedRing)
open OmegaSemiring (Lebesgue.A (lemOf lem₁)) using (_≈_; _≤_; refl; *-cong; ≤-antisym; ≤-trans; 0-least)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open NuisanceExpFamily lem₁ using (contrast-profile)
open NuisanceStatements lem₁ using (Pt; Lik; IsProfile; SameProfile)
open PosteriorContrast lem₁ using (pairPrior; posterior⇒contrast)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Continuity F L using (network-uc)
open import UAT.Net.Deep F L using (Deep)

open import Stats.Pairs.Affine lem₁ using (from-box⇒connected)
open import Stats.Pairs.Coordinates lem₁ using (ext)
open import Stats.Pairs.Example lem₁ using (sums-sufficient)
open import Stats.Pairs.Network lem₁ using (Input; embed; inputs-from-box; inputs-continuous)
open import Stats.Pairs.ProfileStatements lem₁
open import Stats.Pairs.Tuples lem₁ using (tuple-sums)

-- If ψ has no value, every supremum over ψ is 0.
no-nuisance : ∀ {Θ Ψ : QBS S} → (Pt Ψ → ⊥) → (ℓ ℓ′ : Lik {Θ} {Ψ}) → SameProfile {Θ} {Ψ} ℓ ℓ′
no-nuisance {Θ} {Ψ} none ℓ ℓ′ P P′ isP isP′ θ₀ θ₁ = *-cong (all-equal {ℓ} {P} isP θ₀ θ₁) (all-equal {ℓ′} {P′} isP′ θ₁ θ₀)
  where
  all-equal : ∀ {ℓ″ Q} → IsProfile {Θ} {Ψ} ℓ″ Q → ∀ (θ θ′ : Pt Θ) → Q θ ≈ Q θ′
  all-equal {ℓ″} {Q} isQ θ θ′ = ≤-antisym (below θ θ′) (below θ′ θ)
    where
    below : ∀ (θ θ′ : Pt Θ) → Q θ ≤ Q θ′
    below θ θ′ = ≤-trans (proj₂ (isQ θ) _ (λ ψ → ⊥-elim (none ψ))) 0-least

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  {e} {D : Set e} (tstar : D → Vec k) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

  likelihood-agrees : LikelihoodAgrees {Θ} {Ψ} η A-stat finη finA tstar
  likelihood-agrees μ xs p = refl

  joint-profiles : ∀ {n} (tω : D → Vec n) → JointProfiles {Θ} {Ψ} η A-stat finη finA tstar tω
  joint-profiles tω every N xs ys equal P P′ isP isP′ θ₀ θ₁ = decide (lem₁ (Pt Ψ))
    where
    contrast = posterior⇒contrast {ΘΨ} η A-stat finη finA (λ a → tstar (xs a)) (λ a → tstar (ys a))
      (λ p q → every N xs ys equal (pairPrior {ΘΨ} p q))

    decide : _ → _
    decide (inj₁ ψ) = contrast-profile {Θ} {Ψ} η A-stat finη finA (pairPrior {ΘΨ} (θ₀ , ψ) (θ₀ , ψ))
      (λ a → tstar (xs a)) (λ a → tstar (ys a)) contrast P P′ isP isP′ θ₀ θ₁
    decide (inj₂ none) = no-nuisance {Θ} {Ψ} none
      (likelihood {Θ} {Ψ} η A-stat finη finA tstar xs) (likelihood {Θ} {Ψ} η A-stat finη finA tstar ys)
      P P′ isP isP′ θ₀ θ₁

  module _ {n : ℕ} (m : ℕ) (tω : D → Vec n) where

    profile-sums : ∀ {j} (s : D → Vec j) → ProfileSums {Θ} {Ψ} η A-stat finη finA tstar m tω s
    profile-sums s 1≤m box conn {M} m≤M minimal suff =
      tuple-sums m tω 1≤m box conn s {M} m≤M (λ f g equal → minimal f g (suff f g equal))

    profile-every-size : ∀ {j} (s : D → Vec j) → ProfileEverySize {Θ} {Ψ} η A-stat finη finA tstar m tω s
    profile-every-size s 1≤m box conn {M} m≤M minimal every suff N xs ys equal =
      every N xs ys (profile-sums s 1≤m box conn {M} m≤M minimal suff N xs ys equal)

    profile-joint : ProfileJoint {Θ} {Ψ} η A-stat finη finA tstar m tω
    profile-joint 1≤m box conn {M} m≤M minimal suff N xs ys equal =
      sums-sufficient {ΘΨ} η A-stat finη finA (λ i → tstar (xs i)) (λ i → tstar (ys i))
        (profile-sums tstar 1≤m box conn {M} m≤M minimal suff N xs ys equal)

module _ {p D d : ℕ} (N : Deep p D d) {a b : Vec p} (σ : Sg → Sg) (m : ℕ) where

  network-profile : NetworkProfile N {a} {b} σ m
  network-profile uc 1≤m box {Θ} {Ψ} η A-stat finη finA tstar {M} m≤M minimal suff =
    profile-joint {Θ} {Ψ} η A-stat finη finA tstar m net 1≤m box connected {M} m≤M minimal suff
    where
    net : Input a b → Vec d
    net = embed ⟦ N ⟧ᵈ⟨ σ ⟩

    net-uc = network-uc isArchimedean uc N (ext a) (ext b)

    connected = from-box⇒connected net (inputs-from-box net-uc) (inputs-continuous net-uc)
