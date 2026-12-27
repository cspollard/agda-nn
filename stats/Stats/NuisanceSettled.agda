{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Heads that are about θ alone, with no minimal statistic to supply
-- (UAT.md, "B20f"; the algebra is UAT.Exchange.Settled).
--
-- An embedder t is trained on the posterior of θ, with the nuisance ψ
-- integrated out (MarginalHead) or profiled out (ProfileHead).  Then it is
-- right at other sizes if, at the training sizes, data sets that give the
-- same answer now still do after adding any data (Settled).
--
--   Evidences μs     every data set has a normalisable posterior of θ
--   Profiles         every profile likelihood is in (0, ∞)
--   marginal-posterior, profile-posterior
--                    then "same answer" is an equivalence.  Without them it
--                    need not be: qbs asks nothing of two posteriors if one
--                    cannot be normalised
--   two-point        Evidences for the priors (δ_θ₀ + δ_θ₁) ⋉ ρ, if the
--                    marginal likelihood is in (0, ∞) at every θ
--   marginal-small-settled, profile-small-settled
--                    settled and right at all sizes up to d, so right at
--                    each size n with LinkedAt d n (any monoid)
--   marginal-one-settled, profile-one-settled
--                    the same from one size K ≥ d, if Always is cancellative
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.NuisanceSettled (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans)
open import Data.Nat.Base using (_≤_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Level; _⊔_) renaming (suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceProfile using (module NuisanceProfile)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

open OmegaSemiring (Lebesgue.A (lemOf lem₁)) using (_≈_; _+_; _*_; 1#; *-cong; +-cong; *-identityˡ; *-identityʳ; commutativeSemiring)
  renaming (refl to ≈-refl; sym to ≈-sym; trans to ≈-trans)
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

import UAT.Exchange.Base as Base
open import UAT.Exchange.Settled

open SFinite (lemOf lem₁) using (module C; XW; TQ)
open HeadsStatements lem₁ using (lik; Normalisable)
open Nuisance lem₁ using (joint-marginal; marginal-density)
open CondIID lem₁ using (jointM)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior; sum-inverse)
open SFiniteReweight (lemOf lem₁) using (∫ᴹ-reweight; mulH)
open Weights (lemOf lem₁) using (constW)
open NuisanceProfile lem₁ using (profile-exists; joint-profile)
open NuisanceStatements lem₁ using (Pt; Lik; Positive; marg; marginalLik; Proportional; IsProfile; marginalPosterior)
open Hom

open import Stats.Join lem₁ using (positive-one; positive-mul; cancelˡ)
open import Stats.NuisanceHeadStatements lem₁ using (MarginalHead; ProfileHead)

module _ {Θ Ψ : QBS S} {δ : Level} {D : Set δ} (L : D → Lik {Θ} {Ψ}) where

  private
    ΘΨ = _×Q_ S Θ Ψ

    ℓ[_] : List D → Lik {Θ} {Ψ}
    ℓ[ xs ] = lik {Θ} {Ψ} L xs

    -- the likelihood ignores the order of the data
    reordered : ∀ {xs ys} → xs ↭ ys → ∀ p → map ℓ[ xs ] ⟨$⟩ p ≈ map ℓ[ ys ] ⟨$⟩ p
    reordered refl p = ≈-refl
    reordered (prep x e) p = *-cong ≈-refl (reordered e p)
    reordered (swap {xs} {ys} x y e) p = ≈-trans (*-cong ≈-refl (*-cong ≈-refl (reordered e p)))
      (solve 3 (λ a b c → a :* (b :* c) := b :* (a :* c)) ≈-refl
        (map (L x) ⟨$⟩ p) (map (L y) ⟨$⟩ p) (map ℓ[ ys ] ⟨$⟩ p))
    reordered (trans e e′) p = ≈-trans (reordered e p) (reordered e′ p)

    proportional : ∀ {xs ys} → xs ↭ ys → Proportional {ΘΨ} ℓ[ xs ] ℓ[ ys ]
    proportional e = 1# , positive-one , λ p → ≈-trans (reordered e p) (≈-sym (*-identityˡ _))

  Evidences : ∀ {i} {I : Set i} → (I → C.Pre (XW ΘΨ)) → Set (δ ⊔ i ⊔ lsuc 0ℓ)
  Evidences μs = ∀ i xs → Normalisable {Θ} (marginalPosterior {Θ} {Ψ} (μs i) ℓ[ xs ])

  TwoPoint : Hom S Θ (TQ Ψ) → Pt Θ × Pt Θ → C.Pre (XW ΘΨ)
  TwoPoint ρ (θ₀ , θ₁) = jointM {Θ} {Ψ} (pairPrior {Θ} θ₀ θ₁) ρ

  two-point : ∀ ρ → (∀ xs θ → Positive (marg {Θ} {Ψ} ρ ℓ[ xs ] θ)) → Evidences (TwoPoint ρ)
  two-point ρ positive (θ₀ , θ₁) xs = proj₁ inverse ,
    ≈-trans (*-cong mass (≈-refl {proj₁ inverse})) (proj₂ inverse)
    where
    π = pairPrior {Θ} θ₀ θ₁
    l₀ = marg {Θ} {Ψ} ρ ℓ[ xs ] θ₀
    l₁ = marg {Θ} {Ψ} ρ ℓ[ xs ] θ₁
    inverse = sum-inverse l₀ l₁ (proj₁ (positive xs θ₀)) (proj₂ (positive xs θ₀)) (proj₂ (positive xs θ₁))

    mass = ≈-trans (marginal-density {Θ} {Ψ} π ρ ℓ[ xs ] (constW {Θ} 1#))
      (≈-trans (∫ᴹ-reweight {Θ} (marginalLik {Θ} {Ψ} ρ ℓ[ xs ]) π (constW {Θ} 1#))
        (≈-trans (∫-pairPrior {Θ} θ₀ θ₁ (mulH {Θ} (marginalLik {Θ} {Ψ} ρ ℓ[ xs ]) (constW {Θ} 1#)))
          (+-cong (*-identityʳ l₀) (*-identityʳ l₁))))

  Profiles : Set (δ ⊔ lsuc 0ℓ)
  Profiles = ∀ xs P → IsProfile {Θ} {Ψ} ℓ[ xs ] P → ∀ θ → Positive (P θ)

  module _ {c ℓ : Level} (M : CommutativeMonoid c ℓ) (t : D → CommutativeMonoid.Carrier M) where
    open Base M using (IsPosterior; LinkedAt; StablyLinkedAt; SufficientAt; SufficientUpTo; Cancellative)

    module _ {i} {I : Set i} (μs : I → C.Pre (XW ΘΨ)) (evidences : Evidences μs) where

      private
        _~_ = MarginalHead {Θ} {Ψ} L μs

      marginal-posterior : IsPosterior _~_
      marginal-posterior = record
        { isEquiv = record
          { refl  = λ {xs} → same (refl {xs = xs})
          ; sym   = λ e i n n′ hn hn′ f → ≈-sym (e i n′ n hn′ hn f)
          ; trans = λ {_} {ys} e e′ i n n′ hn hn′ f →
              ≈-trans (e i n (proj₁ (evidences i ys)) hn (proj₂ (evidences i ys)) f)
                      (e′ i (proj₁ (evidences i ys)) n′ (proj₂ (evidences i ys)) hn′ f)
          }
        ; reorder = same
        }
        where
        same : ∀ {xs ys} → xs ↭ ys → xs ~ ys
        same {xs} {ys} e i = joint-marginal {Θ} {Ψ} ℓ[ xs ] ℓ[ ys ] (proportional e) (μs i)

      marginal-small-settled : ∀ {d} → (∀ k → k ≤ d → Settled _~_ k) → SufficientUpTo t _~_ d →
        ∀ n → LinkedAt t d n → SufficientAt t _~_ n
      marginal-small-settled settled suff n linked =
        now _~_ M t n (small-sizes _~_ M t marginal-posterior settled suff n linked)

      marginal-one-settled : Cancellative (Always _~_) → ∀ {d K} → d ≤ K → Settled _~_ K → SufficientAt t _~_ K →
        ∀ n → StablyLinkedAt t d n → SufficientAt t _~_ n
      marginal-one-settled cancel d≤K settled suff n linked =
        now _~_ M t n (one-size _~_ M t marginal-posterior cancel d≤K settled suff n linked)

    module _ (profiles : Profiles) where

      private
        _~_ = ProfileHead {Θ} {Ψ} L

      profile-posterior : IsPosterior _~_
      profile-posterior = record
        { isEquiv = record
          { refl  = λ {xs} → same (refl {xs = xs})
          ; sym   = λ e P P′ isP isP′ θ₀ θ₁ → ≈-trans (*-comm′ _ _)
              (≈-trans (≈-sym (e P′ P isP′ isP θ₀ θ₁)) (*-comm′ _ _))
          ; trans = λ {_} {ys} → through ys
          }
        ; reorder = same
        }
        where
        *-comm′ = OmegaSemiring.*-comm (Lebesgue.A (lemOf lem₁))

        same : ∀ {xs ys} → xs ↭ ys → xs ~ ys
        same {xs} {ys} e = joint-profile {Θ} {Ψ} ℓ[ xs ] ℓ[ ys ] (proportional e)

        -- multiply the two equations and cancel the profile of ys
        through : ∀ ys {xs zs} → xs ~ ys → ys ~ zs → xs ~ zs
        through ys e e′ P P″ isP isP″ θ₀ θ₁ =
          cancelˡ (Q θ₁ * Q θ₀) (P θ₀ * P″ θ₁) (P θ₁ * P″ θ₀) (positive-mul (pos θ₁) (pos θ₀))
            (≈-trans (arrange (Q θ₁) (Q θ₀) (P θ₀) (P″ θ₁))
              (≈-trans (*-cong (e P Q isP isQ θ₀ θ₁) (e′ Q P″ isQ isP″ θ₀ θ₁))
                (arrange′ (Q θ₁) (Q θ₀) (P θ₁) (P″ θ₀))))
          where
          Q = proj₁ (profile-exists {Θ} {Ψ} ℓ[ ys ])
          isQ = proj₂ (profile-exists {Θ} {Ψ} ℓ[ ys ])
          pos = profiles ys Q isQ

          arrange : ∀ a b u v → (a * b) * (u * v) ≈ (u * a) * (b * v)
          arrange = solve 4 (λ a b u v → (a :* b) :* (u :* v) := (u :* a) :* (b :* v)) ≈-refl

          arrange′ : ∀ a b u v → (u * b) * (a * v) ≈ (a * b) * (u * v)
          arrange′ = solve 4 (λ a b u v → (u :* b) :* (a :* v) := (a :* b) :* (u :* v)) ≈-refl

      profile-small-settled : ∀ {d} → (∀ k → k ≤ d → Settled _~_ k) → SufficientUpTo t _~_ d →
        ∀ n → LinkedAt t d n → SufficientAt t _~_ n
      profile-small-settled settled suff n linked =
        now _~_ M t n (small-sizes _~_ M t profile-posterior settled suff n linked)

      profile-one-settled : Cancellative (Always _~_) → ∀ {d K} → d ≤ K → Settled _~_ K → SufficientAt t _~_ K →
        ∀ n → StablyLinkedAt t d n → SufficientAt t _~_ n
      profile-one-settled cancel d≤K settled suff n linked =
        now _~_ M t n (one-size _~_ M t profile-posterior cancel d≤K settled suff n linked)
