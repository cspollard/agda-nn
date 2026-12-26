{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- From one training size to sufficiency in every sense at every size:
-- statements, as types.  The proofs are in Stats.Join.
--
-- Data x : D have independent positive likelihoods L x (θ , ψ), and are
-- embedded by t : D → M, for any commutative monoid M.  "Exact at N"
-- (ExactAt) says that data sets of size N with equal pools have the same
-- posterior of all parameters, for one prior μ that sees every point: what a
-- head trained at size N on the joint posterior gives if it is exact.
--
--   ExactUpTo      exact at the single size N is the same as: exchanging
--                  at most N data for others with the same pool does not
--                  change the likelihood ratios
--   EnoughFor      N is enough for the model L: if those exchanges do
--                  not change its likelihood ratios, no change of a data
--                  set that keeps its size and pool does
--   JoinModel      if N is enough for L, exact at N gives sufficiency in
--                  every sense at every size: equal posteriors and
--                  marginal posteriors under every prior, equal profile
--                  likelihood ratios, and Fisher and Neyman's
--                  factorisation (SufficientEverySense, from qbs)
--   EnoughForAll   N is enough for every model if equal pools are
--                  RootLinked by exchanges of at most N data
--   Join           the two together: exact at N, and N enough for t
--   NotEnough      with three kinds of data and pools in ℕ there is, for
--                  every N, a model with a posterior exact at N, whose
--                  likelihood ratios are not determined by the pool at N + 1
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.JoinStatements (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; length)
open import Data.Nat.Base using (ℕ; suc; _≤_)
open import Data.Nat.Properties using (+-0-commutativeMonoid)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Level; _⊔_) renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Relation.Nullary.Negation.Core using (¬_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

import UAT.Exchange.Base as Base
import UAT.Exchange.SizeStatements as Size

open SFinite (lemOf lem₁) using (module C; XW)
open SFiniteReweight (lemOf lem₁) using (reweightPre)
open HeadsStatements lem₁ using (lik; Normalisable; SamePosterior; Seen; SufficientEverySense)
open NuisanceStatements lem₁ using (Pt; Lik; Positive; SameRatio)
open Hom

module _ {Θ Ψ : QBS S} {δ : Level} {D : Set δ} (L : D → Lik {Θ} {Ψ}) where

  private
    ΘΨ = _×Q_ S Θ Ψ

  PositiveLik : Set (δ ⊔ lsuc 0ℓ)
  PositiveLik = ∀ x p → Positive (map (L x) ⟨$⟩ p)

  -- equal likelihood ratios between all points
  SameLik : Rel (List D) (lsuc 0ℓ)
  SameLik xs ys = SameRatio (map (lik {Θ} {Ψ} L xs) ⟨$⟩_) (map (lik {Θ} {Ψ} L ys) ⟨$⟩_)

  module _ {c ℓ : Level} (M : CommutativeMonoid c ℓ) (t : D → CommutativeMonoid.Carrier M) where
    open CommutativeMonoid M using () renaming (_≈_ to _≈ₘ_)
    open Base M using (pool; SufficientUpTo; SufficientAt)

    -- what the embedding keeps of a data set
    SamePool : Rel (List D) ℓ
    SamePool xs ys = length xs ≡ length ys × pool t xs ≈ₘ pool t ys

    -- the posterior is defined at size N, and the prior sees every point
    Proper : C.Pre (XW ΘΨ) → ℕ → Set (δ ⊔ lsuc 0ℓ)
    Proper μ N =
      (∀ xs → length xs ≡ N → Normalisable {ΘΨ} (reweightPre {ΘΨ} (lik {Θ} {Ψ} L xs) μ)) ×
      (∀ xs ys p → length xs ≡ N → length ys ≡ N → Seen {ΘΨ} μ (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys) p)

    ExactAt : C.Pre (XW ΘΨ) → ℕ → Set (δ ⊔ ℓ ⊔ lsuc 0ℓ)
    ExactAt μ N = SufficientAt t (λ xs ys → SamePosterior {ΘΨ} μ (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys)) N

    ExactUpTo : Set (δ ⊔ ℓ ⊔ lsuc 0ℓ)
    ExactUpTo = D → PositiveLik → ∀ μ N → Proper μ N → ExactAt μ N Size.⇔ SufficientUpTo t SameLik N

    EnoughFor : ℕ → Set (δ ⊔ ℓ ⊔ lsuc 0ℓ)
    EnoughFor N = SufficientUpTo t SameLik N → ∀ n → SufficientAt t SameLik n

    JoinModel : Set (δ ⊔ ℓ ⊔ lsuc 0ℓ)
    JoinModel = D → Pt ΘΨ → PositiveLik → ∀ μ N → Proper μ N → EnoughFor N → ExactAt μ N →
      SufficientEverySense {Θ} {Ψ} L SamePool 0

    EnoughForAll : Set (δ ⊔ ℓ ⊔ lsuc 0ℓ)
    EnoughForAll = PositiveLik → ∀ N → Size.Everywhere M t (Size.RootLinked M t N) → EnoughFor N

    Join : Set (δ ⊔ ℓ ⊔ lsuc 0ℓ)
    Join = D → Pt ΘΨ → PositiveLik → ∀ μ N → Proper μ N → Size.Everywhere M t (Size.RootLinked M t N) → ExactAt μ N →
      SufficientEverySense {Θ} {Ψ} L SamePool 0

NotEnough : Set (lsuc (lsuc 0ℓ))
NotEnough = ∀ N → Σ[ t ∈ (Fin 3 → ℕ) ] Σ[ Θ ∈ QBS S ] Σ[ Ψ ∈ QBS S ] Σ[ L ∈ (Fin 3 → Lik {Θ} {Ψ}) ]
  Σ[ μ ∈ C.Pre (XW (_×Q_ S Θ Ψ)) ]
    PositiveLik {Θ} {Ψ} L × Proper {Θ} {Ψ} L +-0-commutativeMonoid t μ N × ExactAt {Θ} {Ψ} L +-0-commutativeMonoid t μ N ×
    ¬ Base.SufficientAt +-0-commutativeMonoid t (SameLik {Θ} {Ψ} L) (suc N)
