{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A perfect optimum of the training loss gives every size: statements,
-- as types.  The proofs are in Stats.Pairs.Perfect (the theorems) and
-- Stats.Pairs.PerfectLaw (at the law of the data); an example that meets
-- the hypotheses is Stats.Pairs.PerfectExample.
--
-- The model, tstar, tω, the head q, HeadContinuous, RightAt and the null
-- sets are those of Stats.Pairs.AlmostStatements: 𝒳 is a space of data
-- sets, sets x the data set of x, of size M, and P a measure on 𝒳.
--
--   KLAt μ xs ℓ   ℓ = KL (true posterior of xs ‖ head's posterior at the
--                 pool of xs), under the prior μ.  Both posteriors exist.
--                 The base measure is the head's posterior Q; ratio is a
--                 density of the true one against Q, and the divergence
--                 is qbs's KL Q ratio = ∫ ratio log ratio dQ.
--   LossIsKL      the measurable function loss on 𝒳 is that divergence
--                 at every data set
--   SeesOff bad   μ sees every parameter (qbs's Seen, for the head's
--                 weight and the likelihood) at the data sets with bad = 0
--
--   ZeroRight     divergence 0: the head's posterior is the true one
--   RightZero     and conversely
--   PerfectRight  the head is right wherever the loss is 0
--   PerfectSufficient, PerfectHead, PerfectPairs
--                 if ∫ loss dP = 0, P has full support and the head is
--                 continuous in the pool: the embedder is sufficient at
--                 size M, the head is right at every data set of size M
--                 under every prior, and, with Regular tω and M ≥ 2, the
--                 embedder is sufficient at every size
--
-- At the law of the data.  ν is a base measure on 𝒳, and ℓ and H are the
-- log-likelihood and the head's log-weight, jointly measurable in
-- (θ , x).  evidence x = ∫ e^{ℓ(θ,x)} μ(dθ), and law = evidence · ν is
-- the marginal law of the data when e^{ℓ(θ,·)} is the density of the
-- data against ν given θ.
--
--   KLMeasurable  the divergence is a measurable function of the data set
--   LawSupport    if ν has full support, so has law
--   LawPairs      the conclusion of PerfectPairs, from ∫ kl d law = 0
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.PerfectStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (signedRing)
open OmegaSemiring A using (_≈_; 0#; 1#) renaming (_*_ to _·_)
open SgLinAlg signedRing using (Vec)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SFiniteNorm (lemOf lem₁) using (massP)
open SFiniteReweight (lemOf lem₁) using (reweightPre)
open SFiniteSum (lemOf lem₁) using (scalePre)
open Product (lemOf lem₁) using (intL)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open ExpWeight lem₁ using (expW; expWT; atSg)
open Entropy lem₁ using (densPre)
open KLDiv lem₁ using (KLInt; KL)
open SignedInf lem₁ using (_≃∞_; fromPos)
open HeadsStatements lem₁ using (Normalisable; Seen)
open Hom using (map)

open import Stats.Pairs.CorollaryStatements lem₁ using (Regular)
open import Stats.Pairs.AlmostStatements lem₁
open import Stats.Pairs.Theorem lem₁ using (SufficientAt)

------------------------------------------------------------------------
-- ℓ = KL (posterior for the weight w ‖ posterior for the weight v)

module _ {Θ : QBS S} (μ : C.Pre (XW Θ)) (v w : Hom S Θ WQ) where

  -- n normalises the weight u
  Normalises : Hom S Θ WQ → Cut → Set₁
  Normalises u n = massP {Θ} (reweightPre {Θ} u μ) · n ≈ 1#

  -- (A nest of Σ, as a record takes more than 2 GB to check.)
  KLOf : Cut → Set₁
  KLOf ℓ = Σ[ n ∈ Cut ] Σ[ n′ ∈ Cut ] (Normalises v n × Normalises w n′ × (Σ[ ratio ∈ Hom S Θ WQ ]
    (let Q = scalePre {Θ} n (reweightPre {Θ} v μ)
         P = scalePre {Θ} n′ (reweightPre {Θ} w μ)
     in (∀ f → ∫ᴹ {Θ} (densPre {Θ} Q ratio) f ≈ ∫ᴹ {Θ} P f) ×
        (Σ[ i ∈ KLInt {Θ} Q ratio ] (KL {Θ} Q ratio i ≃∞ fromPos ℓ)))))

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
         {e} {D : Set e} {m : ℕ} (tstar : D → Vec k) (tω : D → Vec m) (M : ℕ)
         (q : Vec m → SgT Θ) (finq : ∀ z → FinT (q z)) where

  private
    Point : Set₁
    Point = Setoid.Carrier (QBS.Carrier Θ)

    Prior : Set₁
    Prior = C.Pre (XW Θ)

    Data : Set e
    Data = Fin M → D

    head : Data → Hom S Θ WQ
    head xs = headWeight {Θ} η A-stat finη finA tstar tω M q finq
                (pool {Θ} η A-stat finη finA tstar tω M q finq xs)

    truth : Prior → Data → Hom S Θ WQ
    truth μ xs = trueWeight {Θ} η A-stat finη finA tstar tω M q finq μ xs

  -- both posteriors are defined
  Posteriors : Prior → Data → Set₁
  Posteriors μ xs = Normalisable {Θ} (reweightPre {Θ} (head xs) μ) × Normalisable {Θ} (reweightPre {Θ} (truth μ xs) μ)

  KLAt : Prior → Data → Cut → Set₁
  KLAt μ xs ℓ = KLOf {Θ} μ (head xs) (truth μ xs) ℓ

  ZeroRight : Set (lsuc 0ℓ ⊔ˡ e)
  ZeroRight = ∀ μ xs → KLAt μ xs 0# → RightAt {Θ} η A-stat finη finA tstar tω M q finq μ xs

  RightZero : Set (lsuc 0ℓ ⊔ˡ e)
  RightZero = ∀ μ xs → Posteriors μ xs → RightAt {Θ} η A-stat finη finA tstar tω M q finq μ xs → KLAt μ xs 0#

  module _ (𝒳 : QBS S) (sets : Setoid.Carrier (QBS.Carrier 𝒳) → Data) where

    private
      Point𝒳 : Set₁
      Point𝒳 = Setoid.Carrier (QBS.Carrier 𝒳)

      Measure : Set₁
      Measure = C.Pre (XW 𝒳)

      Fn : Set₁
      Fn = Hom S 𝒳 WQ

      Support : Measure → Set (lsuc 0ℓ ⊔ˡ e)
      Support = FullSupport {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets

      Cont : Set (lsuc 0ℓ)
      Cont = HeadContinuous q finq

      Sizes : Set (lsuc 0ℓ ⊔ˡ e)
      Sizes = EverySizeSufficient {Θ} η A-stat finη finA tstar tω M q finq

    LossIsKL : Fn → Prior → Set₁
    LossIsKL loss μ = ∀ x → KLAt μ (sets x) (map loss ⟨$⟩ x)

    SeesOff : Fn → Prior → Set₁
    SeesOff bad μ = ∀ x → (map bad ⟨$⟩ x) ≈ 0# → ∀ θ →
      Seen {Θ} μ (head (sets x)) (truth μ (sets x)) θ × Seen {Θ} μ (truth μ (sets x)) (head (sets x)) θ

    PerfectRight : Set₁
    PerfectRight = ∀ μ loss → LossIsKL loss μ →
      HeadRightOff {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets loss μ

    -- the hypotheses of the three theorems
    Perfect : ∀ {c} → Set c → Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ c)
    Perfect C = ∀ (P : Measure) (loss : Fn) μ → LossIsKL loss μ → ∫ᴹ {𝒳} P loss ≈ 0# →
      Support P → Cont → SeesOff loss μ → C

    PerfectSufficient : Set (lsuc 0ℓ ⊔ˡ e)
    PerfectSufficient = Perfect (SufficientAt {Θ} η A-stat finη finA tstar tω M)

    PerfectHead : Set (lsuc 0ℓ ⊔ˡ e)
    PerfectHead = Perfect (EverywhereRight {Θ} η A-stat finη finA tstar tω M q finq)

    PerfectPairs : Set (lsuc 0ℓ ⊔ˡ e)
    PerfectPairs = Perfect (Regular tω → 2 ≤ M → Sizes)

    --------------------------------------------------------------------
    -- at the law of the data

    module _ (ν : Measure) (ℓ H : SgT (_×Q_ S Θ 𝒳)) (finℓ : FinT ℓ) (finH : FinT H) where

      evidence : Prior → Fn
      evidence μ = intL {Θ} {𝒳} μ (expWT ℓ)

      law : Prior → Measure
      law μ = densPre {𝒳} ν (evidence μ)

      LogLikelihood : Prior → Set₁
      LogLikelihood μ = ∀ θ x → expW (atSg ℓ finℓ (θ , x)) ≈ (map (truth μ (sets x)) ⟨$⟩ θ)

      HeadLogWeight : Set₁
      HeadLogWeight = ∀ θ x → expW (atSg H finH (θ , x)) ≈ (map (head (sets x)) ⟨$⟩ θ)

      KLFunction : Prior → Set₁
      KLFunction μ = Σ[ kl ∈ Fn ] LossIsKL kl μ

      KLMeasurable : Set₁
      KLMeasurable = ∀ μ → LogLikelihood μ → HeadLogWeight → (∀ x → Posteriors μ (sets x)) → KLFunction μ

      LawSupport : Set (lsuc 0ℓ ⊔ˡ e)
      LawSupport = ∀ μ → LogLikelihood μ → (∀ x → Posteriors μ (sets x)) → Support ν → Support (law μ)

      LawPairs : Set (lsuc 0ℓ ⊔ˡ e)
      LawPairs = ∀ μ → LogLikelihood μ → HeadLogWeight → (∀ x → Posteriors μ (sets x)) → Support ν → Cont →
        (∀ x θ → Seen {Θ} μ (head (sets x)) (truth μ (sets x)) θ × Seen {Θ} μ (truth μ (sets x)) (head (sets x)) θ) →
        Regular tω → 2 ≤ M →
        Σ[ kl ∈ KLFunction μ ] (∫ᴹ {𝒳} (law μ) (proj₁ kl) ≈ 0# → Sizes)
