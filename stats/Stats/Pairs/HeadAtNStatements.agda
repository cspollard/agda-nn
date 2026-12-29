{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A head that is trained at N, for a real likelihood, any embedder and a
-- hidden nuisance (UAT.md, "A head trained at N"): the statements.
-- Proved in Stats.Pairs.NewHead and Stats.Pairs.HeadAtNMean; for every case
-- together in Stats.Pairs.HeadAtN.
--
-- Everything is about joint laws of (θ , data).  If two of them have the same
-- law of the data, then the KL divergence between them is the mean, over the data,
-- of that between their posteriors.  So a mean over data sets is one KL
-- divergence, and θ may be in any space.
--
--   P   the truth: (θ , xs) from the model, with ψ integrated out
--   G   (θ , xs) ↦ (θ , pool of xs)
--   R   the posterior given the pool: P and R have the same image under G, and
--       the density of R is a function of the pool.  That it exists is a
--       hypothesis
--   H   the head at N, any function of the pool
--   U   any other function of the pool, such as the surrogate of B29c
--
--   NewHead     KL (P ‖ H) ≤ KL (P ‖ U) + KL (R ‖ H), for any measures and any
--               map G: the head loses at most what U does and its own error
--   HeadAtN     so if the log-likelihood of a datum is within ε ≤ ½, at every
--               (θ , ψ), of a function linear in the outputs, and the head is
--               within κ of the posterior given the pool in mean KL, then it is
--               within N ε² + κ of the true posterior of θ
--
-- Without a nuisance, take one point for Ψ.  κ is the excess of the head's mean
-- log-loss over the least one for a function of the pool, by split-law of
-- Stats.Pairs.Split for finitely many θ.
--
-- NOT claimed: that training makes κ small, or finds such an embedder.
--
-- By hand.  Write v = dP/dU, u = dR/dU and w = dR/dH; the last two are functions of
-- G.  Then dP/dH = v w / u, so KL (P ‖ H) = E_P log v + E_P log w − E_P log u.
-- A function of G has the same mean under P and R.  So the last two terms
-- are KL (R ‖ H) and KL (R ‖ U), and the latter is not negative.  It is finite if
-- KL (P ‖ U) is, by Processing.  (The proof integrates one pointwise inequality,
-- which also holds where a density is 0 or ∞.)
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HeadAtNStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; 1#)
open Bounded A using (Sg; _≃_; _+S_; _*S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; _≈ᴹ_; mapM; module C)
open Product (lemOf lem₁) using (prodPre)
open Entropy lem₁ using (densPre)
open KLDiv lem₁ using (KLInt; KL)
open SignedInf lem₁ using (_≤∞_; _+∞_; ι∞)
open SignedOrderTotal lem₁ using (_≤S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open ExpWeight lem₁ using (atSg)
open CondIID lem₁ using (jointM)
open EmbeddingSizeStatements lem₁ using (Separated)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)

open import Stats.Pairs.AverageStatements lem₁ using (DN; JN; lawp; poolN)
open import Stats.Pairs.NearLinearStatements lem₁ using (values; p; datum; datum-fin; Proper)

-- w is a density of P by Q
IsDensity : ∀ {Y : QBS S} → C.Pre (XW Y) → C.Pre (XW Y) → Hom S Y WQ → Set₁
IsDensity {Y} P Q w = _≈ᴹ_ {Y} (densPre {Y} Q w) P

Mass₁ : ∀ {Y : QBS S} → C.Pre (XW Y) → Set₁
Mass₁ {Y} P = ∫ᴹ {Y} P (constW {Y} 1#) ≈ 1#

-- P and R have the same image under G
SameImage : ∀ {Y Z : QBS S} → Hom S Y Z → C.Pre (XW Y) → C.Pre (XW Y) → Set₁
SameImage {Y} {Z} G P R = _≈ᴹ_ {Z} (mapM {Y} {Z} G P) (mapM {Y} {Z} G R)

NewHead : Set₂
NewHead = ∀ {Y Z : QBS S} (G : Hom S Y Z) (P R H U : C.Pre (XW Y)) →
  Mass₁ {Y} P → Mass₁ {Y} H → Mass₁ {Y} U → SameImage {Y} {Z} G P R →
  ∀ (v : Hom S Y WQ) → IsDensity {Y} P U v → ∀ (u : Hom S Z WQ) → IsDensity {Y} R U (_∘H_ S u G) →
  ∀ (w : Hom S Z WQ) → IsDensity {Y} R H (_∘H_ S w G) → ∀ (t : Hom S Y WQ) → IsDensity {Y} P H t →
  ∀ (i : KLInt {Y} U v) (j : KLInt {Y} H (_∘H_ S w G)) (l : KLInt {Y} H t) →
  KL {Y} H t l ≤∞ (KL {Y} U v i +∞ KL {Y} H (_∘H_ S w G) j)

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    Φ : QBS S
    Φ = _×Q_ S Θ Ψ

    prior : C.Pre (XW Φ)
    prior = jointM {Θ} {Ψ} π ρ

    P : Hom S (_×Q_ S Φ D) WQ
    P = p {Φ} {D} prior ν s fin

  module _ (N : ℕ) where

    Xs : QBS S
    Xs = DN {Φ} {D} N

    -- (θ , ψ , xs) ↦ (θ , xs)
    forget : Hom S (_×Q_ S Φ Xs) (_×Q_ S Θ Xs)
    forget = pairQ S (_∘H_ S (fstQ S {Θ} {Ψ}) (fstQ S {Φ} {Xs})) (sndQ S {Φ} {Xs})

    -- the law of (θ , xs) (JN and lawp do not depend on their last two arguments)
    truth : C.Pre (XW (_×Q_ S Θ Xs))
    truth = mapM {_×Q_ S Φ Xs} {_×Q_ S Θ Xs} forget (JN {Φ} {D} prior ν P s fin N)

    -- θ from the prior and xs from its marginal law, independent
    apart : C.Pre (XW (_×Q_ S Θ Xs))
    apart = prodPre {Θ} {Xs} π (lawp {Φ} {D} prior ν P s fin N)

    module _ {k : ℕ} (φ : Fin k → SgT D) (fφ : FinTs φ) {𝒵 : QBS S} (T : Hom S Xs 𝒵) where

      -- T determines the pool, measurably
      PoolCoords : Set₁
      PoolCoords = Σ[ zᵗ ∈ (Fin k → SgT 𝒵) ] Σ[ fz ∈ FinTs zᵗ ] (∀ j xs → atSg (zᵗ j) (fz j) (map T ⟨$⟩ xs) ≃
        poolN {Φ} {D} prior ν P s fin (values {D} φ fφ) N xs j)

      withPool : Hom S (_×Q_ S Θ Xs) (_×Q_ S Θ 𝒵)
      withPool = pairQ S (fstQ S {Θ} {Xs}) (_∘H_ S T (sndQ S {Θ} {Xs}))

      -- the joint law of the data and a head with density h by the prior
      headLaw : Hom S (_×Q_ S Θ 𝒵) WQ → C.Pre (XW (_×Q_ S Θ Xs))
      headLaw h = densPre {_×Q_ S Θ Xs} apart (_∘H_ S h withPool)

      -- r is the posterior given the pool
      IsPoolPosterior : Hom S (_×Q_ S Θ 𝒵) WQ → Set₁
      IsPoolPosterior r = SameImage {_×Q_ S Θ Xs} {_×Q_ S Θ 𝒵} withPool truth (headLaw r)

      HeadAtN : Set₁
      HeadAtN = Proper {Φ} {D} prior ν s fin → PoolCoords →
        ∀ (w : Fin k → SgT Φ) (a : SgT Φ) (b : SgT D) (fw : FinTs w) (fa : FinT a) (fb : FinT b) →
        ∀ ε → (ε +S ε) ≤S 1S →
        Separated {Θ = Φ} (datum {Φ} {D} prior ν s fin) (datum-fin {Φ} {D} prior ν s fin) w a fw fa
          (values {D} φ fφ) (λ x → atSg b fb x) ε →
        ∀ r → IsPoolPosterior r → ∀ h → Mass₁ {_×Q_ S Θ Xs} (headLaw h) →
        ∀ (u : Hom S (_×Q_ S Θ 𝒵) WQ) → IsDensity {_×Q_ S Θ Xs} (headLaw r) (headLaw h) (_∘H_ S u withPool) →
        ∀ (i : KLInt {_×Q_ S Θ Xs} (headLaw h) (_∘H_ S u withPool)) κ →
        KL {_×Q_ S Θ Xs} (headLaw h) (_∘H_ S u withPool) i ≤∞ ι∞ κ →
        ∀ (t : Hom S (_×Q_ S Θ Xs) WQ) → IsDensity {_×Q_ S Θ Xs} truth (headLaw h) t →
        ∀ (j : KLInt {_×Q_ S Θ Xs} (headLaw h) t) →
        KL {_×Q_ S Θ Xs} (headLaw h) t j ≤∞ ι∞ (scaleA N (ε *S ε) +S κ)
