{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The best head is the posterior given the pool (UAT.md, "B12, by
-- hand"): the statements.  The algebra on a finite set is in
-- UAT.Pairs.SplitStatements.
--
-- 𝒳 is the space of data sets, of any size, 𝒵 that of the pools,
-- T : 𝒳 → 𝒵 the pooled embedder, and P the marginal law of the simulated
-- data sets: any finite measure.  The parameters are Fin n.  Densities
-- are given by their logs, measurable and finite (FT).
--
--   Density a       e^{a} has sum 1 over the parameters, at every point
--   KLIs a b k      k is the KL divergence of e^{a} from e^{b}
--   KLExists        there is such a measurable k
--   Normal b a      a is b, normalised: e^{a} ∝ e^{b}
--   NormalExists    every b has such an a, and it is a Density
--   pull r          a head r, a function of the pool, on data sets
--   PoolPosterior   E [p(θ | xs) g(T xs)] = E [r(θ, T xs) g(T xs)] for
--                   every measurable g : 𝒵 → [0, ∞]: r is the posterior
--                   given the pool.  That one exists is not proved
--   SplitLaw        E KL(p ‖ q) = E KL(p ‖ r) + E KL(r ‖ q), in [0, ∞]
--   BestHead        so E KL(p ‖ r) ≤ E KL(p ‖ q), for every head q
--   Unique          two posteriors given the pool: E KL(r ‖ r′) = 0 if
--                   E KL(p ‖ r) is finite
--   NothingLost     if p is a function of the pool, p = r ∘ T, then r is
--                   the posterior given the pool and E KL(p ‖ r) = 0
--
-- The model of N data: s x θ is the finite log-likelihood of one datum,
-- θs i the parameters with log prior weights α i, and sets x the N data
-- at the point x of 𝒳.
--
--   LogJoint J      J x i = α i + Σ s (sets x k) (θs i), measurable
--   HeadSplit       for the true posterior p, the posterior r given the
--                   pool, and any head with log-weights b at the pool,
--                   not normalised: SplitLaw and BestHead for the head's
--                   posterior q.  For every N
--
-- The proofs are in Stats.Pairs.Split; the posterior of N data, for any
-- N, is in Stats.Pairs.SplitModel, and an example where the embedder
-- loses something in Stats.Pairs.SplitExample.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.SplitStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; 0#)
open Bounded A using (Bnd; Sg; _≃_; _+S_; signedRing)
open SgLinAlg signedRing using () renaming (Σ to ΣS)
open ExpWeight lem₁ using (expWT)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SignedLog lem₁ using (PosQ)
open SignedTest lem₁ using (SgT; FinT; _∘T_)
open Weights (lemOf lem₁) using (WQ; constW)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
import UAT.Pairs.SplitStatements F L isNaturalExp as Alg
open IsOrderedHeytingField F using (_-_)

open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open EmbeddingSizeStatements lem₁ using (at)
open import Stats.Pairs.AverageFreeBase lem₁ using (FT; ft; test; fin; val)
open import Stats.Pairs.LossBase lem₁ using (Val)

module _ {n : ℕ} where

  -- logs of weights on the parameters, at each point of a space
  Logs : QBS S → Set₁
  Logs 𝒴 = Fin n → FT 𝒴

  at-point : ∀ {𝒴} → Logs 𝒴 → Pt 𝒴 → Fin n → Sg
  at-point a y i = val (a i) y

  Density : ∀ {𝒴} → Logs 𝒴 → Set₁
  Density {𝒴} a = ∀ y → Alg.Density (at-point {𝒴} a y)

  weight : ∀ {𝒴} → Logs 𝒴 → Fin n → Hom S 𝒴 WQ
  weight a i = expWT (test (a i))

  KLIs : ∀ {𝒴} → Logs 𝒴 → Logs 𝒴 → Hom S 𝒴 WQ → Set₁
  KLIs {𝒴} a b k = ∀ y → Val (Alg.kl (at-point {𝒴} a y) (at-point {𝒴} b y)) (map k ⟨$⟩ y)

  KLExists : QBS S → Set₁
  KLExists 𝒴 = ∀ (a b : Logs 𝒴) → Density {𝒴} a → Density {𝒴} b → Σ[ k ∈ Hom S 𝒴 WQ ] KLIs {𝒴} a b k

  Normal : ∀ {𝒴} → Logs 𝒴 → Logs 𝒴 → Set₁
  Normal {𝒴} b a = Σ[ u ∈ FT 𝒴 ] (∀ i y → at-point {𝒴} a y i ≃ (at-point {𝒴} b y i - val u y))

  NormalExists : QBS S → Set₁
  NormalExists 𝒴 = Fin n → ∀ (b : Logs 𝒴) → Σ[ a ∈ Logs 𝒴 ] (Density {𝒴} a × Normal {𝒴} b a)

  module _ {𝒳 𝒵 : QBS S} (T : Hom S 𝒳 𝒵) where

    pull : Logs 𝒵 → Logs 𝒳
    pull r i = ft (test (r i) ∘T T) (λ x → fin (r i) (map T ⟨$⟩ x))

    module _ (P : C.Pre (XW 𝒳)) where

      Finite : Set₁
      Finite = Bnd (∫ᴹ {𝒳} P (constW {𝒳} (OmegaSemiring.1# A)))

      PoolPosterior : Logs 𝒳 → Logs 𝒵 → Set₁
      PoolPosterior p r = ∀ i (g : Hom S 𝒵 WQ) →
        ∫ᴹ {𝒳} P (mulH {𝒳} (weight {𝒳} p i) (_∘H_ S g T)) ≈
        ∫ᴹ {𝒳} P (mulH {𝒳} (weight {𝒳} (pull r) i) (_∘H_ S g T))

      SplitLaw : Set₁
      SplitLaw = Finite → ∀ (p : Logs 𝒳) (q r : Logs 𝒵) → Density {𝒳} p → Density {𝒵} q → Density {𝒵} r →
        PoolPosterior p r → ∀ kpq kpr krq →
        KLIs {𝒳} p (pull q) kpq → KLIs {𝒳} p (pull r) kpr → KLIs {𝒳} (pull r) (pull q) krq →
        ∫ᴹ {𝒳} P kpq ≈ (∫ᴹ {𝒳} P kpr + ∫ᴹ {𝒳} P krq)

      BestHead : Set₁
      BestHead = Finite → ∀ (p : Logs 𝒳) (r : Logs 𝒵) → Density {𝒳} p → Density {𝒵} r → PoolPosterior p r →
        ∀ kpr → KLIs {𝒳} p (pull r) kpr →
        ∀ (q : Logs 𝒵) → Density {𝒵} q → ∀ kpq → KLIs {𝒳} p (pull q) kpq →
        ∫ᴹ {𝒳} P kpr ≤ ∫ᴹ {𝒳} P kpq

      Unique : Set₁
      Unique = Finite → ∀ (p : Logs 𝒳) (r r′ : Logs 𝒵) → Density {𝒳} p → Density {𝒵} r → Density {𝒵} r′ →
        PoolPosterior p r → PoolPosterior p r′ → ∀ kpr krr′ →
        KLIs {𝒳} p (pull r) kpr → KLIs {𝒳} (pull r) (pull r′) krr′ → Bnd (∫ᴹ {𝒳} P kpr) →
        ∫ᴹ {𝒳} P krr′ ≈ 0#

      NothingLost : Set₁
      NothingLost = ∀ (p : Logs 𝒳) (r : Logs 𝒵) →
        (∀ i x → at-point {𝒳} p x i ≃ at-point {𝒳} (pull r) x i) →
        PoolPosterior p r × (∀ kpr → KLIs {𝒳} p (pull r) kpr → ∫ᴹ {𝒳} P kpr ≈ 0#)

------------------------------------------------------------------------
-- N data

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (finite : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
         {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳)) where

  LogJoint : Logs {n} 𝒳 → Set₁
  LogJoint J = ∀ i x → at-point {n} {𝒳} J x i ≃ (α i +S ΣS N (λ k → at s finite (sets x k) (θs i)))

  HeadSplit : Set₁
  HeadSplit = Finite {n} T P → Fin n →
    ∀ (J : Logs 𝒳) → LogJoint J → ∀ (p : Logs 𝒳) → Density {n} {𝒳} p → Normal {n} {𝒳} J p →
    ∀ (r : Logs 𝒵) → Density {n} {𝒵} r → PoolPosterior {n} T P p r →
    ∀ (b : Logs 𝒵) → Σ[ q ∈ Logs 𝒵 ] (Density {n} {𝒵} q × Normal {n} {𝒵} b q ×
      (Σ[ kpq ∈ Hom S 𝒳 WQ ] Σ[ kpr ∈ Hom S 𝒳 WQ ] Σ[ krq ∈ Hom S 𝒳 WQ ]
        (KLIs {n} {𝒳} p (pull {n} T q) kpq × KLIs {n} {𝒳} p (pull {n} T r) kpr ×
         KLIs {n} {𝒳} (pull {n} T r) (pull {n} T q) krq ×
         (∫ᴹ {𝒳} P kpq ≈ (∫ᴹ {𝒳} P kpr + ∫ᴹ {𝒳} P krq)) × (∫ᴹ {𝒳} P kpr ≤ ∫ᴹ {𝒳} P kpq))))

------------------------------------------------------------------------
-- an embedder that loses something: E KL(p ‖ r) > 0, so by BestHead every
-- head q has a mean divergence bounded away from 0

Loses : Set₂
Loses = Σ[ 𝒳 ∈ QBS S ] Σ[ 𝒵 ∈ QBS S ] Σ[ T ∈ Hom S 𝒳 𝒵 ] Σ[ P ∈ C.Pre (XW 𝒳) ]
  Σ[ p ∈ Logs {2} 𝒳 ] Σ[ r ∈ Logs {2} 𝒵 ] Σ[ kpr ∈ Hom S 𝒳 WQ ]
    (Finite {2} T P × Density {2} {𝒳} p × Density {2} {𝒵} r × PoolPosterior {2} T P p r ×
     KLIs {2} {𝒳} p (pull {2} T r) kpr × PosQ (∫ᴹ {𝒳} P kpr) ×
     (∀ (q : Logs {2} 𝒵) → Density {2} {𝒵} q → ∀ kpq → KLIs {2} {𝒳} p (pull {2} T q) kpq →
       ∫ᴹ {𝒳} P kpr ≤ ∫ᴹ {𝒳} P kpq))
