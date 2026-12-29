{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The loss of any embedder for a real likelihood with a hidden nuisance ψ,
-- on average over data (UAT.md, step B29c with a nuisance): the statements.
-- Proved in Stats.Pairs.Processing, NearLinearHiddenMean and
-- NearLinearHiddenPool; all cases together in Stats.Pairs.AnyEmbedderHidden.
--
-- The parameters are (θ , ψ), with prior π ⋉ ρ: θ from π, then ψ from ρ θ,
-- which may depend on θ.  One ψ is shared by the whole data set.  What is
-- wanted is the marginal posterior of θ, that of (θ , ψ) pushed forward.
--
--   Processing          a function g of the parameter: KL (g P ‖ g Q) ≤ KL (P ‖ Q)
--   MarginalLossAtMost  a pooled surrogate whose marginal posterior of θ has a
--                       mean KL divergence of at most N κ from the true one
--   Marginalise         LossAtMost κ of Stats.Pairs.NearLinearStatements, for
--                       (θ , ψ), gives MarginalLossAtMost κ
--   MarginalPoolOnly    the marginal posterior of the surrogate depends on the
--                       data only through N and the pool
--
-- With embedder-loss and uniform-loss: if the log-likelihood s of a datum is
-- within ε ≤ ½, at every (θ , ψ), of a function linear in φ x, the mean
-- divergence for θ is at most N E e² ≤ N ε².  In the same way for histograms,
-- grids, and embedders within η on pairs.
--
-- This says which φ is good enough, not how it is trained: training on θ
-- alone is not mentioned, and ψ is shown to no head.  It is enough that φ
-- serves (θ , ψ), but not necessary: an embedder that is poor for ψ can be
-- good for θ (hidden-free of UAT.Pairs.FloorVariance).
--
-- NOT claimed: that training finds such a φ; anything on a profiled ψ.
--
-- By hand.  Processing: let ρ̄ be the density of g P by g Q.  Then
-- KL (P ‖ Q) = KL (g P ‖ g Q) + KL (P ‖ Q (ρ̄ ∘ g)), and the last measure has
-- mass 1, so the last term is not negative.  (The proof integrates a pointwise
-- inequality instead, which also holds where a density is 0 or ∞.)  Marginalise: this at almost every data set,
-- with ρ̄ = (∫ p dρ / m_p) / (∫ q dρ / m_q), then the mean over the data.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearLinearHiddenStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 1#)
open Bounded A using (Sg; Bnd; signedRing)
open SgLinAlg signedRing using (_≈V_)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; _≈ᴹ_; mapM; module C)
open Entropy lem₁ using (densPre)
open KLDiv lem₁ using (KLInt; KL)
open SignedInf lem₁ using (_≃∞_; _≤∞_; _−∞_[_])
open SignedExpect lem₁ using (Int; Ex)
open SignedOrderTotal lem₁ using (_≤S_)
open SignedTest lem₁ using (SgT; FinT; FinTs; at⁺; at⁻)
open CondIID lem₁ using (jointM)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)

open import Stats.Pairs.AverageStatements lem₁ using (q; DN; lawp; poolN; Normaliser; post)
open import Stats.Pairs.NearLinearStatements lem₁ using (values; p; PooledModel; LossAtMost)

-- P is Q with density w, and v is the density of the images under g
Processing : Set₂
Processing = ∀ {X Y : QBS S} (g : Hom S X Y) (Q : C.Pre (XW X)) (w : Hom S X WQ) (v : Hom S Y WQ) →
  ∫ᴹ {X} Q (constW {X} 1#) ≈ 1# → ∫ᴹ {X} Q w ≈ 1# →
  _≈ᴹ_ {Y} (densPre {Y} (mapM {X} {Y} g Q) v) (mapM {X} {Y} g (densPre {X} Q w)) →
  ∀ (i : KLInt {X} Q w) (j : KLInt {Y} (mapM {X} {Y} g Q) v) → KL {Y} (mapM {X} {Y} g Q) v j ≤∞ KL {X} Q w i

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  Φ : QBS S
  Φ = _×Q_ S Θ Ψ

  prior : C.Pre (XW Φ)
  prior = jointM {Θ} {Ψ} π ρ

  -- the marginal posterior of θ at xs under the likelihood f, normalised by n
  marginal : (f : Hom S (_×Q_ S Φ D) WQ) (r : SgT (_×Q_ S Φ D)) (fr : FinT r) →
    ∀ N → Pt (DN {Φ} {D} N) → Cut → C.Pre (XW Θ)
  marginal f r fr N xs n = mapM {Φ} {Θ} (fstQ S) (post {Φ} {D} prior ν (p {Φ} {D} prior ν s fin) r fr f N xs n)

  module _ (r : SgT (_×Q_ S Φ D)) (fr : FinT r) (N : ℕ) where

    private
      P Q : Hom S (_×Q_ S Φ D) WQ
      P = p {Φ} {D} prior ν s fin
      Q = q {Φ} {D} prior ν P r fr

      Norm : Hom S (_×Q_ S Φ D) WQ → Pt (DN {Φ} {D} N) → Cut → Set₁
      Norm f = Normaliser {Φ} {D} prior ν P r fr f N

    -- k holds at xs the two parts of the divergence of the marginal posteriors
    DivergenceAt : SgT (DN {Φ} {D} N) → Pt (DN {Φ} {D} N) → Cut → Cut → Set₁
    DivergenceAt k xs nf ng = Σ[ v ∈ Hom S Θ WQ ]
      (_≈ᴹ_ {Θ} (densPre {Θ} (marginal Q r fr N xs ng) v) (marginal P r fr N xs nf) ×
       Σ[ i ∈ KLInt {Θ} (marginal Q r fr N xs ng) v ] Σ[ b ∈ Bnd (at⁻ {DN {Φ} {D} N} k xs) ]
         (KL {Θ} (marginal Q r fr N xs ng) v i ≃∞ (at⁺ {DN {Φ} {D} N} k xs −∞ at⁻ {DN {Φ} {D} N} k xs [ b ])))

    -- both posteriors exist at xs, and k is right there
    RightAt : SgT (DN {Φ} {D} N) → Pt (DN {Φ} {D} N) → Set₁
    RightAt k xs = (Σ[ nf ∈ Cut ] Σ[ ng ∈ Cut ] (Norm P xs nf × Norm Q xs ng)) ×
      (∀ nf ng → Norm P xs nf → Norm Q xs ng → DivergenceAt k xs nf ng)

    -- k is right at almost every data set, and has mean at most N κ
    MeanAtMost : Sg → Set₁
    MeanAtMost κ = Σ[ k ∈ SgT (DN {Φ} {D} N) ] Σ[ i ∈ Int {DN {Φ} {D} N} law k ] Σ[ good ∈ Hom S (DN {Φ} {D} N) WQ ]
      ((∀ xs → map good ⟨$⟩ xs ≤ 1#) × (∫ᴹ {DN {Φ} {D} N} law good ≈ 1#) ×
       (∀ xs → map good ⟨$⟩ xs ≈ 1# → RightAt k xs) ×
       (Ex {DN {Φ} {D} N} law k i ≤S scaleA N κ))
      where
      law : C.Pre (XW (DN {Φ} {D} N))
      law = lawp {Φ} {D} prior ν P r fr N

  module _ {k : ℕ} (φ : Fin k → SgT D) (fφ : FinTs φ) where

    MarginalLossAtMost : Sg → Set₁
    MarginalLossAtMost κ = Σ[ r ∈ SgT (_×Q_ S Φ D) ] Σ[ fr ∈ FinT r ]
      (PooledModel {Φ} {D} prior ν s fin φ fφ r fr × (∀ N → MeanAtMost r fr N κ))

    Marginalise : Set₁
    Marginalise = ∀ κ → LossAtMost {Φ} {D} prior ν s fin φ fφ κ → MarginalLossAtMost κ

    MarginalPoolOnly : Set₁
    MarginalPoolOnly = ∀ r fr → PooledModel {Φ} {D} prior ν s fin φ fφ r fr → ∀ N (xs ys : Pt (DN {Φ} {D} N)) →
      let T = values {D} φ fφ
          P = p {Φ} {D} prior ν s fin
          Q = q {Φ} {D} prior ν P r fr in
      poolN {Φ} {D} prior ν P r fr T N xs ≈V poolN {Φ} {D} prior ν P r fr T N ys →
      ∀ n n′ → Normaliser {Φ} {D} prior ν P r fr Q N xs n → Normaliser {Φ} {D} prior ν P r fr Q N ys n′ →
      _≈ᴹ_ {Θ} (marginal Q r fr N xs n) (marginal Q r fr N ys n′)
