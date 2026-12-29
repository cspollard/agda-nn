{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The loss of any embedder for a real likelihood, on average over data: at
-- most N times the mean square of what is not linear in its outputs
-- (UAT.md, "No sufficient statistic", step B29c): the statements.  Proved in
-- Stats.Pairs.NearLinear (embedder-loss, uniform-loss) and
-- Stats.Pairs.NearLinearPool (pool-only).
--
-- The likelihood of one datum is p (θ , x) = exp (s (θ , x)), for any finite s:
-- no exponential family, no sufficient statistic, no Gaussian.  φ has k
-- outputs: a histogram, splines, or a trained network.  Write
--     s (θ , x) = a θ + b x + ⟨w θ , φ x⟩ + e (θ , x).
--
--   PooledModel    a surrogate q = p e^{−r} which is a density, with
--                  log q (θ , x) = c θ + b x + ⟨w θ , φ x⟩
--   PoolOnly       its posterior depends on the data only through N and the pool
--                  Σ φ (xᵢ)
--   EmbedderLoss   if ∣e∣ ≤ ε with 2 ε ≤ 1, there is one, and the KL divergence from
--                  the posterior under p to that under q has mean at most N E e²,
--                  over θ from the prior and N data from p, for every N,
--                  if e² is integrable
--   UniformLoss    so if s is Separated by φ within ε, the mean is at most N ε²
--
-- The uses, a histogram and a trained embedder, are in
-- Stats.Pairs.HistogramStatements and Stats.Pairs.TrainedMeanStatements.
--
-- By hand.  Let Z θ = E_θ e^{−e} and r = e + log Z.  Then q is a density, and
-- ∣log Z∣ ≤ ε.  By log z ≤ z − 1, and exp (− e) ≤ 1 − e + e² for e ≥ −1,
-- E_θ r ≤ E_θ e + E_θ e^{−e} − 1 ≤ E_θ e².  StepThree of AverageStatements gives
-- E KL ≤ N E r.
--
-- q is the best use of φ that is shown here, not the head that training at
-- N finds: that head's own error comes on top.  NOT claimed: that training
-- finds a good φ.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearLinearStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; 1#)
open Bounded A using (Sg; _≃_; _+S_; _*S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_) renaming (_·_ to _∙_)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; _≈ᴹ_; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SignedTest lem₁ using (SgT; FinT; FinTs; _*T_)
open SignedExpect lem₁ using (Int; Ex)
open ExpWeight lem₁ using (expW; expWT; atSg)
open SignedOrderTotal lem₁ using (_≤S_)
open EmbeddingSizeStatements lem₁ using (Separated)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)

open import Stats.Pairs.AverageStatements lem₁
  using (fibT; q; J1; Normalised; StepThree; meanKL; DN; poolN; Normaliser; post)

-- the values of the outputs at x
values : ∀ {D : QBS S} {k} (φ : Fin k → SgT D) → FinTs φ → Pt D → Vec k
values φ fφ x j = atSg (φ j) (fφ j) x

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S Θ D)) (fin : FinT s) where

  p : Hom S (_×Q_ S Θ D) WQ
  p = expWT s

  -- s as a function of θ, for each datum
  datum : Pt D → SgT Θ
  datum x = fibT {Θ} {D} {D} x s

  datum-fin : ∀ x → FinT (datum x)
  datum-fin x θ = fin (θ , x)

  -- π has mass 1, and p (θ , ·) is a density
  Proper : Set₁
  Proper = (∫ᴹ {Θ} π (constW {Θ} 1#) ≈ 1#) × (∀ θ → ∫ᴹ {D} ν (fixH {Θ} {D} θ p) ≈ 1#)

  module _ {k : ℕ} (φ : Fin k → SgT D) (fφ : FinTs φ) where

    record PooledModel (r : SgT (_×Q_ S Θ D)) (fr : FinT r) : Set₁ where
      field
        normalised : Normalised {Θ} {D} π ν p r fr
        offset     : Pt Θ → Sg
        base       : Pt D → Sg
        weight     : Pt Θ → Vec k
        linear     : ∀ θ x → map (q {Θ} {D} π ν p r fr) ⟨$⟩ (θ , x) ≈
                       expW ((offset θ +S base x) +S (weight θ ∙ values {D} φ fφ x))

    PoolOnly : Set₁
    PoolOnly = ∀ r fr → PooledModel r fr → ∀ N (xs ys : Pt (DN {Θ} {D} N)) →
      let T = values {D} φ fφ
          Q = q {Θ} {D} π ν p r fr in
      poolN {Θ} {D} π ν p r fr T N xs ≈V poolN {Θ} {D} π ν p r fr T N ys →
      ∀ n n′ → Normaliser {Θ} {D} π ν p r fr Q N xs n → Normaliser {Θ} {D} π ν p r fr Q N ys n′ →
      _≈ᴹ_ {Θ} (post {Θ} {D} π ν p r fr Q N xs n) (post {Θ} {D} π ν p r fr Q N ys n′)

    -- some pooled model has a mean divergence of at most N κ, for every N
    LossAtMost : Sg → Set₁
    LossAtMost κ = Σ[ r ∈ SgT (_×Q_ S Θ D) ] Σ[ fr ∈ FinT r ] (PooledModel r fr × (∀ N →
      Σ[ t ∈ StepThree {Θ} {D} π ν p r fr N ] (meanKL {Θ} {D} π ν p r fr N t ≤S scaleA N κ)))

    -- E e² is over θ from π and one datum from p (θ , ·): the law J1, which does not use its last two arguments.
    -- That e² is integrable is assumed: ∣e∣ ≤ ε bounds the value of e, not its two parts
    EmbedderLoss : Set₁
    EmbedderLoss = Proper → ∀ (w : Fin k → SgT Θ) (a : SgT Θ) (b : SgT D) (fw : FinTs w) (fa : FinT a) (fb : FinT b)
      (e : SgT (_×Q_ S Θ D)) (fe : FinT e) →
      (∀ θ x → atSg s fin (θ , x) ≃
        (((atSg a fa θ +S atSg b fb x) +S (values {Θ} w fw θ ∙ values {D} φ fφ x)) +S atSg e fe (θ , x))) →
      ∀ ε → (ε +S ε) ≤S 1S → (∀ z → (atSg e fe z ≤S ε) × (0S ≤S (atSg e fe z +S ε))) →
      ∀ (i : Int {_×Q_ S Θ D} (J1 {Θ} {D} π ν p s fin) (e *T e)) →
        LossAtMost (Ex {_×Q_ S Θ D} (J1 {Θ} {D} π ν p s fin) (e *T e) i)

    UniformLoss : Set₁
    UniformLoss = Proper → ∀ (w : Fin k → SgT Θ) (a : SgT Θ) (b : SgT D) (fw : FinTs w) (fa : FinT a) (fb : FinT b) →
      ∀ ε → (ε +S ε) ≤S 1S →
      Separated {Θ = Θ} datum datum-fin w a fw fa (values {D} φ fφ) (λ x → atSg b fb x) ε → LossAtMost (ε *S ε)
