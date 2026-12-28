{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- PAIRS is nearly optimal, with a rate in the number of outputs (UAT.md,
-- "Approximation quality under PAIRS training", step B10): statements.
--
--   NearBest k η       the defect of tω on pairs is within η of that of
--                      every embedder with k outputs
--   Rate ε η           then Posteriors and NearlySufficientAt, for every
--                      number of data, with chainEps J (8ε + η), under the
--                      box and chain hypotheses of trained-pairs
--   GridRates          parameters with d coordinates in [0, 1], and s
--                      L-Lipschitz in them: k = (1 + m)ᵈ outputs give
--                      ε = L h, for h = 1/(1 + m)
--   HistogramRates     the same for data with d coordinates in [0, 1], and
--                      s L-Lipschitz in them
--
-- With k = (1 + m)ᵈ the error L h is L k^{−1/d}: slow for large d, and d
-- is the smaller of the two dimensions if both theorems apply.  The number
-- of outputs of tω itself is not restricted.  Nothing is said about a lower
-- bound on k, nor about better rates for smoother log-likelihoods.
--
-- The proofs are in Stats.Pairs.Rates.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.RatesStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Product.Base using (_×_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.GridStatements using (module GridStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _+S_; _*S_; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open GridStatements lem₁ using (InCube; Mesh; coords; LipschitzΘ; LipschitzD)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L′)

open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import UAT.Base F L′ using (Point)
open import UAT.Pairs.Connected F L′ using (JoinedToBox)

open import Stats.Pairs.TrainedStatements lem₁
open import Stats.Pairs.TrainedOptimal lem₁ using (PairsDefectOf)

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) (θ₀ : QBS.∣_∣ Θ) where

  module _ (d′ : ℕ) (tω : D → Vec (suc d′)) where

    NearBest : ℕ → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
    NearBest k η = ∀ (T : D → Vec k) δ₂ → PairsDefectOf s fin θ₀ T δ₂ → PairsDefect s fin d′ tω θ₀ (δ₂ +S η)

    Rate : Sg → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
    Rate ε η = ∀ (l u : Point) (box : Box s fin d′ tω θ₀ l u) →
      (joined : JoinedToBox (suc d′) (tωᴾ s fin d′ tω θ₀) l u) →
      ∀ J → Short s fin d′ tω θ₀ l u box joined J →
      Posteriors s fin tω (chainEps s fin d′ tω θ₀ l u box J ((fromℕ 8 *S ε) +S η)) ×
      NearlySufficientAt s fin tω (chainEps s fin d′ tω θ₀ l u box J ((fromℕ 8 *S ε) +S η))

  GridRates : Set (δ ⊔ˡ lsuc 0ℓ)
  GridRates = ∀ {d} (cᵗ : Fin d → SgT Θ) (fc : FinTs cᵗ) → InCube (coords {Θ} cᵗ fc) →
    ∀ L → LipschitzΘ s fin (coords {Θ} cᵗ fc) L → ∀ m h → Mesh m h →
    ∀ d′ tω η → NearBest d′ tω (suc m ^ d) η → Rate d′ tω (L *S h) η

HistogramRates : Set (lsuc (lsuc 0ℓ))
HistogramRates = ∀ {Θ : QBS S} {D : Set₁} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) (θ₀ : QBS.∣_∣ Θ) →
  ∀ {d} (c : D → Vec d) → InCube c → ∀ L → LipschitzD {Θ = Θ} s fin c L → ∀ m h → Mesh m h →
  ∀ d′ tω η → NearBest s fin θ₀ d′ tω (suc m ^ d) η → Rate s fin θ₀ d′ tω (L *S h) η
