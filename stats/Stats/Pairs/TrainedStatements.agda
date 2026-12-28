{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Approximate PAIRS for posteriors, the statements (UAT.md,
-- "Approximation quality under PAIRS training", steps B1 and B5).
--
-- Θ is any S-space, D any type of data, s x : SgT Θ the log-likelihood
-- of one datum, finite at every θ, and T : D → Sgᵏ an embedder.  No
-- exponential family is assumed.  pool T xs = Σᵢ T(xᵢ).
--
--   LinearHead     if s x θ is within ε of a(θ) + b(x) + ⟨w(θ), T x⟩
--                  (qbs's Separated), there is one head G, a function of
--                  N and the pool, with KL ≤ (N ε)² in both directions
--                  for every data set and every prior under which the
--                  evidence is positive and finite.  G depends on a and w
--                  only
--
-- Now T = tω has k = 1 + d′ outputs, θ₀ is a point of Θ and
-- ratio θ x = s x θ − s x θ₀.
--
--   TrainedHead η  a finite head h of the pool that respects ≃ and is
--                  within η of the log-likelihood ratio of every pair of
--                  data, at every θ
--   HeadDefect     then every ratio θ has defect 2η on pairs
--   Box l u        l < u, every point of the box is an embedding, and
--                  each ratio θ is bounded on the data sent into the box
--                  (the bound may depend on θ)
--   Separates ε    a, w : finite signed tests whose values are the
--                  intercept and slope of ratio θ, with s Separated by
--                  them and b x = s x θ₀, within ε
--   Posteriors ε   one head G with KL ≤ (N ε)² for all N, data, priors
--   NearlySufficientAt ε   data sets of the same size with equal pools
--                  have true posteriors within KL (N (ε + ε))²
--
--   Separated′         defect η on pairs, the box, and every datum joined
--                      to it in at most J steps give Separates (C_J η),
--                      C_J = (2k − 1) + J (4k − 1)
--   ApproximatePairs   and Posteriors (C_J η)
--   NearlySufficient   and NearlySufficientAt (C_J η)
--   TrainedPairs       from a head within η on pairs: both, with C_J (2η)
--   InBoxPairs         if all embeddings lie in the box, no chains:
--                      the constant is (2k − 1) η
--
-- The proofs are in Stats.Pairs.TrainedHead, TrainedCoefficients and
-- TrainedPairs.  Excluded middle (lem₁) comes from qbs.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TrainedStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Nat.Base using (ℕ; suc) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_)
open ExpFamAlg signedRing using (sumV; scaleA)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open QBS using () renaming (∣_∣ to Pt)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open SignedOrderTotal lem₁ using (_<S_)
open SignedLog lem₁ using (PosQ)
open ExpWeight lem₁ using (atSg)
open SFinite (lemOf lem₁) using (module C; XW)
open EmbeddingSizeStatements lem₁
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_; _-_)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

open import UAT.Base F L using (Point)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.StableStatements F L
  using (steps; Defect; Filled; InBox; intercept; slope; boxBound; chainBound)

open import Stats.Pairs.Coordinates lem₁ using (ext)

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) where

  pool : ∀ {k N} → (D → Vec k) → (Fin N → D) → Vec k
  pool T xs = sumV (λ i → T (xs i))

  -- B1
  LinearHead : Set (δ ⊔ˡ lsuc 0ℓ)
  LinearHead = ∀ {k} (w : Fin k → SgT Θ) (a : SgT Θ) (fw : FinTs w) (fa : FinT a) →
    Σ[ G ∈ (ℕ → Vec k → SgT Θ) ] Σ[ finG ∈ (∀ N z → FinT (G N z)) ]
      ((∀ N z → IsHead s fin w a fw fa N z (G N z) (finG N z)) ×
       (∀ T b ε → Separated s fin w a fw fa T b ε → ∀ {N} (xs : Fin N → D) (μ : C.Pre (XW Θ)) →
          PosQ (mass μ (loglik s fin xs)) → BndQ (mass μ (loglik s fin xs)) →
          KLWithin μ (loglik s fin xs) (G N (pool T xs)) (scaleA N ε *S scaleA N ε)))

  -- One head for all N, data and priors.
  Posteriors : ∀ {k} → (D → Vec k) → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
  Posteriors {k} T ε =
    Σ[ G ∈ (ℕ → Vec k → SgT Θ) ] Σ[ finG ∈ (∀ N z → FinT (G N z)) ]
      (∀ {N} (xs : Fin N → D) (μ : C.Pre (XW Θ)) →
         PosQ (mass μ (loglik s fin xs)) → BndQ (mass μ (loglik s fin xs)) →
         KLWithin μ (loglik s fin xs) (G N (pool T xs)) (scaleA N ε *S scaleA N ε))

  NearlySufficientAt : ∀ {k} → (D → Vec k) → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
  NearlySufficientAt T ε = ∀ {N} (xs ys : Fin N → D) → pool T xs ≈V pool T ys → ∀ (μ : C.Pre (XW Θ)) →
    PosQ (mass μ (loglik s fin xs)) → BndQ (mass μ (loglik s fin xs)) →
    KLWithin μ (loglik s fin xs) (loglik s fin ys) (scaleA N (ε +S ε) *S scaleA N (ε +S ε))

  -- PairsDefect below, for an embedder with any number of outputs.  At
  -- k = 1 + d′ it is that definition.
  PairsDefectOf : Pt Θ → ∀ {k} → (D → Vec k) → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
  PairsDefectOf θ₀ {k} T η =
    ∀ θ → Defect k (λ x → ext (T x)) (λ x → at s fin x θ +S (-S at s fin x θ₀)) 2 η

  module _ (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ) where

    private
      d : ℕ
      d = suc d′

    -- The embeddings as points of UAT.
    tωᴾ : D → Point
    tωᴾ x = ext (tω x)

    -- The log-likelihood ratio of θ and θ₀.
    ratio : Pt Θ → D → Sg
    ratio θ x = at s fin x θ +S (-S at s fin x θ₀)

    record TrainedHead (η : Sg) : Set (δ ⊔ˡ lsuc 0ℓ) where
      field
        head       : Vec d → SgT Θ
        head-fin   : ∀ z → FinT (head z)
        head-resp  : ∀ z z′ → z ≈V z′ → ∀ θ → atSg (head z) (head-fin z) θ ≃ atSg (head z′) (head-fin z′) θ
        head-close : ∀ x₁ x₂ θ → let z = λ j → tω x₁ j +S tω x₂ j in
          ∣ (((at s fin x₁ θ +S at s fin x₂ θ) - at s fin x₁ θ₀) - at s fin x₂ θ₀) -
            (atSg (head z) (head-fin z) θ - atSg (head z) (head-fin z) θ₀) ∣ ≤ η

    PairsDefect : Sg → Set (δ ⊔ˡ lsuc 0ℓ)
    PairsDefect η = ∀ θ → Defect d tωᴾ (ratio θ) 2 η

    HeadDefect : Set (δ ⊔ˡ lsuc 0ℓ)
    HeadDefect = ∀ η → TrainedHead η → PairsDefect (η +S η)

    record Box (l u : Point) : Set (δ ⊔ˡ lsuc 0ℓ) where
      field
        l<u     : ∀ i → i <ℕ d → l i <S u i
        fill    : Filled d′ tωᴾ (ratio θ₀) l u
        bounded : ∀ θ → Σ[ B ∈ Sg ] (∀ x → InBox d′ tωᴾ (ratio θ) l u x → ∣ ratio θ x ∣ ≤ B)

    module _ (l u : Point) (box : Box l u) where

      open Box box

      -- The same section serves every θ.
      refill : ∀ θ → Filled d′ tωᴾ (ratio θ) l u
      refill θ = record { section = Filled.section fill ; attains = Filled.attains fill }

      interceptAt : Pt Θ → Sg
      interceptAt θ = intercept d′ tωᴾ (ratio θ) l u l<u (refill θ)

      slopeAt : Pt Θ → Point
      slopeAt θ = slope d′ tωᴾ (ratio θ) l u l<u (refill θ)

      -- (2k − 1) η and ((2k − 1) + J (4k − 1)) η.
      boxEps : Sg → Sg
      boxEps = boxBound d′ tωᴾ (ratio θ₀) l u l<u fill

      chainEps : ℕ → Sg → Sg
      chainEps = chainBound d′ tωᴾ (ratio θ₀) l u l<u fill

      Separates : Sg → Set (δ ⊔ˡ lsuc 0ℓ)
      Separates ε =
        Σ[ a ∈ SgT Θ ] Σ[ w ∈ (Fin d → SgT Θ) ] Σ[ fa ∈ FinT a ] Σ[ fw ∈ FinTs w ]
          ((∀ θ → atSg a fa θ ≃ interceptAt θ) ×
           (∀ θ j → atSg (w j) (fw j) θ ≃ slopeAt θ (toℕ j)) ×
           Separated s fin w a fw fa tω (λ x → at s fin x θ₀) ε)

      -- Every datum is joined to the box in at most J steps.
      Short : JoinedToBox d tωᴾ l u → ℕ → Set δ
      Short joined J = ∀ x → steps (proj₂ (proj₂ (joined x))) ≤ℕ J

      -- B5
      Separated′ : Set (δ ⊔ˡ lsuc 0ℓ)
      Separated′ = ∀ η → PairsDefect η → (joined : JoinedToBox d tωᴾ l u) → ∀ J → Short joined J →
        Separates (chainEps J η)

      ApproximatePairs : Set (δ ⊔ˡ lsuc 0ℓ)
      ApproximatePairs = ∀ η → PairsDefect η → (joined : JoinedToBox d tωᴾ l u) → ∀ J → Short joined J →
        Posteriors tω (chainEps J η)

      NearlySufficient : Set (δ ⊔ˡ lsuc 0ℓ)
      NearlySufficient = ∀ η → PairsDefect η → (joined : JoinedToBox d tωᴾ l u) → ∀ J → Short joined J →
        NearlySufficientAt tω (chainEps J η)

      TrainedPairs : Set (δ ⊔ˡ lsuc 0ℓ)
      TrainedPairs = ∀ η → TrainedHead η → (joined : JoinedToBox d tωᴾ l u) → ∀ J → Short joined J →
        Posteriors tω (chainEps J (η +S η)) × NearlySufficientAt tω (chainEps J (η +S η))

      InBoxPairs : Set (δ ⊔ˡ lsuc 0ℓ)
      InBoxPairs = ∀ η → PairsDefect η → (∀ x → InBox d′ tωᴾ (ratio θ₀) l u x) →
        Separates (boxEps η) × Posteriors tω (boxEps η) × NearlySufficientAt tω (boxEps η)
