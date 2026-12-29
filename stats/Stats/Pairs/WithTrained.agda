{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- WithTrained P: P holds of the error C = chainEps J (2 η) of trained-pairs,
-- under its hypotheses.  Some head is within η of the log-likelihood ratios on
-- every pair, the embeddings fill a box, and every datum is joined to it in at
-- most J steps.
--
-- A module of its own, over any log-likelihood s, to save heap.  A record or
-- a data type with these hypotheses exhausts it.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.WithTrained (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ; suc)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _+S_; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L′)
open QBS using () renaming (∣_∣ to Pt)

open import UAT.Base F L′ using (Point)
open import UAT.Pairs.Connected F L′ using (JoinedToBox)

open import Stats.Pairs.TrainedStatements lem₁ using (TrainedHead; Box; Short; chainEps; tωᴾ)

-- s x is the log-likelihood of the datum x
module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) (d′ : ℕ) (tω : D → Vec (suc d′)) where

  WithTrained : ∀ {ℓ} → (Sg → Set ℓ) → Set (δ ⊔ˡ lsuc 0ℓ ⊔ˡ ℓ)
  WithTrained P = ∀ (θ₀ : Pt Θ) (l u : Point) (box : Box s fin d′ tω θ₀ l u) →
    ∀ η → TrainedHead s fin d′ tω θ₀ η →
    (joined : JoinedToBox (suc d′) (tωᴾ s fin d′ tω θ₀) l u) →
    ∀ J → Short s fin d′ tω θ₀ l u box joined J →
    P (chainEps s fin d′ tω θ₀ l u box J (η +S η))
