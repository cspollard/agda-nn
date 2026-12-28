{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A small training loss on pairs gives every size (UAT.md, "B9, by
-- hand"): the statements.  The algebra on a finite set is in
-- UAT.Pairs.SmallStatements.
--
-- Step 3 on its own (MeanToUniform).  P is any measure on any space 𝒳,
-- f any function on the points of 𝒳 (no measurability), and G a
-- nonnegative measurable function.
--
--   Dominated bad G   w f² ≤ G where bad = 0
--   Ball v η m U      0 ≤ U ≤ 1, ∫U dP ≥ m, and 2 ∣f x − v∣ ≤ η where
--                     U x > 0
--   MeanToUniform     if ∫ bad dP = 0, ∫ G dP ≤ K and 4 K < w η² m, then
--                     ∣v∣ ≤ η
--
-- The model.  Θ is an S-space with finitely many points θs i (cover),
-- e^{α i} the prior weight of θs i (any positive weights), s x θ the
-- finite log-likelihood of one datum, tω the embedder, h z θ the head's
-- log-weight at the pool z, and θ₀ a fixed point.  error θ x₁ x₂ is the
-- error of the head's log-ratio of θ to θ₀ at the pair (x₁ , x₂), the
-- quantity of TrainedHead.
--
--   truth, guess    the log-weights α + s x₁ + s x₂ and α + h z of the
--                   true posterior and the head's at the pair
--   At c x₁ x₂      at this pair the true posterior gives every θs i
--                   mass ≥ c, and log (true mass / head mass) ≤ 1 (one
--                   side only)
--   klOf u v        KL (true posterior ‖ head's posterior), u and v the
--                   log-evidences
--
-- The pairs of data are the points x of a space 𝒳, x₁ x and x₂ x their
-- data; Aᵗ and Bᵗ say that truth and guess are measurable on 𝒳.  P is a
-- measure on 𝒳, meant to be the marginal law of the simulated pairs; the
-- theorem holds for any P.
--
--   Evidence        every log-weight has a log-evidence
--   KLMeasurable    a measurable kl with kl x = klOf at x: so the loss
--                   has a mean, this is not assumed
--   AlmostAll c     At c off a set of P-measure 0
--   MeanLoss kl κ   0 ≤ κ and ∫ kl dP ≤ κ
--   Balls η m       each pair (y₁ , y₂) and each θs i has a ball of
--                   P-mass ≥ m on which the error stays within η/2 of its
--                   value at (y₁ , y₂)
--   SmallLoss       if 64 κ < c η² m, the head is TrainedHead η
--   SmallLossPairs  and then trained-pairs' conclusion at every size
--   ModulusBalls    Balls from a relation Near on data: balls of pairs
--                   near (y₁ , y₂) have mass ≥ m, and on them the error
--                   moves by at most η/2
--
-- The proofs are in Stats.Pairs.SmallUniform, SmallPosterior and Small;
-- an example is Stats.Pairs.SmallExample.
--
-- NOT proved: anything for infinitely many parameters; that training
-- reaches a loss κ; that the hypotheses on balls hold for any network; a
-- rate (η as a function of κ) without a lower bound on m.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.SmallStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open OmegaSemiring (Lebesgue.A (lemOf lem₁)) using (_≈_; _≤_; 0#; 1#)
open SgLinAlg signedRing using (Vec; _≈V_)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SignedTest lem₁ using (SgT; FinT)
open ExpWeight lem₁ using (atSg)
open SignedLog lem₁ using (PosQ)
open SignedOrderTotal lem₁ using (_<S_)
open EmbeddingSizeStatements lem₁ using (at)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_) renaming (_≤_ to _≤F_)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

open import UAT.Base F L using (Point)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.SmallStatements F L isNaturalExp using (four; sixtyfour; mean; Normalises; posterior;
  logodds)

open import Stats.Pairs.LossBase lem₁ using (Val; nn)
open import Stats.Pairs.TrainedStatements lem₁ using (module Box; Box; Short; TrainedHead; Posteriors;
  NearlySufficientAt; tωᴾ; chainEps)

------------------------------------------------------------------------
-- step 3

module _ {𝒳 : QBS S} (P : C.Pre (XW 𝒳)) (f : Pt 𝒳 → Sg) where

  Dominated : Sg → Hom S 𝒳 WQ → Hom S 𝒳 WQ → Set₁
  Dominated w bad G = ∀ x → (map bad ⟨$⟩ x) ≈ 0# →
    Σ[ g ∈ Sg ] (Val g (map G ⟨$⟩ x) × ((w *S (f x *S f x)) ≤F g))

  Ball : Sg → Sg → Sg → Hom S 𝒳 WQ → Set₁
  Ball v η m U =
    (∀ x → (map U ⟨$⟩ x) ≤ 1#) × (nn m ≤ ∫ᴹ {𝒳} P U) ×
    (∀ x → PosQ (map U ⟨$⟩ x) → (∣ f x - v ∣ +S ∣ f x - v ∣) ≤F η)

  MeanToUniform : Set₁
  MeanToUniform = ∀ (v w η m K : Sg) → 0S ≤F w → 0S ≤F m → 0S ≤F K →
    ∀ (bad G U : Hom S 𝒳 WQ) → ∫ᴹ {𝒳} P bad ≈ 0# → Dominated w bad G → ∫ᴹ {𝒳} P G ≤ nn K →
    Ball v η m U → (four *S K) <S (w *S ((η *S η) *S m)) → ∣ v ∣ ≤F η

------------------------------------------------------------------------
-- the model

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z)) where

  pairPool : D → D → Vec (suc d′)
  pairPool x₁ x₂ j = tω x₁ j +S tω x₂ j

  headAt : D → D → Pt Θ → Sg
  headAt x₁ x₂ θ = atSg (h (pairPool x₁ x₂)) (hfin (pairPool x₁ x₂)) θ

  error : Pt Θ → D → D → Sg
  error θ x₁ x₂ =
    (((at s fin x₁ θ +S at s fin x₂ θ) - at s fin x₁ θ₀) - at s fin x₂ θ₀) - (headAt x₁ x₂ θ - headAt x₁ x₂ θ₀)

  HeadRespects : Set (lsuc 0ℓ)
  HeadRespects = ∀ z z′ → z ≈V z′ → ∀ θ → atSg (h z) (hfin z) θ ≃ atSg (h z′) (hfin z′) θ

  module _ {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg) where

    Cover : Set₁
    Cover = ∀ θ → Σ[ i ∈ Fin n ] Setoid._≈_ (QBS.Carrier Θ) θ (θs i)

    truth guess : D → D → Fin n → Sg
    truth x₁ x₂ i = α i +S (at s fin x₁ (θs i) +S at s fin x₂ (θs i))
    guess x₁ x₂ i = α i +S headAt x₁ x₂ (θs i)

    At : Sg → D → D → Set (lsuc 0ℓ)
    At c x₁ x₂ = ∀ u v → Normalises (truth x₁ x₂) u → Normalises (guess x₁ x₂) v → ∀ i →
      (c ≤F posterior (truth x₁ x₂) u i) × (logodds (truth x₁ x₂) u (guess x₁ x₂) v i ≤F 1S)

    klOf : D → D → Sg → Sg → Sg
    klOf x₁ x₂ u v = mean (posterior (truth x₁ x₂) u) (logodds (truth x₁ x₂) u (guess x₁ x₂) v)

    Evidence : Set (lsuc 0ℓ)
    Evidence = ∀ (a : Fin n → Sg) → Fin n → Σ[ u ∈ Sg ] Normalises a u

    -- the pairs of data
    module _ (𝒳 : QBS S) (x₁ x₂ : Pt 𝒳 → D)
             (Aᵗ Bᵗ : Fin n → SgT 𝒳) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i)) where

      Measurable : Set₁
      Measurable = (∀ i x → atSg (Aᵗ i) (finA i) x ≃ truth (x₁ x) (x₂ x) i) ×
                   (∀ i x → atSg (Bᵗ i) (finB i) x ≃ guess (x₁ x) (x₂ x) i)

      KLIs : Hom S 𝒳 WQ → Set₁
      KLIs kl = ∀ x u v → Normalises (truth (x₁ x) (x₂ x)) u → Normalises (guess (x₁ x) (x₂ x)) v →
        Val (klOf (x₁ x) (x₂ x) u v) (map kl ⟨$⟩ x)

      KLMeasurable : Set₁
      KLMeasurable = Fin n → Measurable → Σ[ kl ∈ Hom S 𝒳 WQ ] KLIs kl

      module _ (P : C.Pre (XW 𝒳)) where

        AlmostAll : Sg → Set₁
        AlmostAll c = Σ[ bad ∈ Hom S 𝒳 WQ ] ((∫ᴹ {𝒳} P bad ≈ 0#) ×
          (∀ x → (map bad ⟨$⟩ x) ≈ 0# → At c (x₁ x) (x₂ x)))

        MeanLoss : Hom S 𝒳 WQ → Sg → Set₁
        MeanLoss kl κ = (0S ≤F κ) × (∫ᴹ {𝒳} P kl ≤ nn κ)

        errorAt : Fin n → Pt 𝒳 → Sg
        errorAt i x = error (θs i) (x₁ x) (x₂ x)

        Balls : Sg → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
        Balls η m = ∀ i y₁ y₂ → Σ[ U ∈ Hom S 𝒳 WQ ] Ball P (errorAt i) (error (θs i) y₁ y₂) η m U

        SmallLoss : Set (δ ⊔ˡ lsuc 0ℓ)
        SmallLoss = Cover → HeadRespects → Measurable → ∀ (c η m κ : Sg) → 0S ≤F c → 0S ≤F m →
          AlmostAll c → ∀ kl → KLIs kl → MeanLoss kl κ → Balls η m →
          (sixtyfour *S κ) <S (c *S ((η *S η) *S m)) → TrainedHead s fin d′ tω θ₀ η

        SmallLossPairs : Set (δ ⊔ˡ lsuc 0ℓ)
        SmallLossPairs = ∀ (l u : Point) (box : Box s fin d′ tω θ₀ l u) →
          Cover → HeadRespects → Measurable → ∀ (c η m κ : Sg) → 0S ≤F c → 0S ≤F m →
          AlmostAll c → ∀ kl → KLIs kl → MeanLoss kl κ → Balls η m →
          (sixtyfour *S κ) <S (c *S ((η *S η) *S m)) →
          (joined : JoinedToBox (suc d′) (tωᴾ s fin d′ tω θ₀) l u) → ∀ J → Short s fin d′ tω θ₀ l u box joined J →
          Posteriors s fin tω (chainEps s fin d′ tω θ₀ l u box J (η +S η)) ×
          NearlySufficientAt s fin tω (chainEps s fin d′ tω θ₀ l u box J (η +S η))

        -- a modulus, for any notion Near of two data being close
        module _ (Near : D → D → Set δ) (η m : Sg) where

          NearBalls : Set (δ ⊔ˡ lsuc 0ℓ)
          NearBalls = ∀ y₁ y₂ → Σ[ U ∈ Hom S 𝒳 WQ ]
            ((∀ x → (map U ⟨$⟩ x) ≤ 1#) × (nn m ≤ ∫ᴹ {𝒳} P U) ×
             (∀ x → PosQ (map U ⟨$⟩ x) → Near y₁ (x₁ x) × Near y₂ (x₂ x)))

          Modulus : Set (δ ⊔ˡ lsuc 0ℓ)
          Modulus = ∀ y₁ y₂ z₁ z₂ → Near y₁ z₁ → Near y₂ z₂ → ∀ i →
            (∣ error (θs i) z₁ z₂ - error (θs i) y₁ y₂ ∣ +S ∣ error (θs i) z₁ z₂ - error (θs i) y₁ y₂ ∣) ≤F η

          ModulusBalls : Set (δ ⊔ˡ lsuc 0ℓ)
          ModulusBalls = NearBalls → Modulus → Balls η m
