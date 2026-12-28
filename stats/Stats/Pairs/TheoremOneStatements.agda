{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Theorem 1 of the PAIRS paper in the paper's form (UAT.md, B24):
-- statements, as types.
--
-- D is any type of data.  The embedder is tω : D → ℝⁿ, the paper's
-- minimal sufficient statistic is s : D → ℝʲ.
--
-- B24a (proved in Stats.Pairs.AffineFromSums)
--   AffineFromSums   if equal sums of tω give equal sums of s at every
--                    size, sums of m embeddings contain a box, the data
--                    are chain-connected and s is bounded on the m-sets
--                    sent into the box, then s = A tω + b
--
-- B24b (proved in Stats.Pairs.AlmostAny).  Any likelihood L x (θ , ψ),
-- with ρ θ the law of ψ given θ.  ψ is never shown to the head q.  The
-- marginal likelihood of a set of M data is e^{ℓ xs θ}; data are compared
-- by any notion of nearness Near n, finer for larger n.
--   OneDense         the head right under one prior π on a dense set of
--                    sets: it is right at every set of size M under every
--                    prior of θ, and tω is marginally sufficient at M
--   OneAlmost        the same from a head right off a null set of a law of
--                    full support
--
-- B24c (proved in Stats.Pairs.TheoremOne).  With s marginally minimal at
-- M ≥ 2m and marginally sufficient at every size:
--   TheoremOneRight  from a head right off a null set
--   TheoremOne       from a training loss of 0
-- conclude that tω is marginally sufficient at every size, that the head is
-- right at every set of size M, and that s = A tω + b.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TheoremOneStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.List.Base using (tabulate)
open import Data.Nat.Base using (ℕ; _+_; _≤_)
open import Data.Product.Base using (Σ-syntax; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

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
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PairsTheorem using (module PairsTheorem)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _+S_; -S_; signedRing)
open OmegaSemiring A using (_≈_; _*_; 0#; 1#)
open SgLinAlg signedRing using (Vec; Mat; _≈V_)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; expWT)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (module C; XW; TQ; _≈ᴹ_; ∫ᴹ)
open SFiniteIncl (lemOf lem₁) using (ιPre)
open SFiniteNorm (lemOf lem₁) using (massP; normPre)
open SFiniteReweight (lemOf lem₁) using (reweightPre)
open SignedLog lem₁ using (PosQ)
open SignedTest lem₁ using (SgT; FinT)
open CondIID lem₁ using (jointM)
open HeadsStatements lem₁ using (lik; Normalisable; Seen)
open NuisanceStatements lem₁ using (Pt; Lik; SameMarginal; marginalPosterior; marginalLik; marg)
open PairsTheorem lem₁ using (Affine)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

open import Stats.Pairs.Affine lem₁ using (_≤1/_; InBox; ChainConnected)
import Stats.Pairs.AlmostStatements lem₁ as Almost
open import Stats.Pairs.MarginalStatements lem₁ using (Prior; SumsDetermine)
open import Stats.Pairs.PerfectStatements lem₁ using (KLOf)
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox; tuple-sum)

------------------------------------------------------------------------
-- B24a

module _ {e} {D : Set e} {n j : ℕ} (m : ℕ) (tω : D → Vec n) (s : D → Vec j) where

  -- s is bounded on the m-sets that are sent into the box
  BoundedOnBox : TupleBox m tω → Set (lsuc 0ℓ ⊔ˡ e)
  BoundedOnBox box = Σ[ B ∈ ℕ ] (∀ (v : Fin m → D) → InBox (proj₁ box) (proj₁ (proj₂ box)) (tuple-sum m tω v) →
    ∀ i → ∣ tuple-sum m s v i ∣ ≤F fromℕ B)

  AffineFromSums : Set (lsuc 0ℓ ⊔ˡ e)
  AffineFromSums = 1 ≤ m → (box : TupleBox m tω) → ChainConnected tω → SumsDetermine tω s → BoundedOnBox box →
    Σ[ M ∈ Mat j n ] Σ[ b ∈ Vec j ] Affine s tω M b

------------------------------------------------------------------------
-- B24b: any likelihood

module _ {Θ Ψ : QBS S} {e} {D : Set e} (L-lik : D → Lik {Θ} {Ψ}) (ρ : Hom S Θ (TQ Ψ)) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

  -- the joint prior π(dθ) ρ(θ)(dψ)
  joint : Prior Θ → Prior ΘΨ
  joint π = jointM {Θ} {Ψ} π ρ

  -- the likelihood of a set of data
  setLik : ∀ {N} → (Fin N → D) → Lik {Θ} {Ψ}
  setLik xs = lik {Θ} {Ψ} L-lik (tabulate xs)

  -- and its marginal likelihood, a weight on Θ
  marginalWeight : ∀ {N} → (Fin N → D) → Hom S Θ WQ
  marginalWeight xs = marginalLik {Θ} {Ψ} ρ (setLik xs)

  -- equal marginal posteriors of θ under every prior of θ
  SameMarginals : ∀ {N} → (Fin N → D) → (Fin N → D) → Set₁
  SameMarginals xs ys = ∀ π → SameMarginal {Θ} {Ψ} (joint π) (setLik xs) (setLik ys)

  MarginalSufficient : ∀ {n} → (D → Vec n) → ℕ → Set (lsuc 0ℓ ⊔ˡ e)
  MarginalSufficient t N = ∀ (xs ys : Fin N → D) →
    sumV (λ i → t (xs i)) ≈V sumV (λ i → t (ys i)) → SameMarginals xs ys

  MarginalMinimal : ∀ {j} → (D → Vec j) → ℕ → Set (lsuc 0ℓ ⊔ˡ e)
  MarginalMinimal s N = ∀ (xs ys : Fin N → D) →
    SameMarginals xs ys → sumV (λ i → s (xs i)) ≈V sumV (λ i → s (ys i))

  module _ (M : ℕ) where

    private
      Data : Set e
      Data = Fin M → D

    -- e^{ℓ xs θ} is the marginal likelihood of xs at θ
    LogMarginal : (Data → Pt Θ → Sg) → Set (lsuc 0ℓ ⊔ˡ e)
    LogMarginal ℓ = ∀ xs θ → marg {Θ} {Ψ} ρ (setLik xs) θ ≈ expW (ℓ xs θ)

    module _ {n : ℕ} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z)) where

      headWeight : Data → Hom S Θ WQ
      headWeight xs = expWT (q (sumV (λ i → tω (xs i))))

      -- under the prior π, the head's posterior is the marginal posterior
      RightAt : Prior Θ → Data → Set₁
      RightAt π xs = ∀ c c′ (hc : massP {Θ} (reweightPre {Θ} (headWeight xs) π) * c ≈ 1#)
        (hc′ : massP {Θ} (marginalPosterior {Θ} {Ψ} (joint π) (setLik xs)) * c′ ≈ 1#) →
        _≈ᴹ_ {Θ} (ιPre {Θ} (normPre {Θ} (reweightPre {Θ} (headWeight xs) π) c hc))
                 (ιPre {Θ} (normPre {Θ} (marginalPosterior {Θ} {Ψ} (joint π) (setLik xs)) c′ hc′))

      Conclusion : Set (lsuc 0ℓ ⊔ˡ e)
      Conclusion = MarginalSufficient tω M × (∀ π xs → RightAt π xs)

      -- π sees every θ, and both posteriors exist, at the good sets
      Proper : ∀ {g} → (Data → Set g) → Prior Θ → Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g)
      Proper Good π = ∀ xs → Good xs →
        (Normalisable {Θ} (reweightPre {Θ} (headWeight xs) π) ×
         Normalisable {Θ} (marginalPosterior {Θ} {Ψ} (joint π) (setLik xs))) ×
        (∀ θ → Seen {Θ} π (headWeight xs) (marginalWeight xs) θ ×
               Seen {Θ} π (marginalWeight xs) (headWeight xs) θ)

      module _ {r} (Near : ℕ → D → D → Set r) where

        Decreasing : Set (e ⊔ˡ r)
        Decreasing = ∀ {n n′} → n ≤ n′ → ∀ x y → Near n′ x y → Near n x y

        EmbedderContinuous : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
        EmbedderContinuous = ∀ x n → Σ[ δ ∈ ℕ ] (∀ y → Near δ x y → ∀ i → (tω y i +S -S tω x i) ≤1/ n)

        LogContinuous : (Data → Pt Θ → Sg) → Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
        LogContinuous ℓ = ∀ θ xs n → Σ[ δ ∈ ℕ ] (∀ ys → (∀ i → Near δ (xs i) (ys i)) →
          (ℓ ys θ +S -S ℓ xs θ) ≤1/ n)

        ContinuousMarginal : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
        ContinuousMarginal = Σ[ ℓ ∈ (Data → Pt Θ → Sg) ] (LogMarginal ℓ × LogContinuous ℓ)

        -- the continuity that is assumed of the model, embedder and head
        Continuity : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
        Continuity = Decreasing × EmbedderContinuous × ContinuousMarginal × Almost.HeadContinuous q finq

        Dense : ∀ {g} → (Data → Set g) → Set (e ⊔ˡ g ⊔ˡ r)
        Dense Good = ∀ (xs : Data) n → Σ[ ys ∈ Data ] (Good ys × (∀ i → Near n (xs i) (ys i)))

        OneDense : ∀ {g} → (Data → Set g) → Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ g ⊔ˡ r)
        OneDense Good = ∀ π → Continuity → Dense Good → Proper Good π → (∀ xs → Good xs → RightAt π xs) → Conclusion

        ----------------------------------------------------------------
        -- null sets: 𝒳 is a space of data sets, sets x the data set of x

        module _ (𝒳 : QBS S) (sets : Pt 𝒳 → Data) where

          FullSupport : Prior 𝒳 → Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
          FullSupport P = ∀ (xs : Data) n → Σ[ U ∈ Hom S 𝒳 WQ ]
            (PosQ (∫ᴹ {𝒳} P U) × (∀ x → PosQ (map U ⟨$⟩ x) → ∀ i → Near n (xs i) (sets x i)))

          -- P has full support, and bad vanishes off a P-null set
          Law : Prior 𝒳 → Hom S 𝒳 WQ → Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
          Law P bad = ∫ᴹ {𝒳} P bad ≈ 0# × FullSupport P

          GoodOff : Hom S 𝒳 WQ → Data → Set (lsuc 0ℓ ⊔ˡ e)
          GoodOff bad xs = Σ[ x ∈ Pt 𝒳 ] ((map bad ⟨$⟩ x) ≈ 0# × sets x ≡ xs)

          RightOff : Hom S 𝒳 WQ → Prior Θ → Set₁
          RightOff bad π = ∀ x → (map bad ⟨$⟩ x) ≈ 0# → RightAt π (sets x)

          OneAlmost : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
          OneAlmost = ∀ P bad → Law P bad → ∀ π → Continuity → Proper (GoodOff bad) π → RightOff bad π → Conclusion

          --------------------------------------------------------------
          -- B24c: the theorem

          module _ {j : ℕ} (s : D → Vec j) (m : ℕ) where

            -- the hypotheses on s and the embedder
            Sizes : Set (lsuc 0ℓ ⊔ˡ e)
            Sizes = 1 ≤ m × (Σ[ box ∈ TupleBox m tω ] BoundedOnBox m tω s box) × ChainConnected tω ×
              (m + m ≤ M) × MarginalMinimal s M × (∀ N → MarginalSufficient s N)

            Everything : Set (lsuc 0ℓ ⊔ˡ e)
            Everything = (∀ N → MarginalSufficient tω N) × (∀ π xs → RightAt π xs) ×
              (Σ[ W ∈ Mat j n ] Σ[ b ∈ Vec j ] Affine s tω W b)

            TheoremOneRight : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
            TheoremOneRight = Sizes → ∀ P bad → Law P bad → ∀ π → Continuity → Proper (GoodOff bad) π →
              RightOff bad π → Everything

            -- the loss at x is the divergence of the head's posterior from the
            -- marginal posterior, under the prior π
            LossIsKL : Hom S 𝒳 WQ → Prior Θ → Set₁
            LossIsKL loss π = ∀ x → KLOf {Θ} π (headWeight (sets x)) (marginalWeight (sets x)) (map loss ⟨$⟩ x)

            SeesOff : Hom S 𝒳 WQ → Prior Θ → Set₁
            SeesOff bad π = ∀ x → (map bad ⟨$⟩ x) ≈ 0# → ∀ θ →
              Seen {Θ} π (headWeight (sets x)) (marginalWeight (sets x)) θ ×
              Seen {Θ} π (marginalWeight (sets x)) (headWeight (sets x)) θ

            TheoremOne : Set (lsuc 0ℓ ⊔ˡ e ⊔ˡ r)
            TheoremOne = Sizes → ∀ P loss → Law P loss → ∀ π → Continuity → LossIsKL loss π → SeesOff loss π → Everything
