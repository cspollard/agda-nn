{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N when a nuisance ψ is shared by the data set, never
-- shown to a head, and the likelihood is only nearly an exponential family
-- (UAT.md, B25a): the statements.  Stats.Pairs.HiddenStatements is the case
-- ε = 0.
--
-- The family is that of Stats.Pairs.HiddenStatements, with the exponent
-- ⟨η i ψ , t x⟩ − A i ψ for one datum.  The true model has the
-- log-likelihood s̃ i x, a finite measurable function of ψ.
--
--   Close c ε          at every i, x and ψ, s̃ i x is within ε of the
--                      exponent of the family plus c x
--   TrueMarginals ℓ̃    ℓ̃ xs i is the log of the marginal likelihood of xs
--                      under the true model, with ψ integrated out
--
-- Training and the posteriors at size N are for the true marginals ℓ̃.
-- StrongMinimal is for the marginals ℓ of the family.
--
--   PoolLossNear ζ     E KL(p ‖ r) ≤ (N (H ζ + ε))² × the mass of P
--   PoolFinalNear ζ    for P of mass 1 and E KL(r ‖ q) ≤ κN:
--                      E KL(p ‖ q) ≤ (N (H ζ + ε))² + κN
--   NearlyNearLoss, NearlyNearFinal
--                      these from StatisticNear ζ and 0 ≤ ζ
--   NearlyHiddenFinal  from a small loss on i at size M ≥ 2m:
--                      PoolFinalNear (C_J w / m), if StrongMinimal holds at
--                      (e + 2Mε) + (e + 2Mε), for a width w ≥ 0
--
-- The hypotheses 0 ≤ ζ and 0 ≤ w are not in the case ε = 0.  They cannot
-- be dropped: with k = 0 statistics StrongMinimal and StatisticNear hold
-- for every w and ζ, and a negative one could cancel N ε.
--
-- The proofs are in Stats.Pairs.NearlyMarginal and Nearly, an example in
-- Stats.Pairs.NearlyExample.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearlyStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _+_) renaming (_≤_ to _≤ℕ_; _<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; proj₂)
open import Data.Vec.Base using () renaming (Vec to Tuple; replicate to constant)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _*_; 0#; 1#)
open Bounded A using (Sg; _≃_; _+S_; _*S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_; _·_) renaming (Σ to ΣS)
open ExpFamAlg signedRing using (sumV; scaleA)
open ExpWeight lem₁ using (expW; expWT; atSg)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_) renaming (_≤_ to _≤F_)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

open import UAT.Base F L using (Point)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.SmallStatements F L isNaturalExp using (sixtyfour; mean; Normalises; posterior; logodds)
open import UAT.Pairs.StableStatements F L using (steps; Filled; InBox)
open import UAT.Pairs.Tuples F L using (tuple-sum)
open import UAT.Pairs.TuplesStable F L using (tuple-value; tupleEps)

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; val; test; Σᵗ)
open import Stats.Pairs.Coordinates lem₁ using (ext)
open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.LossBase lem₁ using (Val; nn)
open import Stats.Pairs.SmallStatements lem₁ using (Ball)
open import Stats.Pairs.SplitStatements lem₁ using (Logs; Density; Normal; KLIs; Finite; pull; PoolPosterior)

open import Stats.Pairs.HiddenStatements lem₁

module _ {Ψ : QBS S} {n k : ℕ}
         (η : Fin n → Fin k → SgT Ψ) (A-stat : Fin n → SgT Ψ)
         (finη : ∀ i → FinTs (η i)) (finA : ∀ i → FinT (A-stat i))
         (ρ : Fin n → C.Pre (XW Ψ)) (α : Fin n → Sg)
         {δ} {D : Set δ} (t : D → Vec k)
         (s̃ : Fin n → D → FT Ψ) where

  Close : (D → Sg) → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
  Close c ε = ∀ i x (ψ : Pt Ψ) →
    ∣ val (s̃ i x) ψ - (((t x · (λ a → atSg (η i a) (finη i a) ψ)) - atSg (A-stat i) (finA i) ψ) +S c x) ∣ ≤F ε

  trueLik : ∀ {N} → Fin n → (Fin N → D) → Hom S Ψ WQ
  trueLik {N} i xs = expWT (test (Σᵗ N (λ m → s̃ i (xs m))))

  TrueMarginals : ∀ {N} → ((Fin N → D) → Fin n → Sg) → Set (δ ⊔ˡ lsuc 0ℓ)
  TrueMarginals ℓ̃ = ∀ xs i → ∫ᴹ {Ψ} (ρ i) (trueLik i xs) ≈ expW (ℓ̃ xs i)

  module _ (d′ : ℕ) (tω : D → Vec (suc d′))
           {N : ℕ} (ℓ ℓ̃ : (Fin N → D) → Fin n → Sg)
           {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵)
           (P : C.Pre (XW 𝒳)) (c : D → Sg) (ε : Sg) where

    -- (N (H ζ + ε))²
    squareᵋ : Sg → Sg → Sg
    squareᵋ H ζ = scaleA N ((H *S ζ) +S ε) *S scaleA N ((H *S ζ) +S ε)

    -- the posteriors p and r are those of the true marginals ℓ̃
    PoolLossNear PoolFinalNear : Sg → Sg → Set₁
    PoolLossNear H ζ = Fin n → Finite {n} T P → ∀ p r →
      Posteriorsᴺ η A-stat finη finA ρ α t d′ tω ℓ̃ sets T P p r →
      ∀ kpr → KLIs {n} {𝒳} p (pull {n} T r) kpr →
      ∫ᴹ {𝒳} P kpr ≤ (nn (squareᵋ H ζ) * mass η A-stat finη finA ρ α t d′ tω ℓ̃ sets T P)
    PoolFinalNear H ζ = Fin n → mass η A-stat finη finA ρ α t d′ tω ℓ̃ sets T P ≈ 1# → ∀ p r →
      Posteriorsᴺ η A-stat finη finA ρ α t d′ tω ℓ̃ sets T P p r →
      ∀ (q : Logs {n} 𝒵) → Density {n} {𝒵} q →
      ∀ krq → KLIs {n} {𝒳} (pull {n} T r) (pull {n} T q) krq →
      ∀ κN → 0S ≤F κN → ∫ᴹ {𝒳} P krq ≤ nn κN →
      ∀ kpq → KLIs {n} {𝒳} p (pull {n} T q) kpq → ∫ᴹ {𝒳} P kpq ≤ nn (squareᵋ H ζ +S κN)

    NearlyNearLoss NearlyNearFinal : Set (δ ⊔ˡ lsuc 0ℓ)
    NearlyNearLoss = Marginals η A-stat finη finA ρ α t ℓ → TrueMarginals ℓ̃ → Close c ε →
      PoolCoords η A-stat finη finA ρ α t d′ tω ℓ̃ sets T P → Pt 𝒳 → ∀ H ζ →
      Bound₁ η A-stat finη finA ρ α t H → StatisticNear η A-stat finη finA ρ α t d′ tω ζ → 0S ≤F ζ →
      PoolLossNear H ζ
    NearlyNearFinal = Marginals η A-stat finη finA ρ α t ℓ → TrueMarginals ℓ̃ → Close c ε →
      PoolCoords η A-stat finη finA ρ α t d′ tω ℓ̃ sets T P → Pt 𝒳 → ∀ H ζ →
      Bound₁ η A-stat finη finA ρ α t H → StatisticNear η A-stat finη finA ρ α t d′ tω ζ → 0S ≤F ζ →
      PoolFinalNear H ζ

    NearlyHiddenFinal : ∀ {M} (ℓᴹ ℓ̃ᴹ : (Fin M → D) → Fin n → Sg) (h : Vec (suc d′) → Fin n → Sg)
      (𝒯 : QBS S) (draws : Pt 𝒯 → Fin M → D) (Q : C.Pre (XW 𝒯)) → Set (δ ⊔ˡ lsuc 0ℓ)
    NearlyHiddenFinal {M} ℓᴹ ℓ̃ᴹ h 𝒯 draws Q =
      Marginals η A-stat finη finA ρ α t ℓᴹ → Marginals η A-stat finη finA ρ α t ℓ →
      TrueMarginals ℓ̃ᴹ → TrueMarginals ℓ̃ → Close c ε →
      PoolCoords η A-stat finη finA ρ α t d′ tω ℓ̃ sets T P → Pt 𝒳 → ∀ H → Bound₁ η A-stat finη finA ρ α t H →
      ∀ c₀ e b κ kl → SetTraining η A-stat finη finA ρ α t d′ tω ℓ̃ᴹ h 𝒯 draws Q c₀ e b kl →
      0S ≤F κ → ∫ᴹ {𝒯} Q kl ≤ nn κ → (sixtyfour *S κ) <S (c₀ *S ((e *S e) *S b)) →
      ∀ w → 0S ≤F w →
      StrongMinimal η A-stat finη finA ρ α t ℓᴹ
        ((e +S (scaleA M ε +S scaleA M ε)) +S (e +S (scaleA M ε +S scaleA M ε))) w →
      ∀ m′ J → TupleReach η A-stat finη finA ρ α t d′ tω m′ J → (suc m′ + suc m′) ≤ℕ M →
      PoolFinalNear H (tupleEps d′ m′ J w)
