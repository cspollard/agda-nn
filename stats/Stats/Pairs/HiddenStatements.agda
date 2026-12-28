{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N when a nuisance ψ is shared by the whole data set
-- and never shown to a head, neither on small sets nor at size N (UAT.md,
-- B22): the statements.
--
-- The model.  Finitely many parameters i : Fin n, with prior weights
-- e^{α i}, and a nuisance ψ in any space Ψ with any law ρ i.  Given (i , ψ)
-- the data are independent with density exp(⟨η i ψ , t x⟩ − A i ψ), and
-- t : D → Sgᵏ.  tω : D → Sg^{1 + d′} is the embedder.
--
--   Marginals ℓ       ℓ xs i is the log of the marginal likelihood of xs,
--                     with ψ integrated out.  It is no sum over the data
--   Bound₁ H          Σ_a ∣η i ψ a∣ ≤ H
--   StrongMinimal ℓ δ w   if the ratios of ℓ at xs and ys, of size M, are
--                     within δ, then each coordinate of Σ t is within w.
--                     This is minimality of Σ t for i, made quantitative
--   HeadAt ℓ h η      h, on the pools, is within η of the ratios of ℓ on
--                     every data set of size M, and respects ≃ of pools
--
-- Training at size M sees i and the pool.  𝒯 is the space of training sets,
-- draws y the data at y, and Q their law.
--
--   SetTraining       what small-loss assumes, for ℓ in place of a sum of
--                     log-likelihoods: posterior masses ≥ c and a one-sided
--                     bound off a null set, a measurable divergence kl, and
--                     balls of mass ≥ b
--   SetLoss           if ∫ kl dQ ≤ κ and 64 κ < c η² b, then HeadAt ℓ h η
--   TupleReach m′ J   the sums of m = 1 + m′ embeddings fill a box, and
--                     every constant tuple is joined to it in ≤ J steps
--   StatisticNear ζ   each coordinate of t is within ζ of an affine function
--                     of tω, at every datum
--   HeadNear          HeadAt ℓ h η, StrongMinimal ℓ (2η) w, TupleReach and
--                     2m ≤ M give StatisticNear (C_J w / m)
--
-- Size N.  𝒳 is the space of data sets, T : 𝒳 → 𝒵 the pooled embedder, P
-- the law of the data sets.  p is the marginal posterior of i given the N
-- data, r that given the pool, q any head.
--
--   PoolLoss ζ        E KL(p ‖ r) ≤ (N H ζ)² × the mass of P
--   PoolFinal ζ       for P of mass 1 and E KL(r ‖ q) ≤ κN:
--                     E KL(p ‖ q) ≤ (N H ζ)² + κN
--   NearLoss, NearFinal    these from StatisticNear ζ
--   HiddenFinal       all together: a small loss on i at size M ≥ 2m gives
--                     PoolFinal (C_J w / m)
--
-- NOT proved: that training reaches κ or κN; that r exists; that a model is
-- StrongMinimal (Stats.Pairs.HiddenExample has one that is).  Without such a
-- hypothesis the conclusion can fail: UAT.Pairs.HiddenFail.
--
-- The proofs are in Stats.Pairs.HiddenLoss, HiddenNear and Hidden.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HiddenStatements (lem₁ : LEM₁) where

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
open ExpWeight lem₁ using (expW; atSg)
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

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; val)
open import Stats.Pairs.Coordinates lem₁ using (ext)
open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.LossBase lem₁ using (Val; nn)
open import Stats.Pairs.SmallStatements lem₁ using (Ball)
open import Stats.Pairs.SplitStatements lem₁ using (Logs; Density; Normal; KLIs; Finite; pull; PoolPosterior)

module _ {Ψ : QBS S} {n k : ℕ}
         (η : Fin n → Fin k → SgT Ψ) (A-stat : Fin n → SgT Ψ)
         (finη : ∀ i → FinTs (η i)) (finA : ∀ i → FinT (A-stat i))
         (ρ : Fin n → C.Pre (XW Ψ)) (α : Fin n → Sg)
         {δ} {D : Set δ} (t : D → Vec k) where

  -- a function of data sets of size N and parameters
  LogLik : ℕ → Set (δ ⊔ˡ lsuc 0ℓ)
  LogLik N = (Fin N → D) → Fin n → Sg

  Marginals : ∀ {N} → LogLik N → Set (δ ⊔ˡ lsuc 0ℓ)
  Marginals ℓ = ∀ xs i →
    ∫ᴹ {Ψ} (ρ i) (likelihood {Ψ} (η i) (A-stat i) (finη i) (finA i) t (ρ i) xs) ≈ expW (ℓ xs i)

  Bound₁ : Sg → Set₁
  Bound₁ H = ∀ i (ψ : Pt Ψ) → ΣS k (λ a → ∣ atSg (η i a) (finη i a) ψ ∣) ≤F H

  -- the ratio of i to j at xs
  gap : ∀ {N} → LogLik N → (Fin N → D) → Fin n → Fin n → Sg
  gap ℓ xs i j = ℓ xs i - ℓ xs j

  StrongMinimal : ∀ {M} → LogLik M → Sg → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
  StrongMinimal {M} ℓ e w = ∀ (xs ys : Fin M → D) → (∀ i j → ∣ gap ℓ xs i j - gap ℓ ys i j ∣ ≤F e) →
    ∀ a → ∣ sumV (λ m → t (xs m)) a - sumV (λ m → t (ys m)) a ∣ ≤F w

  ----------------------------------------------------------------------
  -- the embedder

  module _ (d′ : ℕ) (tω : D → Vec (suc d′)) where

    private
      d : ℕ
      d = suc d′

    pool : ∀ {N} → (Fin N → D) → Vec d
    pool xs = sumV (λ m → tω (xs m))

    -- b a + ⟨ W a , tω x ⟩
    StatisticNear : Sg → Set (δ ⊔ˡ lsuc 0ℓ)
    StatisticNear ζ = Σ[ b ∈ Vec k ] Σ[ W ∈ (Fin k → Vec d) ]
      (∀ x a → ∣ t x a - (b a +S (W a · tω x)) ∣ ≤F ζ)

    tωᴾ : D → Point
    tωᴾ x = ext (tω x)

    sums : (m′ : ℕ) → Tuple D (suc m′) → Point
    sums m′ = tuple-sum d tωᴾ (suc m′)

    coordinate : (m′ : ℕ) → Fin k → Tuple D (suc m′) → Sg
    coordinate m′ a = tuple-value (λ x → t x a)

    -- (a product: as a record it takes a minute to check)
    TupleReach : (m′ J : ℕ) → Set (δ ⊔ˡ lsuc 0ℓ)
    TupleReach m′ J = Σ[ l ∈ Point ] Σ[ u ∈ Point ]
      ((∀ i → i <ℕ d → l i <S u i) ×
       (∀ a → Filled d′ (sums m′) (coordinate m′ a) l u) ×
       (∀ a → Σ[ B ∈ Sg ] (∀ v → InBox d′ (sums m′) (coordinate m′ a) l u v → ∣ coordinate m′ a v ∣ ≤F B)) ×
       (Σ[ joined ∈ JoinedToBox d (sums m′) l u ]
          (∀ x → steps (proj₂ (proj₂ (joined (constant (suc m′) x)))) ≤ℕ J)))

    --------------------------------------------------------------------
    -- training at size M, on i and the pool

    module _ {M : ℕ} (ℓ : LogLik M) (h : Vec d → Fin n → Sg) where

      Respects : Set (lsuc 0ℓ)
      Respects = ∀ z z′ → z ≈V z′ → ∀ i → h z i ≃ h z′ i

      -- the error of the head's ratio of i to j
      error : (Fin M → D) → Fin n → Fin n → Sg
      error xs i j = gap ℓ xs i j - (h (pool xs) i - h (pool xs) j)

      HeadAt : Sg → Set (δ ⊔ˡ lsuc 0ℓ)
      HeadAt e = Respects × (∀ xs i j → ∣ error xs i j ∣ ≤F e)

      truth guess : (Fin M → D) → Fin n → Sg
      truth xs i = α i +S ℓ xs i
      guess xs i = α i +S h (pool xs) i

      -- the true posterior of i has masses ≥ c, and log (true / head) ≤ 1
      At : Sg → (Fin M → D) → Set (lsuc 0ℓ)
      At c xs = ∀ u v → Normalises (truth xs) u → Normalises (guess xs) v → ∀ i →
        (c ≤F posterior (truth xs) u i) × (logodds (truth xs) u (guess xs) v i ≤F 1S)

      module _ (𝒯 : QBS S) (draws : Pt 𝒯 → Fin M → D) (Q : C.Pre (XW 𝒯)) where

        KLAt : Hom S 𝒯 WQ → Set₁
        KLAt kl = ∀ y u v → Normalises (truth (draws y)) u → Normalises (guess (draws y)) v →
          Val (mean (posterior (truth (draws y)) u) (logodds (truth (draws y)) u (guess (draws y)) v))
              (map kl ⟨$⟩ y)

        SetTraining : Sg → Sg → Sg → Hom S 𝒯 WQ → Set (δ ⊔ˡ lsuc 0ℓ)
        SetTraining c e b kl =
          Respects × (0S ≤F c) × (0S ≤F b) ×
          (Σ[ bad ∈ Hom S 𝒯 WQ ] ((∫ᴹ {𝒯} Q bad ≈ 0#) × (∀ y → (map bad ⟨$⟩ y) ≈ 0# → At c (draws y)))) ×
          KLAt kl ×
          (∀ ys i j → Σ[ U ∈ Hom S 𝒯 WQ ] Ball {𝒯} Q (λ y → error (draws y) i j) (error ys i j) e b U)

        SetLoss : Set (δ ⊔ˡ lsuc 0ℓ)
        SetLoss = ∀ c e b κ kl → SetTraining c e b kl → 0S ≤F κ → ∫ᴹ {𝒯} Q kl ≤ nn κ →
          (sixtyfour *S κ) <S (c *S ((e *S e) *S b)) → HeadAt e

      HeadNear : Set (δ ⊔ˡ lsuc 0ℓ)
      HeadNear = ∀ e w → HeadAt e → StrongMinimal ℓ (e +S e) w → ∀ m′ J → TupleReach m′ J →
        (suc m′ + suc m′) ≤ℕ M → StatisticNear (tupleEps d′ m′ J w)

    --------------------------------------------------------------------
    -- size N

    module _ {N : ℕ} (ℓ : LogLik N) {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵)
             (P : C.Pre (XW 𝒳)) where

      PoolCoords : Set₁
      PoolCoords = Σ[ zᵗ ∈ (Fin d → FT 𝒵) ] (∀ j x → val (zᵗ j) (map T ⟨$⟩ x) ≃ pool (sets x) j)

      mass : _
      mass = ∫ᴹ {𝒳} P (constW {𝒳} 1#)

      -- (N H ζ)²
      square : Sg → Sg → Sg
      square H ζ = scaleA N (H *S ζ) *S scaleA N (H *S ζ)

      Posteriorsᴺ : Logs {n} 𝒳 → Logs {n} 𝒵 → Set₁
      Posteriorsᴺ p r = Density {n} {𝒳} p × Density {n} {𝒵} r × PoolPosterior {n} T P p r ×
        (Σ[ joint ∈ Logs {n} 𝒳 ] ((∀ i x → val (joint i) x ≃ (α i +S ℓ (sets x) i)) × Normal {n} {𝒳} joint p))

      PoolLoss PoolFinal : Sg → Sg → Set₁
      PoolLoss H ζ = Fin n → Finite {n} T P → ∀ p r → Posteriorsᴺ p r →
        ∀ kpr → KLIs {n} {𝒳} p (pull {n} T r) kpr → ∫ᴹ {𝒳} P kpr ≤ (nn (square H ζ) * mass)
      PoolFinal H ζ = Fin n → mass ≈ 1# → ∀ p r → Posteriorsᴺ p r →
        ∀ (q : Logs {n} 𝒵) → Density {n} {𝒵} q →
        ∀ krq → KLIs {n} {𝒳} (pull {n} T r) (pull {n} T q) krq →
        ∀ κN → 0S ≤F κN → ∫ᴹ {𝒳} P krq ≤ nn κN →
        ∀ kpq → KLIs {n} {𝒳} p (pull {n} T q) kpq → ∫ᴹ {𝒳} P kpq ≤ nn (square H ζ +S κN)

      NearLoss NearFinal : Set (δ ⊔ˡ lsuc 0ℓ)
      NearLoss  = Marginals ℓ → PoolCoords → Pt 𝒳 → ∀ H ζ → Bound₁ H → StatisticNear ζ → PoolLoss H ζ
      NearFinal = Marginals ℓ → PoolCoords → Pt 𝒳 → ∀ H ζ → Bound₁ H → StatisticNear ζ → PoolFinal H ζ

      HiddenFinal : ∀ {M} (ℓᴹ : LogLik M) (h : Vec d → Fin n → Sg)
        (𝒯 : QBS S) (draws : Pt 𝒯 → Fin M → D) (Q : C.Pre (XW 𝒯)) → Set (δ ⊔ˡ lsuc 0ℓ)
      HiddenFinal {M} ℓᴹ h 𝒯 draws Q =
        Marginals ℓᴹ → Marginals ℓ → PoolCoords → Pt 𝒳 → ∀ H → Bound₁ H →
        ∀ c e b κ kl → SetTraining ℓᴹ h 𝒯 draws Q c e b kl → 0S ≤F κ → ∫ᴹ {𝒯} Q kl ≤ nn κ →
        (sixtyfour *S κ) <S (c *S ((e *S e) *S b)) →
        ∀ w → StrongMinimal ℓᴹ (e +S e) w → ∀ m′ J → TupleReach m′ J → (suc m′ + suc m′) ≤ℕ M →
        PoolFinal H (tupleEps d′ m′ J w)
