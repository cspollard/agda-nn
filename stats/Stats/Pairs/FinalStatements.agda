{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- One bound on the head that is used at size N (UAT.md, B13): the
-- statements.  They join the split of the error (B12), the approximate
-- theorem (B5), the training loss on pairs (B9) and the number of outputs
-- (B10), for finitely many parameters.
--
-- The model.  s x θ is the finite log-likelihood of one datum, θs i the
-- parameters with prior weights e^{α i}, tω : D → Sgᵏ the embedder.  sets x
-- are the N data at the point x of 𝒳, T : 𝒳 → 𝒵 the pooled embedder, as
-- a morphism, and P the law of the data sets.
--
--   PoolCoords        measurable functions zᵗ j on 𝒵 with zᵗ j (T x) the
--                     j-th coordinate of Σ tω(xᵢ).  So 𝒵 may keep more
--                     than the pool, but not less
--   EmbedderLoss ε    E KL(p ‖ r) ≤ (N ε)² × the mass of P, for p the true
--                     posterior and r the posterior given the pool
--   Final ε           for P of mass 1 and any head q with E KL(r ‖ q) ≤ κN:
--                     E KL(p ‖ q) ≤ (N ε)² + κN
--
--   SeparatedLoss     EmbedderLoss ε if s is Separated within ε by tω
--   SeparatedFinal    and Final ε
--   DefectFinal       if tω has defect δ on pairs, with the box and the
--                     chains of trained-pairs: Final (C_J δ)
--   TrainedFinal      a head within η on every pair (B5): Final (C_J (2η))
--   NearBestFinal     tω within η of the best defect with k outputs, for
--                     which ε is possible (B10): Final (C_J (8ε + η))
--   LossFinal         a mean loss κ on pairs with 64 κ < c η² m (B9):
--                     Final (C_J (2η))
--
-- The training loss and the number of outputs together:
--
--   PairKL T g β      the head g on the pools of T : D → Sgᵏ has KL ≤ β
--                     at every pair of data.  g need not be measurable
--   LeastLoss         k outputs and an error ε per datum allow β = (2ε)²
--   NearLeast k κ kl  the mean loss ∫ kl is at most β + κ, for every β
--                     that is possible with k outputs.  This follows if
--                     the loss is within κ of that of every (T , g), as a
--                     mean is at most the largest value for mass 1
--   JoinedFinal       if 64 ((2ε)² + κ) < c η² m: Final (C_J (2η))
--   GridFinal         the same with k = (1 + m)ᵈ and ε = L h, h = 1/(1 + m),
--                     for s L-Lipschitz in d coordinates of the parameter
--   HistogramFinal    the same for d coordinates of the data
--
-- So at size N
--   E KL(p ‖ q) ≤ (N C_J 2η)² + κN,  64 ((2 L h)² + κ) < c η² m.
-- κ is the excess loss on pairs and κN that at size N, over the best head.
-- For a run of training, both are functions of the effort, and the theorem
-- holds at each value of it.
--
-- NOT proved: that training reaches any κ or κN; that r exists (a
-- hypothesis); anything for infinitely many parameters.  P and the law of
-- the pairs need not be related, and P need not be the law of simulated
-- data.
--
-- The proofs are in Stats.Pairs.Final and Stats.Pairs.FinalRates.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.FinalStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.GridStatements using (module GridStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _*_; 1#)
open Bounded A using (Sg; _≃_; _+S_; _*S_; 0S; signedRing)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (scaleA)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open EmbeddingSizeStatements lem₁ using (at; Separated)
open GridStatements lem₁ using (SeparatedWith; InCube; Mesh; coords; LipschitzΘ; LipschitzD)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L′)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import UAT.Base F L′ using (Point)
open import UAT.Pairs.Connected F L′ using (JoinedToBox)
open import UAT.Pairs.SmallStatements F L′ isNaturalExp using (sixtyfour; mean; Normalises; posterior; logodds)

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; val)
open import Stats.Pairs.LossBase lem₁ using (nn)
open import Stats.Pairs.RatesStatements lem₁ using (NearBest)
open import Stats.Pairs.SmallStatements lem₁
  using (Cover; HeadRespects; Measurable; AlmostAll; MeanLoss; Balls)
  renaming (KLIs to PairKLIs)
open import Stats.Pairs.SplitStatements lem₁
  using (Logs; Density; Normal; KLIs; Finite; pull; PoolPosterior; LogJoint)
open import Stats.Pairs.TrainedStatements lem₁
  using (pool; Box; Short; TrainedHead; PairsDefect; tωᴾ; chainEps)

------------------------------------------------------------------------
-- training on pairs: 𝒫 is the space of pairs, Q their law, h the head

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
         (𝒫 : QBS S) (x₁ x₂ : Pt 𝒫 → D)
         (Aᵗ Bᵗ : Fin n → SgT 𝒫) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i))
         (Q : C.Pre (XW 𝒫)) where

  -- the hypotheses of small-loss, but for the size of the loss (a product:
  -- as a record it exhausts the heap)
  PairTraining : Sg → Sg → Sg → Hom S 𝒫 WQ → Set (δ ⊔ˡ lsuc 0ℓ)
  PairTraining c η m kl =
    Cover s fin d′ tω θ₀ h hfin θs α × HeadRespects s fin d′ tω θ₀ h hfin ×
    Measurable s fin d′ tω θ₀ h hfin θs α 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB ×
    (0S ≤F c) × (0S ≤F m) ×
    AlmostAll s fin d′ tω θ₀ h hfin θs α 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q c ×
    PairKLIs s fin d′ tω θ₀ h hfin θs α 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB kl ×
    Balls s fin d′ tω θ₀ h hfin θs α 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q η m

------------------------------------------------------------------------
-- a finite measure on the data sets, and a head at size N

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
         {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳)) where

  PoolCoords : ∀ {k} → (D → Vec k) → Set₁
  PoolCoords {k} tω = Σ[ zᵗ ∈ (Fin k → FT 𝒵) ] (∀ j x → val (zᵗ j) (map T ⟨$⟩ x) ≃ pool s fin tω (sets x) j)

  mass : _
  mass = ∫ᴹ {𝒳} P (constW {𝒳} 1#)

  -- (N ε)²
  square : Sg → Sg
  square ε = scaleA N ε *S scaleA N ε

  -- p is the true posterior of the N data, r the posterior given the pool
  Posteriorsᴺ : Logs {n} 𝒳 → Logs {n} 𝒵 → Set₁
  Posteriorsᴺ p r = Density {n} {𝒳} p × Density {n} {𝒵} r × PoolPosterior {n} T P p r ×
    (Σ[ J ∈ Logs {n} 𝒳 ] (LogJoint s fin θs α sets T P J × Normal {n} {𝒳} J p))

  EmbedderLoss : Sg → Set₁
  EmbedderLoss ε = Fin n → Finite {n} T P → ∀ p r → Posteriorsᴺ p r →
    ∀ kpr → KLIs {n} {𝒳} p (pull {n} T r) kpr → ∫ᴹ {𝒳} P kpr ≤ (nn (square ε) * mass)

  Final : Sg → Set₁
  Final ε = Fin n → mass ≈ 1# → ∀ p r → Posteriorsᴺ p r →
    ∀ (q : Logs {n} 𝒵) → Density {n} {𝒵} q →
    ∀ krq → KLIs {n} {𝒳} (pull {n} T r) (pull {n} T q) krq →
    ∀ κN → 0S ≤F κN → ∫ᴹ {𝒳} P krq ≤ nn κN →
    ∀ kpq → KLIs {n} {𝒳} p (pull {n} T q) kpq → ∫ᴹ {𝒳} P kpq ≤ nn (square ε +S κN)

  module _ {k : ℕ} (tω : D → Vec k) where

    SeparatedLoss SeparatedFinal : Set (δ ⊔ˡ lsuc 0ℓ)
    SeparatedLoss = PoolCoords tω → ∀ (w : Fin k → SgT Θ) (a : SgT Θ) (fw : FinTs w) (fa : FinT a) (b : D → Sg) ε →
      Separated s fin w a fw fa tω b ε → EmbedderLoss ε
    SeparatedFinal = PoolCoords tω → ∀ (w : Fin k → SgT Θ) (a : SgT Θ) (fw : FinTs w) (fa : FinT a) (b : D → Sg) ε →
      Separated s fin w a fw fa tω b ε → Final ε

  ----------------------------------------------------------------------
  -- the embedder of a network, good on pairs

  module _ (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ) where

    -- Final with the constant of trained-pairs, under its hypotheses on the
    -- box and the chains
    ChainFinal : Sg → Set (δ ⊔ˡ lsuc 0ℓ)
    ChainFinal η = PoolCoords tω → ∀ (l u : Point) (box : Box s fin d′ tω θ₀ l u) →
      (joined : JoinedToBox (suc d′) (tωᴾ s fin d′ tω θ₀) l u) →
      ∀ J → Short s fin d′ tω θ₀ l u box joined J → Final (chainEps s fin d′ tω θ₀ l u box J η)

    DefectFinal TrainedFinal NearBestFinal : Set (δ ⊔ˡ lsuc 0ℓ)
    DefectFinal   = ∀ η → PairsDefect s fin d′ tω θ₀ η → ChainFinal η
    TrainedFinal  = ∀ η → TrainedHead s fin d′ tω θ₀ η → ChainFinal (η +S η)
    NearBestFinal = ∀ k ε η → SeparatedWith s fin k ε → NearBest s fin θ₀ d′ tω k η → ChainFinal ((fromℕ 8 *S ε) +S η)

    -------------------------------------------------------------------
    -- a small training loss on pairs

    module _ (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
             (𝒫 : QBS S) (x₁ x₂ : Pt 𝒫 → D)
             (Aᵗ Bᵗ : Fin n → SgT 𝒫) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i))
             (Q : C.Pre (XW 𝒫)) where

      LossFinal : Set (δ ⊔ˡ lsuc 0ℓ)
      LossFinal = ∀ c η m κ kl → PairTraining s fin θs α d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q c η m kl →
        MeanLoss s fin d′ tω θ₀ h hfin θs α 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q kl κ →
        (sixtyfour *S κ) <S (c *S ((η *S η) *S m)) → ChainFinal (η +S η)

------------------------------------------------------------------------
-- the least loss on pairs with k outputs

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg) where

  PairKL : ∀ {k} → (D → Vec k) → (Vec k → Fin n → Sg) → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
  PairKL tω g β = ∀ y₁ y₂ u v →
    let a = λ i → α i +S (at s fin y₁ (θs i) +S at s fin y₂ (θs i))
        b = λ i → α i +S g (λ j → tω y₁ j +S tω y₂ j) i
    in Normalises a u → Normalises b v → mean (posterior a u) (logodds a u b v) ≤F β

  Possible : ℕ → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
  Possible k β = Σ[ tω ∈ (D → Vec k) ] Σ[ g ∈ (Vec k → Fin n → Sg) ] PairKL tω g β

  -- (2 ε)²
  LeastLoss : Set (δ ⊔ˡ lsuc 0ℓ)
  LeastLoss = ∀ k ε → SeparatedWith s fin k ε → Possible k ((ε +S ε) *S (ε +S ε))

  NearLeast : ∀ {𝒫 : QBS S} (Q : C.Pre (XW 𝒫)) → ℕ → Sg → Hom S 𝒫 WQ → Set (δ ⊔ˡ lsuc 0ℓ)
  NearLeast {𝒫} Q k κ kl = ∀ β → Possible k β → ∫ᴹ {𝒫} Q kl ≤ nn (β +S κ)

------------------------------------------------------------------------
-- the loss and the number of outputs together

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
         {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
         (𝒫 : QBS S) (x₁ x₂ : Pt 𝒫 → D)
         (Aᵗ Bᵗ : Fin n → SgT 𝒫) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i))
         (Q : C.Pre (XW 𝒫)) where

  -- the joined bound, when k outputs allow an error ε per datum
  JoinedAt : ℕ → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
  JoinedAt k ε = ∀ c η m κ kl →
    PairTraining s fin θs α d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q c η m kl →
    0S ≤F κ → NearLeast s fin θs α {𝒫} Q k κ kl →
    (sixtyfour *S (((ε +S ε) *S (ε +S ε)) +S κ)) <S (c *S ((η *S η) *S m)) →
    ChainFinal s fin θs α sets T P d′ tω θ₀ (η +S η)

  JoinedFinal : Set (δ ⊔ˡ lsuc 0ℓ)
  JoinedFinal = ∀ k ε → SeparatedWith s fin k ε → JoinedAt k ε

  GridFinal : Set (δ ⊔ˡ lsuc 0ℓ)
  GridFinal = ∀ {d} (cᵗ : Fin d → SgT Θ) (fc : FinTs cᵗ) → InCube (coords {Θ} cᵗ fc) →
    ∀ L → LipschitzΘ s fin (coords {Θ} cᵗ fc) L → ∀ m mesh → Mesh m mesh → JoinedAt (suc m ^ d) (L *S mesh)

module _ {Θ : QBS S} {D : Set₁} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
         {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
         (𝒫 : QBS S) (x₁ x₂ : Pt 𝒫 → D)
         (Aᵗ Bᵗ : Fin n → SgT 𝒫) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i))
         (Q : C.Pre (XW 𝒫)) where

  HistogramFinal : Set (lsuc 0ℓ)
  HistogramFinal = ∀ {d} (c : D → Vec d) → InCube c → ∀ L → LipschitzD {Θ = Θ} s fin c L → ∀ m mesh → Mesh m mesh →
    JoinedAt s fin θs α sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q (suc m ^ d) (L *S mesh)
