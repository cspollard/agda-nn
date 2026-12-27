{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Linear heads on average, the statements (UAT.md, "B11a, by hand").
--
-- π is a prior on Θ (mass 1), ν any s-finite base measure on the data D,
-- p (θ , x) the density of one datum against ν, and r (θ , x) the error
-- of a surrogate, q = p e^{−r}, which is again a density.  Expectations
-- are over θ ~ π and data independent given θ.
--
--   PairIdentity  E (r x₁ + r x₂)² = 2 E r² + 2 E_θ (E r)²
--   PairBound     E (r x₁ + r x₂)² ≤ κ  gives  2 E r² ≤ κ
--   PerDatumKL    r ≥ −1: KL (p_θ ‖ q_θ) = E_θ r ≤ E_θ r²
--   MeanSquareKL  r ≥ −1: E r ≤ E r²
--   IIDLaw        the density p^N is that of N independent data
--   StepThree N   r ≥ −1, E r² finite:
--                 E KL (p (θ | xs) ‖ q (θ | xs)) + KL (m_p ‖ m_q) = N E r
--   PerDatumBound r ≥ −1, E r² finite:  E KL ≤ N E r²
--   AverageBound  r ≥ −1, E (r x₁ + r x₂)² ≤ κ:  2 E KL ≤ N κ, every N
--   PoolPosterior a linear surrogate has a posterior that depends on the
--                 data only through N and the pool Σ T xᵢ
--
-- r is a signed test (a difference of two [0, ∞]-valued ones), finite at
-- every point.  Integrability of (r x₁ + r x₂)² means that the integrals
-- of both its parts are finite; no other integrability is assumed.
--
-- The mean E KL is the expectation under the law of the data of the signed
-- test klT, whose value at xs is E_{p (θ | xs)} λ (θ , xs), where
-- λ = Σᵢ r (θ , xsᵢ) − log (m_p xs / m_q xs) is the log of the ratio of
-- the two posterior densities.  StepThree says that this value is the
-- KL divergence of the posteriors for all data sets in a set of full
-- measure (where good = 1).
--
-- The proofs are in Stats.Pairs.AverageOne, AverageData, AverageKL.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (module LogRecip; recC; recC-cong)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#) renaming (_*_ to _·_)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_) renaming (_·_ to _∙_)
open ExpFamAlg signedRing using (sumV; scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; _≈ᴹ_; module C)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre)
open SFiniteSum (lemOf lem₁) using (scalePre)
open Product (lemOf lem₁) using (prodPre; intL; intR)
open FinProd lem₁ using (ΠQ; prodⁿ)
open LogRecip (lemOf lem₁) using (Meas-recC)
open FatouAux lem₁ using (addX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; _*T_; _∘T_; constT)
open ExpWeight lem₁ using (expW; expWT; atSg)
open Entropy lem₁ using (densPre; logT)
open KLDiv lem₁ using (KLInt; KL)
open SignedExpect lem₁ using (Int; Ex)
open SignedInf lem₁ using (ι∞; _≃∞_)
open SignedOrderTotal lem₁ using (_≤S_)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)

-- x ↦ 1 / x on [0, ∞], with 1 / 0 = ∞ and 1 / ∞ = 0.
recH : Hom S WQ WQ
recH = record { map = record { to = recC ; cong = recC-cong } ; map-random = λ mα → Meas-recC mα }

module _ {Θ D : QBS S} where

  -- (θ , (x , xs)) ↦ (θ , x)  and  (θ , xs)
  headQ : ∀ {Y : QBS S} → Hom S (_×Q_ S Θ (_×Q_ S D Y)) (_×Q_ S Θ D)
  headQ = pairQ S (fstQ S) (_∘H_ S (fstQ S) (sndQ S))

  tailQ : ∀ {Y : QBS S} → Hom S (_×Q_ S Θ (_×Q_ S D Y)) (_×Q_ S Θ Y)
  tailQ = pairQ S (fstQ S) (_∘H_ S (sndQ S) (sndQ S))

  DN : ℕ → QBS S
  DN N = ΠQ N (λ _ → D)

  -- f (θ , x₁) ⋯ f (θ , x_N)
  tens : Hom S (_×Q_ S Θ D) WQ → ∀ N → Hom S (_×Q_ S Θ (DN N)) WQ
  tens f zero    = constW {_×Q_ S Θ (DN zero)} 1#
  tens f (suc N) = mulH {_×Q_ S Θ (DN (suc N))} (_∘H_ S f headQ) (_∘H_ S (tens f N) tailQ)

  -- g (θ , x₁) + ⋯ + g (θ , x_N), in [0, ∞] and on the parts of a signed test
  sumW : Hom S (_×Q_ S Θ D) WQ → ∀ N → Hom S (_×Q_ S Θ (DN N)) WQ
  sumW g zero    = constW {_×Q_ S Θ (DN zero)} 0#
  sumW g (suc N) = addX {_×Q_ S Θ (DN (suc N))} (_∘H_ S g headQ) (_∘H_ S (sumW g N) tailQ)

  sumr : SgT (_×Q_ S Θ D) → ∀ N → SgT (_×Q_ S Θ (DN N))
  sumr g N = sumW (posT g) N , sumW (negT g) N

  -- a test on Θ × Y at the point y of Y
  fibT : ∀ {Y : QBS S} → Pt Y → SgT (_×Q_ S Θ Y) → SgT Θ
  fibT {Y} y g = fixH₂ {Θ} {Y} y (posT g) , fixH₂ {Θ} {Y} y (negT g)

  module _ (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
           (r : SgT (_×Q_ S Θ D)) (fin : FinT r) where

    -- the surrogate p e^{−r}
    q : Hom S (_×Q_ S Θ D) WQ
    q = mulH {_×Q_ S Θ D} p (expWT (-T r))

    record Normalised : Set₁ where
      field
        π-mass : ∫ᴹ {Θ} π (constW {Θ} 1#) ≈ 1#
        p-mass : ∀ θ → ∫ᴹ {D} ν (fixH {Θ} {D} θ p) ≈ 1#
        q-mass : ∀ θ → ∫ᴹ {D} ν (fixH {Θ} {D} θ q) ≈ 1#

    LowerBounded : Set₁
    LowerBounded = ∀ z → (-S 1S) ≤S atSg r fin z

    --------------------------------------------------------------------
    -- One datum and two

    -- the law of (θ , x)
    J1 : C.Pre (XW (_×Q_ S Θ D))
    J1 = densPre (prodPre {Θ} {D} π ν) p

    DD : QBS S
    DD = _×Q_ S D D

    x₁ x₂ : Hom S (_×Q_ S Θ DD) (_×Q_ S Θ D)
    x₁ = pairQ S (fstQ S) (_∘H_ S (fstQ S) (sndQ S))
    x₂ = pairQ S (fstQ S) (_∘H_ S (sndQ S) (sndQ S))

    -- the law of (θ , x₁ , x₂)
    J2 : C.Pre (XW (_×Q_ S Θ DD))
    J2 = densPre (prodPre {Θ} {DD} π (prodPre {D} {D} ν ν)) (mulH {_×Q_ S Θ DD} (_∘H_ S p x₁) (_∘H_ S p x₂))

    pairSum pairSq : SgT (_×Q_ S Θ DD)
    pairSum = (r ∘T x₁) +T (r ∘T x₂)
    pairSq  = pairSum *T pairSum

    sqr : SgT (_×Q_ S Θ D)
    sqr = r *T r

    -- θ ↦ E_θ r
    meanr : SgT Θ
    meanr = intR {Θ} {D} ν (mulH {_×Q_ S Θ D} p (posT r)) , intR {Θ} {D} ν (mulH {_×Q_ S Θ D} p (negT r))

    PairIdentity : Set₁
    PairIdentity = Normalised → (i : Int {_×Q_ S Θ DD} J2 pairSq) →
      Σ[ j ∈ Int {_×Q_ S Θ D} J1 sqr ] Σ[ k ∈ Int {Θ} π (meanr *T meanr) ]
        (Ex {_×Q_ S Θ DD} J2 pairSq i ≃
          ((Ex {_×Q_ S Θ D} J1 sqr j +S Ex {_×Q_ S Θ D} J1 sqr j) +S
           (Ex {Θ} π (meanr *T meanr) k +S Ex {Θ} π (meanr *T meanr) k)))

    PairBound : Set₁
    PairBound = Normalised → ∀ κ (i : Int {_×Q_ S Θ DD} J2 pairSq) → Ex {_×Q_ S Θ DD} J2 pairSq i ≤S κ →
      Σ[ j ∈ Int {_×Q_ S Θ D} J1 sqr ] (Ex {_×Q_ S Θ D} J1 sqr j +S Ex {_×Q_ S Θ D} J1 sqr j) ≤S κ

    -- p_θ and q_θ as measures
    Pθ Qθ : Pt Θ → C.Pre (XW D)
    Pθ θ = densPre {D} ν (fixH {Θ} {D} θ p)
    Qθ θ = densPre {D} ν (fixH {Θ} {D} θ q)

    atθ : Pt Θ → SgT (_×Q_ S Θ D) → SgT D
    atθ θ g = fixH {Θ} {D} θ (posT g) , fixH {Θ} {D} θ (negT g)

    PerDatumKL : Set₁
    PerDatumKL = Normalised → LowerBounded → ∀ θ (j : Int {D} (Pθ θ) (atθ θ sqr)) →
      let ρ = expWT (atθ θ r) in
      Σ[ i ∈ Int {D} (Pθ θ) (atθ θ r) ] (_≈ᴹ_ {D} (densPre (Qθ θ) ρ) (Pθ θ) ×
        Σ[ k ∈ KLInt (Qθ θ) ρ ] ((KL (Qθ θ) ρ k ≃∞ ι∞ (Ex {D} (Pθ θ) (atθ θ r) i)) ×
          (Ex {D} (Pθ θ) (atθ θ r) i ≤S Ex {D} (Pθ θ) (atθ θ sqr) j)))

    -- E_θ KL (p_θ ‖ q_θ) = E r ≤ E r²
    MeanSquareKL : Set₁
    MeanSquareKL = Normalised → LowerBounded → (j : Int {_×Q_ S Θ D} J1 sqr) →
      Σ[ i ∈ Int {_×Q_ S Θ D} J1 r ] (Ex {_×Q_ S Θ D} J1 r i ≤S Ex {_×Q_ S Θ D} J1 sqr j)

    --------------------------------------------------------------------
    -- N data

    νN : ∀ N → C.Pre (XW (DN N))
    νN N = prodⁿ N (λ _ → D) (λ _ → ν)

    -- the marginal densities of the data
    mp mq : ∀ N → Hom S (DN N) WQ
    mp N = intL {Θ} {DN N} π (tens p N)
    mq N = intL {Θ} {DN N} π (tens q N)

    -- the law of the data, and that of (θ , xs)
    lawp lawq : ∀ N → C.Pre (XW (DN N))
    lawp N = densPre (νN N) (mp N)
    lawq N = densPre (νN N) (mq N)

    JN : ∀ N → C.Pre (XW (_×Q_ S Θ (DN N)))
    JN N = densPre (prodPre {Θ} {DN N} π (νN N)) (tens p N)

    IIDLaw : Set₁
    IIDLaw = ∀ N θ →
      _≈ᴹ_ {DN N} (prodⁿ N (λ _ → D) (λ _ → Pθ θ)) (densPre (νN N) (fixH {Θ} {DN N} θ (tens p N)))

    -- m_p / m_q
    ρm : ∀ N → Hom S (DN N) WQ
    ρm N = mulH {DN N} (mp N) (_∘H_ S recH (mq N))

    -- the log of the ratio of the posterior densities
    lam : ∀ N → SgT (_×Q_ S Θ (DN N))
    lam N = sumr r N +T (-T (logT (ρm N) ∘T sndQ S))

    -- xs ↦ E_{p (θ | xs)} λ (θ , xs)
    weight : ∀ N → Hom S (_×Q_ S Θ (DN N)) WQ
    weight N = mulH {_×Q_ S Θ (DN N)} (tens p N) (_∘H_ S (_∘H_ S recH (mp N)) (sndQ S))

    klT : ∀ N → SgT (DN N)
    klT N = intL {Θ} {DN N} π (mulH {_×Q_ S Θ (DN N)} (weight N) (posT (lam N))) ,
            intL {Θ} {DN N} π (mulH {_×Q_ S Θ (DN N)} (weight N) (negT (lam N)))

    -- the posterior at xs, normalised by n
    post : (f : Hom S (_×Q_ S Θ D) WQ) → ∀ N → Pt (DN N) → Cut → C.Pre (XW Θ)
    post f N xs n = scalePre {Θ} n (reweightPre {Θ} (fixH₂ {Θ} {DN N} xs (tens f N)) π)

    Normaliser : (f : Hom S (_×Q_ S Θ D) WQ) → ∀ N → Pt (DN N) → Cut → Set₁
    Normaliser f N xs n = ∫ᴹ {Θ} π (fixH₂ {Θ} {DN N} xs (tens f N)) · n ≈ 1#

    -- p (θ | xs) / q (θ | xs)
    ratio : ∀ N → Pt (DN N) → Hom S Θ WQ
    ratio N xs = mulH {Θ} (expWT (fibT {DN N} xs (sumr r N)))
                          (constW {Θ} ((map (mq N) ⟨$⟩ xs) · recC (map (mp N) ⟨$⟩ xs)))

    -- These are products and not records: Agda's positivity check for a
    -- record with such fields exhausts the heap.

    -- λ (· , xs)
    lamAt : ∀ N → Pt (DN N) → SgT Θ
    lamAt N xs = fibT {DN N} xs (lam N)

    -- KL (p (θ | xs) ‖ q (θ | xs)), for the posteriors normalised by nf and
    -- ng: q's posterior times the ratio is p's, the divergence is
    -- E_{p (θ | xs)} λ, and klT holds the two parts of that integral.
    Divergence : ∀ N → Pt (DN N) → Cut → Cut → Set₁
    Divergence N xs nf ng =
      _≈ᴹ_ {Θ} (densPre {Θ} (post q N xs ng) (ratio N xs)) (post p N xs nf) ×
      Σ[ i ∈ Int {Θ} (post p N xs nf) (lamAt N xs) ] Σ[ k ∈ KLInt {Θ} (post q N xs ng) (ratio N xs) ]
        ((KL {Θ} (post q N xs ng) (ratio N xs) k ≃∞ ι∞ (Ex {Θ} (post p N xs nf) (lamAt N xs) i)) ×
         (∫ᴹ {Θ} (post p N xs nf) (posT (lamAt N xs)) ≈ map (posT (klT N)) ⟨$⟩ xs) ×
         (∫ᴹ {Θ} (post p N xs nf) (negT (lamAt N xs)) ≈ map (negT (klT N)) ⟨$⟩ xs))

    -- both posteriors exist at xs, and Divergence holds
    PerData : ∀ N → Pt (DN N) → Set₁
    PerData N xs =
      (Σ[ nf ∈ Cut ] Σ[ ng ∈ Cut ] (Normaliser p N xs nf × Normaliser q N xs ng)) ×
      (∀ nf ng → Normaliser p N xs nf → Normaliser q N xs ng → Divergence N xs nf ng)

    -- good = 1 on a set of data of full measure, and there PerData holds
    AlmostAll : ∀ N → Set₁
    AlmostAll N = Σ[ good ∈ Hom S (DN N) WQ ]
      ((∀ xs → map good ⟨$⟩ xs ≤ 1#) ×
       (∫ᴹ {DN N} (lawp N) good ≈ 1#) ×
       (∀ xs → map good ⟨$⟩ xs ≈ 1# → PerData N xs))

    -- KL (m_p ‖ m_q) = E log (m_p / m_q) ≥ 0, all expectations under m_p
    Marginals : ∀ N → Int {DN N} (lawp N) (logT (ρm N)) → Set₁
    Marginals N i =
      _≈ᴹ_ {DN N} (densPre {DN N} (lawq N) (ρm N)) (lawp N) ×
      (Σ[ k ∈ KLInt {DN N} (lawq N) (ρm N) ]
         (KL {DN N} (lawq N) (ρm N) k ≃∞ ι∞ (Ex {DN N} (lawp N) (logT (ρm N)) i))) ×
      (0S ≤S Ex {DN N} (lawp N) (logT (ρm N)) i)

    -- in order: E KL and KL (m_p ‖ m_q) are finite, E r exists,
    --   E KL + KL (m_p ‖ m_q) = N E r
    StepThree : ℕ → Set₁
    StepThree N =
      Σ[ mean-int ∈ Int {DN N} (lawp N) (klT N) ]
      Σ[ marg-int ∈ Int {DN N} (lawp N) (logT (ρm N)) ]
      Σ[ r-int ∈ Int {_×Q_ S Θ D} J1 r ]
        ((∫ᴹ {DN N} (lawp N) (constW {DN N} 1#) ≈ 1#) ×
         Marginals N marg-int ×
         ((Ex {DN N} (lawp N) (klT N) mean-int +S Ex {DN N} (lawp N) (logT (ρm N)) marg-int)
            ≃ scaleA N (Ex {_×Q_ S Θ D} J1 r r-int)) ×
         AlmostAll N)

    -- E KL, the mean over data sets of size N of the KL divergence of the posteriors
    meanKL : ∀ N → StepThree N → Sg
    meanKL N s = Ex {DN N} (lawp N) (klT N) (proj₁ s)

    StepThreeHolds : Set₁
    StepThreeHolds = Normalised → LowerBounded → Int {_×Q_ S Θ D} J1 sqr → ∀ N → StepThree N

    PerDatumBound : Set₁
    PerDatumBound = Normalised → LowerBounded → (j : Int {_×Q_ S Θ D} J1 sqr) → ∀ N →
      Σ[ s ∈ StepThree N ] meanKL N s ≤S scaleA N (Ex {_×Q_ S Θ D} J1 sqr j)

    AverageBound : Set₁
    AverageBound = Normalised → LowerBounded → ∀ κ (i : Int {_×Q_ S Θ DD} J2 pairSq) →
      Ex {_×Q_ S Θ DD} J2 pairSq i ≤S κ → ∀ N →
      Σ[ s ∈ StepThree N ] (meanKL N s +S meanKL N s) ≤S scaleA N κ

    --------------------------------------------------------------------
    -- The posterior of a linear surrogate

    poolN : ∀ {k} → (Pt D → Vec k) → ∀ N → Pt (DN N) → Vec k
    poolN T zero    _        = λ _ → 0S
    poolN T (suc N) (x , xs) = λ j → T x j +S poolN T N xs j

    PoolPosterior : Set₁
    PoolPosterior = ∀ {k} (a : Pt Θ → Sg) (b : Pt D → Sg) (w : Pt Θ → Vec k) (T : Pt D → Vec k) →
      (∀ θ x → map q ⟨$⟩ (θ , x) ≈ expW ((a θ +S b x) +S (w θ ∙ T x))) →
      ∀ N (xs ys : Pt (DN N)) → poolN T N xs ≈V poolN T N ys →
      ∀ n n′ → Normaliser q N xs n → Normaliser q N ys n′ → _≈ᴹ_ {Θ} (post q N xs n) (post q N ys n′)
