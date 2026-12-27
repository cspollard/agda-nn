{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- From the training loss on pairs to every size, for linear heads: the
-- statements (UAT.md, "B9a, by hand"; the setting and the names are those
-- of Stats.Pairs.AverageStatements).
--
-- π is a prior on Θ, ν a base measure on the data D, p (θ , x) the
-- density of one datum, and r a finite signed test.  The head's weight
-- for one datum is q = p e^{−r}.  It need not be a density.  Its
-- posterior at a pair is proportional to π(θ) q(θ , x₁) q(θ , x₂), and
--
--   λ (θ , x₁ , x₂) = r (θ , x₁) + r (θ , x₂) + g (x₁ , x₂)
--
-- is the log of the ratio of the true posterior density to the head's,
-- where g is a log of the ratio of the two evidences.
--
--   Loss π-mass, p-mass  the prior and every p (θ , ·) have mass 1
--        dominated       p (θ , x) ≤ C p (θ′ , x)
--        evidence        e^{g} m_p = m_q at every pair
--        small           −1 ≤ λ ≤ 1 everywhere
--   Canonical            λc, the same function as λ, with bounded parts
--   PairKL               at almost every pair both posteriors exist, the
--                        ratio of their densities is e^{λ}, and their KL
--                        divergence is E_{p (θ | x₁ , x₂)} λ = klC
--   PairLoss κ           E klC ≤ κ: the excess training loss on pairs
--   LossFinite           that expectation exists
--   Centred              rt = r − b (x), with E_π rt = 0 and |rt| ≤ 1
--   LogNormaliser        e^{z θ} = E_{p θ} e^{−rt}
--   LinearForm           the surrogate of a linear head is linear, with the
--                        same w, and so depends on the pool only
--   AllSizes K           at every N the surrogate p e^{−rt−z} is
--                        normalised and E KL ≤ N K (1 + C²) κ
--   ExpSquare K          K ≥ 0 and t² ≤ K (t + e^{−t} − 1) for |t| ≤ 1
--
-- AllSizes is Stats.Pairs.LossTheorem.loss-sizes (with K = 4), PairKL is
-- Stats.Pairs.LossKL.pair-kl, and Stats.Pairs.LossExample meets the
-- hypotheses.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.LossStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#) renaming (_*_ to _·_)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; signedRing)
open SubSemiring finite using (Is-0; Is-+)
open SgLinAlg signedRing using (Vec; _≈V_) renaming (_·_ to _∙_)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; _≈ᴹ_; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (intL)
open FinProd lem₁ using (ΠQ)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; _∘T_)
open ExpWeight lem₁ using (expW; expWT; atSg)
open Entropy lem₁ using (densPre; logT)
open KLDiv lem₁ using (KLInt; KL)
open SignedExpect lem₁ using (Int; Ex)
open SignedInf lem₁ using (ι∞; _≃∞_)
open SignedOrderTotal lem₁ using (_≤S_)
open EmbeddingSizeReals lem₁ using (expS)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)

open import Stats.Pairs.AverageStatements lem₁

-- a finite value of [0, ∞] as a signed number
⟪_,_⟫ : (c : Cut) → Bnd c → Sg
⟪ c , b ⟫ = record { pos = c ; neg = 0# ; pos-fin = b ; neg-fin = Is-0 }

ExpSquare : Sg → Set₁
ExpSquare K = (0S ≤S K) × (∀ t → (-S 1S) ≤S t → t ≤S 1S → ((t *S t) +S K) ≤S (K *S (expS (-S t) +S t)))

-- the data set of two
pairOf : ∀ {D : QBS S} → Pt D → Pt D → Pt (ΠQ 2 (λ _ → D))
pairOf x₁ x₂ = x₁ , x₂ , _

module _ {Θ D : QBS S} where

  -- r (θ , x) + z θ
  shiftT : SgT (_×Q_ S Θ D) → SgT Θ → SgT (_×Q_ S Θ D)
  shiftT r z = r +T (z ∘T fstQ S)

  shift-fin : ∀ r z → FinT r → FinT z → FinT (shiftT r z)
  shift-fin r z fin finz y =
    Is-+ (proj₁ (fin y)) (proj₁ (finz (proj₁ y))) , Is-+ (proj₂ (fin y)) (proj₂ (finz (proj₁ y)))

  module _ (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
           (r : SgT (_×Q_ S Θ D)) (fin : FinT r)
           (g : SgT (DN {Θ} {D} 2)) (fing : FinT g) where

    private
      XD XN : QBS S
      XD = DN {Θ} {D} 2
      XN = _×Q_ S Θ XD

    -- λ (θ , x₁ , x₂), pointwise
    lam₂ : Pt Θ → Pt D → Pt D → Sg
    lam₂ θ x₁ x₂ = (atSg r fin (θ , x₁) +S atSg r fin (θ , x₂)) +S atSg g fing (pairOf x₁ x₂)

    record Loss (C : Cut) : Set₁ where
      field
        π-mass    : ∫ᴹ {Θ} π (constW {Θ} 1#) ≈ 1#
        p-mass    : ∀ θ → ∫ᴹ {D} ν (fixH {Θ} {D} θ p) ≈ 1#
        C-finite  : Bnd C
        dominated : ∀ θ θ′ x → map p ⟨$⟩ (θ , x) ≤ C · (map p ⟨$⟩ (θ′ , x))
        evidence  : ∀ xs → expW (atSg g fing xs) · (map (mp π ν p r fin 2) ⟨$⟩ xs)
                             ≈ map (mq π ν p r fin 2) ⟨$⟩ xs
        small     : ∀ θ x₁ x₂ → ((-S 1S) ≤S lam₂ θ x₁ x₂) × (lam₂ θ x₁ x₂ ≤S 1S)

    -- λ as a test, and with the parts of e^{λ}'s logarithm
    lamT lamC : SgT XN
    lamT = sumr r 2 +T (g ∘T sndQ S)
    lamC = logT (expWT lamT)

    -- xs ↦ E_{p (θ | xs)} λc (θ , xs)
    klC : SgT XD
    klC = intL {Θ} {XD} π (mulH {XN} (weight π ν p r fin 2) (posT lamC)) ,
          intL {Θ} {XD} π (mulH {XN} (weight π ν p r fin 2) (negT lamC))

    Canonical : Set₁
    Canonical = Σ[ finc ∈ FinT lamC ]
      (∀ θ x₁ x₂ → atSg lamC finc (θ , pairOf x₁ x₂) ≃ lam₂ θ x₁ x₂)

    PairDivergence : Pt XD → Cut → Cut → Set₁
    PairDivergence xs nf ng =
      let P = post π ν p r fin p 2 xs nf
          Q = post π ν p r fin (q π ν p r fin) 2 xs ng
          ρ = ratio π ν p r fin 2 xs
          λx = fibT {Θ} {XD} xs lamC
      in (_≈ᴹ_ {Θ} (densPre {Θ} Q ρ) P) ×
         (∀ θ → map ρ ⟨$⟩ θ ≈ map (expWT lamT) ⟨$⟩ (θ , xs)) ×
         (Σ[ i ∈ Int {Θ} P λx ] Σ[ k ∈ KLInt {Θ} Q ρ ]
            ((KL {Θ} Q ρ k ≃∞ ι∞ (Ex {Θ} P λx i)) ×
             (∫ᴹ {Θ} P (posT λx) ≈ map (posT klC) ⟨$⟩ xs) ×
             (∫ᴹ {Θ} P (negT λx) ≈ map (negT klC) ⟨$⟩ xs)))

    PairData : Pt XD → Set₁
    PairData xs =
      (Σ[ nf ∈ Cut ] Σ[ ng ∈ Cut ]
         (Normaliser π ν p r fin p 2 xs nf × Normaliser π ν p r fin (q π ν p r fin) 2 xs ng)) ×
      (∀ nf ng → Normaliser π ν p r fin p 2 xs nf → Normaliser π ν p r fin (q π ν p r fin) 2 xs ng →
         PairDivergence xs nf ng)

    PairKL : Cut → Set₁
    PairKL C = Loss C → Canonical × Σ[ good ∈ Hom S XD WQ ]
      ((∀ xs → map good ⟨$⟩ xs ≤ 1#) ×
       (∫ᴹ {XD} (lawp π ν p r fin 2) good ≈ 1#) ×
       (∀ xs → map good ⟨$⟩ xs ≈ 1# → PairData xs))

    PairLoss : Sg → Set₁
    PairLoss κ = Σ[ i ∈ Int {XD} (lawp π ν p r fin 2) klC ] Ex {XD} (lawp π ν p r fin 2) klC i ≤S κ

    -- the loss is finite
    LossFinite : Cut → Set₁
    LossFinite C = Loss C → Int {XD} (lawp π ν p r fin 2) klC

    --------------------------------------------------------------------
    -- the conclusion

    module _ (rt : SgT (_×Q_ S Θ D)) (finrt : FinT rt) (z : SgT Θ) (finz : FinT z) where

      -- the surrogate is p e^{−R}
      R : SgT (_×Q_ S Θ D)
      R = shiftT rt z

      finR : FinT R
      finR = shift-fin rt z finrt finz

      Centred : Set₁
      Centred =
        (∀ θ x → ((-S 1S) ≤S atSg rt finrt (θ , x)) × (atSg rt finrt (θ , x) ≤S 1S)) ×
        (Σ[ b ∈ (Pt D → Sg) ] (∀ θ x → atSg rt finrt (θ , x) ≃ (atSg r fin (θ , x) +S (-S b x)))) ×
        (∀ x → Σ[ i ∈ Int {Θ} π (fibT {Θ} {D} x rt) ] Ex {Θ} π (fibT {Θ} {D} x rt) i ≃ 0S)

      LogNormaliser : Set₁
      LogNormaliser = ∀ θ → expW (atSg z finz θ) ≈
        ∫ᴹ {D} ν (fixH {Θ} {D} θ (mulH {_×Q_ S Θ D} p (expWT (-T rt))))

      Sizes : Sg → Cut → Sg → Set₁
      Sizes K C κ = ∀ (C-fin : Bnd C) N →
        Normalised π ν p R finR ×
        (Σ[ s ∈ StepThree π ν p R finR N ]
           meanKL π ν p R finR N s ≤S scaleA N (K *S ((1S +S (⟪ C , C-fin ⟫ *S ⟪ C , C-fin ⟫)) *S κ)))

      LinearForm : Set₁
      LinearForm = ∀ {k} (a : Pt Θ → Sg) (b : Pt D → Sg) (w : Pt Θ → Vec k) (T : Pt D → Vec k) →
        (∀ θ x → map (q π ν p r fin) ⟨$⟩ (θ , x) ≈ expW ((a θ +S b x) +S (w θ ∙ T x))) →
        Σ[ b′ ∈ (Pt D → Sg) ]
          ((∀ θ x → map (q π ν p R finR) ⟨$⟩ (θ , x)
                      ≈ expW (((a θ +S (-S atSg z finz θ)) +S b′ x) +S (w θ ∙ T x))) ×
           (∀ N (xs ys : Pt (DN {Θ} {D} N)) →
              poolN π ν p R finR T N xs ≈V poolN π ν p R finR T N ys →
              ∀ n n′ → Normaliser π ν p R finR (q π ν p R finR) N xs n →
                       Normaliser π ν p R finR (q π ν p R finR) N ys n′ →
                       _≈ᴹ_ {Θ} (post π ν p R finR (q π ν p R finR) N xs n)
                                 (post π ν p R finR (q π ν p R finR) N ys n′)))

    AllSizes : Sg → Cut → Set₁
    AllSizes K C = Loss C → ∀ κ → PairLoss κ →
      Σ[ rt ∈ SgT (_×Q_ S Θ D) ] Σ[ finrt ∈ FinT rt ] Σ[ z ∈ SgT Θ ] Σ[ finz ∈ FinT z ]
        (Centred rt finrt z finz × LogNormaliser rt finrt z finz × Sizes rt finrt z finz K C κ ×
         LinearForm rt finrt z finz)
