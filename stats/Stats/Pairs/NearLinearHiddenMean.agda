{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Marginalise of Stats.Pairs.NearLinearHiddenStatements: the loss of the
-- marginal posterior of θ is at most that of the posterior of (θ , ψ),
-- given the data-processing inequality (Processing).
--
-- Route.  At each data set the marginal posteriors have the density
-- v = m̃P / m̃Q · m_q / m_p (Stats.Pairs.NearLinearHiddenMeanData), with
-- m̃ the likelihood integrated over ψ.  k holds ∫ (m̃P / m_p) log± v dπ,
-- measurable in the data, which where good = 1 are the two parts of the
-- divergence.  There Processing bounds it by klT, and the negative part
-- is at most 1; integrate (Stats.Pairs.NearLinearHiddenMeanAE).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearLinearHiddenMean (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_; module Func)
import Relation.Binary.PropositionalEquality as ≡
open ≡ using (_≡_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (recC; recC-cong)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  *-assoc; *-identityˡ; *-identityʳ; ≤-trans; ≤-reflexive; ≤-antisym; +-mono; ≤-refl; ≤-+ʳ;
  commutativeSemiring)
open Bounded A using (Bnd; Sg; finite)
open SubSemiring finite using (Is-0; Is-1; Is-+)
open ExpFamAlg (Bounded.signedRing A) using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-map; _≈ᴹ_; mapM; module C)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteStrong (lemOf lem₁) using (fixH; ∫ᴹ-σ)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (intL; intL-pt; cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; FinTs; at⁺; at⁻)
open ExpWeight lem₁ using (expWT)
open Entropy lem₁ using (densPre; logT; logPH; logNH; ∫-dens)
open KLDiv lem₁ using (KLInt; KL; KLInt-fin)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈)
open SignedInf lem₁ using (ι∞; _≃∞_; _≤∞_; mk≃∞; mk≤∞; _−∞_[_])
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-trans)
open SignedLimitsAlg lem₁ using (cancel-le)
open CondIID lem₁ using (inner)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageAE lem₁ using (module Marginal)
open import Stats.Pairs.NearLinearStatements lem₁ using (p; PooledModel; LossAtMost)
open import Stats.Pairs.NearLinearHiddenStatements lem₁
open import Stats.Pairs.NearLinearHiddenMeanData lem₁ using (marg; marg-at; mpost; ∫-full; ∫-mpost; module Density)
open import Stats.Pairs.NearLinearHiddenMeanAE lem₁ using (ae-≤)
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

private
  bnd1 : ∀ {m} → m ≈ 1# → Bnd m
  bnd1 e = let n , h = Is-1 in n , ≤-trans (≤-reflexive e) h

  -- the cancellations: c₁ and c₂ come from the two comparisons of divergences
  combine : ∀ M⁺ M⁻ K⁺ K⁻ T⁺ T⁻ c₁ c₂ → Bnd K⁻ → Bnd c₁ → Bnd c₂ →
    K⁺ + T⁻ + c₁ ≈ T⁺ + K⁻ + c₁ → M⁺ + K⁻ + c₂ ≤ K⁺ + M⁻ + c₂ → M⁺ + T⁻ ≤ T⁺ + M⁻
  combine M⁺ M⁻ K⁺ K⁻ T⁺ T⁻ c₁ c₂ bK b₁ b₂ e le = cancel-le {K⁻} bK
    (≤-trans (≤-reflexive (solve 3 (λ k m t → k :+ (m :+ t) := (m :+ k) :+ t) refl K⁻ M⁺ T⁻))
      (≤-trans (+-mono le′ ≤-refl)
        (≤-reflexive (trans (solve 3 (λ k m t → (k :+ m) :+ t := (k :+ t) :+ m) refl K⁺ M⁻ T⁻)
          (trans (+-cong e′ refl) (solve 3 (λ t k m → (t :+ k) :+ m := k :+ (t :+ m)) refl T⁺ K⁻ M⁻))))))
    where
    le′ : M⁺ + K⁻ ≤ K⁺ + M⁻
    le′ = cancel-le {c₂} b₂ (≤-trans (≤-reflexive (+-comm _ _)) (≤-trans le (≤-reflexive (+-comm _ _))))

    e′ : K⁺ + T⁻ ≈ T⁺ + K⁻
    e′ = ≤-antisym
      (cancel-le {c₁} b₁ (≤-reflexive (trans (+-comm _ _) (trans e (+-comm _ _)))))
      (cancel-le {c₁} b₁ (≤-reflexive (trans (+-comm _ _) (trans (sym e) (+-comm _ _)))))

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    Φ′ : QBS S
    Φ′ = _×Q_ S Θ Ψ

    μ : C.Pre (XW Φ′)
    μ = prior π ρ ν s fin

    lik : Hom S (_×Q_ S Φ′ D) WQ
    lik = p {Φ′} {D} μ ν s fin

  module At (proc : Processing) (r : SgT (_×Q_ S Φ′ D)) (fr : FinT r)
            (norm : Normalised {Φ′} {D} μ ν lik r fr) (N : ℕ) where

    open Marginal {Φ′} {D} μ ν lik r fr norm N

    private
      Y : QBS S
      Y = _×Q_ S Θ XD

      assoc : Hom S (_×Q_ S Y Ψ) XN
      assoc = pairQ S (pairQ S (_∘H_ S (fstQ S) (fstQ S)) (sndQ S)) (_∘H_ S (sndQ S) (fstQ S))

    -- the likelihood integrated over ψ, measurable in (θ , xs)
    mY : Hom S XN WQ → Hom S Y WQ
    mY f = inner {Y} {Ψ} (_∘H_ S ρ (fstQ S)) (_∘H_ S f assoc)

    ratioD : Hom S XD WQ
    ratioD = mulH {XD} Mq (_∘H_ S recH Mp)

    ṽ wt : Hom S Y WQ
    ṽ = mulH {Y} (mY pN) (mulH {Y} (_∘H_ S recH (mY qN)) (_∘H_ S ratioD (sndQ S)))
    wt = mulH {Y} (mY pN) (_∘H_ S (_∘H_ S recH Mp) (sndQ S))

    kpart : Hom S WQ WQ → Hom S XD WQ
    kpart g = intL {Θ} {XD} π (mulH {Y} wt (_∘H_ S g ṽ))

    k : SgT XD
    k = kpart logPH , kpart logNH

    abstract
      mY-at : ∀ f θ xs → map (mY f) ⟨$⟩ (θ , xs) ≈ map (marg π ρ (fixH₂ {Φ′} {XD} xs f)) ⟨$⟩ θ
      mY-at f θ xs = trans (∫ᴹ-σ {Y} {Ψ} (θ , xs) (map ρ ⟨$⟩ θ) (_∘H_ S f assoc))
        (trans (∫ᴹ-cong {Ψ} (map ρ ⟨$⟩ θ) {fixH {Y} {Ψ} (θ , xs) (_∘H_ S f assoc)}
                  {fixH {Θ} {Ψ} θ (fixH₂ {Φ′} {XD} xs f)} (λ _ → refl))
          (sym (marg-at π ρ (fixH₂ {Φ′} {XD} xs f) θ)))

    -- at a data set where both posteriors exist
    module Good (xs : Pt XD) (nf ng : Cut)
                (hp : Normaliser {Φ′} {D} μ ν lik r fr lik N xs nf)
                (hq : Normaliser {Φ′} {D} μ ν lik r fr qq N xs ng)
                (dv : Divergence {Φ′} {D} μ ν lik r fr N xs nf ng) where

      private
        F G E : Hom S Φ′ WQ
        F = fixH₂ {Φ′} {XD} xs pN
        G = fixH₂ {Φ′} {XD} xs qN
        E = fixH₂ {Φ′} {XD} xs (expWT (sumr r N))

        a-inv : m xs * nf ≈ 1#
        a-inv = trans (*-cong (Mp-pt xs) refl) hp

        b-inv : n xs * ng ≈ 1#
        b-inv = trans (*-cong (Mq-pt xs) refl) hq

      module Dn = Density π ρ F G E (λ φ → tilt (φ , xs)) (m xs) (n xs) nf ng (Mp-pt xs) (Mq-pt xs) a-inv b-inv
      open Dn using (mF; mG; v; P̄; Q̄; nf≈; dens; Q̄-mass; neg≤1)

      abstract
        k-at : ∀ (g : Hom S WQ WQ) → map (kpart g) ⟨$⟩ xs ≈ ∫ᴹ {Θ} P̄ (_∘H_ S g v)
        k-at g = trans (intL-pt {Θ} {XD} π (mulH {Y} wt (_∘H_ S g ṽ)) xs)
          (trans (∫ᴹ-cong {Θ} π {fixH₂ {Θ} {XD} xs (mulH {Y} wt (_∘H_ S g ṽ))}
                    {mulH {Θ} (constW {Θ} (recC (m xs))) (mulH {Θ} mF (_∘H_ S g v))} pointwise)
            (trans (cmul π (recC (m xs)) (mulH {Θ} mF (_∘H_ S g v)))
              (trans (*-cong nf≈ refl) (sym (∫-mpost π ρ F nf (_∘H_ S g v))))))
          where
          pointwise : ∀ θ → map (fixH₂ {Θ} {XD} xs (mulH {Y} wt (_∘H_ S g ṽ))) ⟨$⟩ θ
                            ≈ map (mulH {Θ} (constW {Θ} (recC (m xs))) (mulH {Θ} mF (_∘H_ S g v))) ⟨$⟩ θ
          pointwise θ = trans (*-cong (*-cong (mY-at pN θ xs) refl) (Func.cong (map g) same))
            (solve 3 (λ x c y → (x :* c) :* y := c :* (x :* y)) refl
              (map mF ⟨$⟩ θ) (recC (m xs)) (map g ⟨$⟩ (map v ⟨$⟩ θ)))
            where
            same : map ṽ ⟨$⟩ (θ , xs) ≈ map v ⟨$⟩ θ
            same = *-cong (mY-at pN θ xs) (*-cong (recC-cong (mY-at qN θ xs)) refl)

        private
          postP postQ : C.Pre (XW Φ′)
          postP = post {Φ′} {D} μ ν lik r fr lik N xs nf
          postQ = post {Φ′} {D} μ ν lik r fr qq N xs ng

          rat : Hom S Φ′ WQ
          rat = ratio {Φ′} {D} μ ν lik r fr N xs

          lamx : SgT Φ′
          lamx = lamAt {Φ′} {D} μ ν lik r fr N xs

          full-dens : _≈ᴹ_ {Φ′} (densPre {Φ′} postQ rat) postP
          full-dens = proj₁ dv

          ii : Int {Φ′} postP lamx
          ii = proj₁ (proj₂ dv)

          kk : KLInt {Φ′} postQ rat
          kk = proj₁ (proj₂ (proj₂ dv))

          value : KL {Φ′} postQ rat kk ≃∞ ι∞ (Ex {Φ′} postP lamx ii)
          value = proj₁ (proj₂ (proj₂ (proj₂ dv)))

          T⁺eq : ∫ᴹ {Φ′} postP (posT lamx) ≈ map (posT (klT {Φ′} {D} μ ν lik r fr N)) ⟨$⟩ xs
          T⁺eq = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ dv))))

          T⁻eq : ∫ᴹ {Φ′} postP (negT lamx) ≈ map (negT (klT {Φ′} {D} μ ν lik r fr N)) ⟨$⟩ xs
          T⁻eq = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ dv))))

          massQ : ∫ᴹ {Φ′} postQ (constW {Φ′} 1#) ≈ 1#
          massQ = trans (∫-full π ρ G ng (constW {Φ′} 1#))
            (trans (*-cong refl (trans (∫ᴹ-cong {Φ′} μ {mulH {Φ′} G (constW {Φ′} 1#)} {G} (λ _ → *-identityʳ _))
              (sym (Mq-pt xs)))) (trans (*-comm _ _) b-inv))

          massP : ∫ᴹ {Φ′} postP (constW {Φ′} 1#) ≈ 1#
          massP = trans (∫-full π ρ F nf (constW {Φ′} 1#))
            (trans (*-cong refl (trans (∫ᴹ-cong {Φ′} μ {mulH {Φ′} F (constW {Φ′} 1#)} {F} (λ _ → *-identityʳ _))
              (sym (Mp-pt xs)))) (trans (*-comm _ _) a-inv))

          massw : ∫ᴹ {Φ′} postQ rat ≈ 1#
          massw = trans (∫ᴹ-cong {Φ′} postQ {rat} {mulH {Φ′} rat (constW {Φ′} 1#)} (λ _ → sym (*-identityʳ _)))
            (trans (sym (∫-dens {Φ′} postQ rat (constW {Φ′} 1#))) (trans (full-dens (constW {Φ′} 1#)) massP))

          image : _≈ᴹ_ {Θ} (densPre {Θ} (mapM {Φ′} {Θ} (fstQ S) postQ) v)
                            (mapM {Φ′} {Θ} (fstQ S) (densPre {Φ′} postQ rat))
          image g = trans (dens g) (trans (∫ᴹ-map {Φ′} {Θ} (fstQ S) postP g)
            (trans (sym (full-dens (_∘H_ S g (fstQ S)))) (sym (∫ᴹ-map {Φ′} {Θ} (fstQ S) (densPre {Φ′} postQ rat) g))))

          j : KLInt {Θ} Q̄ v
          j = KLInt-fin {Θ} Q̄ v (bnd1 Q̄-mass)

          less : KL {Θ} Q̄ v j ≤∞ KL {Φ′} postQ rat kk
          less = proc {Φ′} {Θ} (fstQ S) postQ rat v massQ massw image kk j

          M⁺eq : ∫ᴹ {Θ} (densPre {Θ} Q̄ v) (_∘H_ S logPH v) ≈ map (kpart logPH) ⟨$⟩ xs
          M⁺eq = trans (dens (_∘H_ S logPH v)) (sym (k-at logPH))

          M⁻eq : ∫ᴹ {Θ} (densPre {Θ} Q̄ v) (_∘H_ S logNH v) ≈ map (kpart logNH) ⟨$⟩ xs
          M⁻eq = trans (dens (_∘H_ S logNH v)) (sym (k-at logNH))

        neg-one : map (kpart logNH) ⟨$⟩ xs ≤ 1#
        neg-one = ≤-trans (≤-reflexive (sym M⁻eq)) neg≤1

        cross : (map (kpart logPH) ⟨$⟩ xs) + (map (negT (klT {Φ′} {D} μ ν lik r fr N)) ⟨$⟩ xs)
                ≤ (map (posT (klT {Φ′} {D} μ ν lik r fr N)) ⟨$⟩ xs) + (map (kpart logNH) ⟨$⟩ xs)
        cross = from value less
          where
          from : KL {Φ′} postQ rat kk ≃∞ ι∞ (Ex {Φ′} postP lamx ii) → KL {Θ} Q̄ v j ≤∞ KL {Φ′} postQ rat kk →
                 (map (kpart logPH) ⟨$⟩ xs) + (map (negT (klT {Φ′} {D} μ ν lik r fr N)) ⟨$⟩ xs)
                 ≤ (map (posT (klT {Φ′} {D} μ ν lik r fr N)) ⟨$⟩ xs) + (map (kpart logNH) ⟨$⟩ xs)
          from (mk≃∞ c₁ b₁ e) (mk≤∞ c₂ b₂ le) =
            ≤-trans (≤-reflexive (+-cong (sym M⁺eq) (sym T⁻eq)))
              (≤-trans (combine _ _ _ _ _ _ c₁ c₂ kk b₁ b₂ e le) (≤-reflexive (+-cong T⁺eq M⁻eq)))

        -- DivergenceAt with the two marginal posteriors as variables
        At′ : C.Pre (XW Θ) → C.Pre (XW Θ) → Set₁
        At′ Q′ P′ = Σ[ u ∈ Hom S Θ WQ ] (_≈ᴹ_ {Θ} (densPre {Θ} Q′ u) P′ ×
          Σ[ i ∈ KLInt {Θ} Q′ u ] Σ[ b ∈ Bnd (at⁻ {XD} k xs) ] (KL {Θ} Q′ u i ≃∞ (at⁺ {XD} k xs −∞ at⁻ {XD} k xs [ b ])))

        at-bars : At′ Q̄ P̄
        at-bars = v , dens , j , b , mk≃∞ 0# Is-0 (+-cong (+-cong M⁺eq (sym M⁻eq)) refl)
          where
          b : Bnd (at⁻ {XD} k xs)
          b = bnd≤ {Θ} neg-one (bnd1 refl)

        Q≡ : marginal π ρ ν s fin qq r fr N xs ng ≡ Q̄
        Q≡ = ≡.refl

        P≡ : marginal π ρ ν s fin lik r fr N xs nf ≡ P̄
        P≡ = ≡.refl

        divergence : DivergenceAt π ρ ν s fin r fr N k xs nf ng
        divergence = ≡.subst₂ At′ (≡.sym Q≡) (≡.sym P≡) at-bars

    abstract
      mean : ∀ κ (t : StepThree {Φ′} {D} μ ν lik r fr N) → meanKL {Φ′} {D} μ ν lik r fr N t ≤S scaleA N κ →
             MeanAtMost π ρ ν s fin r fr N κ
      mean κ t bound = k , int , good , good≤1 , full , right ,
          ≤S-trans {Ex {XD} L k int} {meanKL {Φ′} {D} μ ν lik r fr N t} {scaleA N κ}
            (≤S-intro {Ex {XD} L k int} {meanKL {Φ′} {D} μ ν lik r fr N t} crossed) bound
        where
        almost : AlmostAll {Φ′} {D} μ ν lik r fr N
        almost = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ t)))))

        good : Hom S XD WQ
        good = proj₁ almost

        good≤1 : ∀ xs → map good ⟨$⟩ xs ≤ 1#
        good≤1 = proj₁ (proj₂ almost)

        full : ∫ᴹ {XD} L good ≈ 1#
        full = proj₁ (proj₂ (proj₂ almost))

        perdata : ∀ xs → map good ⟨$⟩ xs ≈ 1# → PerData {Φ′} {D} μ ν lik r fr N xs
        perdata = proj₂ (proj₂ (proj₂ almost))

        right : ∀ xs → map good ⟨$⟩ xs ≈ 1# → RightAt π ρ ν s fin r fr N k xs
        right xs h = proj₁ (perdata xs h) ,
          λ nf ng hp hq → Good.divergence xs nf ng hp hq (proj₂ (perdata xs h) nf ng hp hq)

        K⁺ K⁻ T⁺ T⁻ unit1 : Hom S XD WQ
        K⁺ = kpart logPH
        K⁻ = kpart logNH
        T⁺ = posT (klT {Φ′} {D} μ ν lik r fr N)
        T⁻ = negT (klT {Φ′} {D} μ ν lik r fr N)
        unit1 = constW {XD} 1#

        at-good : ∀ xs → map good ⟨$⟩ xs ≈ 1# →
          ((map K⁻ ⟨$⟩ xs) ≤ 1#) ×
          ((map K⁺ ⟨$⟩ xs) + (map T⁻ ⟨$⟩ xs) ≤ (map T⁺ ⟨$⟩ xs) + (map K⁻ ⟨$⟩ xs))
        at-good xs h =
          let nf , ng , hp , hq = proj₁ (perdata xs h)
              dv = proj₂ (perdata xs h) nf ng hp hq
          in Good.neg-one xs nf ng hp hq dv , Good.cross xs nf ng hp hq dv

        ae-L : ∀ (f g : Hom S XD WQ) → (∀ xs → map good ⟨$⟩ xs ≈ 1# → map f ⟨$⟩ xs ≤ map g ⟨$⟩ xs) →
               ∫ᴹ {XD} L f ≤ ∫ᴹ {XD} L g
        ae-L f g = ae-≤ {XD} L good f g L-mass good≤1 full

        neg-int : ∫ᴹ {XD} L K⁻ ≤ 1#
        neg-int = ≤-trans (ae-L K⁻ unit1 (λ xs h → proj₁ (at-good xs h))) (≤-reflexive L-mass)

        pos-int : ∫ᴹ {XD} L K⁺ ≤ ∫ᴹ {XD} L T⁺ + 1#
        pos-int = ≤-trans (ae-L K⁺ (addX {XD} T⁺ unit1) (λ xs h → ≤-trans ≤-+ʳ
                    (≤-trans (proj₂ (at-good xs h)) (+-mono ≤-refl (proj₁ (at-good xs h))))))
          (≤-reflexive (trans (∫ᴹ-addX {XD} L T⁺ unit1) (+-cong refl L-mass)))

        int : Int {XD} L k
        int = bnd≤ {XD} pos-int (Is-+ (proj₁ (proj₁ t)) (bnd1 refl)) , bnd≤ {XD} neg-int (bnd1 refl)

        crossed : ∫ᴹ {XD} L K⁺ + ∫ᴹ {XD} L T⁻ ≤ ∫ᴹ {XD} L T⁺ + ∫ᴹ {XD} L K⁻
        crossed = ≤-trans (≤-reflexive (sym (∫ᴹ-addX {XD} L K⁺ T⁻)))
          (≤-trans (ae-L (addX {XD} K⁺ T⁻) (addX {XD} T⁺ K⁻) (λ xs h → proj₂ (at-good xs h)))
            (≤-reflexive (∫ᴹ-addX {XD} L T⁺ K⁻)))

  marginalise : Processing → ∀ {k} (φ : Fin k → SgT D) (fφ : FinTs φ) → Marginalise π ρ ν s fin {k} φ fφ
  marginalise proc φ fφ κ (r , fr , model , loss) = r , fr , model ,
    λ N → At.mean proc r fr (PooledModel.normalised model) N κ (proj₁ (loss N)) (proj₂ (loss N))
