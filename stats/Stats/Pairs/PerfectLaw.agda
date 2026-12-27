{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A perfect optimum at the law of the data.  Each proof has the type of
-- the same name in Stats.Pairs.PerfectStatements:
--
--   kl-measurable  KL (true posterior ‖ head's posterior) is a measurable
--                  function of the data set
--   law-support    the marginal law of the data has full support if the
--                  base measure has
--   law-pairs      so a head whose mean divergence under the marginal law
--                  is 0 gives sufficiency at every size
--
-- Route for kl-measurable.  With m_t x = ∫ e^{ℓ} dμ and
-- m_h x = ∫ e^{H} dμ, the density of the true posterior against the
-- head's is ρ (θ , x) = e^{ℓ − H} m_h x / m_t x, jointly measurable.  So
-- the two parts ∫ e^{ℓ} log^± ρ dμ / m_t x of the divergence are
-- measurable in x.  The negative part is at most 1 (x log⁻ x ≤ 1), and
-- the divergence is their difference, ≥ 0 by Gibbs.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.PerfectLaw (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Limits using (_×Q_; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ; module Near)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (module LogRecip; recC; recC-cong)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.XLog using (module XLog)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)

import Data.Rational.Unnormalised.Base as ℚ
import Data.Rational.Unnormalised.Properties as ℚP

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Bnd; finite; signedRing)
open SgLinAlg signedRing using (Vec)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; sym; trans; +-cong; *-cong; *-comm; *-assoc; *-identityˡ; *-identityʳ; zeroʳ; +-comm; +-identityˡ; +-identityʳ; *-mono; ≤-trans; ≤-reflexive; commutativeSemiring)
  renaming (_+_ to _⊕_; _*_ to _·_; refl to ≈refl)
open SubSemiring finite using (Is-0; Is-1)
open Near (lemOf lem₁) using (cancel-bnd-⊑)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ; ∫ᴹ-cong)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteNorm (lemOf lem₁) using (massP; inv-pos; inv-fin; inv-unique)
open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale)
open Product (lemOf lem₁) using (intL; intL-pt; cmul)
open FatouAux lem₁ using (monusH)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open Monus lem₁ using (monus-add)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open LogRecip (lemOf lem₁) using (Meas-recC)
open SignedTest lem₁ using (SgT; FinT; FinTs; -T_)
open SignedLog lem₁ using (PosQ; PosQ-mul)
open XLog lem₁ using (nonpos)
open SignedInf lem₁ using (mk≃∞; mk≤∞; _≃∞_; _≤∞_; fromPos)
open ExpWeight lem₁ using (expWT; atSg; expW-+; expW-0; expW-cong)
open Entropy lem₁ using (densPre; logPH; logNH; ∫-dens)
open KLDiv lem₁ using (KLInt; KL; KLInt-fin; KL-nonneg; xlogN-le)
open HeadsStatements lem₁ using (Normalisable)
open Cut using (mem; down)
open Hom using (map)
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

open import Stats.Pairs.AverageLemmas lem₁ using (Unit; unit-of)
open import Stats.Pairs.PerfectGibbs lem₁ using (below-infinity-if)
open import Stats.Pairs.PerfectStatements lem₁

private
  -- a number with an inverse is positive and finite
  unit-inv : ∀ m n → m · n ≈ 1# → PosQ m × Unit m
  unit-inv m n e = pos-m , unit-of pos-m bnd-m
    where
    pos-m : PosQ m
    pos-m = let a , _ , 0<a , _ , ma , _ = inv-pos m n e in a , 0<a , ma

    below : ∀ {ρ} r → mem m r → (r ℚ.< ρ) ⊎ (r ℚ.< ρ → ⊥) → (mem m ρ → ⊥) → r ℚ.< ρ
    below r mr (inj₁ lt) no = lt
    below r mr (inj₂ nlt) no = ⊥-elim (no (down m (ℚP.≮⇒≥ nlt) mr))

    bnd-m : BndQ m
    bnd-m = let ρ , no = inv-fin m n e in ρ , λ r mr → below r mr (lemOf lem₁ (r ℚ.< ρ)) no

  recH : Hom S WQ WQ
  recH = record { map = record { to = recC ; cong = recC-cong } ; map-random = λ mα → Meas-recC mα }

private
  mass≈ : ∀ {Θ : QBS S} (μ : C.Pre (XW Θ)) (u : Hom S Θ WQ) → massP {Θ} (reweightPre {Θ} u μ) ≈ ∫ᴹ {Θ} μ u
  mass≈ {Θ} μ u = trans (∫ᴹ-reweight {Θ} u μ (constW {Θ} 1#))
    (∫ᴹ-cong {Θ} μ {mulH {Θ} u (constW {Θ} 1#)} {u} (λ _ → *-identityʳ _))

------------------------------------------------------------------------
-- The divergence of two weights given jointly

module _ {Θ 𝒳 : QBS S} (μ : C.Pre (XW Θ)) (G G⁻ T : Hom S (_×Q_ S Θ 𝒳) WQ)
         (v w : Setoid.Carrier (QBS.Carrier 𝒳) → Hom S Θ WQ)
         (v-G : ∀ x θ → (map (v x) ⟨$⟩ θ) ≈ (map G ⟨$⟩ (θ , x)))
         (w-T : ∀ x θ → (map (w x) ⟨$⟩ θ) ≈ (map T ⟨$⟩ (θ , x)))
         (G-inv : ∀ θ x → (map G⁻ ⟨$⟩ (θ , x)) · (map G ⟨$⟩ (θ , x)) ≈ 1#)
         (posts : ∀ x → Normalisable {Θ} (reweightPre {Θ} (v x) μ) × Normalisable {Θ} (reweightPre {Θ} (w x) μ))
         where

  private
    mh mt recmt : Hom S 𝒳 WQ
    mh = intL {Θ} {𝒳} μ G
    mt = intL {Θ} {𝒳} μ T
    recmt = _∘H_ S recH mt

    ρJ : Hom S (_×Q_ S Θ 𝒳) WQ
    ρJ = mulH {_×Q_ S Θ 𝒳} T (mulH {_×Q_ S Θ 𝒳} G⁻
           (mulH {_×Q_ S Θ 𝒳} (_∘H_ S mh (sndQ S)) (_∘H_ S recmt (sndQ S))))

    klP klN : Hom S 𝒳 WQ
    klP = mulH {𝒳} recmt (intL {Θ} {𝒳} μ (mulH {_×Q_ S Θ 𝒳} T (_∘H_ S logPH ρJ)))
    klN = mulH {𝒳} recmt (intL {Θ} {𝒳} μ (mulH {_×Q_ S Θ 𝒳} T (_∘H_ S logNH ρJ)))

    module At (x : Setoid.Carrier (QBS.Carrier 𝒳)) where

      n n′ : Cut
      n = proj₁ (proj₁ (posts x))
      n′ = proj₁ (proj₂ (posts x))

      hv : massP {Θ} (reweightPre {Θ} (v x) μ) · n ≈ 1#
      hv = proj₂ (proj₁ (posts x))

      hw : massP {Θ} (reweightPre {Θ} (w x) μ) · n′ ≈ 1#
      hw = proj₂ (proj₂ (posts x))

      mh≈ : massP {Θ} (reweightPre {Θ} (v x) μ) ≈ (map mh ⟨$⟩ x)
      mh≈ = trans (mass≈ μ (v x)) (trans (∫ᴹ-cong {Θ} μ {v x} {fixH₂ {Θ} {𝒳} x G} (v-G x))
              (sym (intL-pt {Θ} {𝒳} μ G x)))

      mt≈ : massP {Θ} (reweightPre {Θ} (w x) μ) ≈ (map mt ⟨$⟩ x)
      mt≈ = trans (mass≈ μ (w x)) (trans (∫ᴹ-cong {Θ} μ {w x} {fixH₂ {Θ} {𝒳} x T} (w-T x))
              (sym (intL-pt {Θ} {𝒳} μ T x)))

      mt-n′ : (map mt ⟨$⟩ x) · n′ ≈ 1#
      mt-n′ = trans (*-cong (sym mt≈) ≈refl) hw

      -- 1 / m_t x
      rec≈ : recC (map mt ⟨$⟩ x) ≈ n′
      rec≈ = inv-unique {map mt ⟨$⟩ x} (proj₂ (unit-inv _ n′ mt-n′)) mt-n′

      mh-n : (map mh ⟨$⟩ x) · n ≈ 1#
      mh-n = trans (*-cong (sym mh≈) ≈refl) hv

      Q P : C.Pre (XW Θ)
      Q = scalePre {Θ} n (reweightPre {Θ} (v x) μ)
      P = scalePre {Θ} n′ (reweightPre {Θ} (w x) μ)

      ρ : Hom S Θ WQ
      ρ = fixH₂ {Θ} {𝒳} x ρJ

      ∫Q : ∀ f → ∫ᴹ {Θ} Q f ≈ (n · ∫ᴹ {Θ} μ (mulH {Θ} (v x) f))
      ∫Q f = trans (∫ᴹ-scale {Θ} n (reweightPre {Θ} (v x) μ) f) (*-cong ≈refl (∫ᴹ-reweight {Θ} (v x) μ f))

      ∫P : ∀ f → ∫ᴹ {Θ} P f ≈ (n′ · ∫ᴹ {Θ} μ (mulH {Θ} (w x) f))
      ∫P f = trans (∫ᴹ-scale {Θ} n′ (reweightPre {Θ} (w x) μ) f) (*-cong ≈refl (∫ᴹ-reweight {Θ} (w x) μ f))

      -- e^H ρ = e^ℓ m_h / m_t
      tilt : ∀ θ → ((map (v x) ⟨$⟩ θ) · (map ρ ⟨$⟩ θ)) ≈
             (((map mh ⟨$⟩ x) · recC (map mt ⟨$⟩ x)) · (map (w x) ⟨$⟩ θ))
      tilt θ = trans (*-cong (v-G x θ) ≈refl) (trans
        (solve 4 (λ g t g⁻ c → g :* (t :* (g⁻ :* c)) := (g⁻ :* g) :* (c :* t)) ≈refl
           (map G ⟨$⟩ (θ , x)) (map T ⟨$⟩ (θ , x)) (map G⁻ ⟨$⟩ (θ , x)) ((map mh ⟨$⟩ x) · recC (map mt ⟨$⟩ x)))
        (trans (*-cong (G-inv θ x) (*-cong ≈refl (sym (w-T x θ)))) (*-identityˡ _)))

      dens′ : ∀ f → ∫ᴹ {Θ} (densPre {Θ} Q ρ) f ≈ (recC (map mt ⟨$⟩ x) · ∫ᴹ {Θ} μ (mulH {Θ} (w x) f))
      dens′ f = trans (∫-dens {Θ} Q ρ f) (trans (∫Q (mulH {Θ} ρ f))
        (trans (*-cong ≈refl (trans
            (∫ᴹ-cong {Θ} μ {mulH {Θ} (v x) (mulH {Θ} ρ f)}
               {mulH {Θ} (constW {Θ} ((map mh ⟨$⟩ x) · recC (map mt ⟨$⟩ x))) (mulH {Θ} (w x) f)}
               (λ θ → trans (sym (*-assoc _ _ _)) (trans (*-cong (tilt θ) ≈refl) (*-assoc _ _ _))))
            (cmul μ ((map mh ⟨$⟩ x) · recC (map mt ⟨$⟩ x)) (mulH {Θ} (w x) f))))
          (trans (solve 4 (λ n m r i → n :* ((m :* r) :* i) := (m :* n) :* (r :* i)) ≈refl
                    n (map mh ⟨$⟩ x) (recC (map mt ⟨$⟩ x)) (∫ᴹ {Θ} μ (mulH {Θ} (w x) f)))
            (trans (*-cong mh-n ≈refl) (*-identityˡ _)))))

      dens : ∀ f → ∫ᴹ {Θ} (densPre {Θ} Q ρ) f ≈ ∫ᴹ {Θ} P f
      dens f = trans (dens′ f) (trans (*-cong rec≈ ≈refl) (sym (∫P f)))

      Q-mass : ∫ᴹ {Θ} Q (constW {Θ} 1#) ≈ 1#
      Q-mass = trans (∫ᴹ-scale {Θ} n (reweightPre {Θ} (v x) μ) (constW {Θ} 1#)) (trans (*-comm _ _) hv)

      ρ-mass : ∫ᴹ {Θ} Q ρ ≈ 1#
      ρ-mass = trans (∫ᴹ-cong {Θ} Q {ρ} {mulH {Θ} ρ (constW {Θ} 1#)} (λ _ → sym (*-identityʳ _)))
        (trans (sym (∫-dens {Θ} Q ρ (constW {Θ} 1#))) (trans (dens (constW {Θ} 1#))
          (trans (∫ᴹ-scale {Θ} n′ (reweightPre {Θ} (w x) μ) (constW {Θ} 1#)) (trans (*-comm _ _) hw))))

      i : KLInt {Θ} Q ρ
      i = KLInt-fin {Θ} Q ρ (let b , le = Is-1 in b , ≤-trans (≤-reflexive Q-mass) le)

      -- the two parts of the divergence are klP and klN
      part : ∀ (h : Hom S WQ WQ) →
        ∫ᴹ {Θ} (densPre {Θ} Q ρ) (_∘H_ S h ρ) ≈
        (map (mulH {𝒳} recmt (intL {Θ} {𝒳} μ (mulH {_×Q_ S Θ 𝒳} T (_∘H_ S h ρJ)))) ⟨$⟩ x)
      part h = trans (dens′ (_∘H_ S h ρ)) (*-cong ≈refl (trans
        (∫ᴹ-cong {Θ} μ {mulH {Θ} (w x) (_∘H_ S h ρ)} {fixH₂ {Θ} {𝒳} x (mulH {_×Q_ S Θ 𝒳} T (_∘H_ S h ρJ))}
           (λ θ → *-cong (w-T x θ) ≈refl))
        (sym (intL-pt {Θ} {𝒳} μ (mulH {_×Q_ S Θ 𝒳} T (_∘H_ S h ρJ)) x))))

      klN≤1 : (map klN ⟨$⟩ x) ≤ 1#
      klN≤1 = ≤-trans (≤-reflexive (trans (sym (part logNH)) (∫-dens {Θ} Q ρ (_∘H_ S logNH ρ))))
        (≤-trans (∫ᴹ-monoX {Θ} Q {mulH {Θ} ρ (_∘H_ S logNH ρ)} {constW {Θ} 1#} (λ θ → xlogN-le (map ρ ⟨$⟩ θ)))
          (≤-reflexive Q-mass))

      klN≤klP : (map klN ⟨$⟩ x) ≤ (map klP ⟨$⟩ x)
      klN≤klP = go (KL-nonneg {Θ} Q ρ i Q-mass ρ-mass)
        where
        go : fromPos 0# ≤∞ KL {Θ} Q ρ i → (map klN ⟨$⟩ x) ≤ (map klP ⟨$⟩ x)
        go (mk≤∞ k kf le) = ≤-trans (≤-reflexive (sym (part logNH)))
          (≤-trans (cancel-bnd-⊑ {k} (bnd-rat k kf)
              (≤-trans (≤-reflexive (trans (+-comm _ _) (sym (+-cong (+-identityˡ _) ≈refl))))
                (≤-trans le (≤-reflexive (trans (+-cong (+-identityʳ _) ≈refl) (+-comm _ _))))))
            (≤-reflexive (part logPH)))

    bndN : ∀ x → BndQ (map klN ⟨$⟩ x)
    bndN x = (1ℚᵘ , λ r m → Cut-ap (At.klN≤1 x) r m)
      where
      open import QBS.Analysis.LowerReals using (module _⊑_)
      open import Data.Rational.Unnormalised.Base using (1ℚᵘ)
      open _⊑_ using () renaming (ap to Cut-ap)

  kl : Hom S 𝒳 WQ
  kl = monusH {𝒳} klP klN bndN

  kl-at : ∀ x → KLOf {Θ} μ (v x) (w x) (map kl ⟨$⟩ x)
  kl-at x = n , n′ , hv , hw , ρ , dens , i , value
    where
    open At x

    bN : Bnd (map klN ⟨$⟩ x)
    bN = proj₁ Is-1 , ≤-trans klN≤1 (proj₂ Is-1)

    value : KL {Θ} Q ρ i ≃∞ fromPos (map kl ⟨$⟩ x)
    value = mk≃∞ 0# Is-0 (+-cong (trans (+-identityʳ _) (trans (part logPH)
      (trans (sym (monus-add (map klP ⟨$⟩ x) (map klN ⟨$⟩ x) bN klN≤klP))
        (trans (+-comm _ _) (+-cong ≈refl (sym (part logNH))))))) ≈refl)

------------------------------------------------------------------------
-- e^{−h} e^{h} = 1, for a test h

private
  exp-inverse : ∀ {X : QBS S} (h : SgT X) → FinT h → ∀ x →
    ((map (expWT (-T h)) ⟨$⟩ x) · (map (expWT h) ⟨$⟩ x)) ≈ 1#
  exp-inverse h fin x = trans (sym (expW-+ (Bounded.-S_ A a) a))
    (trans (expW-cong {Bounded._+S_ A (Bounded.-S_ A a) a} {Bounded.0S A} (Bounded.+S-inverseˡ A a)) expW-0)
    where a = atSg h fin x

------------------------------------------------------------------------
-- A base measure reweighted by a positive density keeps its support

module _ {𝒳 : QBS S} (ν : C.Pre (XW 𝒳)) (d : Hom S 𝒳 WQ) (pos : ∀ x → PosQ (map d ⟨$⟩ x)) where

  charges : ∀ (U : Hom S 𝒳 WQ) → PosQ (∫ᴹ {𝒳} ν U) → PosQ (∫ᴹ {𝒳} (densPre {𝒳} ν d) U)
  charges U charged = decide (lemOf lem₁ (PosQ (∫ᴹ {𝒳} (densPre {𝒳} ν d) U)))
    where
    dU : Hom S 𝒳 WQ
    dU = mulH {𝒳} d U

    decide : PosQ (∫ᴹ {𝒳} (densPre {𝒳} ν d) U) ⊎ (PosQ (∫ᴹ {𝒳} (densPre {𝒳} ν d) U) → ⊥) →
             PosQ (∫ᴹ {𝒳} (densPre {𝒳} ν d) U)
    decide (inj₁ yes) = yes
    decide (inj₂ no) = ⊥-elim (¬pos (let r , 0<r , mr = charged in r , 0<r , Cut-ap bound r mr))
      where
      open import QBS.Analysis.LowerReals using (infC; module _⊑_)
      open _⊑_ using () renaming (ap to Cut-ap)
      open import QBS.Analysis.RationalLemmas using (<-irrefl; <-trans; ≃-refl)

      zero : ∫ᴹ {𝒳} ν dU ≤ 0#
      zero = nonpos _ (λ p → no (let r , 0<r , mr = p in
        r , 0<r , Cut-ap (≤-reflexive (sym (∫-dens {𝒳} ν d U))) r mr))

      pt : ∀ x → (map U ⟨$⟩ x) ≤ (infC · (map dU ⟨$⟩ x))
      pt x = below-infinity-if (map U ⟨$⟩ x) (map dU ⟨$⟩ x)
        (PosQ-mul {map d ⟨$⟩ x} {map U ⟨$⟩ x} (pos x))

      bound : ∫ᴹ {𝒳} ν U ≤ 0#
      bound = ≤-trans (∫ᴹ-monoX {𝒳} ν {U} {mulH {𝒳} (constW {𝒳} infC) dU} pt)
        (≤-trans (≤-reflexive (trans (cmul {𝒳} ν infC dU) ≈refl))
          (≤-trans (*-mono infC zero) (≤-reflexive (zeroʳ infC))))

      ¬pos : PosQ 0# → ⊥
      ¬pos (q , 0<q , q<0) = <-irrefl ≃-refl (<-trans 0<q q<0)

------------------------------------------------------------------------
-- The statements

open import Stats.Pairs.AlmostStatements lem₁ using (headWeight; trueWeight; pool)
open import Stats.Pairs.Perfect lem₁ using (perfect-pairs)

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
         {e} {D : Set e} {m : ℕ} (tstar : D → Vec k) (tω : D → Vec m) (M : ℕ)
         (q : Vec m → SgT Θ) (finq : ∀ z → FinT (q z))
         (𝒳 : QBS S) (sets : Setoid.Carrier (QBS.Carrier 𝒳) → (Fin M → D))
         (ν : C.Pre (XW 𝒳)) (ℓ H : SgT (_×Q_ S Θ 𝒳)) (finℓ : FinT ℓ) (finH : FinT H) where

  kl-measurable : KLMeasurable {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets ν ℓ H finℓ finH
  kl-measurable μ likely headlog posts =
    kl μ G G⁻ T v w v-G w-T (λ θ x → exp-inverse H finH (θ , x)) posts , kl-at μ G G⁻ T v w v-G w-T (λ θ x → exp-inverse H finH (θ , x)) posts
    where
    G G⁻ T : Hom S (_×Q_ S Θ 𝒳) WQ
    G = expWT H
    G⁻ = expWT (-T H)
    T = expWT ℓ

    v w : Setoid.Carrier (QBS.Carrier 𝒳) → Hom S Θ WQ
    v x = headWeight {Θ} η A-stat finη finA tstar tω M q finq (pool {Θ} η A-stat finη finA tstar tω M q finq (sets x))
    w x = trueWeight {Θ} η A-stat finη finA tstar tω M q finq μ (sets x)

    v-G : ∀ x θ → (map (v x) ⟨$⟩ θ) ≈ (map G ⟨$⟩ (θ , x))
    v-G x θ = sym (headlog θ x)

    w-T : ∀ x θ → (map (w x) ⟨$⟩ θ) ≈ (map T ⟨$⟩ (θ , x))
    w-T x θ = sym (likely θ x)

  law-support : LawSupport {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets ν ℓ H finℓ finH
  law-support μ likely posts support xs n =
    let U , charged , near = support xs n
    in U , charges ν (intL {Θ} {𝒳} μ (expWT ℓ)) positive U charged , near
    where
    positive : ∀ x → PosQ (map (intL {Θ} {𝒳} μ (expWT ℓ)) ⟨$⟩ x)
    positive x = proj₁ (unit-inv _ (proj₁ (proj₂ (posts x))) (trans (*-cong (sym same) ≈refl) (proj₂ (proj₂ (posts x)))))
      where
      w = trueWeight {Θ} η A-stat finη finA tstar tω M q finq μ (sets x)
      same : massP {Θ} (reweightPre {Θ} w μ) ≈ (map (intL {Θ} {𝒳} μ (expWT ℓ)) ⟨$⟩ x)
      same = trans (mass≈ μ w) (trans (∫ᴹ-cong {Θ} μ {w} {fixH₂ {Θ} {𝒳} x (expWT ℓ)} (λ θ → sym (likely θ x)))
        (sym (intL-pt {Θ} {𝒳} μ (expWT ℓ) x)))

  law-pairs : LawPairs {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets ν ℓ H finℓ finH
  law-pairs μ likely headlog posts support cont sees regular two =
    measurable , λ zero →
      perfect-pairs {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets (densPre {𝒳} ν (intL {Θ} {𝒳} μ (expWT ℓ)))
        (proj₁ measurable) μ (proj₂ measurable) zero (law-support μ likely posts support) cont
        (λ x _ → sees x) regular two
    where
    measurable = kl-measurable μ likely headlog posts
