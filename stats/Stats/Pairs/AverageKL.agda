{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Step 3 of B11a and the two final bounds
-- (Stats.Pairs.AverageStatements).
--
--   step-three       StepThreeHolds
--   per-datum-bound  PerDatumBound: E KL ≤ N E r²
--   average-bound    AverageBound: E KL ≤ N κ / 2
--
-- Route.  Write mp, mq for the marginal densities.  Each has integral 1,
-- so it is finite almost everywhere; {mq = 0} is mp-null, because a
-- normalised surrogate is positive where p is (AverageAE).  At a finite,
-- positive mp and mq the log ratio of the posteriors is
-- Σ r xᵢ − log (mp / mq) (AverageLog), and all integrals are in [0, ∞],
-- on the parts.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageKL (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit.Base using (tt)
open import Function.Bundles using (_⟨$⟩_)
import Data.Rational.Unnormalised.Base as ℚ
import Data.Rational.Unnormalised.Properties as ℚP

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module Cut; _⊑_; module _⊑_; mk⊑; infC)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (0ℚᵘ; 0<1; <-irrefl) renaming (≃-refl to ≃ℚ-refl)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.IntegrableFinite using (module IntegrableFinite)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  +-assoc; *-assoc; *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ; ≤-refl; ≤-trans;
  ≤-reflexive; ≤-antisym; +-mono; *-mono; ≤-+ʳ; 0-least; commutativeSemiring)
open Bounded A using (Bnd; Sg; _≃_; _+S_; -S_; 0S; 1S; finite; nat; mk≃; ≃-sym; ≃-trans; signedRing)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+)
open SgLinAlg signedRing using () renaming (Σ-+ to ΣS-+)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (prodPre; intL; intL-pt; ∫-prod; cmul)
open SFiniteNorm (lemOf lem₁) using (inv-pos; inv-fin; inv-unique)
open MonusAlg lem₁ using (rat-bnd)
open FinProd lem₁ using (prodⁿ)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; _∘T_)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong; expW-pos; expW-bnd; log-expW)
open SignedLog lem₁ using (PosQ; logP; logN; logS; log-mul; logP-cong; logN-cong; PosQ-mul; BndQ-mul)
open Entropy lem₁ using (densPre; logT; logPH; logNH; ∫-dens)
open KLDiv lem₁ using (KLInt; KL; KLInt-fin; KL-nonneg; xlogN-le)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈)
open SignedInf lem₁ using (ι∞; _≃∞_; _≤∞_; mk≃∞; mk≤∞; fromPos)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-refl; ≤S-trans; ≃⇒≤S; +S-mono-≤; mk≤S)
open IntegrableFinite lem₁ using (finχ; finχ-in; finχ-out; fin⇒bnd; zero-of; ∫-fin-cut)
open Cut using (mem; down)
open Hom using (map)
open import Algebra.Structures using (module IsCommutativeRing)
open IsCommutativeRing (Bounded.isCommutativeRing A) using () renaming (+-identityʳ to +S-identityʳ)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageLemmas lem₁
open import Stats.Pairs.AverageData lem₁
open import Stats.Pairs.AverageOne lem₁ using (mean-square-kl; pair-bound)

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

open import Stats.Pairs.AverageAE lem₁
open import Stats.Pairs.AverageLog lem₁

private
  bnd1 : ∀ {m} → m ≈ 1# → Bnd m
  bnd1 e = let n , h = Is-1 in n , ≤-trans (≤-reflexive e) h

  nat-fin : ∀ k → Bnd (nat k)
  nat-fin k = k , ≤-refl

  one≰zero : 1# ≤ 0# → ⊥
  one≰zero le = <-irrefl ≃ℚ-refl (_⊑_.ap le 0ℚᵘ 0<1)

module Step {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
            (r : SgT (_×Q_ S Θ D)) (fin : FinT r) (norm : Normalised π ν p r fin) (N : ℕ) where

  open Normalised norm
  open Marginal π ν p r fin norm N
  open Ratio π ν p r fin norm N

  -- ∫ (mp · u) dν^N = ∫ u against the marginal law
  ∫L : ∀ u → ∫ᴹ {XD} L u ≈ ∫ᴹ {XD} V (mulH {XD} Mp u)
  ∫L u = ∫-dens {XD} V Mp u

  --------------------------------------------------------------------
  -- marginals

  marg-dens : _≈ᴹ_ {XD} (densPre {XD} Lq ρd) L
  marg-dens g = trans (∫-dens {XD} Lq ρd g) (trans (∫-dens {XD} V Mq (mulH {XD} ρd g))
    (trans (ae-eq (mulH {XD} Mq (mulH {XD} ρd g)) (mulH {XD} Mp g) units zero-m) (sym (∫L g))))
    where
    units : ∀ xs → Unit (m xs) → Unit (n xs) →
            n xs * ((m xs * recC (n xs)) * (map g ⟨$⟩ xs)) ≈ m xs * (map g ⟨$⟩ xs)
    units xs um un = trans (solve 4 (λ n m r g → n :* ((m :* r) :* g) := (n :* r) :* (m :* g)) refl
                              (n xs) (m xs) (recC (n xs)) (map g ⟨$⟩ xs))
      (trans (*-cong un refl) (*-identityˡ _))

    zero-m : ∀ xs → m xs ≈ 0# → n xs * ((m xs * recC (n xs)) * (map g ⟨$⟩ xs)) ≈ m xs * (map g ⟨$⟩ xs)
    zero-m xs m0 = trans (*-cong refl (trans (*-cong (trans (*-cong m0 refl) (zeroˡ _)) refl) (zeroˡ _)))
      (trans (zeroʳ _) (sym (trans (*-cong m0 refl) (zeroˡ _))))

  marg-dens-one : ∫ᴹ {XD} Lq ρd ≈ 1#
  marg-dens-one = trans (∫ᴹ-cong {XD} Lq {ρd} {mulH {XD} ρd (constW {XD} 1#)} (λ _ → sym (*-identityʳ _)))
    (trans (sym (∫-dens {XD} Lq ρd (constW {XD} 1#))) (trans (marg-dens (constW {XD} 1#)) L-mass))

  --------------------------------------------------------------------
  -- the KL of one set of data, mp KL = up ∫ pN λ

  -- ∫ (weight · f) dπ
  K : Hom S XN WQ → Hom S XD WQ
  K f = intL {Θ} {XD} π (mulH {XN} (weight π ν p r fin N) f)

  K-pt : ∀ f xs → map (K f) ⟨$⟩ xs ≈ recC (m xs) * (map (w f) ⟨$⟩ xs)
  K-pt f xs = trans (intL-pt {Θ} {XD} π (mulH {XN} (weight π ν p r fin N) f) xs)
    (trans (∫ᴹ-cong {Θ} π {Fx (mulH {XN} (weight π ν p r fin N) f) xs}
              {mulH {Θ} (constW {Θ} (recC (m xs))) (mulH {Θ} (Fx pN xs) (Fx f xs))}
              (λ θ → solve 3 (λ a c b → (a :* c) :* b := c :* (a :* b)) refl
                       (map pN ⟨$⟩ (θ , xs)) (recC (m xs)) (map f ⟨$⟩ (θ , xs))))
      (trans (cmul π (recC (m xs)) (mulH {Θ} (Fx pN xs) (Fx f xs))) (*-cong refl (sym (w-pt f xs)))))

  ∫L-J : ∀ u → ∫ᴹ {XD} L u ≈ ∫ᴹ {XN} J (_∘H_ S u (sndQ S))
  ∫L-J u = trans (∫L u) (sym (∫J-data u))

  ∫L-K : ∀ f → ∫ᴹ {XD} L (K f) ≈ ∫ᴹ {XN} J f
  ∫L-K f = trans (∫L (K f)) (trans (ae-eq (mulH {XD} Mp (K f)) (w f) units zero-m) (sym (∫J f)))
    where
    move : ∀ xs → m xs * (map (K f) ⟨$⟩ xs) ≈ (m xs * recC (m xs)) * (map (w f) ⟨$⟩ xs)
    move xs = trans (*-cong refl (K-pt f xs)) (sym (*-assoc _ _ _))

    units : ∀ xs → Unit (m xs) → Unit (n xs) → m xs * (map (K f) ⟨$⟩ xs) ≈ map (w f) ⟨$⟩ xs
    units xs um _ = trans (move xs) (trans (*-cong um refl) (*-identityˡ _))

    zero-m : ∀ xs → m xs ≈ 0# → m xs * (map (K f) ⟨$⟩ xs) ≈ map (w f) ⟨$⟩ xs
    zero-m xs m0 = trans (trans (*-cong m0 refl) (zeroˡ _)) (sym (w-zero f xs m0))

  --------------------------------------------------------------------
  -- the pieces of StepThree

  module _ (i : Int {_×Q_ S Θ D} (J1 π ν p r fin) r) where

    mean-int : Int {XD} L (klT π ν p r fin N)
    mean-int = bnd≈ {XD} (∫L-K (λ⁺)) (λ⁺-fin i) , bnd≈ {XD} (∫L-K (λ⁻)) (λ⁻-fin i)

    marg-int : Int {XD} L (logT ρd)
    marg-int = bnd≈ {XD} (∫L-J lPm) (lPm-fin i) , bnd≈ {XD} (∫L-J lNm) (lNm-fin i)

    marginals : Marginals π ν p r fin N marg-int
    marginals = marg-dens , (k , mk≃∞ 0# Is-0 (+-cong (+-cong (marg-dens lPm) (sym (marg-dens lNm))) refl)) , nonneg
      where
      k : KLInt {XD} Lq ρd
      k = KLInt-fin {XD} Lq ρd (bnd1 Lq-mass)

      from : fromPos 0# ≤∞ KL {XD} Lq ρd k → 0S ≤S Ex {XD} L (logT ρd) marg-int
      from (mk≤∞ c c-fin le) = mk≤S c c-fin (≤-trans (≤-reflexive (+-cong (+-cong refl (sym (marg-dens lNm))) refl))
                                  (≤-trans le (≤-reflexive (+-cong (+-cong (marg-dens lPm) refl) refl))))

      nonneg : 0S ≤S Ex {XD} L (logT ρd) marg-int
      nonneg = from (KL-nonneg {XD} Lq ρd k Lq-mass marg-dens-one)

    times-pos : ∀ k (e : Sg) → pos (scaleA k e) ≈ times k (pos e)
    times-pos zero    e = refl
    times-pos (suc k) e = +-cong refl (times-pos k e)

    times-neg : ∀ k (e : Sg) → neg (scaleA k e) ≈ times k (neg e)
    times-neg zero    e = refl
    times-neg (suc k) e = +-cong refl (times-neg k e)

    chain : (Ex {XD} L (klT π ν p r fin N) mean-int +S Ex {XD} L (logT ρd) marg-int)
            ≃ scaleA N (Ex {_×Q_ S Θ D} (J1 π ν p r fin) r i)
    chain = mk≃ 0# Is-0 (+-cong (trans
        (+-cong (+-cong Kp refl) (times-neg N (Ex {_×Q_ S Θ D} (J1 π ν p r fin) r i)))
        (trans (solve 4 (λ a b c d → ((a :+ b) :+ c) :+ d := a :+ ((d :+ c) :+ b)) refl
                  (times N (E⁺ i)) (∫ᴹ {XD} L lNm) (∫ᴹ {XD} L lPm) (times N (E⁻ i)))
          (sym (+-cong (times-pos N (Ex {_×Q_ S Θ D} (J1 π ν p r fin) r i)) (+-cong Kn refl))))) refl)
      where
      Kp : ∫ᴹ {XD} L (K λ⁺) ≈ times N (E⁺ i) + ∫ᴹ {XD} L lNm
      Kp = trans (∫L-K λ⁺) (trans (∫ᴹ-addX {XN} J R⁺ lNm′) (+-cong (∫R⁺ i) (sym (∫L-J lNm))))

      Kn : ∫ᴹ {XD} L (K λ⁻) ≈ times N (E⁻ i) + ∫ᴹ {XD} L lPm
      Kn = trans (∫L-K λ⁻) (trans (∫ᴹ-addX {XN} J R⁻ lPm′) (+-cong (∫R⁻ i) (sym (∫L-J lPm))))

  --------------------------------------------------------------------
  -- almost every set of data

    up uq G χ good : Hom S XD WQ
    up = mulH {XD} Mp (_∘H_ S recH Mp)
    uq = mulH {XD} Mq (_∘H_ S recH Mq)
    G = addX {XD} (K λ⁺) (K λ⁻)
    χ = finχ G
    good = mulH {XD} (mulH {XD} up uq) χ

    χ≤1 : ∀ xs → map χ ⟨$⟩ xs ≤ 1#
    χ≤1 xs = [ (λ b → ≤-reflexive (finχ-in G xs b)) , (λ nb → ≤-trans (≤-reflexive (finχ-out G xs nb)) 0-least) ]′
               (lemOf lem₁ (BndQ (map G ⟨$⟩ xs)))

    uu≤1 : ∀ xs → (map up ⟨$⟩ xs) * (map uq ⟨$⟩ xs) ≤ 1#
    uu≤1 xs = ≤-trans (*-mono _ (unit≤1 (n xs))) (≤-trans (≤-reflexive (*-identityʳ _)) (unit≤1 (m xs)))

    good≤1 : ∀ xs → map good ⟨$⟩ xs ≤ 1#
    good≤1 xs = ≤-trans (*-mono _ (χ≤1 xs)) (≤-trans (≤-reflexive (*-identityʳ _)) (uu≤1 xs))

    good-full : ∫ᴹ {XD} L good ≈ 1#
    good-full = trans (∫ᴹ-cong {XD} L {good} {mulH {XD} χ (mulH {XD} up uq)} (λ _ → *-comm _ _))
      (trans (∫-fin-cut L G (mulH {XD} up uq) G-fin)
        (trans (∫L (mulH {XD} up uq)) (trans (ae-eq (mulH {XD} Mp (mulH {XD} up uq)) Mp units zero-m) Mp-mass)))
      where
      G-fin : Bnd (∫ᴹ {XD} L G)
      G-fin = bnd≤ {XD} (≤-reflexive (∫ᴹ-addX {XD} L (K λ⁺) (K λ⁻))) (Is-+ (proj₁ mean-int) (proj₂ mean-int))

      units : ∀ xs → Unit (m xs) → Unit (n xs) → m xs * ((map up ⟨$⟩ xs) * (map uq ⟨$⟩ xs)) ≈ m xs
      units xs um un = trans (*-cong refl (trans (*-cong um un) (*-identityˡ _))) (*-identityʳ _)

      zero-m : ∀ xs → m xs ≈ 0# → m xs * ((map up ⟨$⟩ xs) * (map uq ⟨$⟩ xs)) ≈ m xs
      zero-m xs m0 = trans (trans (*-cong m0 refl) (zeroˡ _)) (sym m0)

    module _ (xs : Pt XD) (um : Unit (m xs)) (un : Unit (n xs)) (b : BndQ (map G ⟨$⟩ xs)) where

      private
        normp : Normaliser π ν p r fin p N xs (recC (m xs))
        normp = trans (*-cong (sym (Mp-pt xs)) refl) um

        normq : Normaliser π ν p r fin qq N xs (recC (n xs))
        normq = trans (*-cong (sym (Mq-pt xs)) refl) un

      module _ (nf ng : Cut) (hp : Normaliser π ν p r fin p N xs nf) (hq : Normaliser π ν p r fin qq N xs ng) where

        P Q : C.Pre (XW Θ)
        P = post π ν p r fin p N xs nf
        Q = post π ν p r fin qq N xs ng

        ρ : Hom S Θ WQ
        ρ = ratio π ν p r fin N xs

        nf≈ : nf ≈ recC (m xs)
        nf≈ = inv-unique hp (trans (*-cong (sym (Mp-pt xs)) refl) um)

        ng-n : n xs * ng ≈ 1#
        ng-n = trans (*-cong (Mq-pt xs) refl) hq

        ∫P : ∀ g → ∫ᴹ {Θ} P g ≈ recC (m xs) * ∫ᴹ {Θ} π (mulH {Θ} (Fx pN xs) g)
        ∫P g = trans (∫-post π ν p r fin p N xs nf g) (*-cong nf≈ refl)

        dens : _≈ᴹ_ {Θ} (densPre {Θ} Q ρ) P
        dens g = trans (∫-dens {Θ} Q ρ g) (trans (∫-post π ν p r fin qq N xs ng (mulH {Θ} ρ g))
          (trans (*-cong refl (trans (∫ᴹ-cong {Θ} π {mulH {Θ} (Fx qN xs) (mulH {Θ} ρ g)}
                      {mulH {Θ} (constW {Θ} (n xs * recC (m xs))) (mulH {Θ} (Fx pN xs) g)} pointwise)
                    (cmul π (n xs * recC (m xs)) (mulH {Θ} (Fx pN xs) g))))
            (trans (solve 4 (λ k n c i → k :* ((n :* c) :* i) := (n :* k) :* (c :* i)) refl
                      ng (n xs) (recC (m xs)) (∫ᴹ {Θ} π (mulH {Θ} (Fx pN xs) g)))
              (trans (*-cong ng-n refl) (trans (*-identityˡ _) (sym (∫P g)))))))
          where
          pointwise : ∀ θ → map (mulH {Θ} (Fx qN xs) (mulH {Θ} ρ g)) ⟨$⟩ θ
                      ≈ map (mulH {Θ} (constW {Θ} (n xs * recC (m xs))) (mulH {Θ} (Fx pN xs) g)) ⟨$⟩ θ
          pointwise θ = trans (solve 4 (λ q e c g → q :* ((e :* c) :* g) := c :* ((q :* e) :* g)) refl
              (map qN ⟨$⟩ (θ , xs)) (map (expWT (sumr r N)) ⟨$⟩ (θ , xs)) (n xs * recC (m xs)) (map g ⟨$⟩ θ))
            (*-cong refl (*-cong (tilt (θ , xs)) refl))

        lamx : SgT Θ
        lamx = lamAt π ν p r fin N xs

        P-part : ∀ (f : Hom S XN WQ) → ∫ᴹ {Θ} P (Fx f xs) ≈ map (K f) ⟨$⟩ xs
        P-part f = trans (∫P (Fx f xs)) (trans (*-cong refl (sym (w-pt f xs))) (sym (K-pt f xs)))

        K-fin⁺ : Bnd (map (K λ⁺) ⟨$⟩ xs)
        K-fin⁺ = let k , le = rat-bnd _ b in bnd≤ {Θ} (≤-+ʳ {map (K λ⁺) ⟨$⟩ xs} {map (K λ⁻) ⟨$⟩ xs}) (bnd≤ {Θ} le (nat-fin k))

        K-fin⁻ : Bnd (map (K λ⁻) ⟨$⟩ xs)
        K-fin⁻ = let k , le = rat-bnd _ b in
          bnd≤ {Θ} (≤-trans (≤-+ʳ {map (K λ⁻) ⟨$⟩ xs} {map (K λ⁺) ⟨$⟩ xs}) (≤-reflexive (+-comm (map (K λ⁻) ⟨$⟩ xs) (map (K λ⁺) ⟨$⟩ xs)))) (bnd≤ {Θ} le (nat-fin k))

        ii : Int {Θ} P lamx
        ii = bnd≈ {Θ} (P-part λ⁺) K-fin⁺ , bnd≈ {Θ} (P-part λ⁻) K-fin⁻

        kk : KLInt {Θ} Q ρ
        kk = KLInt-fin {Θ} Q ρ (bnd1 (trans (∫-post π ν p r fin qq N xs ng (constW {Θ} 1#))
              (trans (*-cong refl (trans (∫ᴹ-cong {Θ} π {mulH {Θ} (Fx qN xs) (constW {Θ} 1#)} {Fx qN xs}
                                             (λ _ → *-identityʳ _)) (sym (Mq-pt xs))))
                (trans (*-comm _ _) ng-n))))

        value : KL {Θ} Q ρ kk ≃∞ ι∞ (Ex {Θ} P lamx ii)
        value = mk≃∞ 0# Is-0 (+-cong both refl)
          where
          lP lN : Hom S Θ WQ
          lP = _∘H_ S logPH ρ
          lN = _∘H_ S logNH ρ

          both : ∫ᴹ {Θ} (densPre {Θ} Q ρ) lP + ∫ᴹ {Θ} P (negT lamx)
                 ≈ ∫ᴹ {Θ} P (posT lamx) + ∫ᴹ {Θ} (densPre {Θ} Q ρ) lN
          both = trans (+-cong (dens lP) refl) (trans (sym (∫ᴹ-addX {Θ} P lP (negT lamx)))
            (trans (∫ᴹ-cong {Θ} P {addX {Θ} lP (negT lamx)} {addX {Θ} (posT lamx) lN}
                      (λ θ → log-ratio θ xs um un))
              (trans (∫ᴹ-addX {Θ} P (posT lamx) lN) (+-cong refl (sym (dens lN))))))

        divergence : Divergence π ν p r fin N xs nf ng
        divergence = dens , ii , kk , value , P-part λ⁺ , P-part λ⁻

      per-data : PerData π ν p r fin N xs
      per-data = (recC (m xs) , recC (n xs) , normp , normq) , divergence

    almost : AlmostAll π ν p r fin N
    almost = good , good≤1 , good-full , at-good
      where
      -- factors at most 1 with product 1
      factor : ∀ a b → a ≤ 1# → b ≤ 1# → a * b ≈ 1# → a ≈ 1#
      factor a b a≤ b≤ e = ≤-antisym a≤ (≤-trans (≤-reflexive (sym e)) (≤-trans (*-mono a b≤) (≤-reflexive (*-identityʳ a))))

      at-good : ∀ xs → map good ⟨$⟩ xs ≈ 1# → PerData π ν p r fin N xs
      at-good xs e = per-data xs um un bnd
        where
        uu : (map up ⟨$⟩ xs) * (map uq ⟨$⟩ xs) ≈ 1#
        uu = factor _ _ (uu≤1 xs) (χ≤1 xs) e

        um : Unit (m xs)
        um = factor _ _ (unit≤1 (m xs)) (unit≤1 (n xs)) uu

        un : Unit (n xs)
        un = factor _ _ (unit≤1 (n xs)) (unit≤1 (m xs)) (trans (*-comm _ _) uu)

        χ-one : map χ ⟨$⟩ xs ≈ 1#
        χ-one = factor _ _ (χ≤1 xs) (uu≤1 xs) (trans (*-comm _ _) e)

        bnd : BndQ (map G ⟨$⟩ xs)
        bnd = [ (λ b → b) , (λ nb → ⊥-elim (one≰zero (≤-trans (≤-reflexive (sym χ-one)) (≤-reflexive (finχ-out G xs nb))))) ]′
                (lemOf lem₁ (BndQ (map G ⟨$⟩ xs)))

    step : StepThree π ν p r fin N
    step = mean-int , marg-int , i , L-mass , marginals , chain , almost

----------------------------------------------------------------------------

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
         (r : SgT (_×Q_ S Θ D)) (fin : FinT r) where

  step-three : StepThreeHolds π ν p r fin
  step-three norm low j N = Step.step π ν p r fin norm N (proj₁ (mean-square-kl π ν p r fin norm low j))

  private
    -- KL(marginals) ≥ 0
    drop : ∀ a b c → 0S ≤S b → (a +S b) ≃ c → a ≤S c
    drop a b c b≥0 e = ≤S-trans {a} {a +S 0S} {c} (≃⇒≤S {a} {a +S 0S} (≃-sym {a +S 0S} {a} (+S-identityʳ a)))
      (≤S-trans {a +S 0S} {a +S b} {c} (+S-mono-≤ {a} {a} {0S} {b} (≤S-refl {a}) b≥0) (≃⇒≤S {a +S b} {c} e))

    scale-mono : ∀ N x y → x ≤S y → scaleA N x ≤S scaleA N y
    scale-mono zero    x y le = ≤S-refl {0S}
    scale-mono (suc N) x y le = +S-mono-≤ {x} {y} {scaleA N x} {scaleA N y} le (scale-mono N x y le)

  per-datum-bound : PerDatumBound π ν p r fin
  per-datum-bound norm low j N = s , ≤S-trans {meanKL π ν p r fin N s} {scaleA N Er} {scaleA N Er²}
      (drop (meanKL π ν p r fin N s) E-marg (scaleA N Er) nonneg chain) (scale-mono N Er Er² (proj₂ ms))
    where
    ms : Σ (Int (J1 π ν p r fin) r) (λ i → Ex (J1 π ν p r fin) r i ≤S Ex (J1 π ν p r fin) (sqr π ν p r fin) j)
    ms = mean-square-kl π ν p r fin norm low j

    s : StepThree π ν p r fin N
    s = step-three norm low j N

    Er Er² E-marg : Sg
    Er = Ex (J1 π ν p r fin) r (proj₁ ms)
    Er² = Ex (J1 π ν p r fin) (sqr π ν p r fin) j
    E-marg = Ex (lawp π ν p r fin N) (logT (ρm π ν p r fin N)) (proj₁ (proj₂ s))

    nonneg : 0S ≤S E-marg
    nonneg = proj₂ (proj₂ (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ s))))))

    chain : (meanKL π ν p r fin N s +S E-marg) ≃ scaleA N Er
    chain = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ s)))))

  average-bound : AverageBound π ν p r fin
  average-bound norm low κ i le N = s ,
      ≤S-trans {M +S M} {scaleA N Er² +S scaleA N Er²} {scaleA N κ}
        (+S-mono-≤ {M} {scaleA N Er²} {M} {scaleA N Er²} bound bound)
        (≤S-trans {scaleA N Er² +S scaleA N Er²} {scaleA N (Er² +S Er²)} {scaleA N κ}
          (≃⇒≤S {scaleA N Er² +S scaleA N Er²} {scaleA N (Er² +S Er²)}
             (≃-sym {scaleA N (Er² +S Er²)} {scaleA N Er² +S scaleA N Er²} (ΣS-+ N (λ _ → Er²) (λ _ → Er²))))
          (scale-mono N (Er² +S Er²) κ (proj₂ pb)))
    where
    pb : Σ (Int (J1 π ν p r fin) (sqr π ν p r fin)) (λ j →
           (Ex (J1 π ν p r fin) (sqr π ν p r fin) j +S Ex (J1 π ν p r fin) (sqr π ν p r fin) j) ≤S κ)
    pb = pair-bound π ν p r fin norm κ i le

    Er² : Sg
    Er² = Ex (J1 π ν p r fin) (sqr π ν p r fin) (proj₁ pb)

    pd : Σ (StepThree π ν p r fin N) (λ s → meanKL π ν p r fin N s ≤S scaleA N Er²)
    pd = per-datum-bound norm low (proj₁ pb) N

    s : StepThree π ν p r fin N
    s = proj₁ pd

    M : Sg
    M = meanKL π ν p r fin N s

    bound : M ≤S scaleA N Er²
    bound = proj₂ pd
