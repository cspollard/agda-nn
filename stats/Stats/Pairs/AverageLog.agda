{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Step 3 of B11a: the log ratio of the two posteriors and its
-- integrability (Stats.Pairs.AverageKL).
--
--   log-ratio   log⁺ ratio + λ⁻ = λ⁺ + log⁻ ratio, where
--               λ = Σ r − log (mp / mq)
--   lNm-le      E log⁻ (mp / mq) ≤ 1
--   lNr-le      E log⁻ ratio ≤ 1
--   λ⁺-fin, λ⁻-fin, lPm-fin   the parts are integrable
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageLog (lem₁ : LEM₁) where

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
open import QBS.Analysis.RationalLemmas using (0ℚᵘ)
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
open SignedInf lem₁ using (ι∞; _≃∞_; _≤∞_; mk≃∞; mk≤∞)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-refl; ≤S-trans; ≃⇒≤S; +S-mono-≤)
open IntegrableFinite lem₁ using (finχ; finχ-in; finχ-out; fin⇒bnd; zero-of; ∫-fin-cut)
open Cut using (mem; down)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageLemmas lem₁
open import Stats.Pairs.AverageData lem₁
open import Stats.Pairs.AverageOne lem₁ using (mean-square-kl; pair-bound)

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

open import Stats.Pairs.AverageAE lem₁

private
  -- reciprocals of a unit
  rec-pos : ∀ {m} → Unit m → PosQ (recC m)
  rec-pos {m} u = let a , _ , 0<a , _ , ma , _ = inv-pos (recC m) m (trans (*-comm (recC m) m) u) in a , 0<a , ma

  rec-bnd : ∀ {m} → Unit m → BndQ (recC m)
  rec-bnd {m} u =
    let ρ , n = inv-fin (recC m) m (trans (*-comm (recC m) m) u)
    in ρ , λ r mr → below r mr (lemOf lem₁ (r ℚ.< ρ)) n
    where
    below : ∀ {ρ} r → mem (recC m) r → (r ℚ.< ρ) ⊎ (r ℚ.< ρ → ⊥) → (mem (recC m) ρ → ⊥) → r ℚ.< ρ
    below r mr (inj₁ lt) n = lt
    below r mr (inj₂ nlt) n = ⊥-elim (n (down (recC m) (ℚP.≮⇒≥ nlt) mr))

  -- log x + log y = s if x y = e^s
  log-split : ∀ (s : Sg) (x y : Cut) (px : PosQ x) (py : PosQ y) (bx : BndQ x) (by : BndQ y) →
    x * y ≈ expW s → s ≃ (logS x px bx +S logS y py by)
  log-split s x y px py bx by e =
    ≃-trans {s} {logS (expW s) (expW-pos s) (expW-bnd s)} {logS x px bx +S logS y py by}
      (≃-sym {logS (expW s) (expW-pos s) (expW-bnd s)} {s} (log-expW s))
      (≃-trans {logS (expW s) (expW-pos s) (expW-bnd s)} {logS (x * y) (PosQ-mul {x} {y} px py) (BndQ-mul {x} {y} bx by)}
         {logS x px bx +S logS y py by}
         (mk≃ 0# Is-0 (+-cong (+-cong (logP-cong {expW s} {x * y} (sym e)) (logN-cong {x * y} {expW s} e)) refl))
         (log-mul x y px py bx by))

  cross : ∀ (x y : Sg) → x ≃ y → pos x + neg y ≈ pos y + neg x
  cross x y e = ≤-antisym (≤S-cancel {x} {y} (≃⇒≤S {x} {y} e)) (≤S-cancel {y} {x} (≃⇒≤S {y} {x} (≃-sym {x} {y} e)))

  log-parts : ∀ (s : Sg) (x y : Cut) (px : PosQ x) (py : PosQ y) (bx : BndQ x) (by : BndQ y) →
    x * y ≈ expW s → pos s + (logN x + logN y) ≈ (logP x + logP y) + neg s
  log-parts s x y px py bx by e = cross s (logS x px bx +S logS y py by) (log-split s x y px py bx by e)

module Ratio {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
             (r : SgT (_×Q_ S Θ D)) (fin : FinT r) (norm : Normalised π ν p r fin) (N : ℕ) where

  open Normalised norm
  open Marginal π ν p r fin norm N

  --------------------------------------------------------------------
  -- the log ratio

  R⁺ R⁻ : Hom S XN WQ
  R⁺ = sumW (posT r) N
  R⁻ = sumW (negT r) N

  ρd : Hom S XD WQ
  ρd = ρm π ν p r fin N

  lPm lNm : Hom S XD WQ
  lPm = _∘H_ S logPH ρd
  lNm = _∘H_ S logNH ρd

  -- the posterior ratio
  ρX : Hom S XN WQ
  ρX = mulH {XN} (expWT (sumr r N)) (_∘H_ S (mulH {XD} Mq (_∘H_ S recH Mp)) (sndQ S))

  lPr lNr : Hom S XN WQ
  lPr = _∘H_ S logPH ρX
  lNr = _∘H_ S logNH ρX

  λ⁺ λ⁻ : Hom S XN WQ
  λ⁺ = posT (lam π ν p r fin N)
  λ⁻ = negT (lam π ν p r fin N)

  lNm′ lPm′ : Hom S XN WQ
  lNm′ = _∘H_ S lNm (sndQ S)
  lPm′ = _∘H_ S lPm (sndQ S)

  λ⁺-split : ∀ z → map λ⁺ ⟨$⟩ z ≈ map (addX {XN} R⁺ lNm′) ⟨$⟩ z
  λ⁺-split z = refl

  λ⁻-split : ∀ z → map λ⁻ ⟨$⟩ z ≈ map (addX {XN} R⁻ lPm′) ⟨$⟩ z
  λ⁻-split z = refl

  -- lP ratio + λ⁻ = λ⁺ + lN ratio
  log-ratio : ∀ (θ : Pt Θ) (xs : Pt XD) → Unit (m xs) → Unit (n xs) →
    (map lPr ⟨$⟩ (θ , xs)) + (map λ⁻ ⟨$⟩ (θ , xs)) ≈ (map λ⁺ ⟨$⟩ (θ , xs)) + (map lNr ⟨$⟩ (θ , xs))
  log-ratio θ xs um un =
    trans (step₁ (logP (E * U)) (neg s) (logP W))
      (trans (sym both) (step₂ (pos s) (logN (E * U)) (logN W)))
    where
    step₁ : ∀ a b c → a + (b + c) ≈ (a + c) + b
    step₁ a b c = solve 3 (λ a b c → a :+ (b :+ c) := (a :+ c) :+ b) refl a b c
    step₂ : ∀ a b c → a + (b + c) ≈ (a + c) + b
    step₂ a b c = step₁ a b c

    z : Pt XN
    z = θ , xs

    s : Sg
    s = atSg (sumr r N) (sum-finT r fin N) z

    E U W : Cut
    E = expW s
    U = n xs * recC (m xs)
    W = m xs * recC (n xs)

    pE : PosQ E
    pE = expW-pos s
    bE : BndQ E
    bE = expW-bnd s
    pU : PosQ U
    pU = PosQ-mul {n xs} {recC (m xs)} (unit-pos {n xs} un) (rec-pos {m xs} um)
    bU : BndQ U
    bU = BndQ-mul {n xs} {recC (m xs)} (unit-bnd {n xs} un) (rec-bnd {m xs} um)
    pρ : PosQ (E * U)
    pρ = PosQ-mul {E} {U} pE pU
    bρ : BndQ (E * U)
    bρ = BndQ-mul {E} {U} bE bU
    pW : PosQ W
    pW = PosQ-mul {m xs} {recC (n xs)} (unit-pos {m xs} um) (rec-pos {n xs} un)
    bW : BndQ W
    bW = BndQ-mul {m xs} {recC (n xs)} (unit-bnd {m xs} um) (rec-bnd {n xs} un)

    back : (E * U) * W ≈ E
    back = trans (solve 5 (λ e n m′ m n′ → (e :* (n :* m′)) :* (m :* n′) := e :* ((m :* m′) :* (n :* n′))) refl
                    E (n xs) (recC (m xs)) (m xs) (recC (n xs)))
      (trans (*-cong refl (trans (*-cong um un) (*-identityˡ _))) (*-identityʳ _))

    both : pos s + (logN (E * U) + logN W) ≈ (logP (E * U) + logP W) + neg s
    both = log-parts s (E * U) W pρ pW bρ bW back

  --------------------------------------------------------------------
  -- integrability

  module _ (i : Int {_×Q_ S Θ D} (J1 π ν p r fin) r) where

    E⁺ E⁻ : Cut
    E⁺ = ∫ᴹ {_×Q_ S Θ D} (J1 π ν p r fin) (posT r)
    E⁻ = ∫ᴹ {_×Q_ S Θ D} (J1 π ν p r fin) (negT r)

    ∫R⁺ : ∫ᴹ {XN} J R⁺ ≈ times N E⁺
    ∫R⁺ = ∫-joint-sum π ν p N p-mass π-mass (posT r)

    ∫R⁻ : ∫ᴹ {XN} J R⁻ ≈ times N E⁻
    ∫R⁻ = ∫-joint-sum π ν p N p-mass π-mass (negT r)

    times-bnd : ∀ k {c} → Bnd c → Bnd (times k c)
    times-bnd zero    b = Is-0
    times-bnd (suc k) b = Is-+ b (times-bnd k b)

    R⁺-fin : Bnd (∫ᴹ {XN} J R⁺)
    R⁺-fin = bnd≈ {XN} ∫R⁺ (times-bnd N (proj₁ i))

    R⁻-fin : Bnd (∫ᴹ {XN} J R⁻)
    R⁻-fin = bnd≈ {XN} ∫R⁻ (times-bnd N (proj₂ i))

    -- E log⁻ (mp / mq) ≤ 1
    lNm-le : ∫ᴹ {XD} V (mulH {XD} Mp lNm) ≤ 1#
    lNm-le = ≤-trans (ae-le (mulH {XD} Mp lNm) (mulH {XD} Mq (mulH {XD} ρd (_∘H_ S logNH ρd)))
                (λ xs um un → ≤-reflexive (sym (trans (sym (*-assoc _ _ _)) (*-cong (moved xs un) refl))))
                (λ xs m0 → ≤-trans (≤-reflexive (trans (*-cong m0 refl) (zeroˡ _))) 0-least))
      (≤-trans (∫ᴹ-monoX V {mulH {XD} Mq (mulH {XD} ρd (_∘H_ S logNH ρd))} {Mq} (λ xs →
                  ≤-trans (*-mono (n xs) (xlogN-le (map ρd ⟨$⟩ xs))) (≤-reflexive (*-identityʳ _))))
        (≤-reflexive Mq-mass))
      where
      moved : ∀ xs → Unit (n xs) → n xs * (m xs * recC (n xs)) ≈ m xs
      moved xs un = trans (solve 3 (λ n m r → n :* (m :* r) := (n :* r) :* m) refl (n xs) (m xs) (recC (n xs)))
        (trans (*-cong un refl) (*-identityˡ _))

    lNm-fin : Bnd (∫ᴹ {XN} J lNm′)
    lNm-fin = bnd≤ {XN} (≤-trans (≤-reflexive (∫J-data lNm)) lNm-le) Is-1

    -- E log⁻ (posterior ratio) ≤ 1
    lNr-le : ∫ᴹ {XN} J lNr ≤ 1#
    lNr-le = ≤-trans (≤-reflexive (∫J lNr)) (≤-trans (ae-le (w lNr) Mp units zero-m) (≤-reflexive Mp-mass))
      where
      zero-m : ∀ xs → m xs ≈ 0# → map (w lNr) ⟨$⟩ xs ≤ m xs
      zero-m xs m0 = ≤-trans (≤-reflexive (w-zero lNr xs m0)) 0-least

      units : ∀ xs → Unit (m xs) → Unit (n xs) → map (w lNr) ⟨$⟩ xs ≤ m xs
      units xs um un = ≤-trans (≤-reflexive (w-pt lNr xs))
        (≤-trans (∫ᴹ-monoX π {mulH {Θ} (Fx pN xs) (Fx lNr xs)} {mulH {Θ} (constW {Θ} c) (Fx qN xs)} pointwise)
          (≤-reflexive (trans (cmul π c (Fx qN xs)) (trans (*-cong refl (sym (Mq-pt xs))) total))))
        where
        c : Cut
        c = m xs * recC (n xs)

        total : c * n xs ≈ m xs
        total = trans (solve 3 (λ m r n → (m :* r) :* n := (n :* r) :* m) refl (m xs) (recC (n xs)) (n xs))
          (trans (*-cong un refl) (*-identityˡ _))

        pointwise : ∀ θ → map (mulH {Θ} (Fx pN xs) (Fx lNr xs)) ⟨$⟩ θ
                          ≤ map (mulH {Θ} (constW {Θ} c) (Fx qN xs)) ⟨$⟩ θ
        pointwise θ = ≤-trans (≤-reflexive eq)
          (≤-trans (*-mono ((map qN ⟨$⟩ z) * c) (xlogN-le (map ρX ⟨$⟩ z)))
            (≤-reflexive (trans (*-identityʳ _) (*-comm _ _))))
          where
          z : Pt XN
          z = θ , xs
          e q′ : Cut
          e = map (expWT (sumr r N)) ⟨$⟩ z
          q′ = map qN ⟨$⟩ z

          eq : (map pN ⟨$⟩ z) * (map lNr ⟨$⟩ z)
               ≈ (q′ * c) * ((map ρX ⟨$⟩ z) * logN (map ρX ⟨$⟩ z))
          eq = trans (*-cong (sym (trans (*-cong refl units1) (*-identityʳ _))) refl)
            (trans (*-cong (*-cong (sym (tilt z)) refl) refl)
              (solve 7 (λ q e m n′ n m′ l →
                          ((q :* e) :* ((m :* m′) :* (n :* n′))) :* l
                          := (q :* (m :* n′)) :* ((e :* (n :* m′)) :* l)) refl
                 q′ e (m xs) (recC (n xs)) (n xs) (recC (m xs)) (logN (map ρX ⟨$⟩ z))))
            where
            units1 : (m xs * recC (m xs)) * (n xs * recC (n xs)) ≈ 1#
            units1 = trans (*-cong um un) (*-identityˡ _)

    lNr-fin : Bnd (∫ᴹ {XN} J lNr)
    lNr-fin = bnd≤ {XN} lNr-le Is-1

    -- lP (mp / mq) is bounded by the parts above, since lP ratio ≥ 0
    lPm-fin : Bnd (∫ᴹ {XN} J lPm′)
    lPm-fin = bnd≤ {XN} le (Is-+ (Is-+ R⁺-fin lNm-fin) lNr-fin)
      where
      g : Hom S XN WQ
      g = addX {XN} (addX {XN} R⁺ lNm′) lNr

      le : ∫ᴹ {XN} J lPm′ ≤ (∫ᴹ {XN} J R⁺ + ∫ᴹ {XN} J lNm′) + ∫ᴹ {XN} J lNr
      le = ≤-trans (≤-reflexive (∫J lPm′)) (≤-trans (ae-le (w lPm′) (w g) units zero-m)
        (≤-reflexive (trans (sym (∫J g)) (trans (∫ᴹ-addX {XN} J (addX {XN} R⁺ lNm′) lNr)
          (+-cong (∫ᴹ-addX {XN} J R⁺ lNm′) refl)))))
        where
        zero-m : ∀ xs → m xs ≈ 0# → map (w lPm′) ⟨$⟩ xs ≤ map (w g) ⟨$⟩ xs
        zero-m xs m0 = ≤-trans (≤-reflexive (w-zero lPm′ xs m0)) 0-least

        units : ∀ xs → Unit (m xs) → Unit (n xs) → map (w lPm′) ⟨$⟩ xs ≤ map (w g) ⟨$⟩ xs
        units xs um un = ≤-trans (≤-reflexive (w-pt lPm′ xs))
          (≤-trans (∫ᴹ-monoX π {mulH {Θ} (Fx pN xs) (Fx lPm′ xs)} {mulH {Θ} (Fx pN xs) (Fx g xs)}
                      (λ θ → *-mono (map pN ⟨$⟩ (θ , xs)) (pointwise θ)))
            (≤-reflexive (sym (w-pt g xs))))
          where
          pointwise : ∀ θ → map lPm ⟨$⟩ xs ≤ map g ⟨$⟩ (θ , xs)
          pointwise θ = ≤-trans (≤-trans ≤-+ʳ (≤-reflexive (+-comm _ _)))
            (≤-trans (≤-trans ≤-+ʳ (≤-reflexive (+-comm _ _)))
              (≤-reflexive (log-ratio θ xs um un)))

    λ⁺-fin : Bnd (∫ᴹ {XN} J λ⁺)
    λ⁺-fin = bnd≈ {XN} (∫ᴹ-addX {XN} J R⁺ lNm′) (Is-+ R⁺-fin lNm-fin)

    λ⁻-fin : Bnd (∫ᴹ {XN} J λ⁻)
    λ⁻-fin = bnd≈ {XN} (∫ᴹ-addX {XN} J R⁻ lPm′) (Is-+ R⁻-fin lPm-fin)
