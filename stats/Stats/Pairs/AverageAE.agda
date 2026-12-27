{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Step 3 of B11a: the marginal densities mp, mq and "almost everywhere"
-- (Stats.Pairs.AverageKL).
--
--   tilt    q^N e^{Σ r} = p^N
--   Z-Mp    {mq = 0} is mp-null, because a normalised surrogate is
--           positive where p is
--   ae-le   ∫ f ≤ ∫ g dν^N if f ≤ g where mp = 0, and where mp and mq
--           are positive and finite (each has integral 1)
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageAE (lem₁ : LEM₁) where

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

private
  bnd1 : ∀ {m} → m ≈ 1# → Bnd m
  bnd1 e = let n , h = Is-1 in n , ≤-trans (≤-reflexive e) h

  ⊑-+ˡ : ∀ a b → a ⊑ a + b
  ⊑-+ˡ a b = ≤-+ʳ {a} {b}

  ⊑-+ʳ : ∀ a b → b ⊑ a + b
  ⊑-+ʳ a b = ≤-trans (≤-+ʳ {b} {a}) (≤-reflexive (+-comm b a))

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

module _ {Θ D : QBS S} where

  sum-fin : ∀ (g : Hom S (_×Q_ S Θ D) WQ) → (∀ y → Bnd (map g ⟨$⟩ y)) → ∀ N (z : Pt (_×Q_ S Θ (DN {Θ} {D} N))) →
            Bnd (map (sumW g N) ⟨$⟩ z)
  sum-fin g gf zero    _              = Is-0
  sum-fin g gf (suc N) (θ , x , xs) = Is-+ (gf (θ , x)) (sum-fin g gf N (θ , xs))

  sum-finT : ∀ (r : SgT (_×Q_ S Θ D)) → FinT r → ∀ N → FinT (sumr r N)
  sum-finT r fin N z = sum-fin (posT r) (λ y → proj₁ (fin y)) N z , sum-fin (negT r) (λ y → proj₂ (fin y)) N z

module Marginal {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
         (r : SgT (_×Q_ S Θ D)) (fin : FinT r) (norm : Normalised π ν p r fin) (N : ℕ) where

  open Normalised norm

  XN XD : QBS S
  XN = _×Q_ S Θ (DN {Θ} {D} N)
  XD = DN {Θ} {D} N

  qq : Hom S (_×Q_ S Θ D) WQ
  qq = q π ν p r fin

  V : C.Pre (XW XD)
  V = νN π ν p r fin N

  base : C.Pre (XW XN)
  base = prodPre {Θ} {XD} π V

  pN qN : Hom S XN WQ
  pN = tens p N
  qN = tens qq N

  Mp Mq : Hom S XD WQ
  Mp = mp π ν p r fin N
  Mq = mq π ν p r fin N

  L Lq : C.Pre (XW XD)
  L = lawp π ν p r fin N
  Lq = lawq π ν p r fin N

  J : C.Pre (XW XN)
  J = JN π ν p r fin N

  m n : Pt XD → Cut
  m xs = map Mp ⟨$⟩ xs
  n xs = map Mq ⟨$⟩ xs

  -- masses
  Mp-mass : ∫ᴹ {XD} V Mp ≈ 1#
  Mp-mass = trans (∫ᴹ-cong {XD} V {Mp} {mulH {XD} Mp (constW {XD} 1#)} (λ _ → sym (*-identityʳ _)))
    (trans (sym (∫-dens {XD} V Mp (constW {XD} 1#))) (marg-mass π ν p N p-mass π-mass))

  Mq-mass : ∫ᴹ {XD} V Mq ≈ 1#
  Mq-mass = trans (∫ᴹ-cong {XD} V {Mq} {mulH {XD} Mq (constW {XD} 1#)} (λ _ → sym (*-identityʳ _)))
    (trans (sym (∫-dens {XD} V Mq (constW {XD} 1#))) (marg-mass π ν qq N q-mass π-mass))

  L-mass : ∫ᴹ {XD} L (constW {XD} 1#) ≈ 1#
  L-mass = marg-mass π ν p N p-mass π-mass

  Lq-mass : ∫ᴹ {XD} Lq (constW {XD} 1#) ≈ 1#
  Lq-mass = marg-mass π ν qq N q-mass π-mass

  --------------------------------------------------------------------
  -- integrating θ out

  Fx : Hom S XN WQ → Pt XD → Hom S Θ WQ
  Fx f xs = fixH₂ {Θ} {XD} xs f

  w : Hom S XN WQ → Hom S XD WQ
  w f = intL {Θ} {XD} π (mulH {XN} pN f)

  w-pt : ∀ f xs → map (w f) ⟨$⟩ xs ≈ ∫ᴹ {Θ} π (mulH {Θ} (Fx pN xs) (Fx f xs))
  w-pt f xs = trans (intL-pt {Θ} {XD} π (mulH {XN} pN f) xs)
    (∫ᴹ-cong {Θ} π {Fx (mulH {XN} pN f) xs} {mulH {Θ} (Fx pN xs) (Fx f xs)} (λ _ → refl))

  Mp-pt : ∀ xs → m xs ≈ ∫ᴹ {Θ} π (Fx pN xs)
  Mp-pt xs = intL-pt {Θ} {XD} π pN xs

  Mq-pt : ∀ xs → n xs ≈ ∫ᴹ {Θ} π (Fx qN xs)
  Mq-pt xs = intL-pt {Θ} {XD} π qN xs

  ∫J : ∀ f → ∫ᴹ {XN} J f ≈ ∫ᴹ {XD} V (w f)
  ∫J f = trans (∫-dens {XN} base pN f) (∫-prod {Θ} {XD} π V (mulH {XN} pN f))

  ∫J-data : ∀ u → ∫ᴹ {XN} J (_∘H_ S u (sndQ S)) ≈ ∫ᴹ {XD} V (mulH {XD} Mp u)
  ∫J-data u = trans (∫-joint-data π ν p N u) (∫-dens {XD} V Mp u)

  -- nothing is integrated where mp = 0
  w-zero : ∀ f xs → m xs ≈ 0# → map (w f) ⟨$⟩ xs ≈ 0#
  w-zero f xs z = trans (w-pt f xs) (null-mul π (Fx pN xs) (Fx f xs) (trans (sym (Mp-pt xs)) z))

  -- q^N e^{Σ r} = p^N
  one : ∀ y → (map qq ⟨$⟩ y) * (map (expWT r) ⟨$⟩ y) ≈ map p ⟨$⟩ y
  one y = trans (*-assoc _ _ _) (trans (*-cong refl cancel) (*-identityʳ _))
    where
    t : Sg
    t = atSg r fin y
    cancel : expW (-S t) * expW t ≈ 1#
    cancel = trans (sym (expW-+ (-S t) t))
      (trans (expW-cong { (-S t) +S t} {0S} (Bounded.+S-inverseˡ A t)) expW-0)

  tiltN : ∀ k (z : Pt (_×Q_ S Θ (DN {Θ} {D} k))) →
    (map (tens qq k) ⟨$⟩ z) * (map (expWT (sumr r k)) ⟨$⟩ z) ≈ map (tens p k) ⟨$⟩ z
  tiltN zero z = trans (*-identityˡ _) (trans
    (expW-cong {atSg (sumr r zero) (sum-finT r fin zero) z} {0S} (mk≃ 0# Is-0 refl)) expW-0)
  tiltN (suc k) (θ , x , xs) = trans (*-cong refl (trans
      (expW-cong {sumS} {atSg r fin (θ , x) +S atSg (sumr r k) finS′ (θ , xs)} (mk≃ 0# Is-0 refl))
      (expW-+ (atSg r fin (θ , x)) (atSg (sumr r k) finS′ (θ , xs)))))
    (trans (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl _ _ _ _)
      (*-cong (one (θ , x)) (tiltN k (θ , xs))))
    where
    finS′ : FinT (sumr r k)
    finS′ = sum-finT r fin k

    sumS : Sg
    sumS = atSg (sumr r (suc k)) (sum-finT r fin (suc k)) (θ , x , xs)

  tilt : ∀ z → (map qN ⟨$⟩ z) * (map (expWT (sumr r N)) ⟨$⟩ z) ≈ map pN ⟨$⟩ z
  tilt z = tiltN N z

  --------------------------------------------------------------------
  -- almost everywhere

  -- [mq = 0]
  Z : Hom S XD WQ
  Z = finχ (mulH {XD} (constW {XD} infC) Mq)

  Z-zero : ∀ xs → BndQ (infC * n xs) → n xs ≈ 0#
  Z-zero xs b = let k , le = rat-bnd _ b
                in zero-of (n xs) k (λ j → ≤-trans (≤-reflexive (*-comm (nat j) (n xs)))
                     (≤-trans (*-mono (n xs) (mk⊑ (λ _ _ → tt))) (≤-trans (≤-reflexive (*-comm (n xs) infC)) le)))

  Z-Mq : ∀ xs → n xs * (map Z ⟨$⟩ xs) ≈ 0#
  Z-Mq xs = go (lemOf lem₁ (BndQ (infC * n xs)))
    where
    go : BndQ (infC * n xs) ⊎ (BndQ (infC * n xs) → ⊥) → n xs * (map Z ⟨$⟩ xs) ≈ 0#
    go (inj₁ b) = trans (*-cong (Z-zero xs b) refl) (zeroˡ _)
    go (inj₂ nb) = trans (*-cong refl (finχ-out (mulH {XD} (constW {XD} infC) Mq) xs nb)) (zeroʳ _)

  Z-one : ∀ xs → n xs ≈ 0# → map Z ⟨$⟩ xs ≈ 1#
  Z-one xs z = finχ-in (mulH {XD} (constW {XD} infC) Mq) xs
    (fin⇒bnd-0 (trans (*-cong refl z) (zeroʳ infC)))
    where
    fin⇒bnd-0 : ∀ {t} → t ≈ 0# → BndQ t
    fin⇒bnd-0 e = 0ℚᵘ , λ q mq → zero-below q (_⊑_.ap (proj₁ e) q mq)
      where
      zero-below : ∀ q → mem 0# q → q ℚ.< 0ℚᵘ
      zero-below q z = z

  -- {mq = 0} is mp-null: q is positive where p is
  Z-Mp : ∫ᴹ {XD} V (mulH {XD} Mp Z) ≈ 0#
  Z-Mp = trans (sym (∫J-data Z)) (trans (∫-dens {XN} base pN Zs)
    (trans (∫ᴹ-cong {XN} base {mulH {XN} pN Zs} {mulH {XN} (mulH {XN} qN Zs) ρs} (λ z → sym (trans
             (solve 3 (λ q z e → (q :* z) :* e := (q :* e) :* z) refl _ _ _)
             (*-cong (tilt z) refl))))
      (null-mul base (mulH {XN} qN Zs) ρs qz)))
    where
    Zs ρs : Hom S XN WQ
    Zs = _∘H_ S Z (sndQ S)
    ρs = expWT (sumr r N)

    qz : ∫ᴹ {XN} base (mulH {XN} qN Zs) ≈ 0#
    qz = trans (sym (∫-dens {XN} base qN Zs))
      (trans (∫-joint-data π ν qq N Z) (trans (∫-dens {XD} V Mq Z)
        (trans (∫ᴹ-cong {XD} V {mulH {XD} Mq Z} {mulH {XD} (constW {XD} 0#) Z} (λ xs → trans (Z-Mq xs) (sym (zeroˡ _))))
          (trans (cmul V 0# Z) (zeroˡ _)))))


  -- to compare ∫ f and ∫ g under ν^N, look where mp = 0, and where mp and mq are positive and finite
  ae-le : ∀ (f g : Hom S XD WQ) → (∀ xs → Unit (m xs) → Unit (n xs) → map f ⟨$⟩ xs ≤ map g ⟨$⟩ xs) →
    (∀ xs → m xs ≈ 0# → map f ⟨$⟩ xs ≤ map g ⟨$⟩ xs) → ∫ᴹ {XD} V f ≤ ∫ᴹ {XD} V g
  ae-le f g units zero-m =
    ≤-trans (≤-reflexive (sym (∫-fin-cut V G f bG)))
      (≤-trans (∫ᴹ-monoX V {mulH {XD} (finχ G) f} {addX {XD} g (mulH {XD} (mulH {XD} Mp Z) h)} pointwise)
        (≤-reflexive (trans (∫ᴹ-addX {XD} V g (mulH {XD} (mulH {XD} Mp Z) h))
          (trans (+-cong refl (null-mul V (mulH {XD} Mp Z) h Z-Mp)) (+-identityʳ _)))))
    where
    G h : Hom S XD WQ
    G = addX {XD} Mp Mq
    h = mulH {XD} (_∘H_ S recH Mp) f

    bG : Bnd (∫ᴹ {XD} V G)
    bG = bnd≤ {XD} (≤-reflexive (∫ᴹ-addX {XD} V Mp Mq)) (Is-+ (bnd1 Mp-mass) (bnd1 Mq-mass))

    pointwise : ∀ xs → map (mulH {XD} (finχ G) f) ⟨$⟩ xs
                       ≤ map (addX {XD} g (mulH {XD} (mulH {XD} Mp Z) h)) ⟨$⟩ xs
    pointwise xs = go (lemOf lem₁ (BndQ (map G ⟨$⟩ xs)))
      where
      F₀ G₀ z : Cut
      F₀ = map f ⟨$⟩ xs
      G₀ = map g ⟨$⟩ xs
      z = map Z ⟨$⟩ xs

      Goal : Set₁
      Goal = (map (finχ G) ⟨$⟩ xs) * F₀ ≤ G₀ + (m xs * z) * (recC (m xs) * F₀)

      go : BndQ (map G ⟨$⟩ xs) ⊎ (BndQ (map G ⟨$⟩ xs) → ⊥) → Goal
      go (inj₂ nb) = ≤-trans (≤-reflexive (trans (*-cong (finχ-out G xs nb) refl) (zeroˡ _))) 0-least
      go (inj₁ b) = ≤-trans (≤-reflexive (trans (*-cong (finχ-in G xs b) refl) (*-identityˡ _)))
        (cases (zero-or-unit (m xs) bm bm′) (zero-or-unit (n xs) bn bn′))
        where
        bm′ : BndQ (m xs)
        bm′ = proj₁ b , λ q mq → proj₂ b q (_⊑_.ap (⊑-+ˡ (m xs) (n xs)) q mq)
        bn′ : BndQ (n xs)
        bn′ = proj₁ b , λ q mq → proj₂ b q (_⊑_.ap (⊑-+ʳ (m xs) (n xs)) q mq)
        bm : Bnd (m xs)
        bm = rat-bnd _ bm′
        bn : Bnd (n xs)
        bn = rat-bnd _ bn′

        cases : (m xs ≈ 0#) ⊎ Unit (m xs) → (n xs ≈ 0#) ⊎ Unit (n xs) → F₀ ≤ G₀ + (m xs * z) * (recC (m xs) * F₀)
        cases (inj₁ m0) _ = ≤-trans (zero-m xs m0) ≤-+ʳ
        cases (inj₂ um) (inj₂ un) = ≤-trans (units xs um un) ≤-+ʳ
        cases (inj₂ um) (inj₁ n0) = ≤-trans (≤-reflexive (sym (trans (*-cong (trans (*-cong refl (Z-one xs n0))
            (*-identityʳ _)) refl) (trans (sym (*-assoc _ _ _)) (trans (*-cong um refl) (*-identityˡ _))))))
          (≤-trans ≤-+ʳ (≤-reflexive (+-comm _ _)))

  ae-eq : ∀ (f g : Hom S XD WQ) → (∀ xs → Unit (m xs) → Unit (n xs) → map f ⟨$⟩ xs ≈ map g ⟨$⟩ xs) →
    (∀ xs → m xs ≈ 0# → map f ⟨$⟩ xs ≈ map g ⟨$⟩ xs) → ∫ᴹ {XD} V f ≈ ∫ᴹ {XD} V g
  ae-eq f g units zero-m = ≤-antisym
    (ae-le f g (λ xs um un → ≤-reflexive (units xs um un)) (λ xs z → ≤-reflexive (zero-m xs z)))
    (ae-le g f (λ xs um un → ≤-reflexive (sym (units xs um un))) (λ xs z → ≤-reflexive (sym (zero-m xs z))))
