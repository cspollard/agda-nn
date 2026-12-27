{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The training loss on pairs of B9a (Stats.Pairs.LossStatements) is the
-- mean KL divergence of the posteriors.
--
--   pair-kl       PairKL: λc is λ, and on a set of pairs of full measure
--                 both posteriors exist, q's times the ratio is p's, and
--                 KL (p (θ | x₁ , x₂) ‖ q (θ | x₁ , x₂)) = E λ = klC
--
-- The finiteness of the loss is Stats.Pairs.LossTheorem.loss-finite.
--
-- Route.  The set of pairs is that of step three for the head r = 0
-- (Stats.Pairs.LossPairs.step₀), where p's posterior exists.  There
-- m_q = e^{g} m_p, so q's posterior exists too.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.LossKL (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_; Func)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)

import Data.Rational.Unnormalised.Base as ℚ
import Data.Rational.Unnormalised.Properties as ℚP

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  *-assoc; *-identityˡ; *-identityʳ; ≤-trans; ≤-reflexive; commutativeSemiring)
open Bounded A using (Bnd; Sg; finite; mk≃)
open Sg
open SubSemiring finite using (Is-0; Is-1)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteNorm (lemOf lem₁) using (inv-pos; inv-fin; inv-unique)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (intL-pt; cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong)
open Entropy lem₁ using (densPre; logT; logPH; logNH; ∫-dens)
open KLDiv lem₁ using (KLInt; KL; KLInt-fin)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈)
open SignedInf lem₁ using (ι∞; _≃∞_; mk≃∞)
open Hom using (map)
open Cut using (mem; down)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageData lem₁ using (∫-post)
open import Stats.Pairs.AverageAE lem₁ using (sum-finT)
open import Stats.Pairs.AverageLemmas lem₁ using (Unit; unit-of)
open import Stats.Pairs.LossStatements lem₁
open import Stats.Pairs.LossPairs lem₁
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

private
  -- a number with an inverse is positive and finite
  unit-inv : ∀ m n → m * n ≈ 1# → Unit m
  unit-inv m n e = unit-of pos-m bnd-m
    where
    pos-m : _
    pos-m = let a , _ , 0<a , _ , ma , _ = inv-pos m n e in a , 0<a , ma

    below : ∀ {ρ} r → mem m r → (r ℚ.< ρ) ⊎ (r ℚ.< ρ → ⊥) → (mem m ρ → ⊥) → r ℚ.< ρ
    below r mr (inj₁ lt) no = lt
    below r mr (inj₂ nlt) no = ⊥-elim (no (down m (ℚP.≮⇒≥ nlt) mr))

    bnd-m : BndQ m
    bnd-m = let ρ , no = inv-fin m n e in ρ , λ r mr → below r mr (lemOf lem₁ (r ℚ.< ρ)) no

  bnd1 : ∀ {m} → m ≈ 1# → Bnd m
  bnd1 e = let n , h = Is-1 in n , ≤-trans (≤-reflexive e) h

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
         (r : SgT (_×Q_ S Θ D)) (fin : FinT r)
         (g : SgT (DN {Θ} {D} 2)) (fing : FinT g) {C : Cut} (loss : Loss π ν p r fin g fing C) where

  open Loss loss
  open Model π ν p r fin g fing loss using (XD; XN; lamT′; lamC′; finc; c-bound; finT; canonical; step₀)

  private
    pp qq : Hom S XN WQ
    pp = tens p 2
    qq = tens (q π ν p r fin) 2

    er : Hom S XN WQ
    er = expWT (sumr r 2)

    λ⁺ λ⁻ : Hom S XN WQ
    λ⁺ = posT lamC′
    λ⁻ = negT lamC′

    e : Hom S XN WQ
    e = expWT lamT′

    L : C.Pre (XW XD)
    L = lawp π ν p r fin 2

    klC′ : SgT XD
    klC′ = klC π ν p r fin g fing

    -- q (x₁) q (x₂) e^{r x₁ + r x₂} = p (x₁) p (x₂)
    tilt : ∀ θ xs → (map qq ⟨$⟩ (θ , xs)) * (map er ⟨$⟩ (θ , xs)) ≈ map pp ⟨$⟩ (θ , xs)
    tilt θ xs@(x₁ , x₂ , _) = trans (*-cong refl split)
      (trans (solve 7 (λ a b u v s t o → ((a :* u) :* ((b :* v) :* o)) :* (s :* t) := (a :* (b :* o)) :* ((u :* s) :* (v :* t)))
               refl (map p ⟨$⟩ (θ , x₁)) (map p ⟨$⟩ (θ , x₂)) (expW (-S₀ a₁)) (expW (-S₀ a₂)) (expW a₁) (expW a₂) 1#)
        (trans (*-cong refl (trans (*-cong (one a₁) (one a₂)) (*-identityˡ 1#))) (*-identityʳ _)))
      where
      open Bounded A using () renaming (-S_ to -S₀_; _+S_ to _+S₀_; 0S to 0S₀; +S-inverseˡ to +S-inverseˡ₀)
      a₁ a₂ : Sg
      a₁ = atSg r fin (θ , x₁)
      a₂ = atSg r fin (θ , x₂)

      split : map er ⟨$⟩ (θ , xs) ≈ expW a₁ * expW a₂
      split = trans (expW-cong {atSg (sumr r 2) (sum-finT r fin 2) (θ , xs)} {a₁ +S₀ a₂}
                       (mk≃ 0# Is-0 (+-cong (+-cong (+-cong refl (+-identityʳ-Ω _)) (sym (+-cong refl (+-identityʳ-Ω _)))) refl)))
                (expW-+ a₁ a₂)
        where open OmegaSemiring A using () renaming (+-identityʳ to +-identityʳ-Ω)

      one : ∀ a → expW (-S₀ a) * expW a ≈ 1#
      one a = trans (sym (expW-+ (-S₀ a) a)) (trans (expW-cong {(-S₀ a) +S₀ a} {0S₀} (+S-inverseˡ₀ a)) expW-0)

    -- the pair, at a set where p's posterior exists
    module At (xs : Pt XD) (nf₀ : Cut) (hp₀ : Normaliser π ν p r fin p 2 xs nf₀) where

      mpx mqx Ip : Cut
      mpx = map (mp π ν p r fin 2) ⟨$⟩ xs
      mqx = map (mq π ν p r fin 2) ⟨$⟩ xs
      Ip = ∫ᴹ {Θ} π (fixH₂ {Θ} {XD} xs pp)

      mp≈ : mpx ≈ Ip
      mp≈ = intL-pt {Θ} {XD} π pp xs

      mq≈ : mqx ≈ ∫ᴹ {Θ} π (fixH₂ {Θ} {XD} xs qq)
      mq≈ = intL-pt {Θ} {XD} π qq xs

      unit : Unit mpx
      unit = unit-inv mpx nf₀ (trans (*-cong mp≈ refl) hp₀)

      G : Sg
      G = atSg g fing xs

      -- both posteriors exist
      ng₀ : Cut
      ng₀ = expW (Bounded.-S_ A G) * nf₀

      hq₀ : Normaliser π ν p r fin (q π ν p r fin) 2 xs ng₀
      hq₀ = trans (*-cong (trans (sym mq≈) (sym (evidence xs))) refl)
        (trans (solve 4 (λ a m b n → (a :* m) :* (b :* n) := (b :* a) :* (m :* n)) refl
                  (expW G) mpx (expW (Bounded.-S_ A G)) nf₀)
          (trans (*-cong inverse (trans (*-cong mp≈ refl) hp₀)) (*-identityˡ 1#)))
        where
        inverse : expW (Bounded.-S_ A G) * expW G ≈ 1#
        inverse = trans (sym (expW-+ (Bounded.-S_ A G) G))
          (trans (expW-cong {Bounded._+S_ A (Bounded.-S_ A G) G} {Bounded.0S A} (Bounded.+S-inverseˡ A G)) expW-0)

      module _ (nf ng : Cut) (hp : Normaliser π ν p r fin p 2 xs nf)
               (hq : Normaliser π ν p r fin (q π ν p r fin) 2 xs ng) where

        P Q : C.Pre (XW Θ)
        P = post π ν p r fin p 2 xs nf
        Q = post π ν p r fin (q π ν p r fin) 2 xs ng

        ρ : Hom S Θ WQ
        ρ = ratio π ν p r fin 2 xs

        eθ : Hom S Θ WQ
        eθ = fixH₂ {Θ} {XD} xs e

        rec≈ : recC mpx ≈ nf
        rec≈ = inv-unique unit (trans (*-cong mp≈ refl) hp)

        -- m_q / m_p = e^{g}
        mm : mqx * recC mpx ≈ expW G
        mm = trans (*-cong (sym (evidence xs)) refl)
          (trans (*-assoc _ _ _) (trans (*-cong refl unit) (*-identityʳ _)))

        ρ≈ : ∀ θ → map ρ ⟨$⟩ θ ≈ map (expWT lamT′) ⟨$⟩ (θ , xs)
        ρ≈ θ = trans (*-cong refl mm) (trans (sym (expW-+ a G))
          (expW-cong {Bounded._+S_ A a G} {atSg lamT′ finT (θ , xs)} (mk≃ 0# Is-0 refl)))
          where
          a : Sg
          a = atSg (sumr r 2) (sum-finT r fin 2) (θ , xs)

        ∫P : ∀ h → ∫ᴹ {Θ} P h ≈ nf * ∫ᴹ {Θ} π (mulH {Θ} (fixH₂ {Θ} {XD} xs pp) h)
        ∫P h = ∫-post π ν p r fin p 2 xs nf h

        dens : _≈ᴹ_ {Θ} (densPre {Θ} Q ρ) P
        dens h = trans (∫-dens {Θ} Q ρ h) (trans (∫-post π ν p r fin (q π ν p r fin) 2 xs ng (mulH {Θ} ρ h))
          (trans (*-cong refl (trans (∫ᴹ-cong {Θ} π {mulH {Θ} (fixH₂ {Θ} {XD} xs qq) (mulH {Θ} ρ h)}
                      {mulH {Θ} (constW {Θ} (mqx * recC mpx)) (mulH {Θ} (fixH₂ {Θ} {XD} xs pp) h)} pointwise)
                    (cmul π (mqx * recC mpx) (mulH {Θ} (fixH₂ {Θ} {XD} xs pp) h))))
            (trans (solve 4 (λ k n c i → k :* ((n :* c) :* i) := (n :* k) :* (c :* i)) refl
                      ng mqx (recC mpx) (∫ᴹ {Θ} π (mulH {Θ} (fixH₂ {Θ} {XD} xs pp) h)))
              (trans (*-cong (trans (*-cong mq≈ refl) hq) (*-cong rec≈ refl))
                (trans (*-identityˡ _) (sym (∫P h)))))))
          where
          pointwise : ∀ θ → map (mulH {Θ} (fixH₂ {Θ} {XD} xs qq) (mulH {Θ} ρ h)) ⟨$⟩ θ
                      ≈ map (mulH {Θ} (constW {Θ} (mqx * recC mpx)) (mulH {Θ} (fixH₂ {Θ} {XD} xs pp) h)) ⟨$⟩ θ
          pointwise θ = trans (solve 4 (λ a b c d → a :* ((b :* c) :* d) := c :* ((a :* b) :* d)) refl
              (map qq ⟨$⟩ (θ , xs)) (map er ⟨$⟩ (θ , xs)) (mqx * recC mpx) (map h ⟨$⟩ θ))
            (*-cong refl (*-cong (tilt θ xs) refl))

        P-mass : ∫ᴹ {Θ} P (constW {Θ} 1#) ≈ 1#
        P-mass = trans (∫P (constW {Θ} 1#))
          (trans (*-cong refl (∫ᴹ-cong {Θ} π {mulH {Θ} (fixH₂ {Θ} {XD} xs pp) (constW {Θ} 1#)} {fixH₂ {Θ} {XD} xs pp}
                                 (λ _ → *-identityʳ _)))
            (trans (*-comm _ _) hp))

        Q-mass : ∫ᴹ {Θ} Q (constW {Θ} 1#) ≈ 1#
        Q-mass = trans (∫-post π ν p r fin (q π ν p r fin) 2 xs ng (constW {Θ} 1#))
          (trans (*-cong refl (∫ᴹ-cong {Θ} π {mulH {Θ} (fixH₂ {Θ} {XD} xs qq) (constW {Θ} 1#)} {fixH₂ {Θ} {XD} xs qq}
                                 (λ _ → *-identityʳ _)))
            (trans (*-comm _ _) hq))

        lamx : SgT Θ
        lamx = fibT {Θ} {XD} xs lamC′

        -- E_{p (θ | xs)} of a part of λc is the part of klC
        P-part : ∀ (f : Hom S XN WQ) →
          ∫ᴹ {Θ} P (fixH₂ {Θ} {XD} xs f) ≈ recC mpx * ∫ᴹ {Θ} π (mulH {Θ} (fixH₂ {Θ} {XD} xs pp) (fixH₂ {Θ} {XD} xs f))
        P-part f = trans (∫P (fixH₂ {Θ} {XD} xs f)) (*-cong (sym rec≈) refl)

        part : ∀ (f : Hom S XN WQ) →
          ∫ᴹ {Θ} π (fixH₂ {Θ} {XD} xs (mulH {XN} (weight π ν p r fin 2) f))
          ≈ recC mpx * ∫ᴹ {Θ} π (mulH {Θ} (fixH₂ {Θ} {XD} xs pp) (fixH₂ {Θ} {XD} xs f))
        part f = trans (∫ᴹ-cong {Θ} π {fixH₂ {Θ} {XD} xs (mulH {XN} (weight π ν p r fin 2) f)}
                          {mulH {Θ} (constW {Θ} (recC mpx)) (mulH {Θ} (fixH₂ {Θ} {XD} xs pp) (fixH₂ {Θ} {XD} xs f))}
                          (λ θ → solve 3 (λ a c b → (a :* c) :* b := c :* (a :* b)) refl
                                   (map pp ⟨$⟩ (θ , xs)) (recC mpx) (map f ⟨$⟩ (θ , xs))))
                   (cmul π (recC mpx) (mulH {Θ} (fixH₂ {Θ} {XD} xs pp) (fixH₂ {Θ} {XD} xs f)))

        pos-part : ∫ᴹ {Θ} P (posT lamx) ≈ map (posT klC′) ⟨$⟩ xs
        pos-part = trans (P-part λ⁺) (trans (sym (part λ⁺))
          (sym (intL-pt {Θ} {XD} π (mulH {XN} (weight π ν p r fin 2) λ⁺) xs)))

        neg-part : ∫ᴹ {Θ} P (negT lamx) ≈ map (negT klC′) ⟨$⟩ xs
        neg-part = trans (P-part λ⁻) (trans (sym (part λ⁻))
          (sym (intL-pt {Θ} {XD} π (mulH {XN} (weight π ν p r fin 2) λ⁻) xs)))

        small-part : ∀ (f : Hom S Θ WQ) → (∀ θ → map f ⟨$⟩ θ ≤ 1#) → Bnd (∫ᴹ {Θ} P f)
        small-part f le = bnd≤ {Θ} (∫ᴹ-monoX P {f} {constW {Θ} 1#} le) (bnd≈ {Θ} P-mass Is-1)

        ii : Int {Θ} P lamx
        ii = small-part (posT lamx) (λ θ → proj₁ (c-bound (θ , xs))) ,
             small-part (negT lamx) (λ θ → proj₂ (c-bound (θ , xs)))

        kk : KLInt {Θ} Q ρ
        kk = KLInt-fin {Θ} Q ρ (bnd1 Q-mass)

        value : KL {Θ} Q ρ kk ≃∞ ι∞ (Ex {Θ} P lamx ii)
        value = mk≃∞ 0# Is-0 (+-cong both refl)
          where
          lP lN : Hom S Θ WQ
          lP = _∘H_ S logPH ρ
          lN = _∘H_ S logNH ρ

          log-pt : ∀ θ → (map lP ⟨$⟩ θ) + (map (negT lamx) ⟨$⟩ θ) ≈ (map (posT lamx) ⟨$⟩ θ) + (map lN ⟨$⟩ θ)
          log-pt θ = +-cong (Func.cong (map logPH) (ρ≈ θ)) (sym (Func.cong (map logNH) (ρ≈ θ)))

          both : ∫ᴹ {Θ} (densPre {Θ} Q ρ) lP + ∫ᴹ {Θ} P (negT lamx)
                 ≈ ∫ᴹ {Θ} P (posT lamx) + ∫ᴹ {Θ} (densPre {Θ} Q ρ) lN
          both = trans (+-cong (dens lP) refl) (trans (sym (∫ᴹ-addX {Θ} P lP (negT lamx)))
            (trans (∫ᴹ-cong {Θ} P {addX {Θ} lP (negT lamx)} {addX {Θ} (posT lamx) lN} log-pt)
              (trans (∫ᴹ-addX {Θ} P (posT lamx) lN) (+-cong refl (sym (dens lN))))))

        divergence : PairDivergence π ν p r fin g fing xs nf ng
        divergence = dens , ρ≈ , ii , kk , value , pos-part , neg-part

      pair-data : PairData π ν p r fin g fing xs
      pair-data = (nf₀ , ng₀ , hp₀ , hq₀) , divergence

  pair-kl′ : Canonical π ν p r fin g fing × Σ[ good ∈ Hom S XD WQ ]
    ((∀ xs → map good ⟨$⟩ xs ≤ 1#) × (∫ᴹ {XD} L good ≈ 1#) ×
     (∀ xs → map good ⟨$⟩ xs ≈ 1# → PairData π ν p r fin g fing xs))
  pair-kl′ = canonical ,
    (let _ , _ , _ , _ , _ , _ , good , good≤1 , good-full , at-good = step₀
     in good , good≤1 , good-full , λ xs h →
          let (nf , _ , hp , _) , _ = at-good xs h in At.pair-data xs nf hp)

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
         (r : SgT (_×Q_ S Θ D)) (fin : FinT r)
         (g : SgT (DN {Θ} {D} 2)) (fing : FinT g) where

  pair-kl : ∀ C → PairKL π ν p r fin g fing C
  pair-kl C loss = pair-kl′ π ν p r fin g fing loss
