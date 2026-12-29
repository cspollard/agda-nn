{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The marginal posteriors of θ at one data set
-- (Stats.Pairs.NearLinearHiddenStatements).
--
-- F and G are the two likelihoods of the data set, weights on Θ × Ψ with
-- F = G E, and a, b their masses under π ⋉ ρ, inverted by nf and ng.  Let
-- mF θ = ∫ F (θ , ψ) dρθ(ψ), and mG likewise.  Then the marginal
-- posterior under F is nf mF · π, and v = mF / mG · b / a is its density
-- by the one under G.  mG is finite π-almost everywhere, and where it is 0
-- so is mF, because F = G E.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearLinearHiddenMeanData (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Bundles using (_⟨$⟩_)
import Data.Rational.Unnormalised.Base as ℚ
import Data.Rational.Unnormalised.Properties as ℚP

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.IntegrableFinite using (module IntegrableFinite)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; *-cong; *-comm; *-assoc;
  *-identityˡ; *-identityʳ; zeroˡ; zeroʳ; ≤-trans; ≤-reflexive; commutativeSemiring)
open Bounded A using (Bnd; finite)
open SubSemiring finite using (Is-0; Is-1)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-map; _≈ᴹ_; mapM; module C)
open SFiniteStrong (lemOf lem₁) using (fixH; ∫ᴹ-σ)
open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale)
open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre)
open SFiniteNorm (lemOf lem₁) using (inv-pos; inv-fin; inv-unique)
open Product (lemOf lem₁) using (cmul)
open CondIID lem₁ using (jointM; ∫-joint; inner)
open MonusAlg lem₁ using (rat-bnd)
open IntegrableFinite lem₁ using (finχ; finχ-in; finχ-out; ∫-fin-cut)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedLog lem₁ using (logN)
open Entropy lem₁ using (densPre; logNH; ∫-dens)
open KLDiv lem₁ using (xlogN-le)
open Cut using (mem; down)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁ using (recH)
open import Stats.Pairs.AverageLemmas lem₁ using (Unit; unit-of; zero-or-unit; null-mul)
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

-- a number with an inverse is positive and finite
unit-inv : ∀ a n → a * n ≈ 1# → Unit a
unit-inv a n h = unit-of pos bd
  where
  pos = let q , _ , 0<q , _ , mq , _ = inv-pos a n h in q , 0<q , mq

  below : ∀ {ρ} r → mem a r → (r ℚ.< ρ) ⊎ (r ℚ.< ρ → ⊥) → (mem a ρ → ⊥) → r ℚ.< ρ
  below r mr (inj₁ lt) no = lt
  below r mr (inj₂ nlt) no = ⊥-elim (no (down a (ℚP.≮⇒≥ nlt) mr))

  bd : BndQ a
  bd = let ρ , no = inv-fin a n h in ρ , λ r mr → below r mr (lemOf lem₁ (r ℚ.< ρ)) no

module _ {Θ Ψ : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) where

  private
    Φ : QBS S
    Φ = _×Q_ S Θ Ψ

    μ : C.Pre (XW Φ)
    μ = jointM {Θ} {Ψ} π ρ

  -- ∫ F (θ , ψ) dρθ(ψ)
  marg : Hom S Φ WQ → Hom S Θ WQ
  marg F = inner {Θ} {Ψ} ρ F

  marg-at : ∀ F θ → map (marg F) ⟨$⟩ θ ≈ ∫ᴹ {Ψ} (map ρ ⟨$⟩ θ) (fixH {Θ} {Ψ} θ F)
  marg-at F θ = ∫ᴹ-σ {Θ} {Ψ} θ (map ρ ⟨$⟩ θ) F

  abstract
    ∫-marg : ∀ F → ∫ᴹ {Φ} μ F ≈ ∫ᴹ {Θ} π (marg F)
    ∫-marg F = ∫-joint {Θ} {Ψ} π ρ F

    -- a function of θ is a constant factor under ρθ
    marg-fst : ∀ F (g : Hom S Θ WQ) θ →
      map (marg (mulH {Φ} F (_∘H_ S g (fstQ S)))) ⟨$⟩ θ ≈ (map (marg F) ⟨$⟩ θ) * (map g ⟨$⟩ θ)
    marg-fst F g θ = trans (marg-at G θ)
      (trans (∫ᴹ-cong {Ψ} q {fixH {Θ} {Ψ} θ G} {mulH {Ψ} (constW {Ψ} c) (fixH {Θ} {Ψ} θ F)} (λ y → *-comm _ _))
        (trans (cmul {Ψ} q c (fixH {Θ} {Ψ} θ F)) (trans (*-cong refl (sym (marg-at F θ))) (*-comm _ _))))
      where
      G : Hom S Φ WQ
      G = mulH {Φ} F (_∘H_ S g (fstQ S))
      c : Cut
      c = map g ⟨$⟩ θ
      q : C.Pre (XW Ψ)
      q = map ρ ⟨$⟩ θ

  -- the marginal of the posterior with likelihood F, normalised by n
  mpost : Hom S Φ WQ → Cut → C.Pre (XW Θ)
  mpost F n = mapM {Φ} {Θ} (fstQ S) (scalePre {Φ} n (reweightPre {Φ} F μ))

  abstract
    ∫-full : ∀ F n (h : Hom S Φ WQ) → ∫ᴹ {Φ} (scalePre {Φ} n (reweightPre {Φ} F μ)) h ≈ n * ∫ᴹ {Φ} μ (mulH {Φ} F h)
    ∫-full F n h = trans (∫ᴹ-scale {Φ} n _ h) (*-cong refl (∫-dens {Φ} μ F h))

    ∫-mpost : ∀ F n (g : Hom S Θ WQ) → ∫ᴹ {Θ} (mpost F n) g ≈ n * ∫ᴹ {Θ} π (mulH {Θ} (marg F) g)
    ∫-mpost F n g = trans (∫ᴹ-map {Φ} {Θ} (fstQ S) (scalePre {Φ} n (reweightPre {Φ} F μ)) g)
      (trans (∫-full F n (_∘H_ S g (fstQ S)))
        (*-cong refl (trans (∫-marg (mulH {Φ} F (_∘H_ S g (fstQ S))))
          (∫ᴹ-cong {Θ} π {marg (mulH {Φ} F (_∘H_ S g (fstQ S)))} {mulH {Θ} (marg F) g} (marg-fst F g)))))

  module Density (F G E : Hom S Φ WQ) (tilt : ∀ z → (map G ⟨$⟩ z) * (map E ⟨$⟩ z) ≈ map F ⟨$⟩ z)
                 (a b nf ng : Cut) (a≈ : a ≈ ∫ᴹ {Φ} μ F) (b≈ : b ≈ ∫ᴹ {Φ} μ G)
                 (a-inv : a * nf ≈ 1#) (b-inv : b * ng ≈ 1#) where

    mF mG v : Hom S Θ WQ
    mF = marg F
    mG = marg G
    v = mulH {Θ} mF (mulH {Θ} (_∘H_ S recH mG) (constW {Θ} (b * recC a)))

    P̄ Q̄ : C.Pre (XW Θ)
    P̄ = mpost F nf
    Q̄ = mpost G ng

    abstract
      nf≈ : recC a ≈ nf
      nf≈ = inv-unique (unit-inv a nf a-inv) a-inv

    private
      abstract
        b-fin : Bnd (∫ᴹ {Θ} π mG)
        b-fin = let ρ₀ , h = unit-inv b ng b-inv
                    k , le = rat-bnd b (proj₁ (bd b ng b-inv) , proj₂ (bd b ng b-inv))
                in k , ≤-trans (≤-reflexive (sym (trans b≈ (∫-marg G)))) le
          where
          bd : ∀ x n → x * n ≈ 1# → BndQ x
          bd x n h = let ρ , no = inv-fin x n h in ρ , λ r mr → below r mr (lemOf lem₁ (r ℚ.< ρ)) no
            where
            below : ∀ {ρ} r → mem x r → (r ℚ.< ρ) ⊎ (r ℚ.< ρ → ⊥) → (mem x ρ → ⊥) → r ℚ.< ρ
            below r mr (inj₁ lt) no = lt
            below r mr (inj₂ nlt) no = ⊥-elim (no (down x (ℚP.≮⇒≥ nlt) mr))

        mF-zero : ∀ θ → map mG ⟨$⟩ θ ≈ 0# → map mF ⟨$⟩ θ ≈ 0#
        mF-zero θ z = trans (marg-at F θ)
          (trans (∫ᴹ-cong {Ψ} q {fixH {Θ} {Ψ} θ F} {mulH {Ψ} (fixH {Θ} {Ψ} θ G) (fixH {Θ} {Ψ} θ E)} (λ y → sym (tilt (θ , y))))
            (null-mul q (fixH {Θ} {Ψ} θ G) (fixH {Θ} {Ψ} θ E) (trans (sym (marg-at G θ)) z)))
          where
          q : C.Pre (XW Ψ)
          q = map ρ ⟨$⟩ θ

        -- to compare two integrals under π, look where mG is 0 and where it is positive and finite
        ae : (f g : Hom S Θ WQ) →
          (∀ θ → Unit (map mG ⟨$⟩ θ) → map f ⟨$⟩ θ ≈ map g ⟨$⟩ θ) →
          (∀ θ → map mF ⟨$⟩ θ ≈ 0# → map f ⟨$⟩ θ ≈ map g ⟨$⟩ θ) →
          ∫ᴹ {Θ} π f ≈ ∫ᴹ {Θ} π g
        ae f g units zeros = trans (sym (∫-fin-cut π mG f b-fin))
          (trans (∫ᴹ-cong {Θ} π {mulH {Θ} (finχ mG) f} {mulH {Θ} (finχ mG) g} pointwise) (∫-fin-cut π mG g b-fin))
          where
          pointwise : ∀ θ → map (mulH {Θ} (finχ mG) f) ⟨$⟩ θ ≈ map (mulH {Θ} (finχ mG) g) ⟨$⟩ θ
          pointwise θ = go (lemOf lem₁ (BndQ (map mG ⟨$⟩ θ)))
            where
            same : BndQ (map mG ⟨$⟩ θ) → map f ⟨$⟩ θ ≈ map g ⟨$⟩ θ
            same bq = [ (λ z → zeros θ (mF-zero θ z)) , units θ ]′
                        (zero-or-unit (map mG ⟨$⟩ θ) (rat-bnd _ bq) bq)

            go : BndQ (map mG ⟨$⟩ θ) ⊎ (BndQ (map mG ⟨$⟩ θ) → ⊥) →
                 map (mulH {Θ} (finχ mG) f) ⟨$⟩ θ ≈ map (mulH {Θ} (finχ mG) g) ⟨$⟩ θ
            go (inj₁ bq) = *-cong refl (same bq)
            go (inj₂ nb) = trans (*-cong (finχ-out mG θ nb) refl)
              (trans (zeroˡ _) (sym (trans (*-cong (finχ-out mG θ nb) refl) (zeroˡ _))))

    abstract
      dens : _≈ᴹ_ {Θ} (densPre {Θ} Q̄ v) P̄
      dens g = trans (∫-dens {Θ} Q̄ v g) (trans (∫-mpost G ng (mulH {Θ} v g))
        (trans (sym (cmul π ng H)) (trans (ae (mulH {Θ} (constW {Θ} ng) H) K units zeros)
          (trans (cmul π nf (mulH {Θ} mF g)) (sym (∫-mpost F nf g))))))
        where
        H K : Hom S Θ WQ
        H = mulH {Θ} mG (mulH {Θ} v g)
        K = mulH {Θ} (constW {Θ} nf) (mulH {Θ} mF g)

        move : ∀ n x y r b′ c z → n * (y * ((x * (r * (b′ * c))) * z)) ≈ ((b′ * n) * (y * r)) * (c * (x * z))
        move n x y r b′ c z = solve 7 (λ n x y r b c z →
          n :* (y :* ((x :* (r :* (b :* c))) :* z)) := ((b :* n) :* (y :* r)) :* (c :* (x :* z))) refl n x y r b′ c z

        units : ∀ θ → Unit (map mG ⟨$⟩ θ) → map (mulH {Θ} (constW {Θ} ng) H) ⟨$⟩ θ ≈ map K ⟨$⟩ θ
        units θ u = trans (move ng (map mF ⟨$⟩ θ) (map mG ⟨$⟩ θ) (recC (map mG ⟨$⟩ θ)) b (recC a) (map g ⟨$⟩ θ))
          (trans (*-cong (trans (*-cong b-inv u) (*-identityˡ _)) refl) (trans (*-identityˡ _) (*-cong nf≈ refl)))

        zeros : ∀ θ → map mF ⟨$⟩ θ ≈ 0# → map (mulH {Θ} (constW {Θ} ng) H) ⟨$⟩ θ ≈ map K ⟨$⟩ θ
        zeros θ z = trans (trans (*-cong refl (trans (*-cong refl (trans (*-cong (trans (*-cong z refl) (zeroˡ _)) refl)
                        (zeroˡ _))) (zeroʳ _))) (zeroʳ _))
          (sym (trans (*-cong refl (trans (*-cong z refl) (zeroˡ _))) (zeroʳ _)))

      Q̄-mass : ∫ᴹ {Θ} Q̄ (constW {Θ} 1#) ≈ 1#
      Q̄-mass = trans (∫-mpost G ng (constW {Θ} 1#))
        (trans (*-cong refl (trans (∫ᴹ-cong {Θ} π {mulH {Θ} mG (constW {Θ} 1#)} {mG} (λ _ → *-identityʳ _))
          (sym (trans b≈ (∫-marg G))))) (trans (*-comm _ _) b-inv))

      -- the negative part of the divergence is at most 1
      neg≤1 : ∫ᴹ {Θ} (densPre {Θ} Q̄ v) (_∘H_ S logNH v) ≤ 1#
      neg≤1 = ≤-trans (≤-reflexive (∫-dens {Θ} Q̄ v (_∘H_ S logNH v)))
        (≤-trans (∫ᴹ-monoX {Θ} Q̄ {mulH {Θ} v (_∘H_ S logNH v)} {constW {Θ} 1#} (λ θ → xlogN-le (map v ⟨$⟩ θ)))
          (≤-reflexive Q̄-mass))
