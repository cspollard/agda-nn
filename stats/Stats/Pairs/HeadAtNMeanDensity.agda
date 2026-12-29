{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The density of the posterior given the pool by U
-- (Stats.Pairs.HeadAtNMean), over variables.  U is the law with density
-- σ ∘ G by M and R that with density r ∘ G, P has a density v by U, and
-- P and R have the same image under G.  Then r / σ is the density of R
-- by U: where σ = ∞ the measure M is null, as U has mass 1, and where
-- σ = 0 the measure P is null, so r = 0 there.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HeadAtNMeanDensity (lem₁ : LEM₁) where

open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; mk⊑; _⊑_; module _⊑_; infC)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.IntegrableFinite using (module IntegrableFinite)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-assoc;
  *-identityˡ; *-identityʳ; zeroˡ; zeroʳ; +-identityˡ; +-identityʳ; ≤-trans; ≤-reflexive; *-mono;
  commutativeSemiring)
open Bounded A using (Bnd; Sg; _+S_; _*S_; 1S; finite; nat; signedRing)
open SubSemiring finite using (Is-1)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-map; _≈ᴹ_; mapM; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open MonusAlg lem₁ using (rat-bnd)
open IntegrableFinite lem₁ using (finχ; finχ-in; finχ-out; zero-of; ∫-fin-cut)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open ExpWeight lem₁ using (atSg)
open Entropy lem₁ using (densPre; ∫-dens)
open KLDiv lem₁ using (KLInt; KL)
open SignedInf lem₁ using (_≤∞_; _+∞_; ι∞; mk≤∞; ≃∞-refl; ≤∞-refl; ≤∞-trans; +∞-mono)
open SignedOrderTotal lem₁ using (_≤S_; mk≤S)
open EmbeddingSizeStatements lem₁ using (Separated)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁ using (recH)
open import Stats.Pairs.AverageLemmas lem₁ using (Unit; zero-or-unit; null-mul)
open import Stats.Pairs.HeadAtNStatements lem₁ using (IsDensity; Mass₁; SameImage)
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

private
  module Ratio-σ {Y : QBS S} (M : C.Pre (XW Y)) (σ r g : Hom S Y WQ)
    (mass : ∫ᴹ {Y} M σ ≈ 1#)
    (null : ∫ᴹ {Y} M (mulH {Y} (finχ (mulH {Y} (constW {Y} infC) σ)) r) ≈ 0#) where

    u′ : Hom S Y WQ
    u′ = mulH {Y} r (_∘H_ S recH σ)

    private
      χ χ₀ rest : Hom S Y WQ
      χ = finχ σ
      χ₀ = finχ (mulH {Y} (constW {Y} infC) σ)
      rest = mulH {Y} (mulH {Y} χ₀ r) g

      σ-zero : ∀ y → BndQ (infC * (map σ ⟨$⟩ y)) → map σ ⟨$⟩ y ≈ 0#
      σ-zero y b = let k , le = rat-bnd _ b
                       t = map σ ⟨$⟩ y
                   in zero-of t k (λ j → ≤-trans (≤-reflexive (*-comm (nat j) t))
                        (≤-trans (*-mono t (mk⊑ (λ _ _ → _))) (≤-trans (≤-reflexive (*-comm t infC)) le)))

      σχ₀ : ∀ y → (map σ ⟨$⟩ y) * (map χ₀ ⟨$⟩ y) ≈ 0#
      σχ₀ y = go (lemOf lem₁ (BndQ (infC * (map σ ⟨$⟩ y))))
        where
        go : BndQ (infC * (map σ ⟨$⟩ y)) ⊎ (BndQ (infC * (map σ ⟨$⟩ y)) → ⊥) → (map σ ⟨$⟩ y) * (map χ₀ ⟨$⟩ y) ≈ 0#
        go (inj₁ b) = trans (*-cong (σ-zero y b) refl) (zeroˡ _)
        go (inj₂ nb) = trans (*-cong refl (finχ-out (mulH {Y} (constW {Y} infC) σ) y nb)) (zeroʳ _)

      χ₀-one : ∀ y → map σ ⟨$⟩ y ≈ 0# → map χ₀ ⟨$⟩ y ≈ 1#
      χ₀-one y z = finχ-in (mulH {Y} (constW {Y} infC) σ) y
        (bnd0 (trans (*-cong refl z) (zeroʳ infC)))
        where
        bnd0 : ∀ {t} → t ≈ 0# → BndQ t
        bnd0 e = _ , λ q mq → _⊑_.ap (proj₁ e) q mq

      pointwise : ∀ y → map (mulH {Y} χ (mulH {Y} r g)) ⟨$⟩ y ≈
        map (addX {Y} (mulH {Y} χ (mulH {Y} σ (mulH {Y} u′ g))) (mulH {Y} χ rest)) ⟨$⟩ y
      pointwise y = go (lemOf lem₁ (BndQ (map σ ⟨$⟩ y)))
        where
        s₀ c₀ r₀ g₀ χv : Cut
        s₀ = map σ ⟨$⟩ y
        c₀ = map χ₀ ⟨$⟩ y
        r₀ = map r ⟨$⟩ y
        g₀ = map g ⟨$⟩ y
        χv = map χ ⟨$⟩ y

        Goal : Set₁
        Goal = χv * (r₀ * g₀) ≈ χv * (s₀ * ((r₀ * recC s₀) * g₀)) + χv * ((c₀ * r₀) * g₀)

        inner : r₀ * g₀ ≈ s₀ * ((r₀ * recC s₀) * g₀) + (c₀ * r₀) * g₀ → Goal
        inner e = trans (*-cong refl e) (solve 3 (λ c a b → c :* (a :+ b) := c :* a :+ c :* b) refl χv
          (s₀ * ((r₀ * recC s₀) * g₀)) ((c₀ * r₀) * g₀))

        cases : (s₀ ≈ 0#) ⊎ Unit s₀ → r₀ * g₀ ≈ s₀ * ((r₀ * recC s₀) * g₀) + (c₀ * r₀) * g₀
        cases (inj₁ z) = sym (trans (+-cong (trans (*-cong z refl) (zeroˡ _))
          (trans (*-cong (trans (*-cong (χ₀-one y z) refl) (*-identityˡ _)) refl) refl)) (+-identityˡ _))
        cases (inj₂ un) = sym (trans (+-cong first (trans (*-cong (trans (*-cong c0 refl) (zeroˡ _)) refl) (zeroˡ _)))
          (+-identityʳ _))
          where
          first : s₀ * ((r₀ * recC s₀) * g₀) ≈ r₀ * g₀
          first = trans (solve 4 (λ s r t g → s :* ((r :* t) :* g) := (s :* t) :* (r :* g)) refl s₀ r₀ (recC s₀) g₀)
            (trans (*-cong un refl) (*-identityˡ _))
          c0 : c₀ ≈ 0#
          c0 = trans (sym (*-identityˡ _)) (trans (*-cong (sym un) refl)
            (trans (solve 3 (λ s t c → (s :* t) :* c := (s :* c) :* t) refl s₀ (recC s₀) c₀)
              (trans (*-cong (σχ₀ y) refl) (zeroˡ _))))

        go : BndQ s₀ ⊎ (BndQ s₀ → ⊥) → Goal
        go (inj₁ b) = inner (cases (zero-or-unit s₀ (rat-bnd _ b) b))
        go (inj₂ nb) = trans (trans (*-cong (finχ-out σ y nb) refl) (zeroˡ _))
          (sym (trans (+-cong (trans (*-cong (finχ-out σ y nb) refl) (zeroˡ _))
                              (trans (*-cong (finχ-out σ y nb) refl) (zeroˡ _))) (+-identityˡ _)))

    abstract
      same : ∫ᴹ {Y} M (mulH {Y} σ (mulH {Y} u′ g)) ≈ ∫ᴹ {Y} M (mulH {Y} r g)
      same = sym (trans (sym (∫-fin-cut M σ (mulH {Y} r g) σ-bnd))
        (trans (∫ᴹ-cong {Y} M {mulH {Y} χ (mulH {Y} r g)}
                  {addX {Y} (mulH {Y} χ (mulH {Y} σ (mulH {Y} u′ g))) (mulH {Y} χ rest)} pointwise)
          (trans (∫ᴹ-addX {Y} M (mulH {Y} χ (mulH {Y} σ (mulH {Y} u′ g))) (mulH {Y} χ rest))
            (trans (+-cong (∫-fin-cut M σ (mulH {Y} σ (mulH {Y} u′ g)) σ-bnd)
                      (trans (∫-fin-cut M σ rest σ-bnd) (null-mul M (mulH {Y} χ₀ r) g null)))
              (+-identityʳ _)))))
        where
        σ-bnd : Bnd (∫ᴹ {Y} M σ)
        σ-bnd = let k , h = Is-1 in k , ≤-trans (≤-reflexive mass) h


module _ {Y Z : QBS S} (G : Hom S Y Z) (M P R U : C.Pre (XW Y)) (σ r : Hom S Z WQ) (v : Hom S Y WQ)
  (U-val : ∀ g → ∫ᴹ {Y} U g ≈ ∫ᴹ {Y} M (mulH {Y} (_∘H_ S σ G) g))
  (R-val : ∀ g → ∫ᴹ {Y} R g ≈ ∫ᴹ {Y} M (mulH {Y} (_∘H_ S r G) g))
  (P-val : ∀ g → ∫ᴹ {Y} P g ≈ ∫ᴹ {Y} U (mulH {Y} v g))
  (U-mass : Mass₁ {Y} U) (image : SameImage {Y} {Z} G P R) where

  private
    σw rw : Hom S Y WQ
    σw = _∘H_ S σ G
    rw = _∘H_ S r G

    u : Hom S Z WQ
    u = mulH {Z} r (_∘H_ S recH σ)

    σ-mass : ∫ᴹ {Y} M σw ≈ 1#
    σ-mass = trans (∫ᴹ-cong {Y} M {σw} {mulH {Y} σw (constW {Y} 1#)} (λ _ → sym (*-identityʳ _)))
      (trans (sym (U-val (constW {Y} 1#))) U-mass)

    χz : Hom S Z WQ
    χz = finχ (mulH {Z} (constW {Z} infC) σ)

    χw : Hom S Y WQ
    χw = finχ (mulH {Y} (constW {Y} infC) σw)

    abstract
      r-null : ∫ᴹ {Y} M (mulH {Y} χw rw) ≈ 0#
      r-null = trans (∫ᴹ-cong {Y} M {mulH {Y} χw rw} {mulH {Y} rw (_∘H_ S χz G)} (λ _ → *-comm _ _))
        (trans (sym (R-val (_∘H_ S χz G)))
          (trans (sym (∫ᴹ-map {Y} {Z} G R χz)) (trans (sym (image χz))
            (trans (∫ᴹ-map {Y} {Z} G P χz) (trans (P-val (_∘H_ S χz G))
              (trans (U-val (mulH {Y} v (_∘H_ S χz G))) zero))))))
        where
        vχ : Hom S Y WQ
        vχ = mulH {Y} v (_∘H_ S χz G)

        σχ : ∀ y → (map σw ⟨$⟩ y) * (map χw ⟨$⟩ y) ≈ 0#
        σχ y = go (lemOf lem₁ (BndQ (infC * (map σw ⟨$⟩ y))))
          where
          go : BndQ (infC * (map σw ⟨$⟩ y)) ⊎ (BndQ (infC * (map σw ⟨$⟩ y)) → ⊥) →
               (map σw ⟨$⟩ y) * (map χw ⟨$⟩ y) ≈ 0#
          go (inj₁ bq) = let n , le = rat-bnd _ bq
                             s₀ = map σw ⟨$⟩ y
                         in trans (*-cong (zero-of s₀ n (λ m → ≤-trans (≤-reflexive (*-comm (nat m) s₀))
                                (≤-trans (*-mono s₀ (mk⊑ (λ _ _ → _))) (≤-trans (≤-reflexive (*-comm s₀ infC)) le)))) refl)
                              (zeroˡ _)
          go (inj₂ nb) = trans (*-cong refl (finχ-out (mulH {Y} (constW {Y} infC) σw) y nb)) (zeroʳ _)

        zero : ∫ᴹ {Y} M (mulH {Y} σw vχ) ≈ 0#
        zero = trans (∫ᴹ-cong {Y} M {mulH {Y} σw vχ} {mulH {Y} (constW {Y} 0#) vχ} (λ y →
            trans (solve 3 (λ s v c → s :* (v :* c) := (s :* c) :* v) refl
                     (map σw ⟨$⟩ y) (map v ⟨$⟩ y) (map χw ⟨$⟩ y))
              (trans (*-cong (σχ y) refl) (trans (zeroˡ _) (sym (zeroˡ _))))))
          (trans (cmul M 0# vχ) (zeroˡ _))

  pool-density : IsDensity {Y} R U (_∘H_ S u G)
  pool-density g = trans (∫-dens {Y} U (_∘H_ S u G) g)
    (trans (U-val (mulH {Y} (_∘H_ S u G) g))
      (trans (∫ᴹ-cong {Y} M {mulH {Y} σw (mulH {Y} (_∘H_ S u G) g)}
                {mulH {Y} σw (mulH {Y} (Ratio-σ.u′ M σw rw g σ-mass r-null) g)} (λ _ → refl))
        (trans (Ratio-σ.same M σw rw g σ-mass r-null) (sym (R-val g)))))
