{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Posteriors on finitely many parameters.  Each proof has the type of the
-- same name in Stats.Pairs.SmallStatements:
--
--   evidence       every finite family of log-weights has a log-evidence:
--                  the logarithm of Σ e^{a}
--   kl-measurable  KL (true posterior ‖ head's posterior) is a measurable
--                  function on the space of pairs
--   log-evidence   the same with no model (used by Stats.Pairs.HiddenLoss)
--   klOf-mean      klOf is the mean it abbreviates, as an equation to
--                  substitute with (used by SmallExamplePair)
--
-- So the hypotheses of SmallLoss that speak of all log-evidences are not
-- empty, and the loss has a mean.
--
-- Route.  u x = log Σ e^{Aᵗ i x} is measurable, and the divergence is a
-- finite sum of products of such functions.  It is ≥ 0 (Gibbs), so it is
-- its own positive part.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.SmallPosterior (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
import Relation.Binary.PropositionalEquality.Core as Eq
open Eq using (_≡_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-identityˡ;
  *-identityʳ; +-identityˡ; ≤-trans; ≤-reflexive; ≤-+ʳ; +-comm)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; finite; mk≃)
open Sg
open SubSemiring finite using (Is-0)
open Weights (lemOf lem₁) using (WQ)
open SgLinAlg (Bounded.signedRing A) using (Vec)
open ExpWeight lem₁ using (expW; expWT; expW-cong; expW-pos; expW-fin)
open import QBS.Analysis.NegExp using (module NegExp)
open NegExp (lemOf lem₁) using (negExp-zero)
open Entropy lem₁ using (logT; logPH)
open SignedLog lem₁ using (PosQ; logP; logN; logS; logP-ge; logP-le; logN-ge; logN-le; logP-fin; logN-fin)
open SignedTest lem₁ using (SgT; posT; FinT; fromW)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-stable)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open MonusAlg lem₁ using (cut-total)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)
open _⊑_ using (ap)

open import QBS.Analysis.ExpLower using (expC-zero)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using () renaming (exp-cong to expS-cong)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; refl to refl-S; sym to sym-S; trans to trans-S;
  +-cong to +S-cong; *-cong to *S-cong; -‿cong to -S-cong; ≤-respʳ-≈ to ≤F-respʳ)

open import UAT.Pairs.SmallStatements F L isNaturalExp
  using (sumᶠ; mean; Normalises; posterior; logodds)
open import UAT.Pairs.SmallSquare F L isNaturalExp using (sum-cong; exp-normalises; unique; posteriors; gibbs)

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; ft; test; fin; val; _⊕ᵗ_; _⊗ᵗ_; negᵗ; κᵗ)
  renaming (val-+ to valᵗ-+; val-* to valᵗ-*; val-- to valᵗ--; val-κ to valᵗ-κ)
open import Stats.Pairs.LossBase lem₁ using (val-≃; nn-val)
open import Stats.Pairs.SmallStatements lem₁

private

  PosQ-mono : ∀ {x y} → x ≤ y → PosQ x → PosQ y
  PosQ-mono le (r , 0<r , mr) = r , 0<r , ap le r mr

-- e^{log z} = z, for a positive bounded z
abstract
  exp-log : ∀ (z : Cut) (pz : PosQ z) (bz : Bnd z) → expW (logS z pz (bnd-rat z bz)) ≈ z
  exp-log z pz bz = split (cut-total z 1#)
    where
    bq : BndQ z
    bq = bnd-rat z bz

    u : Sg
    u = logS z pz bq

    split : (z ≤ 1#) ⊎ (1# ≤ z) → expW u ≈ z
    split (inj₂ big) = trans (expW-cong {u} {v} (mk≃ 0# Is-0 (+-cong (+-cong refl (sym (logN-ge z big))) refl))) v≈
      where
      v : Sg
      v = record { pos = logP z ; neg = 0# ; pos-fin = logP-fin z bq ; neg-fin = Is-0 }
      v≈ : expW v ≈ z
      v≈ = trans (*-cong refl negExp-zero) (trans (*-identityʳ _) (logP-ge z big bq))
    split (inj₁ small) = trans (expW-cong {u} {v} (mk≃ 0# Is-0 (+-cong (+-cong (logP-le z small) refl) refl))) v≈
      where
      v : Sg
      v = record { pos = 0# ; neg = logN z ; pos-fin = Is-0 ; neg-fin = logN-fin z pz }
      v≈ : expW v ≈ z
      v≈ = trans (*-cong (expC-zero (lemOf lem₁)) refl) (trans (*-identityˡ _) (logN-le z pz small))

private
  -- the parts of a sum of exponentials
  neg-sum : ∀ {n} (a : Fin n → Sg) → neg (sumᶠ (λ i → expS (a i))) ≈ 0#
  neg-sum {zero}  a = refl
  neg-sum {suc n} a = trans (+-cong refl (neg-sum (λ i → a (suc i)))) (+-identityˡ 0#)

  pos-term : ∀ {n} (a : Fin n → Sg) i → expW (a i) ≤ pos (sumᶠ (λ j → expS (a j)))
  pos-term a zero    = ≤-trans (≤-+ʳ {expW (a zero)}) (≤-reflexive refl)
  pos-term a (suc i) = ≤-trans (pos-term (λ j → a (suc j)) i)
    (≤-trans (≤-+ʳ {pos (sumᶠ (λ j → expS (a (suc j))))} {expW (a zero)}) (≤-reflexive (+-comm _ _)))

  sum-positive : ∀ {n} (a : Fin n → Sg) → Fin n → PosQ (pos (sumᶠ (λ i → expS (a i))))
  sum-positive a i = PosQ-mono (pos-term a i) (expW-pos (a i))

  -- so the logarithm of the sum normalises
  log-normalises : ∀ {n} (a : Fin n → Sg) (z : Sg) → z ≃ sumᶠ (λ i → expS (a i)) →
    (pz : PosQ (pos z)) → neg z ≈ 0# → Normalises a (logS (pos z) pz (bnd-rat (pos z) (pos-fin z)))
  log-normalises a z is-sum pz nz = exp-normalises a u (trans-S (sym-S is-sum) (sym-S e≃))
    where
    u : Sg
    u = logS (pos z) pz (bnd-rat (pos z) (pos-fin z))
    e≃ : expS u ≃ z
    e≃ = mk≃ 0# Is-0 (+-cong (+-cong (exp-log (pos z) pz (pos-fin z)) nz) refl)

log-evidence : ∀ {n} (a : Fin n → Sg) → Fin n → Σ[ u ∈ Sg ] Normalises a u
log-evidence a i₀ = _ , log-normalises a (sumᶠ (λ i → expS (a i))) refl-S (sum-positive a i₀) (neg-sum a)

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin′ : ∀ x → FinT (s x))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg) where

  -- klOf spelled out, to be used by subst: at a concrete model Agda would
  -- otherwise unfold the signed numbers to see that the two sides agree
  abstract
    klOf-mean : ∀ x₁ x₂ u v → klOf s fin′ d′ tω θ₀ h hfin θs α x₁ x₂ u v ≡
      mean (posterior (truth s fin′ d′ tω θ₀ h hfin θs α x₁ x₂) u)
           (logodds (truth s fin′ d′ tω θ₀ h hfin θs α x₁ x₂) u (guess s fin′ d′ tω θ₀ h hfin θs α x₁ x₂) v)
    klOf-mean x₁ x₂ u v = Eq.refl

  evidence : Evidence s fin′ d′ tω θ₀ h hfin θs α
  evidence = log-evidence

  module _ (𝒳 : QBS S) (x₁ x₂ : Pt 𝒳 → D)
           (Aᵗ Bᵗ : Fin n → SgT 𝒳) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i)) where

    private
      expᵗ : FT 𝒳 → FT 𝒳
      expᵗ f = ft (fromW (expWT (test f))) (λ x → expW-fin (val f x) , Is-0)

      val-exp : ∀ f x → val (expᵗ f) x ≃ expS (val f x)
      val-exp f x = mk≃ 0# Is-0 refl

      Σᵗ : ∀ {k} → (Fin k → FT 𝒳) → FT 𝒳
      Σᵗ {zero}  g = κᵗ 0S
      Σᵗ {suc k} g = g zero ⊕ᵗ Σᵗ (λ i → g (suc i))

      val-Σ : ∀ {k} (g : Fin k → FT 𝒳) x → val (Σᵗ g) x ≃ sumᶠ (λ i → val (g i) x)
      val-Σ {zero}  g x = valᵗ-κ 0S x
      val-Σ {suc k} g x = trans-S (valᵗ-+ (g zero) (Σᵗ (λ i → g (suc i))) x)
                            (+S-cong refl-S (val-Σ (λ i → g (suc i)) x))

    -- log Σ e^{Cᵗ i x}
    module Log (i₀ : Fin n) (Cᵗ : Fin n → SgT 𝒳) (finC : ∀ i → FinT (Cᵗ i)) where

      C : Fin n → FT 𝒳
      C i = ft (Cᵗ i) (finC i)

      Z : FT 𝒳
      Z = Σᵗ (λ i → expᵗ (C i))

      Z-val : ∀ x → val Z x ≃ sumᶠ (λ i → expS (val (C i) x))
      Z-val x = trans-S (val-Σ (λ i → expᵗ (C i)) x) (sum-cong (λ i → val-exp (C i) x))

      private
        -- the parts of Z, computed
        Z-pos : ∀ {k} (g : Fin k → FT 𝒳) x →
          pos (val (Σᵗ (λ i → expᵗ (g i))) x) ≈ pos (sumᶠ (λ i → expS (val (g i) x)))
        Z-pos {zero}  g x = refl
        Z-pos {suc k} g x = +-cong refl (Z-pos (λ i → g (suc i)) x)

        Z-neg : ∀ {k} (g : Fin k → FT 𝒳) x → neg (val (Σᵗ (λ i → expᵗ (g i))) x) ≈ 0#
        Z-neg {zero}  g x = refl
        Z-neg {suc k} g x = trans (+-cong refl (Z-neg (λ i → g (suc i)) x)) (+-identityˡ 0#)

        positive : ∀ x → PosQ (pos (val Z x))
        positive x = PosQ-mono (≤-reflexive (sym (Z-pos C x))) (sum-positive (λ i → val (C i) x) i₀)

        W : Hom S 𝒳 WQ
        W = posT (test Z)

      u : FT 𝒳
      u = ft (logT W) (λ x → logP-fin (pos (val Z x)) (bnd-rat _ (pos-fin (val Z x))) ,
                             logN-fin (pos (val Z x)) (positive x))

      normalises : ∀ x → Normalises (λ i → val (C i) x) (val u x)
      normalises x = exp-normalises (λ i → val (C i) x) (val u x)
        (trans-S (sym-S (Z-val x)) (sym-S e≃))
        where
        e≃ : expS (val u x) ≃ val Z x
        e≃ = mk≃ 0# Is-0 (+-cong (+-cong
               (trans (expW-cong {val u x} {logS (pos (val Z x)) (positive x) (bnd-rat _ (pos-fin (val Z x)))}
                          (mk≃ 0# Is-0 refl))
                      (exp-log (pos (val Z x)) (positive x) (pos-fin (val Z x))))
               (Z-neg C x)) refl)

    kl-measurable : KLMeasurable s fin′ d′ tω θ₀ h hfin θs α 𝒳 x₁ x₂ Aᵗ Bᵗ finA finB
    kl-measurable i₀ (A-is , B-is) = kl , kl-is
      where
      module T = Log i₀ Aᵗ finA
      module G = Log i₀ Bᵗ finB

      lᵗ pᵗ : Fin n → FT 𝒳
      lᵗ i = (T.C i ⊕ᵗ negᵗ T.u) ⊕ᵗ negᵗ (G.C i ⊕ᵗ negᵗ G.u)
      pᵗ i = expᵗ (T.C i ⊕ᵗ negᵗ T.u)

      meanᵗ : FT 𝒳
      meanᵗ = Σᵗ (λ i → pᵗ i ⊗ᵗ lᵗ i)

      kl : Hom S 𝒳 WQ
      kl = _∘H_ S logPH (expWT (test meanᵗ))

      kl-is : KLIs s fin′ d′ tω θ₀ h hfin θs α 𝒳 x₁ x₂ Aᵗ Bᵗ finA finB kl
      kl-is x u v hu hv = val-≃ {val meanᵗ x} {mean (posterior a u) (logodds a u b v)} same
                            (nn-val (val meanᵗ x) nonneg)
        where
        a b : Fin n → Sg
        a = truth s fin′ d′ tω θ₀ h hfin θs α (x₁ x) (x₂ x)
        b = guess s fin′ d′ tω θ₀ h hfin θs α (x₁ x) (x₂ x)

        u₀ v₀ : Sg
        u₀ = val T.u x
        v₀ = val G.u x

        normal : ∀ (c : Fin n → Sg) (e : Fin n → Sg) w → (∀ i → e i ≃ c i) → Normalises e w → Normalises c w
        normal c e w same hw = trans-S (sum-cong (λ i → expS-cong (+S-cong (sym-S (same i)) refl-S))) hw

        u≃ : u ≃ u₀
        u≃ = unique a u u₀ hu (normal a (λ i → val (T.C i) x) u₀ (λ i → A-is i x) (T.normalises x))

        v≃ : v ≃ v₀
        v≃ = unique b v v₀ hv (normal b (λ i → val (G.C i) x) v₀ (λ i → B-is i x) (G.normalises x))

        shifted : ∀ i → val (T.C i ⊕ᵗ negᵗ T.u) x ≃ (a i +S (-S u))
        shifted i = trans-S (valᵗ-+ (T.C i) (negᵗ T.u) x)
          (+S-cong (A-is i x) (trans-S (valᵗ-- T.u x) (-S-cong (sym-S u≃))))

        shifted′ : ∀ i → val (G.C i ⊕ᵗ negᵗ G.u) x ≃ (b i +S (-S v))
        shifted′ i = trans-S (valᵗ-+ (G.C i) (negᵗ G.u) x)
          (+S-cong (B-is i x) (trans-S (valᵗ-- G.u x) (-S-cong (sym-S v≃))))

        same : val meanᵗ x ≃ mean (posterior a u) (logodds a u b v)
        same = trans-S (val-Σ (λ i → pᵗ i ⊗ᵗ lᵗ i) x) (sum-cong term)
          where
          term : ∀ i → val (pᵗ i ⊗ᵗ lᵗ i) x ≃ (posterior a u i *S logodds a u b v i)
          term i = trans-S (valᵗ-* (pᵗ i) (lᵗ i) x) (*S-cong
            (trans-S (val-exp (T.C i ⊕ᵗ negᵗ T.u) x) (expS-cong (shifted i)))
            (trans-S (valᵗ-+ (T.C i ⊕ᵗ negᵗ T.u) (negᵗ (G.C i ⊕ᵗ negᵗ G.u)) x)
              (+S-cong (shifted i) (trans-S (valᵗ-- (G.C i ⊕ᵗ negᵗ G.u) x) (-S-cong (shifted′ i))))))

        nonneg : 0S ≤S val meanᵗ x
        nonneg = ≤S-stable (≤F-respʳ (sym-S same) (gibbs _ _ (posteriors a b u v hu hv)))
