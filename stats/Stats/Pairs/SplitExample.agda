{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An embedder that loses something: the statement Loses of
-- Stats.Pairs.SplitStatements.
--
--   data        one bit x, under the counting measure on BoolQ
--   pool        one point: the embedder forgets x
--   parameters  two
--   p           the posterior with log-weights 1 if i = x and 0 if not
--   r           the posterior with log-weights 0, 0: the uniform one
--
-- r is the posterior given the pool, as p i (true) + p i (false) = 1 =
-- r i + r i.  E KL(p ‖ r) > 0, so by best-head every head of the pool has
-- a mean divergence of at least that much.
--
-- Degenerate: the pool is a single point, so a head is a single pair of
-- numbers, and the embedder is constant.
--
-- Route: normal-exists normalises both families; the arithmetic is in
-- UAT.Pairs.SplitArithmetic.  It is used for abstract p and r (module
-- Two), so that the normalisers are never unfolded.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.SplitExample (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (1Q)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.XLog using (module XLog)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; +-identityˡ; +-identityʳ;
  distribʳ; ≤-trans; ≤-reflexive; ≤-+ʳ)
open Bounded A using (Bnd; Sg; _≃_; _+S_; -S_; 0S; 1S; finite; mk≃)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SignedExpect lem₁ using (bnd≈)
open SignedLog lem₁ using (PosQ)
open SignedOrderTotal lem₁ using (_<S_; ≤S-intro; ≤S-stable)
open XLog lem₁ using (nonpos)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open BoolOn S using (BoolQ; trueQ; falseQ; constQ; ifQ)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)
open _⊑_ using (ap)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (refl to refl-S; sym to sym-S; trans to trans-S;
  +-cong to +S-cong; -‿cong to -S-cong; +-identityˡ to +S-identityˡ)

import UAT.Pairs.SplitStatements F L isNaturalExp as Alg
open import UAT.Pairs.SmallStatements F L isNaturalExp using (ExpSquare)
open import UAT.Pairs.SplitArithmetic F L isNaturalExp using (Model; swap; positive)

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; ft; val; κᵗ)
  renaming (val-κ to valᵗ-κ)
open import Stats.Pairs.LossBase lem₁ using (Val; val-+; val-≃; exp-square-F)
open import Stats.Pairs.SplitStatements lem₁
open import Stats.Pairs.SplitParts lem₁ using (val-inj; val-exp)
open import Stats.Pairs.Split lem₁ using (normal-exists; kl-exists; best-head)

private
  expsq : ExpSquare
  expsq t h = exp-square-F t (≤S-stable h)

  -- a signed number with a positive value has a positive [0, ∞] value
  val-pos : ∀ {s c} → Val s c → 0S <S s → PosQ c
  val-pos {s} {c} v 0<s = decide (lemOf lem₁ (PosQ c))
    where
    decide : PosQ c ⊎ (PosQ c → ⊥) → PosQ c
    decide (inj₁ p) = p
    decide (inj₂ np) = ⊥-elim (0<s (≤S-intro {s} {0S} below))
      where
      below : pos s + 0# ≤ 0# + neg s
      below = ≤-trans (≤-reflexive (trans (+-identityʳ _) v))
        (≤-trans (≤-reflexive (+-cong (OmegaSemiring.≤-antisym A (nonpos c np) (OmegaSemiring.0-least A)) refl))
          (≤-reflexive refl))

  T : Hom S BoolQ (1Q S)
  T = constQ {BoolQ} {1Q S} tt

  P : C.Pre (XW BoolQ)
  P = pairPrior {BoolQ} trueQ falseQ

  P-finite : Finite {2} T P
  P-finite = bnd≈ {BoolQ} (∫-pairPrior {BoolQ} trueQ falseQ (constW {BoolQ} 1#)) (Is-+ Is-1 Is-1)

  -- the log-weights 1 if i = x, and 0 if not
  b : Logs {2} BoolQ
  b zero    = ft (ifQ {WQ} 1# 0# , constW {BoolQ} 0#) λ { (inj₁ _) → Is-1 , Is-0 ; (inj₂ _) → Is-0 , Is-0 }
  b (suc _) = ft (ifQ {WQ} 0# 1# , constW {BoolQ} 0#) λ { (inj₁ _) → Is-0 , Is-0 ; (inj₂ _) → Is-1 , Is-0 }

  b-zero-true : val (b zero) trueQ ≃ 1S
  b-zero-true = mk≃ 0# Is-0 refl

  b-one-true : val (b (suc zero)) trueQ ≃ 0S
  b-one-true = mk≃ 0# Is-0 refl

  b-zero-false : val (b zero) falseQ ≃ 0S
  b-zero-false = mk≃ 0# Is-0 refl

  b-one-false : val (b (suc zero)) falseQ ≃ 1S
  b-one-false = mk≃ 0# Is-0 refl

  c : Logs {2} (1Q S)
  c _ = κᵗ 0S

  module Two (p : Logs {2} BoolQ) (Dp : Density {2} {BoolQ} p)
             (u : FT BoolQ) (p-is : ∀ i y → val (p i) y ≃ (val (b i) y +S (-S val u y)))
             (r : Logs {2} (1Q S)) (Dr : Density {2} {1Q S} r)
             (v : FT (1Q S)) (r-is : ∀ i y → val (r i) y ≃ (val (c i) y +S (-S val v y))) where

    private
      at : ∀ i y {z} → val (b i) y ≃ z → val (p i) y ≃ (z +S (-S val u y))
      at i y e = trans-S (p-is i y) (+S-cong e refl-S)

      zero-at : ∀ i y {w : Sg} → val (b i) y ≃ 0S → w ≃ val u y → val (p i) y ≃ (-S w)
      zero-at i y e refl-w = trans-S (at i y e) (trans-S (+S-identityˡ _) (-S-cong (sym-S refl-w)))

      r-val : ∀ i → val (r i) tt ≃ (-S val v tt)
      r-val i = trans-S (r-is i tt) (trans-S (+S-cong (valᵗ-κ {1Q S} 0S tt) refl-S) (+S-identityˡ _))

    model : Model (at-point {2} {BoolQ} p trueQ) (at-point {2} {BoolQ} p falseQ) (at-point {2} {1Q S} r tt)
              (val u trueQ) (val u falseQ) (val v tt)
    model = record
      { p₀ = at zero trueQ b-zero-true
      ; p₁ = zero-at (suc zero) trueQ b-one-true refl-S
      ; q₀ = zero-at zero falseQ b-zero-false refl-S
      ; q₁ = at (suc zero) falseQ b-one-false
      ; r₀ = r-val zero
      ; r₁ = r-val (suc zero)
      ; mass-p = Dp trueQ
      ; mass-q = Dp falseQ
      ; mass-r = Dr tt
      }

    post : PoolPosterior {2} T P p r
    post i g = trans (∫-pairPrior {BoolQ} trueQ falseQ (mulH {BoolQ} (weight {2} {BoolQ} p i) (_∘H_ S g T)))
      (trans (sym (distribʳ G (W (p i) trueQ) (W (p i) falseQ)))
        (trans (OmegaSemiring.*-cong A same refl)
          (trans (distribʳ G (W (pull {2} T r i) trueQ) (W (pull {2} T r i) falseQ))
            (sym (∫-pairPrior {BoolQ} trueQ falseQ
                   (mulH {BoolQ} (weight {2} {BoolQ} (pull {2} T r) i) (_∘H_ S g T)))))))
      where
      W : FT BoolQ → Pt BoolQ → Cut
      W f x = map (weight {1} {BoolQ} (λ _ → f) zero) ⟨$⟩ x
      G : Cut
      G = map g ⟨$⟩ tt
      a a′ e : Sg
      a  = val (p i) trueQ
      a′ = val (p i) falseQ
      e  = val (r i) tt
      same : W (p i) trueQ + W (p i) falseQ ≈ W (pull {2} T r i) trueQ + W (pull {2} T r i) falseQ
      same = val-inj {expS e +S expS e}
        (val-≃ {s = expS a +S expS a′} {t = expS e +S expS e} (swap model i)
           (val-+ {expS a} {expS a′} (val-exp a) (val-exp a′)))
        (val-+ {expS e} {expS e} (val-exp e) (val-exp e))

    kpr = kl-exists {2} BoolQ p (pull {2} T r) Dp (λ x → Dr tt)

    loses : PosQ (∫ᴹ {BoolQ} P (proj₁ kpr))
    loses =
      let q , 0<q , m = here
      in q , 0<q , ap (≤-trans ≤-+ʳ (≤-reflexive (sym (∫-pairPrior {BoolQ} trueQ falseQ (proj₁ kpr))))) q m
      where
      here : PosQ (map (proj₁ kpr) ⟨$⟩ trueQ)
      here = val-pos {Alg.kl (at-point {2} {BoolQ} p trueQ) (at-point {2} {1Q S} r tt)}
        (proj₂ kpr trueQ) (positive model expsq)

    result : Loses
    result = BoolQ , 1Q S , T , P , p , r , proj₁ kpr ,
      (P-finite , Dp , Dr , post , proj₂ kpr , loses ,
       λ q Dq kpq K → best-head {2} T P P-finite p r Dp Dr post (proj₁ kpr) (proj₂ kpr) q Dq kpq K)

loses : Loses
loses = Two.result (proj₁ np) (proj₁ (proj₂ np)) (proj₁ (proj₂ (proj₂ np))) (proj₂ (proj₂ (proj₂ np)))
                   (proj₁ nr) (proj₁ (proj₂ nr)) (proj₁ (proj₂ (proj₂ nr))) (proj₂ (proj₂ (proj₂ nr)))
  where
  np = normal-exists {2} BoolQ zero b
  nr = normal-exists {2} (1Q S) zero c
