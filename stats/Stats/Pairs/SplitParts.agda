{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Used by Stats.Pairs.Split: values, sums and positive parts, and the two
-- existence statements of Stats.Pairs.SplitStatements:
--
--   normal-exists   every family of log-weights can be normalised: u = log Σ e^{b}
--   kl-exists       the KL divergence of two densities is a measurable function
--
--   val-inj, val-same   a signed number has one value in [0, ∞], and two
--                   with the same value are equal
--   val-sum, ΣH     a finite sum of values is the value of the finite sum of
--                   morphisms; ∫ΣH compares their integrals term by term
--   uH, wH          the positive and negative part of a finite test
--
-- Route: as Stats.Pairs.SmallPosterior, whose Log is tied to its model.
-- The divergence is a finite sum of finite tests, at least 0 by Gibbs, so
-- it is its own positive part.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.SplitParts (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; 0#; 1#; refl; sym; trans; +-cong; +-comm; +-identityˡ; +-identityʳ;
  ≤-trans; ≤-reflexive; ≤-+ʳ; ≤-antisym; commutativeSemiring)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open ExpWeight lem₁ using (expW; expWT; expW-cong; expW-pos; expW-fin)
open Entropy lem₁ using (logT; logPH)
open SignedLog lem₁ using (PosQ; logS; logP-fin; logN-fin)
open SignedTest lem₁ using (SgT; posT; negT; fromW)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-stable; ≤S-trans; ≃⇒≤S)
open SignedLimitsAlg lem₁ using (cancel-le)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)
open _⊑_ using (ap)

open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using () renaming (exp-cong to expS-cong)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (refl to refl-S; sym to sym-S; trans to trans-S;
  +-cong to +S-cong; -‿cong to -S-cong; ≤-respʳ-≈ to ≤F-respʳ; _≤_ to _≤F_)

open import UAT.Pairs.SmallStatements F L isNaturalExp using (sumᶠ)
open import UAT.Pairs.SmallSquare F L isNaturalExp using (sum-cong; exp-normalises)
open import UAT.Pairs.SplitAlgebra F L isNaturalExp using (kl-nonneg; split; split-self; neg-bound)
import UAT.Pairs.SplitStatements F L isNaturalExp as Alg

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; ft; test; fin; val; _⊕ᵗ_; _⊗ᵗ_; negᵗ; κᵗ)
  renaming (val-+ to valᵗ-+; val-* to valᵗ-*; val-- to valᵗ--; val-κ to valᵗ-κ)
open import Stats.Pairs.LossBase lem₁ using (Val; val-+; val-*; val-≃; val-le; val-ι; ι; nn-val; canon-val)
open import Stats.Pairs.SmallPosterior lem₁ using (exp-log)
open import Stats.Pairs.SplitStatements lem₁

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

----------------------------------------------------------------------------
-- values

private
  cancel-bnd : ∀ {k a b} → Bounded.Bnd A k → k + a ≈ k + b → a ≈ b
  cancel-bnd bk e = ≤-antisym (cancel-le bk (≤-reflexive e)) (cancel-le bk (≤-reflexive (sym e)))

val-inj : ∀ {s x y} → Val s x → Val s y → x ≈ y
val-inj {s} {x} {y} e f = cancel-bnd (neg-fin s)
  (trans (+-comm (neg s) x) (trans (sym e) (trans f (+-comm y (neg s)))))

val-same : ∀ {s t x} → Val s x → Val t x → s ≃ t
val-same {s} {t} {x} e f = mk≃ 0# Is-0 (+-cong (trans (+-cong e refl)
  (trans (solve 3 (λ x a b → (x :+ a) :+ b := (x :+ b) :+ a) refl x (neg s) (neg t)) (+-cong (sym f) refl))) refl)

val-0 : Val 0S 0#
val-0 = sym (+-identityʳ 0#)

val-exp : ∀ s → Val (expS s) (expW s)
val-exp s = sym (+-identityʳ (expW s))

----------------------------------------------------------------------------
-- finite sums of morphisms

ΣH : ∀ {X : QBS S} n → (Fin n → Hom S X WQ) → Hom S X WQ
ΣH {X} zero    g = constW {X} 0#
ΣH {X} (suc n) g = addX {X} (g zero) (ΣH {X} n (λ i → g (suc i)))

val-sum : ∀ {X : QBS S} {n} (s : Fin n → Sg) (g : Fin n → Hom S X WQ) x →
  (∀ i → Val (s i) (map (g i) ⟨$⟩ x)) → Val (sumᶠ s) (map (ΣH {X} n g) ⟨$⟩ x)
val-sum {X} {zero}  s g x h = val-0
val-sum {X} {suc n} s g x h = val-+ {s zero} {sumᶠ (λ i → s (suc i))}
  (h zero) (val-sum {X} (λ i → s (suc i)) (λ i → g (suc i)) x (λ i → h (suc i)))

∫ΣH : ∀ {X : QBS S} (P : C.Pre (XW X)) n (g h : Fin n → Hom S X WQ) →
  (∀ i → ∫ᴹ {X} P (g i) ≈ ∫ᴹ {X} P (h i)) → ∫ᴹ {X} P (ΣH {X} n g) ≈ ∫ᴹ {X} P (ΣH {X} n h)
∫ΣH {X} P zero    g h e = refl
∫ΣH {X} P (suc n) g h e = trans (∫ᴹ-addX {X} P (g zero) (ΣH {X} n (λ i → g (suc i))))
  (trans (+-cong (e zero) (∫ΣH {X} P n (λ i → g (suc i)) (λ i → h (suc i)) (λ i → e (suc i))))
    (sym (∫ᴹ-addX {X} P (h zero) (ΣH {X} n (λ i → h (suc i))))))

----------------------------------------------------------------------------
-- finite tests

module _ {X : QBS S} where

  expᵗ : FT X → FT X
  expᵗ f = ft (fromW (expWT (test f))) (λ x → expW-fin (val f x) , Is-0)

  val-expᵗ : ∀ f x → val (expᵗ f) x ≃ expS (val f x)
  val-expᵗ f x = mk≃ 0# Is-0 refl

  Σᵗ : ∀ {k} → (Fin k → FT X) → FT X
  Σᵗ {zero}  g = κᵗ 0S
  Σᵗ {suc k} g = g zero ⊕ᵗ Σᵗ (λ i → g (suc i))

  val-Σᵗ : ∀ {k} (g : Fin k → FT X) x → val (Σᵗ g) x ≃ sumᶠ (λ i → val (g i) x)
  val-Σᵗ {zero}  g x = valᵗ-κ 0S x
  val-Σᵗ {suc k} g x = trans-S (valᵗ-+ (g zero) (Σᵗ (λ i → g (suc i))) x)
                        (+S-cong refl-S (val-Σᵗ (λ i → g (suc i)) x))

  -- the positive and negative part, as morphisms and as tests
  uH wH : FT X → Hom S X WQ
  uH f = posT (logT (expWT (test f)))
  wH f = negT (logT (expWT (test f)))

  private
    log-fin : ∀ (f : FT X) x → Bounded.Bnd A (map (uH f) ⟨$⟩ x) × Bounded.Bnd A (map (wH f) ⟨$⟩ x)
    log-fin f x = logP-fin (expW (val f x)) (bnd-rat _ (expW-fin (val f x))) ,
                  logN-fin (expW (val f x)) (expW-pos (val f x))

  uᵗ wᵗ : FT X → FT X
  uᵗ f = ft (fromW (uH f)) (λ x → proj₁ (log-fin f x) , Is-0)
  wᵗ f = ft (fromW (wH f)) (λ x → proj₂ (log-fin f x) , Is-0)

  val-u : ∀ f x → Val (val (uᵗ f) x) (map (uH f) ⟨$⟩ x)
  val-u f x = sym (+-identityʳ _)

  val-w : ∀ f x → Val (val (wᵗ f) x) (map (wH f) ⟨$⟩ x)
  val-w f x = sym (+-identityʳ _)

  -- u − w = f
  parts : ∀ f x → (val (uᵗ f) x +S (-S val (wᵗ f) x)) ≃ val f x
  parts f x = trans-S {j = val (ft (logT (expWT (test f))) (log-fin f)) x}
    (mk≃ 0# Is-0 (+-cong (+-cong (+-identityʳ _) (sym (+-identityˡ _))) refl))
    (trans-S (mk≃ 0# Is-0 refl) (canon-val (val f x)))

----------------------------------------------------------------------------
-- normalisation

private
  PosQ-mono : ∀ {x y} → x ≤ y → PosQ x → PosQ y
  PosQ-mono le (r , 0<r , mr) = r , 0<r , ap le r mr

module _ {X : QBS S} where

  private
    term-le : ∀ {n} (g : Fin n → FT X) i x → map (posT (test (g i))) ⟨$⟩ x ≤ pos (val (Σᵗ g) x)
    term-le g zero    x = ≤-+ʳ
    term-le g (suc i) x = ≤-trans (term-le (λ j → g (suc j)) i x) (≤-trans ≤-+ʳ (≤-reflexive (+-comm _ _)))

    neg-exp : ∀ {n} (b : Fin n → FT X) x → neg (val (Σᵗ (λ i → expᵗ (b i))) x) ≈ 0#
    neg-exp {zero}  b x = refl
    neg-exp {suc n} b x = trans (+-cong refl (neg-exp (λ i → b (suc i)) x)) (+-identityˡ 0#)

  -- u = log Σ e^{b}
  module Log {n} (i₀ : Fin n) (b : Fin n → FT X) where

    private
      Z : FT X
      Z = Σᵗ (λ i → expᵗ (b i))

      positive : ∀ x → PosQ (pos (val Z x))
      positive x = PosQ-mono (term-le (λ i → expᵗ (b i)) i₀ x) (expW-pos (val (b i₀) x))

      W : Hom S X WQ
      W = posT (test Z)

    u : FT X
    u = ft (logT W) (λ x → logP-fin (pos (val Z x)) (bnd-rat _ (pos-fin (val Z x))) ,
                           logN-fin (pos (val Z x)) (positive x))

    sum : ∀ x → sumᶠ (λ i → expS (val (b i) x)) ≃ expS (val u x)
    sum x = trans-S (sym-S (trans-S (val-Σᵗ (λ i → expᵗ (b i)) x) (sum-cong (λ i → val-expᵗ (b i) x)))) (sym-S e≃)
      where
      e≃ : expS (val u x) ≃ val Z x
      e≃ = mk≃ 0# Is-0 (+-cong (+-cong
             (trans (expW-cong {val u x} {logS (pos (val Z x)) (positive x) (bnd-rat _ (pos-fin (val Z x)))}
                        (mk≃ 0# Is-0 refl))
                    (exp-log (pos (val Z x)) (positive x) (pos-fin (val Z x))))
             (neg-exp b x)) refl)

normal-exists : ∀ {n} (𝒴 : QBS S) → NormalExists {n} 𝒴
normal-exists {n} 𝒴 i₀ b = a , density , u , shifted
  where
  open Log {𝒴} i₀ b using (u; sum)

  a : Logs {n} 𝒴
  a i = b i ⊕ᵗ negᵗ u

  shifted : ∀ i y → val (a i) y ≃ (val (b i) y +S (-S val u y))
  shifted i y = trans-S (valᵗ-+ (b i) (negᵗ u) y) (+S-cong refl-S (valᵗ-- u y))

  density : Density {n} {𝒴} a
  density y = trans-S (sum-cong (λ i → expS-cong (shifted i y)))
    (exp-normalises (λ i → val (b i) y) (val u y) (sum y))

kl-exists : ∀ {n} (𝒴 : QBS S) → KLExists {n} 𝒴
kl-exists {n} 𝒴 a b Da Db = k , is
  where
  l : Fin n → FT 𝒴
  l i = a i ⊕ᵗ negᵗ (b i)

  meanᵗ : FT 𝒴
  meanᵗ = Σᵗ (λ i → expᵗ (a i) ⊗ᵗ l i)

  k : Hom S 𝒴 WQ
  k = _∘H_ S logPH (expWT (test meanᵗ))

  is : KLIs {n} {𝒴} a b k
  is y = val-≃ {val meanᵗ y} {Alg.kl (at-point {n} {𝒴} a y) (at-point {n} {𝒴} b y)} same
           (nn-val (val meanᵗ y) nonneg)
    where
    term : ∀ i → val (expᵗ (a i) ⊗ᵗ l i) y ≃ (expS (val (a i) y) *S (val (a i) y +S (-S val (b i) y)))
    term i = trans-S (valᵗ-* (expᵗ (a i)) (l i) y) (IsOrderedHeytingField.*-cong F (val-expᵗ (a i) y)
      (trans-S (valᵗ-+ (a i) (negᵗ (b i)) y) (+S-cong refl-S (valᵗ-- (b i) y))))

    same : val meanᵗ y ≃ Alg.kl (at-point {n} {𝒴} a y) (at-point {n} {𝒴} b y)
    same = trans-S (val-Σᵗ (λ i → expᵗ (a i) ⊗ᵗ l i) y) (sum-cong term)

    nonneg = ≤S-stable (≤F-respʳ (sym-S same) (kl-nonneg (at-point {n} {𝒴} a y) (at-point {n} {𝒴} b y) (Da y) (Db y)))

----------------------------------------------------------------------------
-- the pointwise identities, over variables: at the signed values of qbs a
-- comparison of terms must not have to unfold a sum of exponentials

val-weight : ∀ {X : QBS S} (f : FT X) x → Val (expS (val f x)) (map (expWT (test f)) ⟨$⟩ x)
val-weight f x = val-exp (val f x)

val-under : ∀ {X : QBS S} {n} (e v : Fin n → Sg) (W G : Fin n → Hom S X WQ) x →
  (∀ i → Val (expS (e i)) (map (W i) ⟨$⟩ x)) → (∀ i → Val (v i) (map (G i) ⟨$⟩ x)) →
  Val (Alg.under e v) (map (ΣH {X} n (λ i → mulH {X} (W i) (G i))) ⟨$⟩ x)
val-under {X} {n} e v W G x hW hG = val-sum {X} {n} (λ i → expS (e i) *S v i) (λ i → mulH {X} (W i) (G i)) x
  (λ i → val-* {expS (e i)} {v i} (hW i) (hG i))

pointwise : ∀ {n} (a b c u w : Fin n → Sg) (kpq kpr krq Up Wp Ur Wr : Cut) → Alg.Parts b c u w →
  Val (Alg.kl a b) kpq → Val (Alg.kl a c) kpr → Val (Alg.kl c b) krq →
  Val (Alg.under a w) Wp → Val (Alg.under a u) Up → Val (Alg.under c w) Wr → Val (Alg.under c u) Ur →
  Alg.Density b → (∀ i → w i ≤F expS (b i +S (-S c i))) →
  (kpq + Wp ≈ kpr + Up) × (krq + Wr ≈ Ur) × (Wr ≤ 1#)
pointwise a b c u w kpq kpr krq Up Wp Ur Wr uw Kpq Kpr Krq VWp VUp VWr VUr Db w≤ =
  val-inj {Alg.kl a c +S Alg.under a u}
          (val-≃ {s = Alg.kl a b +S Alg.under a w} {t = Alg.kl a c +S Alg.under a u} (split a b c u w uw)
             (val-+ {Alg.kl a b} {Alg.under a w} Kpq VWp))
          (val-+ {Alg.kl a c} {Alg.under a u} Kpr VUp) ,
  val-inj {Alg.under c u}
          (val-≃ {s = Alg.kl c b +S Alg.under c w} {t = Alg.under c u} (split-self b c u w uw)
             (val-+ {Alg.kl c b} {Alg.under c w} Krq VWr))
          VUr ,
  val-le {Alg.under c w} {ι 1# Is-1} VWr (val-ι 1# Is-1)
    (≤S-trans (≤S-stable (neg-bound b c w Db w≤)) (≃⇒≤S {1S} {ι 1# Is-1} (mk≃ 0# Is-0 refl)))
