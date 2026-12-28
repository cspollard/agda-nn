{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The example of Stats.Pairs.SmallExample: at every pair, the loss, and
-- the balls.  P is the law of the pairs, the prior being δ_true + δ_false.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.SmallExampleLoss (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base as ℕ using (zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core using () renaming (refl to ≡-refl)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; sym; trans; +-cong; *-cong; *-identityˡ; *-identityʳ; *-comm;
  +-identityʳ; *-mono; ≤-trans; ≤-reflexive; ≤-+ʳ)
  renaming (_+_ to _⊕_; _*_ to _·_; refl to ≈refl)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; signedRing)
open Sg
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SFiniteStrong (lemOf lem₁) using (fixH)
open Product (lemOf lem₁) using (intL; intL-pt; cmul; ∫-rect)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (_+T_; -T_; _*T_)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-cong; expW-0)
open Entropy lem₁ using (∫-dens)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-stable; ≤S⇒≯S; ≃⇒≤S)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open EmbeddingSizeStatements lem₁ using (at)
open BoolOn S using (BoolQ; trueQ; falseQ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; *-pos; <⇒≤; 0<1) renaming (_≤_ to _≤F_; refl to refl-S; sym to sym-S;
  trans to trans-S; +-cong to +S-cong; *-cong to *S-cong; -‿cong to -S-cong; -‿inverseʳ to -S-inverseʳ;
  ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; <-respʳ-≈ to <S-respʳ;
  <-respˡ-≈ to <S-respˡ; *-identityʳ to *S-identityʳ; *-identityˡ to *S-identityˡ; +-identityˡ to +S-identityˡ;
  +-identityʳ to +S-identityʳ; ≤-<-trans to ≤<S-trans; +-mono-< to +S-mono-<; *-comm to *S-comm)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤-≤)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (1+≤exp; isExp; exp-mono-<) renaming (exp-cong to expS-cong; exp-+ to expS-+; exp-0 to expS-0)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; module _∈[_,_])

open import UAT.Pairs.SmallArithmetic F L isNaturalExp using (module Identities)
open import UAT.Pairs.SmallStatements F L isNaturalExp using (sixteen; Normalises; ExpSquare)
open import UAT.Pairs.SmallSquare F L isNaturalExp using (normalises-exp)

open import Stats.Pairs.LossBase lem₁ using (val-≃; Val; val-*; val-le; nn; nn-val; exp-square-F)
import Stats.Pairs.PerfectExample lem₁ as PE
open import Stats.Pairs.TrainedStatements lem₁
open import Stats.Pairs.SmallStatements lem₁
open import Stats.Pairs.SmallExamplePair lem₁ using (pair-bounds; error-bump)
open import Stats.Pairs.SmallUniform lem₁ using (val-reflect)
open import Stats.Pairs.SmallPosterior lem₁ using (evidence; kl-measurable)

open import Stats.Pairs.SmallExampleModel lem₁

------------------------------------------------------------------------
-- at every pair

expsq : ExpSquare
expsq t high = exp-square-F t (≤S-stable high)

-- the true log-weights of the two parameters
av₀ : ∀ y y′ → truthv y y′ zero ≃ 0S
av₀ y y′ = trans-S {truthv y y′ zero} {0S +S (0S +S 0S)} {0S}
  (+S-cong {0S} {0S} {at s fin y trueQ +S at s fin y′ trueQ} {0S +S 0S} refl-S
    (+S-cong {at s fin y trueQ} {0S} {at s fin y′ trueQ} {0S} (sv-true y) (sv-true y′)))
  Identities.zeros

av₁ : ∀ y y′ → truthv y y′ (suc zero) ≃ ((tv y +S (-S a)) +S (tv y′ +S (-S a)))
av₁ y y′ = trans-S {truthv y y′ (suc zero)} {0S +S ((tv y +S (-S a)) +S (tv y′ +S (-S a)))}
                   {(tv y +S (-S a)) +S (tv y′ +S (-S a))}
  (+S-cong {0S} {0S} {at s fin y falseQ +S at s fin y′ falseQ} {(tv y +S (-S a)) +S (tv y′ +S (-S a))} refl-S
    (+S-cong {at s fin y falseQ} {tv y +S (-S a)} {at s fin y′ falseQ} {tv y′ +S (-S a)} (sv-false y) (sv-false y′)))
  (+S-identityˡ ((tv y +S (-S a)) +S (tv y′ +S (-S a))))

module At-pair (y y′ : Datum) (u v : Sg) (nu : Normalises (truthv y y′) u) (nv : Normalises (guessv y y′) v) =
  Ar.Pair expsq (tv y) (tv y′) (tv≥0 y) (tv≤1 y) (tv≥0 y′) (tv≤1 y′) (truthv y y′) (guessv y y′)
    (λ i → bv (θs i)) (av₀ y y′) (av₁ y y′) (guess-is y y′) bv-true bv-false u v nu nv

------------------------------------------------------------------------
-- the hypotheses

normaliser : ∀ (av : Fin 2 → Sg) → Σ[ u ∈ Sg ] Normalises av u
normaliser av = evidence s fin 0 PE.t trueQ h hfin θs α av zero

-- e^{s} as an element of [0 , ∞]
val-exp : ∀ r → Val (expS r) (expW r)
val-exp r = sym (+-identityʳ (expW r))

exp≤ : ∀ r r′ → expS r ≤F expS r′ → expW r ≤ expW r′
exp≤ r r′ le = val-le {expS r} {expS r′} (val-exp r) (val-exp r′) (≤S-stable le)

P : C.Pre (XW PE.𝒳)
P = PE.pair-law

Pr : C.Pre (XW BoolQ)
Pr = pairPrior {BoolQ} trueQ falseQ

ev : Hom S PE.𝒳 WQ
ev = intL {BoolQ} {PE.𝒳} Pr (expWT PE.ℓ)

abstract
  -- the positive parts of equal signed numbers with no negative parts
  pos-≃ : ∀ (p q : Sg) → neg p ≈ 0# → neg q ≈ 0# → p ≃ q → pos p ≈ pos q
  pos-≃ p q np nq same = OmegaSemiring.≤-antisym A
    (val-le {p} {q} (val p np) (val q nq) (≃⇒≤S {p} {q} same))
    (val-le {q} {p} (val q nq) (val p np) (≃⇒≤S {q} {p} (sym-S same)))
    where
    val : ∀ (r : Sg) → neg r ≈ 0# → Val r (pos r)
    val r n = sym (trans (+-cong ≈refl n) (+-identityʳ _))

  -- the two weights of a pair sum to the evidence
  two-weights : ∀ (av : Fin 2 → Sg) (u l₀ l₁ : Sg) → Normalises av u → l₀ ≃ av zero → l₁ ≃ av (suc zero) →
    (expW l₀ ⊕ expW l₁) ≈ expW u
  two-weights av u l₀ l₁ nu e₀ e₁ = trans (+-cong ≈refl (sym (+-identityʳ _)))
    (pos-≃ (expS l₀ +S (expS l₁ +S 0S)) (expS u)
      (trans (+-cong ≈refl (+-identityʳ 0#)) (+-identityʳ 0#)) ≈refl
      (trans-S (+S-cong (expS-cong e₀) (+S-cong (expS-cong e₁) refl-S)) (normalises-exp av u nu)))

  -- if e^{u} lies in [1 , e³], so does the sum
  in-range : ∀ (u s : Sg) (x : Cut) → x ≈ expW u → 1S ≤F expS u → expS u ≤F expS s → (1# ≤ x) × (x ≤ expW s)
  in-range u s x is low high =
    ≤-trans (≤-reflexive (sym expW-0)) (≤-trans (exp≤ 0S u (≤F-respˡ (sym-S expS-0) low)) (≤-reflexive (sym is))) ,
    ≤-trans (≤-reflexive is) (exp≤ u s high)

-- the marginal density of a pair lies in [1 , e³]
ev-bounds : ∀ y → (1# ≤ (map ev ⟨$⟩ y)) × ((map ev ⟨$⟩ y) ≤ expW Ar.three)
ev-bounds y = in-range u Ar.three (map ev ⟨$⟩ y) is Q.bottom Q.top
  where
  av = truthv (x₁ y) (x₂ y)
  u = proj₁ (normaliser av)
  nu = proj₂ (normaliser av)
  v = proj₁ (normaliser (guessv (x₁ y) (x₂ y)))
  nv = proj₂ (normaliser (guessv (x₁ y) (x₂ y)))
  module Q = At-pair (x₁ y) (x₂ y) u v nu nv

  is : (map ev ⟨$⟩ y) ≈ expW u
  is = trans (intL-pt {BoolQ} {PE.𝒳} Pr (expWT PE.ℓ) y)
    (trans (∫-pairPrior {BoolQ} trueQ falseQ _)
      (two-weights av u (atSg PE.ℓ PE.finℓ (trueQ , y)) (atSg PE.ℓ PE.finℓ (falseQ , y)) nu (ℓ-is y zero) (ℓ-is y (suc zero))))

ν²-mass : ∫ᴹ {PE.𝒳} PE.ν² (constW {PE.𝒳} 1#) ≈ 1#
ν²-mass = trans (∫ᴹ-cong {PE.𝒳} PE.ν² {constW {PE.𝒳} 1#}
                  {mulH {PE.𝒳} (_∘H_ S (constW {WQ} 1#) (fstQ S)) (_∘H_ S (constW {WQ} 1#) (sndQ S))}
                  (λ _ → sym (*-identityʳ _)))
  (trans (∫-rect {WQ} {WQ} PE.ν PE.ν (constW {WQ} 1#) (constW {WQ} 1#))
    (trans (*-cong ν-mass ν-mass) (*-identityʳ _)))
  where
  ν-mass : ∫ᴹ {WQ} PE.ν (constW {WQ} 1#) ≈ 1#
  ν-mass = trans (∫ᴹ-cong {WQ} PE.ν {constW {WQ} 1#} {fixH {BoolQ} {WQ} trueQ (expWT PE.draw)}
      (λ x → sym (trans (expW-cong {at s fin x trueQ} {0S} (sv-true x)) expW-0)))
    (PE.normalised trueQ)

ν²-const : ∀ k → ∫ᴹ {PE.𝒳} PE.ν² (constW {PE.𝒳} k) ≈ k
ν²-const k = trans (∫ᴹ-cong {PE.𝒳} PE.ν² {constW {PE.𝒳} k} {mulH {PE.𝒳} (constW {PE.𝒳} k) (constW {PE.𝒳} 1#)}
                     (λ _ → sym (*-identityʳ _)))
  (trans (cmul PE.ν² k (constW {PE.𝒳} 1#)) (trans (*-cong ≈refl ν²-mass) (*-identityʳ _)))

-- P has mass at least 1
mass≥1 : 1# ≤ ∫ᴹ {PE.𝒳} P (constW {PE.𝒳} 1#)
mass≥1 = ≤-trans (≤-reflexive (sym (ν²-const 1#)))
  (≤-trans (∫ᴹ-monoX PE.ν² {constW {PE.𝒳} 1#} {mulH {PE.𝒳} ev (constW {PE.𝒳} 1#)}
              (λ y → ≤-trans (proj₁ (ev-bounds y)) (≤-reflexive (sym (*-identityʳ _)))))
    (≤-reflexive (sym (∫-dens {PE.𝒳} PE.ν² ev (constW {PE.𝒳} 1#)))))

bad : Hom S PE.𝒳 WQ
bad = constW {PE.𝒳} 0#

null : ∫ᴹ {PE.𝒳} P bad ≈ 0#
null = trans (∫ᴹ-cong {PE.𝒳} P {bad} {mulH {PE.𝒳} (constW {PE.𝒳} 0#) bad} (λ _ → sym (OmegaSemiring.zeroˡ A _)))
  (trans (cmul P 0# bad) (OmegaSemiring.zeroˡ A _))

almost : AlmostAll s fin 0 PE.t trueQ h hfin θs α PE.𝒳 x₁ x₂ Aᵗ Bᵗ finA finB P c
almost = bad , null , λ y _ u v nu nv i → At-pair.mass (x₁ y) (x₂ y) u v nu nv i , At-pair.odds (x₁ y) (x₂ y) u v nu nv i

measured = kl-measurable s fin 0 PE.t trueQ h hfin θs α PE.𝒳 x₁ x₂ Aᵗ Bᵗ finA finB zero measurable

kl : Hom S PE.𝒳 WQ
kl = proj₁ measured

kl-is : KLIs s fin 0 PE.t trueQ h hfin θs α PE.𝒳 x₁ x₂ Aᵗ Bᵗ finA finB kl
kl-is = proj₂ measured

κ : Sg
κ = Ar.κ

-- the loss at a pair, between two bounds
kl-at : ∀ y → ((map kl ⟨$⟩ y) ≤ nn e) × (nn low ≤ (nn sixteen · (map kl ⟨$⟩ y)))
kl-at y = pair-bounds s fin 0 PE.t trueQ h hfin θs α a 0≤a expsq (x₁ y) (x₂ y) (tv (x₁ y)) (tv (x₂ y))
  (tv≥0 (x₁ y)) (tv≤1 (x₁ y)) (tv≥0 (x₂ y)) (tv≤1 (x₂ y)) (λ i → bv (θs i))
  (av₀ (x₁ y) (x₂ y)) (av₁ (x₁ y) (x₂ y)) (guess-is (x₁ y) (x₂ y)) bv-true bv-false u v nu nv
  (map kl ⟨$⟩ y) (kl-is y u v nu nv)
  where
  u = proj₁ (normaliser (truthv (x₁ y) (x₂ y)))
  nu = proj₂ (normaliser (truthv (x₁ y) (x₂ y)))
  v = proj₁ (normaliser (guessv (x₁ y) (x₂ y)))
  nv = proj₂ (normaliser (guessv (x₁ y) (x₂ y)))

mean-loss : MeanLoss s fin 0 PE.t trueQ h hfin θs α PE.𝒳 x₁ x₂ Aᵗ Bᵗ finA finB P kl κ
mean-loss = Ar.0≤κ , ≤-trans (∫ᴹ-monoX P {kl} {constW {PE.𝒳} (nn e)} (λ y → proj₁ (kl-at y)))
  (≤-trans (≤-reflexive (∫-dens {PE.𝒳} PE.ν² ev (constW {PE.𝒳} (nn e))))
    (≤-trans (∫ᴹ-monoX PE.ν² {mulH {PE.𝒳} ev (constW {PE.𝒳} (nn e))} {constW {PE.𝒳} (nn e · expW Ar.three)}
                (λ y → ≤-trans (≤-reflexive (*-comm _ _)) (*-mono (nn e) (proj₂ (ev-bounds y)))))
      (≤-trans (≤-reflexive (ν²-const (nn e · expW Ar.three)))
        (val-le {κ} {κ} (val-≃ {e *S expS Ar.three} {κ} (sym-S Ar.κ-is)
            (val-* {e} {expS Ar.three} (nn-val e (≤S-stable Ar.0≤e)) (val-exp Ar.three)))
          (nn-val κ (≤S-stable Ar.0≤κ)) (≃⇒≤S {κ} {κ} refl-S)))))

loss-positive : ∫ᴹ {PE.𝒳} P kl ≤ 0# → ⊥
loss-positive none = ≤S⇒≯S (val-reflect {low} {0S} (nn-val low
    (≤S-stable (<⇒≤ strict))) (sym (+-identityʳ 0#)) below) strict
  where
  strict : 0S <S low
  strict = Ar.0<low

  q = nn low

  below : q ≤ 0#
  below = ≤-trans (≤-reflexive (sym (*-identityʳ q))) (≤-trans (*-mono q mass≥1)
    (≤-trans (≤-reflexive (sym (cmul P q (constW {PE.𝒳} 1#))))
      (≤-trans (∫ᴹ-monoX P {mulH {PE.𝒳} (constW {PE.𝒳} q) (constW {PE.𝒳} 1#)}
                  {mulH {PE.𝒳} (constW {PE.𝒳} (nn sixteen)) kl}
                  (λ y → ≤-trans (≤-reflexive (*-identityʳ q)) (proj₂ (kl-at y))))
        (≤-trans (≤-reflexive (cmul P (nn sixteen) kl))
          (≤-trans (*-mono (nn sixteen) none) (≤-reflexive (OmegaSemiring.zeroʳ A _)))))))

------------------------------------------------------------------------
-- the balls are everything: the error does not depend on the data

0≤one : 0S ≤F 1S
0≤one = <⇒≤ 0<1

error-is : ∀ θ y y′ → error s fin 0 PE.t trueQ h hfin θ y y′ ≃ (bv trueQ +S (-S bv θ))
error-is = error-bump s fin 0 PE.t trueQ h hfin bv head-is

balls : Balls s fin 0 PE.t trueQ h hfin θs α PE.𝒳 x₁ x₂ Aᵗ Bᵗ finA finB P 1S 1S
balls i y₁ y₂ = constW {PE.𝒳} 1# , (λ _ → ≤-reflexive ≈refl) , mass , λ y _ → close y
  where
  mass : nn 1S ≤ ∫ᴹ {PE.𝒳} P (constW {PE.𝒳} 1#)
  mass = ≤-trans (val-le {1S} {1S} (nn-val 1S (≤S-stable 0≤one)) (val-1) (≃⇒≤S {1S} {1S} refl-S)) mass≥1
    where
    val-1 : Val 1S 1#
    val-1 = sym (+-identityʳ 1#)

  close : ∀ y → (∣ error s fin 0 PE.t trueQ h hfin (θs i) (x₁ y) (x₂ y) - error s fin 0 PE.t trueQ h hfin (θs i) y₁ y₂ ∣
                +S ∣ error s fin 0 PE.t trueQ h hfin (θs i) (x₁ y) (x₂ y) - error s fin 0 PE.t trueQ h hfin (θs i) y₁ y₂ ∣)
                ≤F 1S
  close y = ≤F-trans (+-mono-≤-≤ none none) (≤F-respˡ (sym-S (+S-identityˡ 0S)) 0≤one)
    where
    none : ∣ error s fin 0 PE.t trueQ h hfin (θs i) (x₁ y) (x₂ y) - error s fin 0 PE.t trueQ h hfin (θs i) y₁ y₂ ∣ ≤F 0S
    none = ≈0⇒∣∣≤ (trans-S (+S-cong (error-is (θs i) (x₁ y) (x₂ y)) (-S-cong (error-is (θs i) y₁ y₂)))
                     (-S-inverseʳ (bv trueQ +S (-S bv (θs i))))) (IsOrderedHeytingField.≤-refl F)
