{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The example of Stats.Pairs.SmallExample: the model and the head.
--
-- The model is that of Stats.Pairs.PerfectExample: two parameters, a
-- uniform against a truncated exponential law, x ∈ [0 , ∞] with the
-- statistic and embedder t x = min (x , 1), and pairs of data.  The head
-- is the exact one plus e = e^{−(w+10)} at θ = true, where a is the
-- log-normaliser at θ = false, w = 2 a + 3, and c = e^{−w} is a lower
-- bound for the posterior masses (UAT.Pairs.SmallArithmetic).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.SmallExampleModel (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base as ℕ using (zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (module Setoid)
open import Relation.Binary.PropositionalEquality.Core using () renaming (refl to ≡-refl)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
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
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; signedRing)
open Sg
open SubSemiring finite using (Is-0; Is-+)
open SgLinAlg signedRing using (Vec)
open Weights (lemOf lem₁) using (WQ)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; _*T_; constT)
open ExpWeight lem₁ using (atSg)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S⇒≯S)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open EmbeddingSizeStatements lem₁ using (at)
open BoolOn S using (BoolQ; trueQ; falseQ; ifQ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; *-pos; <⇒≤; 0<1) renaming (_≤_ to _≤F_; refl to refl-S; sym to sym-S;
  trans to trans-S; +-cong to +S-cong; *-cong to *S-cong; -‿cong to -S-cong; -‿inverseʳ to -S-inverseʳ;
  ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; <-respʳ-≈ to <S-respʳ;
  <-respˡ-≈ to <S-respˡ; *-identityʳ to *S-identityʳ; *-identityˡ to *S-identityˡ; +-identityˡ to +S-identityˡ;
  +-identityʳ to +S-identityʳ; ≤-<-trans to ≤<S-trans; +-mono-< to +S-mono-<; *-comm to *S-comm)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (1+≤exp; isExp; exp-mono-<) renaming (exp-cong to expS-cong; exp-+ to expS-+; exp-0 to expS-0)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; module _∈[_,_])

open import UAT.Pairs.SmallArithmetic F L isNaturalExp using (module Identities; module Example)

open import Stats.Pairs.AverageStatements lem₁ using (fibT)
import Stats.Pairs.PerfectExample lem₁ as PE
open import Stats.Pairs.TrainedStatements lem₁
open import Stats.Pairs.SmallStatements lem₁
open import Stats.Pairs.SmallUniform lem₁ using (val-reflect)

Datum : Set₁
Datum = Pt WQ

------------------------------------------------------------------------
-- the statistic, the model

s : Datum → SgT BoolQ
s x = fibT {BoolQ} {WQ} x PE.draw

fin : ∀ x → FinT (s x)
fin x θ = PE.fin-draw (θ , x)

-- log Z, the normaliser of the second law
a : Sg
a = atSg PE.A-stat PE.finA falseQ

0≤a : 0S ≤F a
0≤a = ≤S⇒≯S {0S} {a} (val-reflect {0S} {a} {0#} {pos a} (sym (+-identityʳ 0#)) (sym (+-identityʳ (pos a)))
        (OmegaSemiring.0-least A))

tv : Datum → Sg
tv x = PE.t x zero

tv≥0 : ∀ x → 0S ≤F tv x
tv≥0 x = _∈[_,_].lo (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ PE.regular))) x)) zero)

tv≤1 : ∀ x → tv x ≤F 1S
tv≤1 x = _∈[_,_].hi (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ PE.regular))) x)) zero)

sv-true : ∀ x → at s fin x trueQ ≃ 0S
sv-true x = trans-S {at s fin x trueQ} {(0S *S tv x) +S (-S 0S)} (mk≃ 0# Is-0 ≈refl) (Identities.zero-stat (tv x))

sv-false : ∀ x → at s fin x falseQ ≃ (tv x +S (-S a))
sv-false x = trans-S {at s fin x falseQ} {(1S *S tv x) +S (-S a)} (mk≃ 0# Is-0 ≈refl) (Identities.one-stat (tv x) a)

------------------------------------------------------------------------
-- the head: the exact one, plus e at θ = true

open module Ar = Example a 0≤a public using (c; e; low)

bump : SgT BoolQ
bump = ifQ {WQ} (pos e) 0# , ifQ {WQ} (neg e) 0#

finb : FinT bump
finb (inj₁ _) = pos-fin e , neg-fin e
finb (inj₂ _) = Is-0 , Is-0

bv : Pt BoolQ → Sg
bv θ = atSg bump finb θ

bv-true : bv trueQ ≃ e
bv-true = mk≃ 0# Is-0 ≈refl

bv-false : bv falseQ ≃ 0S
bv-false = mk≃ 0# Is-0 ≈refl

h : Vec 1 → SgT BoolQ
h z = ((PE.η zero *T constT (z zero)) +T (-T (PE.A-stat +T PE.A-stat))) +T bump

hfin : ∀ z → FinT (h z)
hfin z θ =
  let open SubSemiring finite using (Is-*)
      zp = pos-fin (z zero)
      zn = neg-fin (z zero)
      ηf = PE.finη zero θ
      Af = PE.finA θ
      bf = finb θ
  in Is-+ (Is-+ (Is-+ (Is-* (proj₁ ηf) zp) (Is-* (proj₂ ηf) zn)) (Is-+ (proj₂ Af) (proj₂ Af))) (proj₁ bf) ,
     Is-+ (Is-+ (Is-+ (Is-* (proj₁ ηf) zn) (Is-* (proj₂ ηf) zp)) (Is-+ (proj₁ Af) (proj₁ Af))) (proj₂ bf)

hv : Vec 1 → Pt BoolQ → Sg
hv z θ = atSg (h z) (hfin z) θ

ηv Av : Pt BoolQ → Sg
ηv θ = atSg (PE.η zero) (PE.finη zero) θ
Av θ = atSg PE.A-stat PE.finA θ

hv-split : ∀ z θ → hv z θ ≃ (((ηv θ *S z zero) +S (-S (Av θ +S Av θ))) +S bv θ)
hv-split z θ = mk≃ 0# Is-0 ≈refl

sv-split : ∀ x θ → at s fin x θ ≃ ((ηv θ *S tv x) +S (-S Av θ))
sv-split x θ = mk≃ 0# Is-0 ≈refl

respects : HeadRespects s fin 0 PE.t trueQ h hfin
respects z z′ same θ = trans-S (hv-split z θ)
  (trans-S (+S-cong (+S-cong (*S-cong refl-S (same zero)) refl-S) refl-S) (sym-S (hv-split z′ θ)))

-- the head is the log-likelihood of the pair plus the bump
head-is : ∀ x₁ x₂ θ → headAt s fin 0 PE.t trueQ h hfin x₁ x₂ θ ≃ ((at s fin x₁ θ +S at s fin x₂ θ) +S bv θ)
head-is x₁ x₂ θ = trans-S (hv-split (pairPool s fin 0 PE.t trueQ h hfin x₁ x₂) θ)
  (+S-cong (trans-S (Identities.head-pair (ηv θ) (tv x₁) (tv x₂) (Av θ))
             (sym-S (+S-cong (sv-split x₁ θ) (sv-split x₂ θ)))) refl-S)

------------------------------------------------------------------------
-- the parameters and the pairs

θs : Fin 2 → Pt BoolQ
θs zero    = trueQ
θs (suc _) = falseQ

α : Fin 2 → Sg
α _ = 0S

cover : Cover s fin 0 PE.t trueQ h hfin θs α
cover (inj₁ _) = zero , Setoid.refl (QBS.Carrier BoolQ) {trueQ}
cover (inj₂ _) = suc zero , Setoid.refl (QBS.Carrier BoolQ) {falseQ}

x₁ x₂ : Pt PE.𝒳 → Datum
x₁ = proj₁
x₂ = proj₂

Aᵗ Bᵗ : Fin 2 → SgT PE.𝒳
Aᵗ i = constT 0S +T (fixH {BoolQ} {PE.𝒳} (θs i) (posT PE.ℓ) , fixH {BoolQ} {PE.𝒳} (θs i) (negT PE.ℓ))
Bᵗ i = Aᵗ i +T constT (bv (θs i))

finA : ∀ i → FinT (Aᵗ i)
finA i y = Is-+ Is-0 (proj₁ (PE.finℓ (θs i , y))) , Is-+ Is-0 (proj₂ (PE.finℓ (θs i , y)))

finB : ∀ i → FinT (Bᵗ i)
finB i y = Is-+ (proj₁ (finA i y)) (pos-fin (bv (θs i))) , Is-+ (proj₂ (finA i y)) (neg-fin (bv (θs i)))

truthv guessv : Datum → Datum → Fin 2 → Sg
truthv y y′ = truth s fin 0 PE.t trueQ h hfin θs α y y′
guessv y y′ = guess s fin 0 PE.t trueQ h hfin θs α y y′

guess-is : ∀ y y′ i → guessv y y′ i ≃ (truthv y y′ i +S bv (θs i))
guess-is y y′ i = trans-S (+S-cong refl-S (head-is y y′ (θs i)))
  (Identities.assoc 0S (at s fin y (θs i) +S at s fin y′ (θs i)) (bv (θs i)))

abstract
  ℓ-is : ∀ y i → atSg PE.ℓ PE.finℓ (θs i , y) ≃ truthv (x₁ y) (x₂ y) i
  ℓ-is y i = trans-S {atSg PE.ℓ PE.finℓ (θs i , y)} {at s fin (x₁ y) (θs i) +S at s fin (x₂ y) (θs i)} {truthv (x₁ y) (x₂ y) i}
    (mk≃ 0# Is-0 ≈refl) (sym-S (+S-identityˡ (at s fin (x₁ y) (θs i) +S at s fin (x₂ y) (θs i))))

measurable : Measurable s fin 0 PE.t trueQ h hfin θs α PE.𝒳 x₁ x₂ Aᵗ Bᵗ finA finB
measurable = A-is , λ i y → trans-S (B-split i y) (trans-S (+S-cong (A-is i y) refl-S) (sym-S (guess-is (x₁ y) (x₂ y) i)))
  where
  A-is : ∀ i y → atSg (Aᵗ i) (finA i) y ≃ truthv (x₁ y) (x₂ y) i
  A-is i y = trans-S {atSg (Aᵗ i) (finA i) y} {0S +S atSg PE.ℓ PE.finℓ (θs i , y)} {truthv (x₁ y) (x₂ y) i}
    (mk≃ 0# Is-0 ≈refl) (trans-S (+S-identityˡ (atSg PE.ℓ PE.finℓ (θs i , y))) (ℓ-is y i))

  B-split : ∀ i y → atSg (Bᵗ i) (finB i) y ≃ (atSg (Aᵗ i) (finA i) y +S bv (θs i))
  B-split i y = mk≃ 0# Is-0 ≈refl
