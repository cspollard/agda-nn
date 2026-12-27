{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The two data sets of size 3 + n of Stats.Pairs.PairsFail, over any
-- natural exponential e on the signed values and any a, b with
-- e a ≃ 2 and e b ≃ 5.  Everything here is over variables: comparing
-- instantiated sums would unfold them into cuts.
--
--   equal-pools   equal sums of (x , e x)
--   first-sums    equal sums of x
--   second-sums   sums of x² that differ by gap > 0
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.PairsFailPools (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Core using (Op₁; Op₂)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_; module Equivalence)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary.Negation.Core using (¬_)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField; module IsOrderedHeytingField)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; module IsNaturalExp)

------------------------------------------------------------------------
-- The arithmetic, over an abstract field and exponential

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_) renaming (_·_ to _∙_)
open ExpFamAlg signedRing using (sumV)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs; constT; FinT-constT)
open ExpWeight lem₁ using (atSg)
open Weights (lemOf lem₁) using (WQ)
open BoolOn S using (BoolQ; trueQ; falseQ; constQ; ifQ)
open OmegaSemiring (Lebesgue.A (lemOf lem₁)) using (0#; 1#; _+_; refl; +-cong; +-identityʳ)
open SubSemiring (Bounded.finite (Lebesgue.A (lemOf lem₁))) using (Is-0; Is-1; Is-+)
open Bounded (Lebesgue.A (lemOf lem₁)) using (mk≃)
open QBS using () renaming (∣_∣ to Pt)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open PosteriorContrast lem₁ using (pairPrior; posterior⇒contrast; same⇒Δη; Δη)
open IsOrderedHeytingField F using () renaming (refl to refl-S; sym to sym-S; trans to trans-S;
  +-cong to +S-cong; -‿cong to -S-cong; *-cong to *S-cong′; +-identityʳ to +S-identityʳ)
import Data.Real.Abstract.Exp.Log F L isNaturalExp as Lg

open import Stats.Pairs.PairsFailArithmetic using (module Arithmetic)
open import Stats.Complete lem₁ using (signed-complete)
open import Stats.Pairs.Affine lem₁ using (InBox; module ContainsBox; ContainsBox)
open import Stats.Pairs.GaussNuisanceStatements lem₁ using (powers; module Family; Unbounded)
open import Stats.Pairs.Example lem₁ using (sums-sufficient)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈; module _∈[_,_])

private
  module Ar = Arithmetic F isNaturalExp

-- the embedder x ↦ (x , e x)
embed-with : (Sg → Sg) → Sg → Vec 2
embed-with e x zero    = x
embed-with e x (suc _) = e x

-- three data, then zeros
data3 : ∀ n → Sg → Sg → Sg → Fin (3 +ℕ n) → Sg
data3 n p q r zero                = p
data3 n p q r (suc zero)          = q
data3 n p q r (suc (suc zero))    = r
data3 n p q r (suc (suc (suc _))) = 0S

private
  tail : ∀ n {k} → (Sg → Vec k) → Fin k → Sg
  tail n t j = sumV {n} (λ _ → t 0S) j

  -- the pool of such a data set
  sum3 : ∀ n {k} (t : Sg → Vec k) p q r j →
    sumV (λ i → t (data3 n p q r i)) j ≃ (t p j +S (t q j +S (t r j +S tail n t j)))
  sum3 n t p q r j = refl-S

module Pools {e : Sg → Sg} (N : IsNaturalExp F e) (a b : Sg)
             (ea : e a ≃ (1S +S 1S)) (eb : e b ≃ (((1S +S 1S) +S (1S +S 1S)) +S 1S)) where

  private
    module Ae = Arithmetic F N
    module Da = Ae.Data {a} {b} ea eb

  c d gap : Sg
  c = Da.c
  d = Da.d
  gap = Da.gap

  0<gap : 0S <S gap
  0<gap = Da.0<gap

  equal-pools : ∀ n → sumV (λ i → (embed-with e) (data3 n 0S b c i)) ≈V sumV (λ i → (embed-with e) (data3 n a a d i))
  equal-pools n zero = trans-S (sum3 n (embed-with e) 0S b c zero)
    (trans-S (Da.sum-x (tail n (embed-with e) zero)) (sym-S (sum3 n (embed-with e) a a d zero)))
  equal-pools n (suc zero) = trans-S (sum3 n (embed-with e) 0S b c (suc zero))
    (trans-S (Da.sum-exp (tail n (embed-with e) (suc zero))) (sym-S (sum3 n (embed-with e) a a d (suc zero))))

  first-sums : ∀ n → sumV (λ i → powers (data3 n 0S b c i)) zero
                     ≃ sumV (λ i → powers (data3 n a a d i)) zero
  first-sums n = trans-S (sum3 n powers 0S b c zero)
    (trans-S (Da.sum-x (tail n powers zero)) (sym-S (sum3 n powers a a d zero)))

  second-sums : ∀ n → sumV (λ i → powers (data3 n 0S b c i)) (suc zero)
                      ≃ (sumV (λ i → powers (data3 n a a d i)) (suc zero) +S gap)
  second-sums n = trans-S (sum3 n powers 0S b c (suc zero))
    (trans-S (Da.sum-sq (tail n powers (suc zero)))
      (+S-cong (sym-S (sum3 n powers a a d (suc zero))) (refl-S {gap})))
