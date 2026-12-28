{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The example of Stats.Pairs.SmallExample: the arithmetic at one pair,
-- for any model with two parameters.
--
--   pair-bounds   if the true log-weights are 0 and (p − a) + (q − a),
--                 p q ∈ [0 , 1], and the head's are those plus (e , 0),
--                 then KL (true ‖ head), as an element K of [0 , ∞], has
--                 K ≤ e and c e² ≤ 16 K
--   error-bump    if the head is the exact one plus a bump b, its error
--                 is b θ₀ − b θ
--   two-box       a model with two parameters whose log-ratio is r − a − 0,
--                 r ∈ [0 , 1], has a box, given that l < u and the box is
--                 filled
--
-- with c, e, low = c e² as in UAT.Pairs.SmallArithmetic.  The model is
-- left abstract on purpose: the conversion between KL and the sum it
-- abbreviates is cheap here and would exhaust the heap at the concrete
-- model of the example.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.SmallExamplePair (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Relation.Binary.PropositionalEquality.Core as Eq
open Eq using (_≡_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≤_) renaming (_*_ to _·_)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S)
open SgLinAlg (Bounded.signedRing A) using (Vec)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedTest lem₁ using (SgT; FinT)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-stable)
open EmbeddingSizeStatements lem₁ using (at)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; refl to refl-S; sym to sym-S; trans to trans-S;
  +-cong to +S-cong; -‿cong to -S-cong; -‿inverseʳ to -S-inverseʳ; ≤-respˡ-≈ to ≤F-respˡ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; ≈0⇒∣∣≤)

open import UAT.Base F L using (Point)
open import UAT.Pairs.StableStatements F L using (Filled)
open import UAT.Pairs.SmallStatements F L isNaturalExp
  using (sixteen; Normalises; ExpSquare)
open import UAT.Pairs.SmallArithmetic F L isNaturalExp using (module Identities; module Example)
open import Stats.Pairs.LossBase lem₁ using (Val; val-le; val-*; nn; nn-val)
open import Stats.Pairs.SmallStatements lem₁
open import Stats.Pairs.TrainedStatements lem₁ using (ratio; module Box; Box; tωᴾ)
open import Stats.Pairs.SmallPosterior lem₁ using (klOf-mean)

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin′ : ∀ x → FinT (s x))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
         (θs : Fin 2 → Pt Θ) (α : Fin 2 → Sg)
         (a : Sg) (0≤a : 0S ≤F a) where

  open Example a 0≤a using (e; low; 0≤e; 0≤low; 0≤sixteen; module Pair)

  abstract
    pair-bounds : ExpSquare → ∀ (x₁ x₂ : D) (p q : Sg) → 0S ≤F p → p ≤F 1S → 0S ≤F q → q ≤F 1S →
      (d : Fin 2 → Sg) →
      truth s fin′ d′ tω θ₀ h hfin θs α x₁ x₂ zero ≃ 0S →
      truth s fin′ d′ tω θ₀ h hfin θs α x₁ x₂ (suc zero) ≃ ((p +S (-S a)) +S (q +S (-S a))) →
      (∀ i → guess s fin′ d′ tω θ₀ h hfin θs α x₁ x₂ i ≃ (truth s fin′ d′ tω θ₀ h hfin θs α x₁ x₂ i +S d i)) →
      d zero ≃ e → d (suc zero) ≃ 0S → ∀ (u v : Sg) →
      Normalises (truth s fin′ d′ tω θ₀ h hfin θs α x₁ x₂) u →
      Normalises (guess s fin′ d′ tω θ₀ h hfin θs α x₁ x₂) v → ∀ (K : Cut) →
      Val (klOf s fin′ d′ tω θ₀ h hfin θs α x₁ x₂ u v) K →
      (K ≤ nn e) × (nn low ≤ (nn sixteen · K))
    pair-bounds expsq x₁ x₂ p q p0 p1 q0 q1 d av₀ av₁ bw≈ d₀ d₁ u v nu nv K value =
      val-le value (nn-val e (≤S-stable 0≤e)) (≤S-stable above) ,
      val-le {low} {sixteen *S klOf s fin′ d′ tω θ₀ h hfin θs α x₁ x₂ u v} (nn-val low (≤S-stable 0≤low))
        (val-* {sixteen} {klOf s fin′ d′ tω θ₀ h hfin θs α x₁ x₂ u v} (nn-val sixteen (≤S-stable 0≤sixteen)) value)
        (≤S-stable below)
      where
      module Q = Pair expsq p q p0 p1 q0 q1 (truth s fin′ d′ tω θ₀ h hfin θs α x₁ x₂)
                   (guess s fin′ d′ tω θ₀ h hfin θs α x₁ x₂) d av₀ av₁ bw≈ d₀ d₁ u v nu nv

      above : klOf s fin′ d′ tω θ₀ h hfin θs α x₁ x₂ u v ≤F e
      above = Eq.subst (λ k → k ≤F e) (Eq.sym (klOf-mean s fin′ d′ tω θ₀ h hfin θs α x₁ x₂ u v)) Q.divergence≤

      below : low ≤F (sixteen *S klOf s fin′ d′ tω θ₀ h hfin θs α x₁ x₂ u v)
      below = Eq.subst (λ k → low ≤F (sixteen *S k))
        (Eq.sym (klOf-mean s fin′ d′ tω θ₀ h hfin θs α x₁ x₂ u v)) Q.positive

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin′ : ∀ x → FinT (s x))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z)) where

  abstract
    error-bump : (b : Pt Θ → Sg) →
      (∀ x₁ x₂ θ → headAt s fin′ d′ tω θ₀ h hfin x₁ x₂ θ ≃ ((at s fin′ x₁ θ +S at s fin′ x₂ θ) +S b θ)) →
      ∀ θ x₁ x₂ → error s fin′ d′ tω θ₀ h hfin θ x₁ x₂ ≃ (b θ₀ +S (-S b θ))
    error-bump b is θ x₁ x₂ = trans-S
      (+S-cong refl-S (-S-cong (+S-cong (is x₁ x₂ θ) (-S-cong (is x₁ x₂ θ₀)))))
      (Identities.bumps (at s fin′ x₁ θ) (at s fin′ x₂ θ) (at s fin′ x₁ θ₀) (at s fin′ x₂ θ₀) (b θ) (b θ₀))

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin′ : ∀ x → FinT (s x))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ θ₁ : Pt Θ) (two : ∀ θ → (θ ≡ θ₀) ⊎ (θ ≡ θ₁))
         (a : Sg) (0≤a : 0S ≤F a) where

  open Example a 0≤a using (ratio-upper; ratio-lower; 0≤bound)

  abstract
    -- a box for a model with two parameters whose log-ratio is r − a, r ∈ [0 , 1]
    two-box : (r : D → Sg) → (∀ x → at s fin′ x θ₁ ≃ (r x +S (-S a))) → (∀ x → at s fin′ x θ₀ ≃ 0S) →
      (∀ x → 0S ≤F r x) → (∀ x → r x ≤F 1S) → (l u : Point) → (∀ i → i ℕ.< suc d′ → l i <S u i) →
      Filled d′ (tωᴾ s fin′ d′ tω θ₀) (ratio s fin′ d′ tω θ₀ θ₀) l u →
      Box s fin′ d′ tω θ₀ l u
    two-box r is is₀ 0≤r r≤ l u l<u fill = record
      { l<u     = l<u
      ; fill    = fill
      ; bounded = λ θ → 1S +S a , λ x _ → bound x θ (two θ)
      }
      where
      bound : ∀ x θ → (θ ≡ θ₀) ⊎ (θ ≡ θ₁) → ∣ ratio s fin′ d′ tω θ₀ θ x ∣ ≤F (1S +S a)
      bound x θ (inj₁ Eq.refl) = ≈0⇒∣∣≤ (-S-inverseʳ (at s fin′ x θ₀)) 0≤bound
      bound x θ (inj₂ Eq.refl) = ∣∣≤-intro (≤F-respˡ (sym-S eq) (ratio-upper (r x) (r≤ x)))
                                          (≤F-respˡ (sym-S (-S-cong eq)) (ratio-lower (r x) (0≤r x)))
        where
        eq : ratio s fin′ d′ tω θ₀ θ₁ x ≃ (r x +S (-S a))
        eq = trans-S (+S-cong (is x) (-S-cong (is₀ x))) (Identities.minus-zero (r x +S (-S a)))
