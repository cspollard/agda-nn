{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N from any log-weights of the pool, with no model
-- (the second half of Stats.Pairs.FinalMean, used by Stats.Pairs.Hidden).
--
-- J are log-weights of the data set, p its normalisation, lin log-weights
-- of the pool.  If J is within e of lin ∘ T, up to a function B of the
-- data set, and e² ≤ sq, then
--
--   bound-loss    E KL(p ‖ r) ≤ sq × mass, r the posterior given the pool
--   bound-final   and E KL(p ‖ q) ≤ sq + κN, for a mass of 1 and a head q
--                 with E KL(r ‖ q) ≤ κN
--
-- Route.  lin, normalised, is a head; kl-normalised bounds its divergence
-- from p by e², best-head compares it with r, and split-law adds what q
-- loses against r.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HiddenBound (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 1#; refl; sym; trans; *-cong; *-identityʳ; ≤-trans;
  ≤-reflexive; +-mono)
open Bounded A using (Sg; _+S_; _*S_; 0S; finite)
open SubSemiring finite using (Is-1)
open SignedOrder A using (≃⇒≤S)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedOrderTotal lem₁ using (≤S-stable)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using (isArchimedean)
  renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_) renaming (_≤_ to _≤F_; refl to refl-S; trans to trans-S)
open import Data.Real.Abstract.Field.Properties F using (0≤+0≤)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Exp.Cosh isNaturalExp isArchimedean using (cosh-square)

open import UAT.Pairs.FinalAlgebra F L isNaturalExp using (kl-normalised; cosh-four)
import UAT.Pairs.SplitStatements F L isNaturalExp as Alg

open import Stats.Pairs.AverageFreeBase lem₁ using (val)
open import Stats.Pairs.LossBase lem₁ using (val-le; nn; nn-val) renaming (val-+ to Val-+)
open import Stats.Pairs.SplitStatements lem₁
open import Stats.Pairs.Split lem₁ using (split-law; best-head; kl-exists; normal-exists)

module _ {n : ℕ} {𝒳 𝒵 : QBS S} (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳))
         (J : Logs {n} 𝒳) (lin : Logs {n} 𝒵) (B : Pt 𝒳 → Sg) (e sq : Sg)
         (close : ∀ x i → ∣ val (J i) x - (val (lin i) (map T ⟨$⟩ x) +S B x) ∣ ≤F e)
         (0≤sq : 0S ≤F sq) (le : (e *S e) ≤F sq) where

  private
    ∫const : ∀ c → ∫ᴹ {𝒳} P (constW {𝒳} c) ≈ (c * ∫ᴹ {𝒳} P (constW {𝒳} 1#))
    ∫const c = trans (∫ᴹ-cong {𝒳} P {constW {𝒳} c} {mulH {𝒳} (constW {𝒳} c) (constW {𝒳} 1#)}
                        (λ _ → sym (*-identityʳ c)))
                 (cmul P c (constW {𝒳} 1#))

  bound-loss : Fin n → Finite {n} T P → ∀ (p : Logs {n} 𝒳) (r : Logs {n} 𝒵) → Density {n} {𝒳} p → Density {n} {𝒵} r →
    PoolPosterior {n} T P p r → Normal {n} {𝒳} J p →
    ∀ kpr → KLIs {n} {𝒳} p (pull {n} T r) kpr → ∫ᴹ {𝒳} P kpr ≤ (nn sq * ∫ᴹ {𝒳} P (constW {𝒳} 1#))
  bound-loss i₀ finiteP p r Dp Dr post (U , p≃) kpr Kpr =
    let q , Dq , v , q≃ = normal-exists {n} 𝒵 i₀ lin
        kpq , Kpq = kl-exists {n} 𝒳 p (pull {n} T q) Dp (λ x → Dq (map T ⟨$⟩ x))
    in ≤-trans (best-head {n} T P finiteP p r Dp Dr post kpr Kpr q Dq kpq Kpq)
         (≤-trans (∫ᴹ-monoX P {kpq} {constW {𝒳} (nn sq)} (λ x →
              val-le {Alg.kl (λ i → val (p i) x) (λ i → val (q i) (map T ⟨$⟩ x))} {sq} (Kpq x)
                (nn-val sq (≤S-stable 0≤sq))
                (≤S-stable (IsOrderedHeytingField.≤-trans F
                  (kl-normalised (cosh-four cosh-square) (λ i → val (p i) x) (λ i → val (q i) (map T ⟨$⟩ x))
                     (λ i → val (J i) x) (λ i → val (lin i) (map T ⟨$⟩ x)) (val U x) (val v (map T ⟨$⟩ x))
                     (B x) e (Dp x) (Dq (map T ⟨$⟩ x)) (λ i → p≃ i x) (λ i → q≃ i (map T ⟨$⟩ x)) (close x))
                  le))))
           (≤-reflexive (∫const (nn sq))))

  bound-final : Fin n → ∫ᴹ {𝒳} P (constW {𝒳} 1#) ≈ 1# → ∀ (p : Logs {n} 𝒳) (r : Logs {n} 𝒵) → Density {n} {𝒳} p →
    Density {n} {𝒵} r → PoolPosterior {n} T P p r → Normal {n} {𝒳} J p →
    ∀ (q : Logs {n} 𝒵) → Density {n} {𝒵} q → ∀ krq → KLIs {n} {𝒳} (pull {n} T r) (pull {n} T q) krq →
    ∀ κN → 0S ≤F κN → ∫ᴹ {𝒳} P krq ≤ nn κN →
    ∀ kpq → KLIs {n} {𝒳} p (pull {n} T q) kpq → ∫ᴹ {𝒳} P kpq ≤ nn (sq +S κN)
  bound-final i₀ mass≈1 p r Dp Dr post normal q Dq krq Krq κN 0≤κN mean kpq Kpq =
    let finiteP = let m , h = Is-1 in m , ≤-trans (≤-reflexive mass≈1) h
        kpr , Kpr = kl-exists {n} 𝒳 p (pull {n} T r) Dp (λ x → Dr (map T ⟨$⟩ x))
        loss = ≤-trans (bound-loss i₀ finiteP p r Dp Dr post normal kpr Kpr)
                 (≤-reflexive (trans (*-cong refl mass≈1) (*-identityʳ (nn sq))))
    in ≤-trans (≤-reflexive (split-law {n} T P finiteP p q r Dp Dq Dr post kpq kpr krq Kpq Kpr Krq))
         (≤-trans (+-mono loss mean)
           (val-le {sq +S κN} {sq +S κN}
              (Val-+ {sq} {κN} (nn-val sq (≤S-stable 0≤sq)) (nn-val κN (≤S-stable 0≤κN)))
              (nn-val (sq +S κN) (≤S-stable (0≤+0≤ 0≤sq 0≤κN)))
              (≃⇒≤S {sq +S κN} {sq +S κN} refl-S)))
