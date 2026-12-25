{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- qbs's signed values are Cauchy complete (agda-reals'
-- IsCauchyComplete).  This is about qbs only and belongs there, beside
-- QBS.Reals.SignedInstance, which has the other structures; qbs has no
-- statement of it yet.
--
--   signed-suprema     an increasing sequence of non-negative values with an
--                      upper bound has a least one: such values are cuts,
--                      and qbs has the suprema of increasing cuts
--   signed-complete    so every regular sequence has a limit
--                      (Upstream.Complete.Suprema)
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Complete (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (⨆; ⨆-ub; ⨆-lub; Increasing) renaming
  (Carrier to Cut; _≤_ to _≤ᶜ_; ≤-refl to ≤ᶜ-refl; ≤-trans to ≤ᶜ-trans; ≤-reflexive to ≤ᶜ-reflexive;
   +-mono to +ᶜ-mono; +-identityʳ to +ᶜ-identityʳ; sym to symᶜ)
open Bounded A using (Bnd; Sg; _≃_; 0S; ι; ≃-sym; ≃-refl)
open SignedField lem₁ using (nonneg-rep)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-cancel; ≤S-intro; ≤S-resp; ≤S-trans; ≤S-stable; ≤S⇒≯S)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete)
open import Upstream.Complete.Suprema F L using (HasSuprema⁺; sup⇒complete)

private
  -- The order of non-negative values is that of their cuts.
  to-cut : ∀ {a b} (fa : Bnd a) (fb : Bnd b) → ι {a} fa ≤S ι {b} fb → a ≤ᶜ b
  to-cut {a} {b} fa fb h = ≤ᶜ-trans (≤ᶜ-reflexive (symᶜ (+ᶜ-identityʳ a)))
    (≤ᶜ-trans (≤S-cancel {ι {a} fa} {ι {b} fb} h) (≤ᶜ-reflexive (+ᶜ-identityʳ b)))

  from-cut : ∀ {a b} (fa : Bnd a) (fb : Bnd b) → a ≤ᶜ b → ι {a} fa ≤S ι {b} fb
  from-cut {a} {b} fa fb h = ≤S-intro {ι {a} fa} {ι {b} fb} (+ᶜ-mono h ≤ᶜ-refl)

signed-suprema : HasSuprema⁺
signed-suprema z 0≤z inc b z≤b = s , (λ n → ≤S⇒≯S {z n} {s} (upper n)) , λ c z≤c → ≤S⇒≯S {s} {c} (least c z≤c)
  where
  cut : ∀ x → 0S ≤S x → Σ[ d ∈ Cut ] Σ[ fd ∈ Bnd d ] (x ≃ ι {d} fd)
  cut x h = nonneg-rep {x} h

  zᶜ = λ n → cut (z n) (≤S-stable {0S} {z n} (0≤z n))

  c : ℕ → Cut
  c n = proj₁ (zᶜ n)

  fin : ∀ n → Bnd (c n)
  fin n = proj₁ (proj₂ (zᶜ n))

  rep : ∀ n → z n ≃ ι {c n} (fin n)
  rep n = proj₂ (proj₂ (zᶜ n))

  -- An upper bound of z is one of the cuts.
  bound : ∀ x → (∀ n → z n ≤S x) → Σ[ d ∈ Cut ] Σ[ fd ∈ Bnd d ] (x ≃ ι {d} fd) × (∀ n → c n ≤ᶜ d)
  bound x z≤x = proj₁ xᶜ , proj₁ (proj₂ xᶜ) , proj₂ (proj₂ xᶜ) , λ n →
    to-cut (fin n) (proj₁ (proj₂ xᶜ))
      (≤S-resp {z n} {ι {c n} (fin n)} {x} {ι {proj₁ xᶜ} (proj₁ (proj₂ xᶜ))} (rep n) (proj₂ (proj₂ xᶜ)) (z≤x n))
    where xᶜ = cut x (≤S-trans {0S} {z 0} {x} (≤S-stable {0S} {z 0} (0≤z 0)) (z≤x 0))

  increasing : Increasing c
  increasing n = to-cut (fin n) (fin (suc n))
    (≤S-resp {z n} {ι {c n} (fin n)} {z (suc n)} {ι {c (suc n)} (fin (suc n))} (rep n) (rep (suc n))
      (≤S-stable {z n} {z (suc n)} (inc n)))

  sup : Cut
  sup = ⨆ c increasing

  bᶜ = bound b (λ n → ≤S-stable {z n} {b} (z≤b n))

  sup-fin : Bnd sup
  sup-fin = proj₁ (proj₁ (proj₂ bᶜ)) , ≤ᶜ-trans (⨆-lub c increasing (proj₂ (proj₂ (proj₂ bᶜ)))) (proj₂ (proj₁ (proj₂ bᶜ)))

  s : Sg
  s = ι {sup} sup-fin

  upper : ∀ n → z n ≤S s
  upper n = ≤S-resp {ι {c n} (fin n)} {z n} {s} {s} (≃-sym {z n} {ι {c n} (fin n)} (rep n)) (≃-refl {s})
    (from-cut (fin n) sup-fin (⨆-ub c increasing n))

  least : ∀ x → (∀ n → z n ≤ x) → s ≤S x
  least x z≤x = ≤S-resp {s} {s} {ι {proj₁ xᶜ} (proj₁ (proj₂ xᶜ))} {x} (≃-refl {s})
    (≃-sym {x} {ι {proj₁ xᶜ} (proj₁ (proj₂ xᶜ))} (proj₁ (proj₂ (proj₂ xᶜ))))
    (from-cut sup-fin (proj₁ (proj₂ xᶜ)) (⨆-lub c increasing (proj₂ (proj₂ (proj₂ xᶜ)))))
    where xᶜ = bound x (λ n → ≤S-stable {z n} {x} (z≤x n))

signed-complete : IsCauchyComplete
signed-complete = sup⇒complete signed-suprema
