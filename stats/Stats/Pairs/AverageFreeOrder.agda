{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Steps in the ordered field of signed values, with no integrals in
-- sight.  Used by Stats.Pairs.AverageFree*.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageFreeOrder (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Func; _⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; +-cong; *-cong; *-identityʳ; zeroˡ; zeroʳ; ≤-reflexive; +-mono; ≤-+ʳ) renaming (≤-trans to ≤-transΩ; +-comm to +-commΩ;
  +-identityˡ to +-identityˡΩ; +-identityʳ to +-identityʳΩ; refl to reflΩ; sym to symΩ; trans to transΩ; *-identityˡ to *-identityˡΩ)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; signedRing)
open Sg
open SubSemiring finite using (Is-0; Is-+)
open SgLinAlg signedRing using (Vec; Σ-cong; Σ-+; Σ-scale) renaming (Σ to ΣS; _·_ to _∙_)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (posT; negT)
open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-prod′; ∫-rect)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-stable; ≤S⇒≯S; ≤S-cancel)
open Hom using (map)
open SignedExpect lem₁ using (Int-+; Int-scale; bnd≤; bnd≈)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageFreeBase lem₁
open import Stats.Pairs.AverageFreeStatements lem₁

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (≤-trans; ≤-respˡ-≈; ≤-respʳ-≈; 0<1; <⇒≤; +-identityˡ; +-identityʳ; +-comm;
  -‿inverseʳ; distribʳ; *-identityˡ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; *-mono-<-pos; *-mono-≤-nonneg)

open R using (solve; _:=_; _:+_; _:*_; :-_)

to : ∀ {x y} → x ≤S y → x ≤F y
to {x} {y} = ≤S⇒≯S {x} {y}

from : ∀ {x y} → x ≤F y → x ≤S y
from {x} {y} = ≤S-stable {x} {y}

-- 0 ≤ a − b gives b ≤ a
move : ∀ a b → 0S ≤F (a +S (-S b)) → b ≤F a
move a b h = ≤-respˡ-≈ (+-identityˡ b)
  (≤-respʳ-≈ (solve 2 (λ a b → (a :+ (:- b)) :+ b := a) refl-S a b) (+-mono-≤ b h))

+-mono₂ : ∀ {a b c d} → a ≤F b → c ≤F d → (a +S c) ≤F (b +S d)
+-mono₂ {a} {b} {c} {d} p q = ≤-trans (+-mono-≤ c p)
  (≤-respˡ-≈ (+-comm c b) (≤-respʳ-≈ (+-comm d b) (+-mono-≤ b q)))

*-monoˡ : ∀ {c x y} → 0S ≤F c → x ≤F y → (c *S x) ≤F (c *S y)
*-monoˡ {c} {x} {y} 0≤c le = ≤-respˡ-≈ (*S-comm x c) (≤-respʳ-≈ (*S-comm y c) (*-mono-≤-nonneg 0≤c le))
  where
  *S-comm : ∀ a b → (a *S b) ≃ (b *S a)
  *S-comm = solve 2 (λ a b → a :* b := b :* a) refl-S

-- cancel a positive factor
cancel : ∀ {c x y} → 0S <S c → (c *S x) ≤F (c *S y) → x ≤F y
cancel {c} {x} {y} 0<c le y<x = le (lt (*-mono-<-pos {c = c} 0<c y<x))
  where
  comm : ∀ a b → (a *S b) ≃ (b *S a)
  comm = solve 2 (λ a b → a :* b := b :* a) refl-S
  lt : (y *S c) <S (x *S c) → (c *S y) <S (c *S x)
  lt h = IsOrderedHeytingField.<-respˡ-≈ F (comm y c) (IsOrderedHeytingField.<-respʳ-≈ F (comm x c) h)
