{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The law of the truth (Stats.Pairs.HeadAtNStatements) as an iterated
-- integral: (θ , ψ) from the prior, then n independent data, each with
-- the density p at (θ , ψ); forget ψ.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.QualityLaw (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; trans; *-identityʳ)
open Bounded A using (0S)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-map; mapM; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SFiniteStrong (lemOf lem₁) using (fixH)
open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-prod′)
open FinProd lem₁ using (ΠQ; prodⁿ)
open Entropy lem₁ using (densPre; ∫-dens)
open SignedTest lem₁ using (SgT; FinT; constT; FinT-constT)
open CondIID lem₁ using (jointM)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁ using (DN; tens; νN; JN; Pθ)
open import Stats.Pairs.AverageData lem₁ using (iid-law)
open import Stats.Pairs.HeadAtNStatements lem₁ using (truth; forget; Xs)
open import Stats.Pairs.NearLinearStatements lem₁ using (p)

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    Φ : QBS S
    Φ = _×Q_ S Θ Ψ

    μ : C.Pre (XW Φ)
    μ = jointM {Θ} {Ψ} π ρ

    lik : Hom S (_×Q_ S Φ D) WQ
    lik = p {Φ} {D} μ ν s fin

  -- p at φ, and the law of one datum
  lik-at : Pt Φ → Hom S D WQ
  lik-at φ = fixH {Φ} {D} φ lik

  datumLaw : Pt Φ → C.Pre (XW D)
  datumLaw φ = densPre {D} ν (lik-at φ)

  dataLaw : Pt Φ → ∀ n → C.Pre (XW (DN {Φ} {D} n))
  dataLaw φ n = prodⁿ n (λ _ → D) (λ _ → datumLaw φ)

  -- g (θ , xs) as a function of ((θ , ψ) , xs), at φ
  atφ : ∀ n → Hom S (_×Q_ S Θ (DN {Φ} {D} n)) WQ → Pt Φ → Hom S (DN {Φ} {D} n) WQ
  atφ n g φ = fixH {Φ} {DN {Φ} {D} n} φ (_∘H_ S g (forget π ρ ν s fin n))

  -- φ ↦ the mean of g over the data at φ
  meanφ : ∀ n → Hom S (_×Q_ S Θ (DN {Φ} {D} n)) WQ → Hom S Φ WQ
  meanφ n g = intR {Φ} {DN {Φ} {D} n} (νN {Φ} {D} μ ν lik s fin n)
    (mulH {_×Q_ S Φ (DN {Φ} {D} n)} (tens lik n) (_∘H_ S g (forget π ρ ν s fin n)))

  abstract
    meanφ-at : ∀ n g φ → map (meanφ n g) ⟨$⟩ φ ≈ ∫ᴹ {DN {Φ} {D} n} (dataLaw φ n) (atφ n g φ)
    meanφ-at n g φ = trans (intR-pt {Φ} {XD} V H φ)
      (trans (∫ᴹ-cong {XD} V {fixH {Φ} {XD} φ H} {mulH {XD} F (atφ n g φ)} (λ _ → refl))
        (trans (sym (∫-dens {XD} V F (atφ n g φ)))
          (sym (iid-law {Φ} {D} μ ν lik zero-test (FinT-constT 0S) n φ (atφ n g φ)))))
      where
      XD : QBS S
      XD = DN {Φ} {D} n
      V : C.Pre (XW XD)
      V = νN {Φ} {D} μ ν lik s fin n
      H : Hom S (_×Q_ S Φ XD) WQ
      H = mulH {_×Q_ S Φ XD} (tens lik n) (_∘H_ S g (forget π ρ ν s fin n))
      F : Hom S XD WQ
      F = fixH {Φ} {XD} φ (tens lik n)
      zero-test : SgT (_×Q_ S Φ D)
      zero-test = constT 0S

    ∫law : ∀ n g → ∫ᴹ {_×Q_ S Θ (DN {Φ} {D} n)} (truth π ρ ν s fin n) g ≈ ∫ᴹ {Φ} μ (meanφ n g)
    ∫law n g = trans (∫ᴹ-map {_×Q_ S Φ XD} {_×Q_ S Θ XD} fg (JN {Φ} {D} μ ν lik s fin n) g)
      (trans (∫-dens {_×Q_ S Φ XD} B (tens lik n) (_∘H_ S g fg))
        (∫-prod′ {Φ} {XD} μ V (mulH {_×Q_ S Φ XD} (tens lik n) (_∘H_ S g fg))))
      where
      XD : QBS S
      XD = DN {Φ} {D} n
      V : C.Pre (XW XD)
      V = νN {Φ} {D} μ ν lik s fin n
      B : C.Pre (XW (_×Q_ S Φ XD))
      B = prodPre {Φ} {XD} μ V
      fg : Hom S (_×Q_ S Φ XD) (_×Q_ S Θ XD)
      fg = forget π ρ ν s fin n

    datum-mass : ∀ φ → ∫ᴹ {D} ν (lik-at φ) ≈ 1# → ∫ᴹ {D} (datumLaw φ) (constW {D} 1#) ≈ 1#
    datum-mass φ h = trans (∫-dens {D} ν (lik-at φ) (constW {D} 1#))
      (trans (∫ᴹ-cong {D} ν {mulH {D} (lik-at φ) (constW {D} 1#)} {lik-at φ} (λ _ → *-identityʳ _)) h)
