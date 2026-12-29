{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The density of the marginal posteriors of θ at one data set
-- (Density of Stats.Pairs.NearLinearHiddenMeanData) without the
-- normalisers, over variables: with a and b the masses of the two
-- likelihoods, a / b times the integral of m_G · (m_F / m_G · b / a) · g
-- is that of m_F · g.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HeadAtNMeanTilted (lem₁ : LEM₁) where

open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.LogRecip using (recC; recC-cong)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; trans; *-cong; *-assoc; *-identityˡ)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open CondIID lem₁ using (jointM)
open Entropy lem₁ using (densPre; ∫-dens)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageLemmas lem₁ using (Unit)
open import Stats.Pairs.NearLinearHiddenMeanData lem₁ using (marg; mpost; ∫-mpost; module Density)

module _ {Θ Ψ : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (F G E : Hom S (_×Q_ S Θ Ψ) WQ)
  (tilt : ∀ z → (map G ⟨$⟩ z) * (map E ⟨$⟩ z) ≈ map F ⟨$⟩ z)
  (a b : Cut) (a≈ : a ≈ ∫ᴹ {_×Q_ S Θ Ψ} (jointM {Θ} {Ψ} π ρ) F) (b≈ : b ≈ ∫ᴹ {_×Q_ S Θ Ψ} (jointM {Θ} {Ψ} π ρ) G)
  (ua : Unit a) (ub : Unit b)
  (mF′ mG′ g h l : Hom S Θ WQ)
  (mF-val : ∀ θ → map mF′ ⟨$⟩ θ ≈ map (marg π ρ F) ⟨$⟩ θ)
  (mG-val : ∀ θ → map mG′ ⟨$⟩ θ ≈ map (marg π ρ G) ⟨$⟩ θ)
  (h-val : ∀ θ → map h ⟨$⟩ θ ≈
     (map mG′ ⟨$⟩ θ) * (((map mF′ ⟨$⟩ θ) * (recC (map mG′ ⟨$⟩ θ) * (b * recC a))) * (map g ⟨$⟩ θ)))
  (l-val : ∀ θ → map l ⟨$⟩ θ ≈ (map mF′ ⟨$⟩ θ) * (map g ⟨$⟩ θ)) where

  private
    module Dn = Density π ρ F G E tilt a b (recC a) (recC b) a≈ b≈ ua ub

    abstract
      h≈ : ∫ᴹ {Θ} π h ≈ ∫ᴹ {Θ} π (mulH {Θ} Dn.mG (mulH {Θ} Dn.v g))
      h≈ = ∫ᴹ-cong {Θ} π {h} {mulH {Θ} Dn.mG (mulH {Θ} Dn.v g)} (λ θ → trans (h-val θ)
        (*-cong (mG-val θ) (*-cong (*-cong (mF-val θ) (*-cong (recC-cong (mG-val θ)) refl)) refl)))

      l≈ : ∫ᴹ {Θ} π (mulH {Θ} Dn.mF g) ≈ ∫ᴹ {Θ} π l
      l≈ = ∫ᴹ-cong {Θ} π {mulH {Θ} Dn.mF g} {l} (λ θ → sym (trans (l-val θ) (*-cong (mF-val θ) refl)))

      moved : recC b * ∫ᴹ {Θ} π (mulH {Θ} Dn.mG (mulH {Θ} Dn.v g)) ≈ recC a * ∫ᴹ {Θ} π (mulH {Θ} Dn.mF g)
      moved = trans (sym (∫-mpost π ρ G (recC b) (mulH {Θ} Dn.v g)))
        (trans (sym (∫-dens {Θ} (mpost π ρ G (recC b)) Dn.v g))
          (trans (Dn.dens g) (∫-mpost π ρ F (recC a) g)))

  abstract
    tilted : (a * recC b) * ∫ᴹ {Θ} π h ≈ ∫ᴹ {Θ} π l
    tilted = trans (*-cong refl h≈)
      (trans (*-assoc _ _ _) (trans (*-cong refl moved)
        (trans (sym (*-assoc _ _ _)) (trans (*-cong ua refl) (trans (*-identityˡ _) l≈)))))
