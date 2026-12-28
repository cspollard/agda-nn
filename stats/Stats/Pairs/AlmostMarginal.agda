{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem from a continuous head that is right on a dense set
-- of data sets, with a nuisance ψ that is never shown to the head.  Each
-- proof has the type of the same name in
-- Stats.Pairs.AlmostMarginalStatements:
--
--   dense-marginal       from a head right under every δ_θ₀ + δ_θ₁
--   one-prior-marginal   from a head right under one prior
--
-- Route.  The marginal posterior of θ is the prior reweighted by the
-- marginal likelihood e^{L xs θ} (qbs's marginal-density), so this is
-- Stats.Pairs.AlmostWeights with E = L, which is continuous in xs as
-- LogContinuous says.  Equal pools then give proportional marginal
-- likelihoods.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AlmostMarginal (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.HeadsPrior using (module HeadsPrior)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; _+S_; -S_; signedRing; ≃-refl; ≃-trans; +S-cong)
open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; trans; *-cong)
open SgLinAlg signedRing using (Vec; _≈V_)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-cong)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; _≈ᴹ_)
open SFiniteIncl (lemOf lem₁) using (ιPre)
open SFiniteNorm (lemOf lem₁) using (massP; normPre; ∫-normPre)
open SFiniteReweight (lemOf lem₁) using (reweightPre)
open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open HeadsPrior lem₁ using (full-head)
open HeadsStatements lem₁ using (Normalisable; SamePosterior)
open Nuisance lem₁ using (marginal-density)
open NuisanceStatements lem₁ using (Pt; Lik; marginalPosterior; marginalLik)
open PosteriorContrast lem₁ using (pairPrior; point; norm-scale; reweight-scale)
open Hom

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; :-_; _:=_)

open import Stats.Pairs.Affine lem₁ using (_≤1/_)
open import Stats.Pairs.AlmostLimit lem₁ using (near-sym; sum-near)
import Stats.Pairs.AlmostStatements lem₁ as Almost
import Stats.Pairs.AlmostWeights lem₁ as AW
open import Stats.Pairs.AlmostMarginalStatements lem₁
open import Stats.Pairs.MarginalStatements lem₁ using (Prior; MarginalSufficientAt)

------------------------------------------------------------------------
-- Measures that agree have the same normalised posteriors

private
  same-to : ∀ {Θ : QBS S} (p p′ q : Prior Θ) → _≈ᴹ_ {Θ} q p′ →
    (∀ c c′ (hc : massP {Θ} p * c ≈ 1#) (hc′ : massP {Θ} q * c′ ≈ 1#) →
      _≈ᴹ_ {Θ} (ιPre {Θ} (normPre {Θ} p c hc)) (ιPre {Θ} (normPre {Θ} q c′ hc′))) →
    ∀ c c′ (hc : massP {Θ} p * c ≈ 1#) (hc′ : massP {Θ} p′ * c′ ≈ 1#) →
      _≈ᴹ_ {Θ} (ιPre {Θ} (normPre {Θ} p c hc)) (ιPre {Θ} (normPre {Θ} p′ c′ hc′))
  same-to {Θ} p p′ q eq h c c′ hc hc′ f = trans (h c c′ hc hq f)
    (trans (∫-normPre {Θ} q c′ hq f) (trans (*-cong (refl {c′}) (eq f)) (sym (∫-normPre {Θ} p′ c′ hc′ f))))
    where
    hq : massP {Θ} q * c′ ≈ 1#
    hq = trans (*-cong (eq (constW {Θ} 1#)) (refl {c′})) hc′

------------------------------------------------------------------------

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  (ρ : Hom S Θ (TQ Ψ)) {e} {D : Set e} (tstar : D → Vec k) (M : ℕ)
  {n : ℕ} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z)) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

    Data : Set e
    Data = Fin M → D

    V : Data → Hom S Θ WQ
    V xs = headWeight {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq xs

    lk : Prior Θ → Data → Lik {Θ} {Ψ}
    lk π xs = lik {Θ} {Ψ} η A-stat finη finA ρ tstar M π xs

    W : Prior Θ → Data → Hom S Θ WQ
    W π xs = marginalLik {Θ} {Ψ} ρ (lk π xs)

    P : Prior Θ → Data → Prior Θ
    P π xs = marginalPosterior {Θ} {Ψ} (joint {Θ} {Ψ} η A-stat finη finA ρ tstar M π) (lk π xs)

    density : ∀ π xs → _≈ᴹ_ {Θ} (P π xs) (reweightPre {Θ} (W π xs) π)
    density π xs = marginal-density {Θ} {Ψ} π ρ (lk π xs)

    Right : Prior Θ → Data → Set₁
    Right π xs = RightAt {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq π xs

    right⇒same : ∀ π xs → Right π xs → SamePosterior {Θ} π (V xs) (W π xs)
    right⇒same π xs right = same-to (reweightPre {Θ} (V xs) π) (reweightPre {Θ} (W π xs) π) (P π xs)
      (density π xs) right

    same⇒right : ∀ π xs → SamePosterior {Θ} π (V xs) (W π xs) → Right π xs
    same⇒right π xs same = same-to (reweightPre {Θ} (V xs) π) (P π xs) (reweightPre {Θ} (W π xs) π)
      (λ f → sym (density π xs f)) same

  -- what Stats.Pairs.AlmostWeights needs, from ContinuousMarginal
  private
    module With (continuous : Almost.HeadContinuous q finq)
      (marginal : ContinuousMarginal {Θ} {Ψ} η A-stat finη finA ρ tstar M) where

      L : Data → Pt Θ → Sg
      L = proj₁ marginal

      module Gen = AW.Argument {Θ} {k} {e} {D} {n} tstar tω M q finq L

      weighs : ∀ π xs → Gen.Weighs xs (W π xs)
      weighs π xs θ = proj₁ (proj₂ marginal) π xs θ

      L-near : ∀ θ xs m → Σ[ ε ∈ ℕ ] (∀ (ys : Data) → (∀ i j → (tstar (xs i) j +S -S tstar (ys i) j) ≤1/ ε) →
        (L xs θ +S -S L ys θ) ≤1/ m)
      L-near θ xs m = proj₁ sums , λ ys close → near-sym (proj₂ cont ys
        (proj₂ sums (λ i → tstar (ys i)) (λ i → tstar (xs i)) (λ i j → near-sym (close i j))))
        where
        cont = proj₂ (proj₂ marginal) θ xs m
        sums = sum-near {k} M (proj₁ cont)

      module _ (star : ∀ xs → Gen.Star xs) where

        sufficient : MarginalSufficientAt {Θ} {Ψ} η A-stat finη finA tstar
          (joint {Θ} {Ψ} η A-stat finη finA ρ tstar M) tω M
        sufficient xs ys equal π = norm-scale {Θ} (expW d) (P π xs) (P π ys) proportional
          where
          θ₀ : Pt Θ
          θ₀ = point {Θ} π

          d : Sg
          d = L xs θ₀ +S -S L ys θ₀

          shifted : ∀ θ → L xs θ ≃ d +S L ys θ
          shifted θ = ≃-trans (solve 2 (λ a b → a := (a :+ b) :+ (:- b)) ≃-refl (L xs θ) (L ys θ₀))
            (≃-trans (+S-cong (Gen.star-cross continuous star xs ys equal θ θ₀) ≃-refl)
              (solve 3 (λ a b c → (a :+ b) :+ (:- c) := (b :+ (:- c)) :+ a) ≃-refl (L ys θ) (L xs θ₀) (L ys θ₀)))

          weights : ∀ θ → (map (W π xs) ⟨$⟩ θ) ≈ (expW d * (map (W π ys) ⟨$⟩ θ))
          weights θ = trans (weighs π xs θ) (trans (expW-cong {L xs θ} {d +S L ys θ} (shifted θ))
            (trans (expW-+ d (L ys θ)) (*-cong (refl {expW d}) (sym (weighs π ys θ)))))

          proportional : _≈ᴹ_ {Θ} (P π xs) (scalePre {Θ} (expW d) (P π ys))
          proportional f = trans (density π xs f)
            (trans (reweight-scale {Θ} (expW d) (W π xs) (W π ys) π weights f)
            (trans (∫ᴹ-scale {Θ} (expW d) (reweightPre {Θ} (W π ys) π) f)
            (trans (*-cong (refl {expW d}) (sym (density π ys f)))
              (sym (∫ᴹ-scale {Θ} (expW d) (P π ys) f)))))

        conclusion : Conclusion {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq
        conclusion = sufficient , λ π xs → same⇒right π xs (Gen.star-head xs (star xs) (W π xs) (weighs π xs) π)

  module _ {g} (Good : Data → Set g) where

    abstract
      dense-marginal : DenseMarginal {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq Good
      dense-marginal continuous marginal dense right =
        With.conclusion continuous marginal
          (With.Gen.limit continuous marginal continuous (With.L-near continuous marginal) Good dense star)
        where
        star : ∀ ys → Good ys → With.Gen.Star continuous marginal ys
        star ys good θ₀ θ₁ = With.Gen.pair-star continuous marginal ys (W μ ys)
          (With.weighs continuous marginal μ ys) θ₀ θ₁ (right⇒same μ ys (right θ₀ θ₁ ys good))
          where
          μ : Prior Θ
          μ = pairPrior {Θ} θ₀ θ₁

      one-prior-marginal : OnePriorMarginal {Θ} {Ψ} η A-stat finη finA ρ tstar M tω q finq Good
      one-prior-marginal π continuous marginal dense proper right =
        With.conclusion continuous marginal
          (With.Gen.limit continuous marginal continuous (With.L-near continuous marginal) Good dense star)
        where
        star : ∀ ys → Good ys → With.Gen.Star continuous marginal ys
        star ys good θ₀ θ₁ = With.Gen.ratio-star continuous marginal ys (W π ys)
          (With.weighs continuous marginal π ys) θ₀ θ₁
          (full-head {Θ} π (V ys) (W π ys) (proj₁ (proj₁ (proper ys good))) normalised
            (right⇒same π ys (right ys good))
            (λ θ → proj₁ (proj₂ (proper ys good) θ)) (λ θ → proj₂ (proj₂ (proper ys good) θ)) θ₀ θ₁)
          where
          normalised : Normalisable {Θ} (reweightPre {Θ} (W π ys) π)
          normalised = proj₁ (proj₂ (proj₁ (proper ys good))) ,
            trans (*-cong (sym (density π ys (constW {Θ} 1#))) refl) (proj₂ (proj₂ (proj₁ (proper ys good))))
