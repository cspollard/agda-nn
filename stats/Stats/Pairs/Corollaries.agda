{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Corollaries of the PAIRS theorem, for exponential families.  Each
-- proof has the type of the same name in Stats.Pairs.CorollaryStatements:
--
--   smaller-size        sufficient at M is sufficient at every N ≤ M
--   one-size            one training size M ≥ 2 is enough
--   one-size-affine     and then the statistic is affine in the embedding
--   one-prior           one proper prior is enough
--   one-size-one-prior, one-size-one-prior-affine   the two together
--   same-class          the statistic is affine in each of two embedders
-- Which priors are proper is in Stats.Pairs.ProperPriors.
--
-- Route.  By PosteriorContrast, sufficiency at N says that equal sums of N
-- embeddings give equal contrasts ⟨η(θ₀) − η(θ₁), Σ tstar⟩ (Contrasts N).
-- Add one datum to both sets: it cancels, so Contrasts (N + 1) gives
-- Contrasts N.  Under one prior that sees every θ, equal posteriors give
-- equal likelihood ratios (qbs's full-head), and their logarithms are the
-- contrasts.  The solving for one embedding in same-class is
-- Stats.Pairs.AffineFactor.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Corollaries (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Group as GroupProperties
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (≤⇒≤′)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.HeadsPrior using (module HeadsPrior)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Inference.PosteriorContrastAlg using (module PosteriorContrastAlg)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong)
open OmegaSemiring A using (_≈_; _*_; sym; trans; *-cong; *-comm)
open SgLinAlg signedRing using (Vec; _≈V_; _·_; _*Mv_; _*M_; Σ-cong; Σ-+)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; atSg; expW-+)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open HeadsPrior lem₁ using (full-head)
open NuisanceStatements lem₁ using (SameRatio)
open PosteriorContrast lem₁
  using (SameContrast; Δη; same⇒Δη; Δη⇒same; pairPrior; ηAt; expW-inj; contrast⇒posterior; posterior⇒contrast)
open PosteriorContrastAlg signedRing using (drop-expo)
open Hom

private
  module R = CommutativeRing signedRing
  open GroupProperties R.+-group using (∙-cancelˡ)

open import Stats.Pairs.AffineFactor signedRing using (factor)
open import Stats.Pairs.CorollaryStatements lem₁
open import Stats.Pairs.ProperPriors lem₁ using (exponent; likelihood-at)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt; joined-pairs-theorem; joined-statistic-affine)

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) where

  private
    Point : Set₁
    Point = Setoid.Carrier (QBS.Carrier Θ)

    Δ : Point → Point → Vec k
    Δ = Δη {Θ} η A-stat finη finA

  module _ {e} {D : Set e} (tstar : D → Vec k) where

    private
      -- Equal likelihood ratios are equal contrasts.
      ratio⇒contrast : ∀ μ {N} (xs ys : Fin N → D) →
        SameRatio (map (likelihood {Θ} η A-stat finη finA tstar μ xs) ⟨$⟩_)
                  (map (likelihood {Θ} η A-stat finη finA tstar μ ys) ⟨$⟩_) →
        SameContrast {Θ} η A-stat finη finA (λ i → tstar (xs i)) (λ i → tstar (ys i))
      ratio⇒contrast μ {N} xs ys same θ₀ θ₁ =
        drop-expo N (sumV (λ i → tstar (xs i))) (sumV (λ i → tstar (ys i)))
          (ηAt {Θ} η A-stat finη finA θ₀) (ηAt {Θ} η A-stat finη finA θ₁) (atSg A-stat finA θ₀) (atSg A-stat finA θ₁)
          (expW-inj {ex xs θ₀ +S ex ys θ₁} {ex ys θ₀ +S ex xs θ₁}
            (trans (expW-+ (ex xs θ₀) (ex ys θ₁)) (trans logs (sym (expW-+ (ex ys θ₀) (ex xs θ₁))))))
        where
        ex : (Fin N → D) → Point → Sg
        ex zs θ = exponent {Θ} η A-stat finη finA tstar zs θ
        at = likelihood-at {Θ} η A-stat finη finA tstar μ

        logs : expW (ex xs θ₀) * expW (ex ys θ₁) ≈ expW (ex ys θ₀) * expW (ex xs θ₁)
        logs = trans (*-cong (sym (at xs θ₀)) (sym (at ys θ₁)))
          (trans (same θ₀ θ₁) (trans (*-cong (at xs θ₁) (at ys θ₀)) (*-comm (expW (ex xs θ₁)) (expW (ex ys θ₀)))))

    module _ {m : ℕ} (tω : D → Vec m) where

      private
        Contrasts : ℕ → Set (lsuc 0ℓ ⊔ˡ e)
        Contrasts N = ∀ (xs ys : Fin N → D) → sumV (λ i → tω (xs i)) ≈V sumV (λ i → tω (ys i)) →
          ∀ θ₀ θ₁ → Δ θ₀ θ₁ · sumV (λ i → tstar (xs i)) ≃ Δ θ₀ θ₁ · sumV (λ i → tstar (ys i))

        to-contrasts : ∀ {N} → SufficientAt {Θ} η A-stat finη finA tstar tω N → Contrasts N
        to-contrasts suff xs ys equal θ₀ θ₁ = same⇒Δη {Θ} η A-stat finη finA t t′
          (posterior⇒contrast {Θ} η A-stat finη finA t t′ (λ φ₀ φ₁ → suff xs ys equal (pairPrior {Θ} φ₀ φ₁))) θ₀ θ₁
          where
          t = λ i → tstar (xs i)
          t′ = λ i → tstar (ys i)

        from-contrasts : ∀ {N} → Contrasts N → SufficientAt {Θ} η A-stat finη finA tstar tω N
        from-contrasts contrasts xs ys equal = contrast⇒posterior {Θ} η A-stat finη finA t t′
          (Δη⇒same {Θ} η A-stat finη finA t t′ (contrasts xs ys equal))
          where
          t = λ i → tstar (xs i)
          t′ = λ i → tstar (ys i)

        -- One more datum in both sets cancels.
        drop-one : ∀ N → Contrasts (suc N) → Contrasts N
        drop-one zero    contrasts xs ys equal θ₀ θ₁ = ≃-refl
        drop-one (suc n) contrasts xs ys equal θ₀ θ₁ =
          ∙-cancelˡ (Δ θ₀ θ₁ · tstar x) _ _ (≃-trans (≃-sym (split xs))
            (≃-trans (contrasts (cons xs) (cons ys) (λ j → +S-cong ≃-refl (equal j)) θ₀ θ₁) (split ys)))
          where
          x = xs zero

          cons : (Fin (suc n) → D) → Fin (suc (suc n)) → D
          cons zs zero    = x
          cons zs (suc i) = zs i

          split : ∀ zs → Δ θ₀ θ₁ · sumV (λ i → tstar (cons zs i)) ≃
            Δ θ₀ θ₁ · tstar x +S Δ θ₀ θ₁ · sumV (λ i → tstar (zs i))
          split zs = ≃-trans (Σ-cong k (λ j → R.distribˡ (Δ θ₀ θ₁ j) (tstar x j) (sumV (λ i → tstar (zs i)) j)))
            (Σ-+ k (λ j → Δ θ₀ θ₁ j *S tstar x j) (λ j → Δ θ₀ θ₁ j *S sumV (λ i → tstar (zs i)) j))

        drop-to : ∀ {N M} → N ≤′ M → Contrasts M → Contrasts N
        drop-to ≤′-refl        contrasts = contrasts
        drop-to (≤′-step N≤M) contrasts = drop-to N≤M (drop-one _ contrasts)

      smaller-size : SmallerSize {Θ} η A-stat finη finA tstar tω
      smaller-size N≤M suff = from-contrasts (drop-to (≤⇒≤′ N≤M) (to-contrasts suff))

      one-size : OneSize {Θ} η A-stat finη finA tstar tω
      one-size (l , u , l<u , box , joined) 2≤M suff =
        joined-pairs-theorem {Θ} η A-stat finη finA tstar tω {l} {u} l<u box joined (smaller-size 2≤M suff)

      one-size-affine : OneSizeAffine {Θ} η A-stat finη finA tstar tω
      one-size-affine ((l , u , l<u , box , joined) , ω , cont) 2≤M suff separates =
        joined-statistic-affine {Θ} η A-stat finη finA tstar tω {l} {u} l<u box joined {ω} cont separates
          (λ xs ys equal θ₀ θ₁ → smaller-size 2≤M suff xs ys equal (pairPrior {Θ} θ₀ θ₁))

      one-prior : OnePrior {Θ} η A-stat finη finA tstar tω
      one-prior μ N (normalisable , sees) suff xs ys equal = contrast⇒posterior {Θ} η A-stat finη finA
        (λ i → tstar (xs i)) (λ i → tstar (ys i))
        (ratio⇒contrast μ xs ys (full-head {Θ} μ (likelihood {Θ} η A-stat finη finA tstar μ xs)
          (likelihood {Θ} η A-stat finη finA tstar μ ys) (normalisable xs) (normalisable ys)
          (suff xs ys equal) (sees xs ys) (sees ys xs)))

      one-size-one-prior : OneSizeOnePrior {Θ} η A-stat finη finA tstar tω
      one-size-one-prior regular 2≤M μ proper suff = one-size regular 2≤M (one-prior μ _ proper suff)

      one-size-one-prior-affine : OneSizeOnePriorAffine {Θ} η A-stat finη finA tstar tω
      one-size-one-prior-affine regular 2≤M μ proper suff = one-size-affine regular 2≤M (one-prior μ _ proper suff)

    module _ {m₁ m₂ : ℕ} (t₁ : D → Vec m₁) (t₂ : D → Vec m₂) where

      same-class : SameClass {Θ} η A-stat finη finA tstar t₁ t₂
      same-class regular₁ regular₂ separates 2≤M₁ 2≤M₂ suff₁ suff₂ =
        A₁ , b₁ , A₂ , b₂ , affine₁ , affine₂ , λ R left →
          R *M A₂ , R *Mv (λ j → b₂ j +S -S b₁ j) ,
          factor tstar t₁ t₂ A₁ b₁ A₂ b₂ affine₁ affine₂ R left
        where
        first = one-size-affine t₁ regular₁ 2≤M₁ suff₁ separates
        second = one-size-affine t₂ regular₂ 2≤M₂ suff₂ separates
        A₁ = proj₁ first
        b₁ = proj₁ (proj₂ first)
        affine₁ = proj₂ (proj₂ first)
        A₂ = proj₁ second
        b₂ = proj₁ (proj₂ second)
        affine₂ = proj₂ (proj₂ second)
