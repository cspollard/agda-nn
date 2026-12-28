{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem at one size for any likelihood L x (θ , ψ), with the
-- nuisance ψ never shown to the head (B24b).  Each proof has the type of
-- the same name in Stats.Pairs.TheoremOneStatements:
--
--   one-dense    from a head right under one prior on a dense set of data
--                sets: it is right at every set of size M under every
--                prior, and tω is marginally sufficient at M
--   one-almost   the same from a head right off a null set of a law of
--                full support
--
-- Route.  The marginal posterior of θ is the prior reweighted by the
-- marginal likelihood e^{ℓ xs θ} (qbs's marginal-density), so
-- Stats.Pairs.AlmostWeights applies with E = ℓ; no family of likelihoods is
-- used.  Its limit step is proved again here (`limit`) for any notion of
-- nearness on D, from the continuity of tω, ℓ and the head.  The other
-- steps of AlmostWeights do not see its statistic, so a trivial one is put
-- there.  Data sets off a null set are dense by Stats.Pairs.OffNull.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AlmostAny (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core using () renaming (refl to ≡-refl)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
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
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; expW-+; expW-cong; atSg)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; TQ; ∫ᴹ; _≈ᴹ_)
open SFiniteIncl (lemOf lem₁) using (ιPre)
open SFiniteNorm (lemOf lem₁) using (massP; normPre; ∫-normPre)
open SFiniteReweight (lemOf lem₁) using (reweightPre)
open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale)
open SignedTest lem₁ using (SgT; FinT)
open HeadsPrior lem₁ using (full-head)
open HeadsStatements lem₁ using (Normalisable; SamePosterior)
open Nuisance lem₁ using (marginal-density)
open NuisanceStatements lem₁ using (Pt; Lik; marginalPosterior)
open PosteriorContrast lem₁ using (point; norm-scale; reweight-scale)
open Hom

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; shrink-ˡ; shrink-ʳ)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; :-_; _:=_)
open import UAT.Pairs.SumsArithmetic F L using (total; total-≥)

open import Stats.Pairs.Affine lem₁ using (_≤1/_)
open import Stats.Pairs.AlmostLimit lem₁ using (near-sym; sum-near; near-all; defect)
import Stats.Pairs.AlmostStatements lem₁ as Almost
import Stats.Pairs.AlmostWeights lem₁ as AW
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.OffNull lem₁ using (off-null)
open import Stats.Pairs.TheoremOneStatements lem₁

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

module _ {Θ Ψ : QBS S} {e} {D : Set e} (L-lik : D → Lik {Θ} {Ψ}) (ρ : Hom S Θ (TQ Ψ)) (M : ℕ)
  {n : ℕ} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z)) where

  private
    Data : Set e
    Data = Fin M → D

    V : Data → Hom S Θ WQ
    V = headWeight {Θ} {Ψ} L-lik ρ M tω q finq

    W : Data → Hom S Θ WQ
    W = marginalWeight {Θ} {Ψ} L-lik ρ

    P : Prior Θ → Data → Prior Θ
    P π xs = marginalPosterior {Θ} {Ψ} (joint {Θ} {Ψ} L-lik ρ π) (setLik {Θ} {Ψ} L-lik ρ xs)

    Right : Prior Θ → Data → Set₁
    Right = RightAt {Θ} {Ψ} L-lik ρ M tω q finq

  density : ∀ π xs → _≈ᴹ_ {Θ} (P π xs) (reweightPre {Θ} (W xs) π)
  density π xs = marginal-density {Θ} {Ψ} π ρ (setLik {Θ} {Ψ} L-lik ρ xs)

  right⇒same : ∀ π xs → Right π xs → SamePosterior {Θ} π (V xs) (W xs)
  right⇒same π xs right = same-to (reweightPre {Θ} (V xs) π) (reweightPre {Θ} (W xs) π) (P π xs)
    (density π xs) right

  same⇒right : ∀ π xs → SamePosterior {Θ} π (V xs) (W xs) → Right π xs
  same⇒right π xs same = same-to (reweightPre {Θ} (V xs) π) (P π xs) (reweightPre {Θ} (W xs) π)
    (λ f → sym (density π xs f)) same

  module _ {r} (Near : ℕ → D → D → Set r)
    (continuity : Continuity {Θ} {Ψ} L-lik ρ M tω q finq Near) where

    private
      decreasing = proj₁ continuity
      embedder = proj₁ (proj₂ continuity)
      marginal = proj₁ (proj₂ (proj₂ continuity))
      head = proj₂ (proj₂ (proj₂ continuity))

      ℓ : Data → Pt Θ → Sg
      ℓ = proj₁ marginal

      none : D → Vec 0
      none _ ()

      module Gen = AW.Argument {Θ} {0} {e} {D} {n} none tω M q finq ℓ

      -- the pool and the head's log-weight, as in Gen
      Z : Data → Vec n
      Z xs = sumV (λ i → tω (xs i))

      h : Vec n → Pt Θ → Sg
      h z θ = atSg (q z) (finq z) θ

      weighs : ∀ xs → Gen.Weighs xs (W xs)
      weighs xs θ = proj₁ (proj₂ marginal) xs θ

      -- (*) passes from a dense set of data sets to every one
      limit : ∀ {g} (Good : Data → Set g) → Dense {Θ} {Ψ} L-lik ρ M tω q finq Near Good →
        (∀ ys → Good ys → Gen.Star ys) → ∀ xs → Gen.Star xs
      limit Good dense star xs θ₀ θ₁ = near-all at-precision
        where
        at-precision : ∀ k → ((h (Z xs) θ₀ +S ℓ xs θ₁) +S -S (h (Z xs) θ₁ +S ℓ xs θ₀)) ≤1/ k
        at-precision k = defect k
          (head-near θ₀ (proj₁ (head θ₀ (Z xs) k₂)) (proj₂ (head θ₀ (Z xs) k₂))
            (λ j → shrink-ˡ δ₀ δ₁ (pools j)))
          (head-near θ₁ (proj₁ (head θ₁ (Z xs) k₂)) (proj₂ (head θ₁ (Z xs) k₂))
            (λ j → shrink-ʳ δ₀ δ₁ (pools j)))
          (near-sym (proj₂ (proj₂ (proj₂ marginal) θ₀ xs k₂) ys
            (λ i → decreasing (ℕP.≤-trans (ℕP.m≤m+n ε₀ ε₁) (ℕP.m≤n+m _ (total δt))) _ _ (close i))))
          (near-sym (proj₂ (proj₂ (proj₂ marginal) θ₁ xs k₂) ys
            (λ i → decreasing (ℕP.≤-trans (ℕP.m≤n+m ε₁ ε₀) (ℕP.m≤n+m _ (total δt))) _ _ (close i))))
          (star ys good θ₀ θ₁)
          where
          k₂ = (k ⊗ 1) ⊗ 1
          δ₀ = proj₁ (head θ₀ (Z xs) k₂)
          δ₁ = proj₁ (head θ₁ (Z xs) k₂)
          ε₀ = proj₁ (proj₂ (proj₂ marginal) θ₀ xs k₂)
          ε₁ = proj₁ (proj₂ (proj₂ marginal) θ₁ xs k₂)
          sums = sum-near {n} M (δ₀ + δ₁)
          dz = proj₁ sums

          δt : Fin M → ℕ
          δt i = proj₁ (embedder (xs i) dz)

          approx = dense xs (total δt + (ε₀ + ε₁))
          ys = proj₁ approx
          good = proj₁ (proj₂ approx)
          close = proj₂ (proj₂ approx)

          pools : ∀ j → (Z ys j +S -S Z xs j) ≤1/ (δ₀ + δ₁)
          pools = proj₂ sums (λ i → tω (ys i)) (λ i → tω (xs i))
            (λ i → proj₂ (embedder (xs i) dz) (ys i)
              (decreasing (ℕP.≤-trans (total-≥ δt i) (ℕP.m≤m+n _ _)) _ _ (close i)))

          head-near : ∀ θ δ → (∀ z′ → (∀ j → (z′ j +S -S Z xs j) ≤1/ δ) →
              (h z′ θ +S -S h (Z xs) θ) ≤1/ k₂) →
            (∀ j → (Z ys j +S -S Z xs j) ≤1/ δ) → (h (Z xs) θ +S -S h (Z ys) θ) ≤1/ k₂
          head-near θ δ est near = near-sym (est (Z ys) near)

    -- from (*) at every data set
    conclusion : (∀ xs → Gen.Star xs) → Conclusion {Θ} {Ψ} L-lik ρ M tω q finq
    conclusion star = sufficient , λ π xs → same⇒right π xs (Gen.star-head xs (star xs) (W xs) (weighs xs) π)
      where
      sufficient : MarginalSufficient {Θ} {Ψ} L-lik ρ tω M
      sufficient xs ys equal π = norm-scale {Θ} (expW d) (P π xs) (P π ys) proportional
        where
        θ₀ : Pt Θ
        θ₀ = point {Θ} π

        d : Sg
        d = ℓ xs θ₀ +S -S ℓ ys θ₀

        shifted : ∀ θ → ℓ xs θ ≃ d +S ℓ ys θ
        shifted θ = ≃-trans (solve 2 (λ a b → a := (a :+ b) :+ (:- b)) ≃-refl (ℓ xs θ) (ℓ ys θ₀))
          (≃-trans (+S-cong (Gen.star-cross head star xs ys equal θ θ₀) ≃-refl)
            (solve 3 (λ a b c → (a :+ b) :+ (:- c) := (b :+ (:- c)) :+ a) ≃-refl (ℓ ys θ) (ℓ xs θ₀) (ℓ ys θ₀)))

        weights : ∀ θ → (map (W xs) ⟨$⟩ θ) ≈ (expW d * (map (W ys) ⟨$⟩ θ))
        weights θ = trans (weighs xs θ) (trans (expW-cong {ℓ xs θ} {d +S ℓ ys θ} (shifted θ))
          (trans (expW-+ d (ℓ ys θ)) (*-cong (refl {expW d}) (sym (weighs ys θ)))))

        proportional : _≈ᴹ_ {Θ} (P π xs) (scalePre {Θ} (expW d) (P π ys))
        proportional f = trans (density π xs f)
          (trans (reweight-scale {Θ} (expW d) (W xs) (W ys) π weights f)
          (trans (∫ᴹ-scale {Θ} (expW d) (reweightPre {Θ} (W ys) π) f)
          (trans (*-cong (refl {expW d}) (sym (density π ys f)))
            (sym (∫ᴹ-scale {Θ} (expW d) (P π ys) f)))))

    module _ {g} (Good : Data → Set g) where

      abstract
        one-dense : OneDense {Θ} {Ψ} L-lik ρ M tω q finq Near Good
        one-dense π _ dense proper right = conclusion (limit Good dense star)
          where
          star : ∀ ys → Good ys → Gen.Star ys
          star ys good θ₀ θ₁ = Gen.ratio-star ys (W ys) (weighs ys) θ₀ θ₁
            (full-head {Θ} π (V ys) (W ys) (proj₁ (proj₁ (proper ys good))) normalised
              (right⇒same π ys (right ys good))
              (λ θ → proj₁ (proj₂ (proper ys good) θ)) (λ θ → proj₂ (proj₂ (proper ys good) θ)) θ₀ θ₁)
            where
            normalised : Normalisable {Θ} (reweightPre {Θ} (W ys) π)
            normalised = proj₁ (proj₂ (proj₁ (proper ys good))) ,
              trans (*-cong (sym (density π ys (constW {Θ} 1#))) refl) (proj₂ (proj₂ (proj₁ (proper ys good))))

module _ {Θ Ψ : QBS S} {e} {D : Set e} (L-lik : D → Lik {Θ} {Ψ}) (ρ : Hom S Θ (TQ Ψ)) (M : ℕ)
  {n : ℕ} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z))
  {r} (Near : ℕ → D → D → Set r) (𝒳 : QBS S) (sets : Pt 𝒳 → (Fin M → D)) where

  -- the data sets off a null set are dense
  off-dense : ∀ P bad → Law {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets P bad →
    Dense {Θ} {Ψ} L-lik ρ M tω q finq Near (GoodOff {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets bad)
  off-dense P bad (null , full) xs k = sets x , (x , proj₁ (proj₂ found) , ≡-refl) ,
    proj₂ (proj₂ support) x (proj₂ (proj₂ found))
    where
    support = full xs k
    found = off-null {𝒳} P bad (proj₁ support) null (proj₁ (proj₂ support))
    x = proj₁ found

  abstract
    one-almost : OneAlmost {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets
    one-almost P bad law π continuity proper right =
      one-dense {Θ} {Ψ} L-lik ρ M tω q finq Near continuity _ π continuity (off-dense P bad law) proper
        (λ { xs (x , off , ≡-refl) → right x off })
