{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of theorem-1 (Stats.Pairs.TheoremOne) can all be met.
-- The model, data, embedder t x = min (x , 1), head and law are those of
-- Stats.Pairs.AlmostMarginalExample: θ, ψ ∈ {1 , 2}, ψ a nuisance that
-- changes the likelihood.  Here
--
--   L x           the likelihood of one datum of that model
--   s = tω = t    the statistic is the embedder
--   Near n x y    t x and t y are within 1/(n+1)
--   π             the prior of θ with a point mass at 1 and at 2
--   loss          0, the divergence of the head's posterior from the
--                 marginal posterior, as the head is right
--   M = 2, m = 1
--
--   example       theorem-1 applies
--
-- The model and the hypotheses on it are in
-- Stats.Pairs.TheoremOneExampleHyps.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TheoremOneExample (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (tabulate)
open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
import Level

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Inference.HeadsPrior using (module HeadsPrior)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; _+S_; -S_; 0S; 1S; signedRing)
open OmegaSemiring A using (_≈_; 0#; 1#; _*_; _+_; refl; sym; trans; *-cong; +-cong; +-comm; *-identityˡ; *-identityʳ; zeroˡ; ≤-trans; ≤-reflexive; ≤-+ʳ)
open SgLinAlg signedRing using (Vec; _≈V_)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-pos; expW-fin)
open Product (lemOf lem₁) using (cmul)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (TQ; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_)
open SFiniteIncl (lemOf lem₁) using (ιPre)
open SFiniteNorm (lemOf lem₁) using (massP; normPre; ∫-normPre; inv-resp)
open SFiniteReweight (lemOf lem₁) using (reweightPre; mulH; ∫ᴹ-reweight)
open SignedLog lem₁ using (PosQ; PosQ-one)
open SignedTest lem₁ using (SgT; FinT)
open HeadsPrior lem₁ using (atom-seen)
open HeadsStatements lem₁ using (lik; Normalisable; SamePosterior; Atom; Seen)
open Nuisance lem₁ using (marg-at; marginal-density)
open NuisanceStatements lem₁ using (Pt; Lik; marginalPosterior; marginalLik; marg; SameMarginal)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior; sum-inverse)
open BoolOn S using (BoolQ; trueQ; falseQ)
open Hom
open ExpFamilyPost lem₁ using (module Posteriors)
open ExpFamilyPostAux lem₁ using (prodW-zero; prodW-suc)

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (≤-trans to ≤F-trans)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])
open import Data.Real.Abstract.Field.Modulus F using (1/[1+]-anti)
open import UAT.Pairs.SumsArithmetic F L using (unit-bound)

open import Stats.Pairs.Affine lem₁ using (_≤1/_)
open import Stats.Pairs.AlmostLimit lem₁ using (sum-near)
open import Stats.Pairs.AlmostAny lem₁ using (right⇒same; density)
import Stats.Pairs.AlmostMarginalExample lem₁ as Ex
import Stats.Pairs.AlmostMarginalStatements lem₁ as Fam
open import Stats.Pairs.ConverseMinimal lem₁ using (sufficient; marg-pos)
open import Stats.Pairs.ConverseStatements lem₁ using (ψ-test)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.Perfect lem₁ using (same-zero)
open import Stats.Pairs.PerfectExample lem₁ using (t; 𝒳; sets; ν²; support)
open import Stats.Pairs.TheoremOne lem₁ using (theorem-1)
open import Stats.Pairs.TheoremOneStatements lem₁
open import Stats.Pairs.TheoremOneExampleHyps lem₁

------------------------------------------------------------------------
-- The prior π, for any weights (over variables, so that the model is not
-- unfolded)

private
  atom : ∀ θ → Atom {BoolQ} (∫ᴹ {BoolQ} π) θ
  atom (inj₁ _) = 1# , PosQ-one , λ U → ≤-trans (≤-reflexive (*-identityˡ (map U ⟨$⟩ trueQ)))
    (≤-trans ≤-+ʳ (≤-reflexive (sym (∫-pairPrior {BoolQ} trueQ falseQ U))))
  atom (inj₂ _) = 1# , PosQ-one , λ U → ≤-trans (≤-reflexive (*-identityˡ (map U ⟨$⟩ falseQ)))
    (≤-trans ≤-+ʳ (≤-reflexive (trans (+-comm (map U ⟨$⟩ falseQ) (map U ⟨$⟩ trueQ))
      (sym (∫-pairPrior {BoolQ} trueQ falseQ U)))))

  seen : ∀ (v w : Hom S BoolQ WQ) θ → Seen {BoolQ} π v w θ
  seen v w θ = atom-seen {BoolQ} π θ (atom θ) v w

  -- a weight e^a at 1 and e^b at 2 can be normalised
  normalisable : ∀ (v : Hom S BoolQ WQ) a b → (map v ⟨$⟩ trueQ) ≈ expW a → (map v ⟨$⟩ falseQ) ≈ expW b →
    Normalisable {BoolQ} (reweightPre {BoolQ} v π)
  normalisable v a b at-a at-b = proj₁ inverted , inv-resp (sym mass) (proj₂ inverted)
    where
    inverted = sum-inverse (expW a) (expW b) (expW-pos a) (expW-fin a) (expW-fin b)

    mass : massP {BoolQ} (reweightPre {BoolQ} v π) ≈ expW a + expW b
    mass = trans (∫ᴹ-reweight {BoolQ} v π (constW {BoolQ} 1#))
      (trans (∫-pairPrior {BoolQ} trueQ falseQ (mulH {BoolQ} v (constW {BoolQ} 1#)))
        (+-cong (trans (*-identityʳ (map v ⟨$⟩ trueQ)) at-a) (trans (*-identityʳ (map v ⟨$⟩ falseQ)) at-b)))

  head-normalisable : ∀ (u : SgT BoolQ) (fu : FinT u) → Normalisable {BoolQ} (reweightPre {BoolQ} (expWT u) π)
  head-normalisable u fu = normalisable (expWT u) (atSg u fu trueQ) (atSg u fu falseQ) refl refl

------------------------------------------------------------------------
-- The loss is 0, and π sees both values of θ

private
  V W : (Fin 2 → Data) → Hom S BoolQ WQ
  V xs = headWeight {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq xs
  W xs = marginalWeight {BoolQ} {BoolQ} L-lik Ex.ρ xs

  V-normalisable : ∀ xs → Normalisable {BoolQ} (reweightPre {BoolQ} (V xs) π)
  V-normalisable xs = head-normalisable (Ex.q (sumV (λ i → t (xs i)))) (Ex.finq (sumV (λ i → t (xs i))))

  abstract
    W-normalisable : ∀ xs → Normalisable {BoolQ} (reweightPre {BoolQ} (W xs) π)
    W-normalisable xs =
      normalisable (W xs) (ℓ xs trueQ) (ℓ xs falseQ) (log-marginal xs trueQ) (log-marginal xs falseQ)

    -- the head's posterior is the marginal one, for the sets' likelihoods
    right : ∀ xs → RightAt {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq π xs
    right xs = transfer-right xs (Ex.head-right π xs)

  loss : Hom S 𝒳 WQ
  loss = constW {𝒳} 0#

  abstract
    is-KL : LossIsKL {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq Near 𝒳 sets t 1 loss π
    is-KL x = same-zero π (V (sets x)) (W (sets x)) (V-normalisable (sets x)) (W-normalisable (sets x))
      (right⇒same {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq π (sets x) (right (sets x)))

    sees : SeesOff {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq Near 𝒳 sets t 1 loss π
    sees x _ θ = seen (V (sets x)) (W (sets x)) θ , seen (W (sets x)) (V (sets x)) θ

    law : Law {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq Near 𝒳 sets ν² loss
    law = null , full
      where
      null : ∫ᴹ {𝒳} ν² loss ≈ 0#
      null = trans (∫ᴹ-cong {𝒳} ν² {loss} {mulH {𝒳} (constW {𝒳} 0#) loss} (λ _ → sym (zeroˡ _)))
        (trans (cmul {𝒳} ν² 0# loss) (zeroˡ _))

      full : FullSupport {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq Near 𝒳 sets ν²
      full xs n =
        let U , charged , close = support xs n
        in U , charged , λ x there i → proj₁ (close x there) i

------------------------------------------------------------------------
-- All together

example : Everything {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq Near 𝒳 sets t 1
example = theorem-1 {BoolQ} {BoolQ} L-lik Ex.ρ 2 t Ex.q Ex.finq Near 𝒳 sets t 1 sizes ν² loss law π continuity is-KL sees
