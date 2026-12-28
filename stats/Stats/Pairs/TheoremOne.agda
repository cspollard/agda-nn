{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Theorem 1 of the PAIRS paper in the paper's form (B24c).  Each proof has
-- the type of the same name in Stats.Pairs.TheoremOneStatements:
--
--   theorem-1-right   from a head right off a null set
--   theorem-1         from a training loss of 0
--
-- conclude that tω is marginally sufficient at every size, that the head is
-- right at every set of size M under every prior of θ, and that
-- s = A tω + b.
--
-- Route.  Stats.Pairs.AlmostAny gives the head right everywhere and tω
-- marginally sufficient at M.  So, by the minimality of s, equal sums of tω
-- give equal sums of s at size M, hence at every size (tuple-sums of
-- Stats.Pairs.Tuples).  Sufficiency of s gives that of tω at every size,
-- and Stats.Pairs.AffineFromSums the affine map.  A divergence of 0 is a
-- right posterior (zero-same of Stats.Pairs.Perfect).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TheoremOne (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using () renaming (refl to ≡-refl)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (signedRing)
open OmegaSemiring A using (_*_; 1#; refl; sym; trans; *-cong)
open SgLinAlg signedRing using (Vec)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (TQ)
open SFiniteNorm (lemOf lem₁) using (massP)
open SFiniteReweight (lemOf lem₁) using (reweightPre)
open SignedTest lem₁ using (SgT; FinT)
open HeadsStatements lem₁ using (Normalisable)
open NuisanceStatements lem₁ using (Pt; Lik; marginalPosterior)

open import Stats.Pairs.AffineFromSums lem₁ using (affine-from-sums-statement)
open import Stats.Pairs.AlmostAny lem₁ using (one-almost; density; same⇒right)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior; SumsDetermine)
open import Stats.Pairs.Perfect lem₁ using (zero-same; at-zero; normalisable)
open import Stats.Pairs.TheoremOneStatements lem₁
open import Stats.Pairs.Tuples lem₁ using (tuple-sums)

module _ {Θ Ψ : QBS S} {e} {D : Set e} (L-lik : D → Lik {Θ} {Ψ}) (ρ : Hom S Θ (TQ Ψ)) (M : ℕ)
  {n : ℕ} (tω : D → Vec n) (q : Vec n → SgT Θ) (finq : ∀ z → FinT (q z))
  {r} (Near : ℕ → D → D → Set r) (𝒳 : QBS S) (sets : Pt 𝒳 → (Fin M → D))
  {j : ℕ} (s : D → Vec j) (m : ℕ) where

  abstract
    theorem-1-right : TheoremOneRight {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets s m
    theorem-1-right (1≤m , (box , bounded) , conn , m≤M , minimal , s-sufficient) P bad law π continuity proper right =
      (λ N xs ys equal → s-sufficient N xs ys (determine N xs ys equal)) ,
      proj₂ one-size ,
      affine-from-sums-statement m tω s 1≤m box conn determine bounded
      where
      one-size : Conclusion {Θ} {Ψ} L-lik ρ M tω q finq
      one-size = one-almost {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets P bad law π continuity proper right

      determine : SumsDetermine tω s
      determine = tuple-sums m tω 1≤m box conn s {M} m≤M
        (λ f g equal → minimal f g (proj₁ one-size f g equal))

  abstract
    theorem-1 : TheoremOne {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets s m
    theorem-1 sizes P loss law π continuity isKL sees =
      theorem-1-right sizes P loss law π continuity proper right
      where
      V : Pt 𝒳 → Hom S Θ WQ
      V x = headWeight {Θ} {Ψ} L-lik ρ M tω q finq (sets x)

      W : Pt 𝒳 → Hom S Θ WQ
      W x = marginalWeight {Θ} {Ψ} L-lik ρ (sets x)

      proper : Proper {Θ} {Ψ} L-lik ρ M tω q finq
        (GoodOff {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets loss) π
      proper xs (x , off , ≡-refl) = (proj₁ both , marginal) , sees x off
        where
        both : Normalisable {Θ} (reweightPre {Θ} (V x) π) × Normalisable {Θ} (reweightPre {Θ} (W x) π)
        both = normalisable π (V x) (W x) (isKL x)

        -- the marginal posterior has the mass of π reweighted by W
        marginal : Normalisable {Θ} (marginalPosterior {Θ} {Ψ} (joint {Θ} {Ψ} L-lik ρ π)
          (setLik {Θ} {Ψ} L-lik ρ (sets x)))
        marginal = proj₁ (proj₂ both) , trans (*-cong (density {Θ} {Ψ} L-lik ρ M tω q finq π (sets x) (constW {Θ} 1#)) refl)
          (proj₂ (proj₂ both))

      right : RightOff {Θ} {Ψ} L-lik ρ M tω q finq Near 𝒳 sets loss π
      right x off = same⇒right {Θ} {Ψ} L-lik ρ M tω q finq π (sets x)
        (zero-same π (V x) (W x) (at-zero π (V x) (W x) off (isKL x)))
