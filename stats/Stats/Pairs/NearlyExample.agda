{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of nearly-hidden-final (Stats.Pairs.NearlyStatements)
-- can all be met at once, with ε > 0, at every N.
--
--   Θ , Ψ       θ = 1 or 3, ψ = 1 or 2; ψ is integrated out
--   family      Gaussian with mean θψ, with the statistic t x = min (x, 1)
--               of a datum x ∈ [0, ∞] (Stats.Pairs.HiddenExampleModel)
--   true model  its exponent plus ε (t x)² at θ = 3, ψ = 2
--               (Stats.Pairs.NearlyExampleModel)
--   embedder    tω = t
--   training    pairs (M = 2, m = 1), the head h the log marginal
--               likelihood of the family at the pool.  Its loss on the true
--               model is at most (2 ε)²
--   ε , e       ε = γ / 64 and e = 1/2, with γ > 0 the lower bound of the
--               posterior masses (UAT.Pairs.NearlyArithmetic)
--   size N      the data sets and pool of Stats.Pairs.FinalExampleData
--
--   0<ε         ε is positive
--   example     so nearly-hidden-final applies
--
-- What it does not show.  That the loss of the head is not 0, that the true
-- posterior differs from the family's, or that ψ changes a posterior: none
-- of these is proved, only that ε > 0.  By its definition the perturbation
-- is 0 but at θ = 3, ψ = 2.  The embedder is the statistic of
-- the family, and the head is chosen, not trained.  ε is far smaller than
-- the masses, and the balls are the whole space.  The law of the training
-- pairs and of the N data is a product of uniform measures on [0, 1)
-- (Stats.Pairs.FinalExampleData), not the law of data from either model.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearlyExample (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Vec.Base using ([]; _∷_) renaming (Vec to Tuple)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; sym; trans; +-identityʳ; zeroˡ; ≤-trans; ≤-reflexive; 0-least)
  renaming (_*_ to _·ᶜ_)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_) renaming (Σ to ΣS)
open ExpFamAlg signedRing using (sumV; scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open ExpWeight lem₁ using (atSg)
open SignedOrderTotal lem₁ using (≤S-stable) renaming (_<S_ to _<F_)
open EmbeddingSizeReals lem₁ using (isNaturalExp) renaming (expS to exp)
open BoolOn S using (BoolQ; trueQ; falseQ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; 0<1; <⇒≤; *-pos; ≤-antisym; +-mono-<) renaming (_≤_ to _≤F_; ≤-refl to ≤F-refl;
  ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; <-respˡ-≈ to <-respˡ; <-respʳ-≈ to <-respʳ;
  ≤-<-trans to ≤<-trans)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; +-mono-<-≤; +-mono-<ˡ; -‿anti-<; 0≤+0≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; 0≤∣x∣; 0≤*0≤)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (isExp; exp-mono-<) renaming (exp-cong to exp-congˢ)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-mono-≤)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_)

open import UAT.Base F L using (Point)
open import UAT.Pairs.SmallStatements F L isNaturalExp using (Normalises; sixtyfour; mean; sumᶠ)
open import UAT.Pairs.StableStatements F L using (Filled)
open import UAT.Pairs.TuplesStable F L using (tupleEps)

open import Stats.Pairs.Affine lem₁ using (module ContainsBox; ext-<; res-in)
open import Stats.Pairs.Coordinates lem₁ using (ext; res)
open import Stats.Pairs.LossBase lem₁ using (Val; val-≃; nn; nn-val)
open import Stats.Pairs.SmallStatements lem₁ using (Ball)
import Stats.Pairs.PerfectExample lem₁ as PE
open import Stats.Pairs.HiddenStatements lem₁
open import Stats.Pairs.NearlyStatements lem₁
open import Stats.Pairs.Nearly lem₁ using (nearly-hidden-final)
open import Stats.Pairs.SmallExampleModel lem₁ using (Datum; tv; tv≥0; tv≤1)
open import Stats.Pairs.SmallExampleLoss lem₁ using (normaliser)
open import Stats.Pairs.FinalExampleData lem₁ using (module At)
open import Stats.Pairs.HiddenExampleModel lem₁
open import Stats.Pairs.HiddenExampleMinimal lem₁ using (ℓ; marginals; minimal)

open import Stats.Pairs.HiddenExample lem₁ using (reach)
open import Stats.Pairs.HiddenExampleBounds lem₁ using (h)
open import Stats.Pairs.NearlyExampleModel lem₁
open import Stats.Pairs.NearlyExampleBounds lem₁ using (γ; 0<γ; γ≤1)
open import Stats.Pairs.NearlyExampleLogs lem₁ using (𝒯; draws; Q)
open import Stats.Pairs.NearlyExampleLoss lem₁ using (module Losses)
open import Stats.Pairs.NearlyExampleTraining lem₁ using (module Trained)
open import Stats.Pairs.NearlyExampleNumbers lem₁

private
  module R = CommutativeRing signedRing

0<ε : 0S <F ε
0<ε = proj₁ facts

private
  0<e : 0S <F e
  0<e = proj₁ (proj₂ facts)

  DD≤1 : (scaleA 2 ε +S scaleA 2 ε) ≤F 1S
  DD≤1 = proj₁ (proj₂ (proj₂ facts))

  small : (((scaleA 2 ε +S scaleA 2 ε) +S (scaleA 2 ε +S scaleA 2 ε)) +S
            ((scaleA 2 ε +S scaleA 2 ε) +S (scaleA 2 ε +S scaleA 2 ε))) ≤F e
  small = proj₁ (proj₂ (proj₂ (proj₂ facts)))

  wide : (e +S (scaleA 2 ε +S scaleA 2 ε)) ≤F 1S
  wide = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ facts))))

private
  0≤ε : 0S ≤F ε
  0≤ε = <⇒≤ 0<ε

open Perturbed ε 0≤ε
open Losses ε 0≤ε using (kl; mean-kl)
open Trained ε e 0≤ε 0<e DD≤1 small using (training)

private
  abstract
    0≤κ : 0S ≤F (scaleA 2 ε *S scaleA 2 ε)
    0≤κ = 0≤*0≤ 0≤D 0≤D
      where
      0≤D : 0S ≤F scaleA 2 ε
      0≤D = 0≤+0≤ 0≤ε (0≤+0≤ 0≤ε ≤F-refl)

  bᵢ : Fin 2 → Pt BoolQ → Sg
  bᵢ i ψ = ∣ ηv i ψ ∣

-- the bound of the family's natural parameters.  (Not that of
-- HiddenExample: comparing with its private terms takes minutes)
H : Sg
H = (bᵢ zero trueQ +S bᵢ zero falseQ) +S (bᵢ (suc zero) trueQ +S bᵢ (suc zero) falseQ)

private
  abstract
    bound₁ : Bound₁ η A-stat finη finA ρ α PE.t H
    bound₁ i ψ = ≤F-respˡ (R.sym (R.+-identityʳ _)) (below i ψ)
      where
      left : ∀ {x y : Sg} → 0S ≤F y → x ≤F (x +S y)
      left {x} le = ≤F-respˡ (R.+-identityʳ x) (+-mono-≤ˡ x le)

      right : ∀ {x y : Sg} → 0S ≤F x → y ≤F (x +S y)
      right {x} {y} le = ≤F-respˡ (R.+-identityˡ y) (+-mono-≤ y le)

      0≤pair : ∀ i → 0S ≤F (bᵢ i trueQ +S bᵢ i falseQ)
      0≤pair i = 0≤+0≤ (0≤∣x∣ _) (0≤∣x∣ _)

      below : ∀ i ψ → bᵢ i ψ ≤F H
      below zero (inj₁ _) = ≤F-trans (left (0≤∣x∣ _)) (left (0≤pair (suc zero)))
      below zero (inj₂ _) = ≤F-trans (right (0≤∣x∣ _)) (left (0≤pair (suc zero)))
      below (suc zero) (inj₁ _) = ≤F-trans (left (0≤∣x∣ _)) (right (0≤pair zero))
      below (suc zero) (inj₂ _) = ≤F-trans (right (0≤∣x∣ _)) (right (0≤pair zero))

private
  -- a data set of size N
  point : ∀ N → Pt (At.𝒳 N)
  point zero    = tt
  point (suc N) = 0# , point N

module _ (N : ℕ) where

  private
    sum-at : ∀ n (f : Fin n → Vec 1) → sumV f zero ≃ sumᶠ (λ i → f i zero)
    sum-at zero    f = R.refl
    sum-at (suc n) f = R.+-cong R.refl (sum-at n (λ i → f (suc i)))

    coords : PoolCoords η A-stat finη finA ρ α PE.t 0 PE.t (ℓ̃ {N}) (At.sets N) (At.T N) (At.P N)
    coords = (λ _ → At.zᵗ N) , λ { zero x → R.trans (At.zᵗ-pool N x)
      (R.sym (sum-at N (λ m → PE.t (At.sets N x m)))) ; (suc ()) x }

    -- StrongMinimal of the family at (e + 2 M ε) + (e + 2 M ε) ≤ 1 + 1
    minimal′ : StrongMinimal η A-stat finη finA ρ α PE.t (ℓ PE.t {2})
      ((e +S (scaleA 2 ε +S scaleA 2 ε)) +S (e +S (scaleA 2 ε +S scaleA 2 ε))) 1S
    minimal′ xs ys near = minimal PE.t xs ys (λ i j → ≤F-trans (near i j)
      (≤F-trans (+-mono-≤ (e +S (scaleA 2 ε +S scaleA 2 ε)) wide) (+-mono-≤ˡ 1S wide)))

  example : PoolFinalNear η A-stat finη finA ρ α PE.t s̃ 0 PE.t (ℓ PE.t) ℓ̃ (At.sets N) (At.T N) (At.P N)
              (λ _ → 0S) ε H (tupleEps 0 0 0 1S)
  example = nearly-hidden-final η A-stat finη finA ρ α PE.t s̃ 0 PE.t (ℓ PE.t) ℓ̃ (At.sets N) (At.T N) (At.P N)
    (λ _ → 0S) ε (ℓ PE.t {2}) ℓ̃ h 𝒯 draws Q (marginals PE.t) (marginals PE.t) truly truly close coords
    (point N) H bound₁ γ e 1S (scaleA 2 ε *S scaleA 2 ε) kl training 0≤κ mean-kl (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ facts))))) 1S (<⇒≤ 0<1) minimal′
    0 0 reach (s≤s (s≤s z≤n))
