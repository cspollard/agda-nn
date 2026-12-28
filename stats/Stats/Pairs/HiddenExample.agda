{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of hidden-final (Stats.Pairs.HiddenStatements) can all be
-- met at once, at every N.
--
--   Θ , Ψ       θ = 1 or 3, ψ = 1 or 2; ψ is integrated out
--   model       Gaussian with mean θψ (Stats.Pairs.HiddenExampleModel)
--   data        x ∈ [0, ∞], with the statistic t x = min (x, 1)
--   embedder    tω = t, the statistic itself
--   training    pairs (M = 2, m = 1), the head h the log marginal
--               likelihood at the pool, so of loss 0 (κ = 0)
--   size N      the data sets and pool of Stats.Pairs.FinalExampleData
--
--   minimal     t is StrongMinimal for θ, as 3 > 2 · 1
--   example     so hidden-final applies
--
-- The parts are in HiddenExampleBounds (the head and c) and
-- HiddenExampleTraining (the training hypothesis).
--
-- What it does not show.  The embedder is the statistic itself, and the
-- head is chosen exact, not trained.  The law of the training pairs and of
-- the N data is a product of uniform measures on [0, 1)
-- (Stats.Pairs.FinalExampleData), not the law of data from this model.  c
-- is far below the truth.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HiddenExample (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Vec.Base using ([]; _∷_) renaming (Vec to Tuple)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε)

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
open ExpFamAlg signedRing using (sumV)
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
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; 0≤∣x∣; ≈0⇒∣∣≤)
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
open import Stats.Pairs.Hidden lem₁ using (hidden-final)
open import Stats.Pairs.SmallExampleModel lem₁ using (Datum; tv; tv≥0; tv≤1)
open import Stats.Pairs.SmallExampleLoss lem₁ using (normaliser)
open import Stats.Pairs.FinalExampleData lem₁ using (module At)
open import Stats.Pairs.HiddenExampleModel lem₁
open import Stats.Pairs.HiddenExampleMinimal lem₁ using (ℓ; marginals; minimal)

open import Stats.Pairs.HiddenExampleBounds lem₁
open import Stats.Pairs.HiddenExampleTraining lem₁

private
  module R = CommutativeRing signedRing

------------------------------------------------------------------------
-- the embedder's sums of one datum fill [0, 1]

private
  l u : Vec 1
  l _ = 0S
  u _ = 1S

  contains = proj₁ (proj₂ (proj₂ (proj₂ PE.regular)))

  abstract
    tv-in : ∀ x → (0S ≤F (tv x +S 0S)) × ((tv x +S 0S) ≤F 1S)
    tv-in x = ≤F-respʳ (R.sym (R.+-identityʳ _)) (tv≥0 x) , ≤F-respˡ (R.sym (R.+-identityʳ _)) (tv≤1 x)

reach : TupleReach η A-stat finη finA ρ α PE.t 0 PE.t 0 0
reach = ext l , ext u , ext-< (λ _ → 0<1) , fill , bounded , joined , λ _ → z≤n
  where
  fill : ∀ a → Filled 0 (sums η A-stat finη finA ρ α PE.t 0 PE.t 0)
    (coordinate η A-stat finη finA ρ α PE.t 0 PE.t 0 a) (ext l) (ext u)
  fill a = record
    { section = λ y → ContainsBox.section contains (res y) ∷ []
    ; attains = λ y inside → λ
        { zero _ → R.trans (R.+-identityʳ _)
                     (ContainsBox.attains contains (res y) (res-in {l = l} {u} y inside) zero)
        ; (suc _) (s≤s ()) }
    }

  bounded : ∀ a → Σ[ B ∈ Sg ] (∀ v → _ → ∣ coordinate η A-stat finη finA ρ α PE.t 0 PE.t 0 a v ∣ ≤F B)
  bounded zero = 1S , λ { (x ∷ []) _ → ∣∣≤-intro (proj₂ (tv-in x))
    (≤F-trans (-‿≤0 (proj₁ (tv-in x))) (<⇒≤ 0<1)) }
    where
    -‿≤0 : ∀ {y : Sg} → 0S ≤F y → (-S y) ≤F 0S
    -‿≤0 {y} le = ≤F-respˡ (R.+-identityˡ _) (≤F-respʳ (R.-‿inverseʳ y) (+-mono-≤ (-S y) le))

  joined : _
  joined = λ { (x ∷ []) → (x ∷ []) , (λ
    { zero _ → mk∈ (proj₁ (tv-in x)) (proj₂ (tv-in x))
    ; (suc _) (s≤s ()) }) , ε }

------------------------------------------------------------------------
-- size N, and all together

private
  bᵢ : Fin 2 → Pt BoolQ → Sg
  bᵢ i ψ = ∣ ηv i ψ ∣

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

    coords : PoolCoords η A-stat finη finA ρ α PE.t 0 PE.t (ℓ PE.t) (At.sets N) (At.T N) (At.P N)
    coords = (λ _ → At.zᵗ N) , λ { zero x → R.trans (At.zᵗ-pool N x)
      (R.sym (sum-at N (λ m → PE.t (At.sets N x m)))) ; (suc ()) x }

  example : PoolFinal η A-stat finη finA ρ α PE.t 0 PE.t (ℓ PE.t) (At.sets N) (At.T N) (At.P N)
              H (tupleEps 0 0 0 1S)
  example = hidden-final η A-stat finη finA ρ α PE.t 0 PE.t (ℓ PE.t) (At.sets N) (At.T N) (At.P N)
    (ℓ PE.t {2}) h 𝒯 draws Q (marginals PE.t) (marginals PE.t) coords (point N) H bound₁
    c 1S 1S 0S kl training ≤F-refl mean-kl strict 1S (minimal PE.t) 0 0 reach (s≤s (s≤s z≤n))
