{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- For Stats.Pairs.NearlyExample: the pairs of data and, as finite
-- measurable functions of the pair, the normalised log posteriors of the
-- true model (p) and of the head (q).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearlyExampleLogs (lem₁ : LEM₁) where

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
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; sym; trans; +-identityʳ; zeroˡ; *-cong; *-identityʳ; ≤-trans; ≤-reflexive)
  renaming (_*_ to _·ᶜ_)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; finite; mk≃)
open SubSemiring finite using (Is-0)
open SgLinAlg signedRing using (Vec; _≈V_; Σ-cong) renaming (Σ to ΣS)
open ExpFamAlg signedRing using (sumV; scaleA)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open ExpWeight lem₁ using (atSg)
open FinProd lem₁ using (projQ)
open SignedTest lem₁ using (_∘T_)
open SignedOrderTotal lem₁ using (≤S-stable) renaming (_<S_ to _<F_)
open EmbeddingSizeReals lem₁ using (isNaturalExp) renaming (expS to exp)
open BoolOn S using (BoolQ; trueQ; falseQ)
open SignedInstance lem₁ using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; 0<1; <⇒≤; *-pos; ≤-antisym) renaming (_≤_ to _≤F_; ≤-refl to ≤F-refl;
  ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; <-respˡ-≈ to <-respˡ; <-respʳ-≈ to <-respʳ;
  ≤-<-trans to ≤<-trans)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-<-≤; +-mono-<ˡ; -‿anti-<; -‿anti-≤; 0≤+0≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-lower; ∣∣-cong; ∣+∣≤; ∣x-y∣≈∣y-x∣; ∣-x∣≈∣x∣; 0≤*0≤; -0≈0)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (isExp; exp-mono-<; exp-0; exp-+) renaming (exp-cong to exp-congˢ)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-mono-≤)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_)

open import UAT.Base F L using (Point)
open import UAT.Pairs.SmallStatements F L isNaturalExp using (Normalises; sixtyfour; mean; posterior; logodds; sumᶠ)
open import UAT.Pairs.StableStatements F L using (Filled)
open import UAT.Pairs.TuplesStable F L using (tupleEps)

open import Stats.Pairs.Affine lem₁ using (module ContainsBox; ext-<; res-in)
open import Stats.Pairs.Coordinates lem₁ using (ext; res)
open import Stats.Pairs.LossBase lem₁ using (Val; val-≃; nn; nn-val)
open import Stats.Pairs.SmallStatements lem₁ using (Ball)
import Stats.Pairs.PerfectExample lem₁ as PE
open import Stats.Pairs.HiddenStatements lem₁
open import Stats.Pairs.SmallExampleModel lem₁ using (Datum; tv; tv≥0; tv≤1)
open import Stats.Pairs.SmallExampleLoss lem₁ using (normaliser)
open import Stats.Pairs.HiddenExampleModel lem₁
open import Stats.Pairs.HiddenExampleMinimal lem₁ using (ℓ; marginals)

open import Stats.Pairs.FinalExampleData lem₁ using (module At)
open import Stats.Pairs.HiddenExampleBounds lem₁ using (h; respects; weights; c; 0<c; mass≥c)

open import Data.Real.Abstract.Exp.Cosh isNaturalExp isArchimedean using (cosh-square)
open import UAT.Pairs.FinalAlgebra F L isNaturalExp using (kl-normalised; cosh-four)
import UAT.Pairs.SplitStatements F L isNaturalExp as Alg
open import UAT.Pairs.SmallSquare F L isNaturalExp using (unique; sum-cong)
open import Stats.Pairs.LossBase lem₁ using (val-le)
open import Stats.Pairs.AverageFreeBase lem₁ using (FT; ft; val; _⊕ᵗ_; _⊗ᵗ_; κᵗ; Σᵗ; val-+; val-*; val-κ; val-Σ)
open import Stats.Pairs.SplitStatements lem₁ using (Logs; Density; Normal)
open import Stats.Pairs.Split lem₁ using (normal-exists; kl-exists)
open import Stats.Pairs.NearlyStatements lem₁ using (TrueMarginals)
open import Stats.Pairs.NearlyMarginal lem₁ using (marginal-near)
open import Stats.Pairs.NearlyExampleModel lem₁
open import Stats.Pairs.NearlyExampleBounds lem₁
private
  module R = CommutativeRing signedRing

  0≤1 : 0S ≤F 1S
  0≤1 = <⇒≤ 0<1

  -‿anti : ∀ {x y : Sg} → x ≤F y → (-S y) ≤F (-S x)
  -‿anti = -‿anti-≤

------------------------------------------------------------------------
-- training on pairs

𝒯 : QBS S
𝒯 = At.𝒳 2

draws : Pt 𝒯 → Fin 2 → Datum
draws = At.sets 2

Q = At.P 2

private
  y₀ : Pt 𝒯
  y₀ = 0# , 0# , tt

  datum : Fin 2 → FT 𝒯
  datum m = ft (PE.tT ∘T projQ 2 (λ _ → WQ) m)
    (λ y → Sg.pos-fin (tv (draws y m)) , Sg.neg-fin (tv (draws y m)))

  abstract
    datum-is : ∀ m y → val (datum m) y ≃ tv (draws y m)
    datum-is m y = mk≃ 0# Is-0 (OmegaSemiring.refl A)

    sum-at : ∀ {k} n (f : Fin n → Vec k) a → sumV f a ≃ ΣS n (λ i → f i a)
    sum-at zero    f a = R.refl
    sum-at (suc n) f a = R.+-cong R.refl (sum-at n (λ i → f (suc i)) a)

  -- the sums of the two statistics over a pair
  S₁ S₂ : FT 𝒯
  S₁ = Σᵗ 2 datum
  S₂ = Σᵗ 2 (λ m → datum m ⊗ᵗ datum m)

  abstract
    S₁-is : ∀ y → val S₁ y ≃ ΣS 2 (λ m → tv (draws y m))
    S₁-is y = R.trans (val-Σ {𝒯} 2 datum y) (Σ-cong 2 (λ m → datum-is m y))

    S₂-is : ∀ y → val S₂ y ≃ ΣS 2 (λ m → tv (draws y m) *S tv (draws y m))
    S₂-is y = R.trans (val-Σ {𝒯} 2 (λ m → datum m ⊗ᵗ datum m) y)
      (Σ-cong 2 (λ m → R.trans (val-* {𝒯} (datum m) (datum m) y) (R.*-cong (datum-is m y) (datum-is m y))))

module Logged (ε : Sg) (0≤ε : 0S ≤F ε) where

  open Perturbed ε 0≤ε

  -- the logarithms of the true and the guessed marginals, on 𝒯
  private
    module Head₀ = Measured η A-stat finη finA PE.t (ℓ PE.t) (marginals PE.t) (λ _ → S₁)
      (λ { zero y → R.trans (S₁-is y) (R.sym (sum-at 2 (λ m → PE.t (draws y m)) zero)) ; (suc ()) y }) y₀

    module Truth = Measured η̂ A-stat finη̂ finA t̂ ℓ̃ marginals̃
      (λ { zero → S₁ ; (suc _) → S₂ })
      (λ { zero y → R.trans (S₁-is y) (R.sym (sum-at 2 (λ m → t̂ (draws y m)) zero))
         ; (suc zero) y → R.trans (S₂-is y) (R.sym (sum-at 2 (λ m → t̂ (draws y m)) (suc zero)))
         ; (suc (suc ())) y }) y₀

  J G : Logs {2} 𝒯
  J i = κᵗ (α i) ⊕ᵗ Truth.logm i
  G i = κᵗ (α i) ⊕ᵗ Head₀.logm i

  abstract
    J-is : ∀ i y → val (J i) y ≃ (α i +S ℓ̃ (draws y) i)
    J-is i y = R.trans (val-+ {𝒯} (κᵗ (α i)) (Truth.logm i) y) (R.+-cong (val-κ (α i) y) (Truth.logm-is i y))

    G-is : ∀ i y → val (G i) y ≃ weights (draws y) i
    G-is i y = R.trans (val-+ {𝒯} (κᵗ (α i)) (Head₀.logm i) y) (R.+-cong (val-κ (α i) y) (Head₀.logm-is i y))

  -- abstract: comparing terms with the normalisers in them is slow
  abstract
    p : Σ[ a ∈ Logs {2} 𝒯 ] (Density {2} {𝒯} a × Normal {2} {𝒯} J a)
    p = normal-exists {2} 𝒯 zero J

    q : Σ[ a ∈ Logs {2} 𝒯 ] (Density {2} {𝒯} a × Normal {2} {𝒯} G a)
    q = normal-exists {2} 𝒯 zero G

  U V : FT 𝒯
  U = proj₁ (proj₂ (proj₂ p))
  V = proj₁ (proj₂ (proj₂ q))

  abstract
    p-is : ∀ i y → val (proj₁ p i) y ≃ ((α i +S ℓ̃ (draws y) i) - val U y)
    p-is i y = R.trans (proj₂ (proj₂ (proj₂ p)) i y) (R.+-cong (J-is i y) R.refl)

    q-is : ∀ i y → val (proj₁ q i) y ≃ (weights (draws y) i - val V y)
    q-is i y = R.trans (proj₂ (proj₂ (proj₂ q)) i y) (R.+-cong (G-is i y) R.refl)

