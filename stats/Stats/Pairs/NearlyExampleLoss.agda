{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- For Stats.Pairs.NearlyExample: the loss of the head on pairs.  The log
-- posteriors of the truth and of the head are finite measurable functions
-- of the pair, so their divergence is one (kl-is), and it is at most (M ε)²
-- (mean-kl), by kl-normalised.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearlyExampleLoss (lem₁ : LEM₁) where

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
open import Stats.Pairs.SplitStatements lem₁ using (Logs; Density; KLIs)
open import Stats.Pairs.Split lem₁ using (normal-exists; kl-exists)
open import Stats.Pairs.NearlyStatements lem₁ using (TrueMarginals)
open import Stats.Pairs.NearlyMarginal lem₁ using (marginal-near)
open import Stats.Pairs.NearlyExampleModel lem₁
open import Stats.Pairs.NearlyExampleBounds lem₁
open import Stats.Pairs.NearlyExampleLogs lem₁
private
  module R = CommutativeRing signedRing

  0≤1 : 0S ≤F 1S
  0≤1 = <⇒≤ 0<1

  -‿anti : ∀ {x y : Sg} → x ≤F y → (-S y) ≤F (-S x)
  -‿anti = -‿anti-≤

private
  abstract
    -- over variables
    kl-same : ∀ (P R a b : Fin 2 → Sg) (u v u′ v′ : Sg) → Alg.Density P →
      (∀ i → P i ≃ (a i - u′)) → (∀ i → R i ≃ (b i - v′)) → Alg.Density R →
      Normalises a u → Normalises b v → Alg.kl P R ≃ mean (posterior a u) (logodds a u b v)
    kl-same P R a b u v u′ v′ dP p≈ q≈ dR nu nv = same
      where
      u≈ : u′ ≃ u
      u≈ = unique a u′ u (R.trans (sum-cong (λ i → exp-congˢ (R.sym (p≈ i)))) dP) nu

      v≈ : v′ ≃ v
      v≈ = unique b v′ v (R.trans (sum-cong (λ i → exp-congˢ (R.sym (q≈ i)))) dR) nv

      P≈ : ∀ i → P i ≃ (a i - u)
      P≈ i = R.trans (p≈ i) (R.+-cong R.refl (R.-‿cong u≈))

      R≈ : ∀ i → R i ≃ (b i - v)
      R≈ i = R.trans (q≈ i) (R.+-cong R.refl (R.-‿cong v≈))

      same : Alg.kl P R ≃ mean (posterior a u) (logodds a u b v)
      same = sum-cong (λ i → R.*-cong (exp-congˢ (P≈ i)) (R.+-cong (P≈ i) (R.-‿cong (R≈ i))))

    -- over the marginals, the head and the log posteriors: with those of
    -- the example written in, checking this takes minutes
    kl-at : ∀ (ℓ̂ : (Fin 2 → Datum) → Fin 2 → Sg) (h′ : Vec 1 → Fin 2 → Sg) (kl : Hom S 𝒯 WQ)
      (p q : Logs {2} 𝒯) (U V : FT 𝒯) → Density {2} {𝒯} p → Density {2} {𝒯} q →
      (∀ i y → val (p i) y ≃ ((α i +S ℓ̂ (draws y) i) - val U y)) →
      (∀ i y → val (q i) y ≃ ((α i +S h′ (sumV (λ m → PE.t (draws y m))) i) - val V y)) →
      KLIs {2} {𝒯} p q kl →
      KLAt η A-stat finη finA ρ α PE.t 0 PE.t ℓ̂ h′ 𝒯 draws Q kl
    -- the value is written with truth and guess themselves: Val is a
    -- function, and unless its arguments match as written Agda computes them
    kl-at ℓ̂ h′ kl p q U V dp dq p-is q-is kls y u v nu nv =
      val-≃ {Alg.kl P R} {mean (posterior a u) (logodds a u b v)}
        (kl-same P R a b u v (val U y) (val V y) (dp y) (λ i → p-is i y) (λ i → q-is i y) (dq y) nu nv) (kls y)
      where
      P R a b : Fin 2 → Sg
      P i = val (p i) y
      R i = val (q i) y
      a = truth η A-stat finη finA ρ α PE.t 0 PE.t ℓ̂ h′ (draws y)
      b = guess η A-stat finη finA ρ α PE.t 0 PE.t ℓ̂ h′ (draws y)

module Losses (ε : Sg) (0≤ε : 0S ≤F ε) where

  open Perturbed ε 0≤ε
  open Pairs ε 0≤ε
  open Logged ε 0≤ε

  private
    k = kl-exists {2} 𝒯 (proj₁ p) (proj₁ q) (proj₁ (proj₂ p)) (proj₁ (proj₂ q))

  kl : Hom S 𝒯 WQ
  kl = proj₁ k

  private
    abstract
      kl-le : ∀ (P R a b : Fin 2 → Sg) (u v B : Sg) → Alg.Density P → Alg.Density R →
        (∀ i → P i ≃ (a i - u)) → (∀ i → R i ≃ (b i - v)) → (∀ i → ∣ a i - b i ∣ ≤F B) →
        Alg.kl P R ≤F (B *S B)
      kl-le P R a b u v B dP dR p≈ q≈ close′ = kl-normalised (cosh-four cosh-square) P R a b u v 0S B dP dR p≈ q≈
        (λ i → ≤F-respˡ (∣∣-cong (R.+-cong R.refl (R.-‿cong (R.sym (R.+-identityʳ (b i)))))) (close′ i))

  abstract
    kl-is : KLAt η A-stat finη finA ρ α PE.t 0 PE.t (ℓ̃ {2}) h 𝒯 draws Q kl
    kl-is = kl-at (ℓ̃ {2}) h kl (proj₁ p) (proj₁ q) U V (λ y → proj₁ (proj₂ p) y) (λ y → proj₁ (proj₂ q) y)
      p-is q-is (proj₂ k)

  private
    abstract
      0≤DD : 0S ≤F (D *S D)
      0≤DD = 0≤*0≤ 0≤D 0≤D

  abstract
    mean-kl : ∫ᴹ {𝒯} Q kl ≤ nn (D *S D)
    mean-kl = ≤-trans (∫ᴹ-monoX Q {kl} {constW {𝒯} (nn (D *S D))} pointwise)
      (≤-reflexive (trans (∫ᴹ-cong {𝒯} Q {constW {𝒯} (nn (D *S D))} {mulH {𝒯} (constW {𝒯} (nn (D *S D))) (constW {𝒯} 1#)}
          (λ _ → sym (*-identityʳ _)))
        (trans (cmul {𝒯} Q (nn (D *S D)) (constW {𝒯} 1#))
          (trans (*-cong (OmegaSemiring.refl A) (At.mass≈1 2)) (*-identityʳ _)))))
      where
      pointwise : ∀ y → (map kl ⟨$⟩ y) ≤ nn (D *S D)
      pointwise y = val-le {Alg.kl (λ i → val (proj₁ p i) y) (λ i → val (proj₁ q i) y)} {D *S D} (proj₂ k y)
        (nn-val (D *S D) (≤S-stable 0≤DD))
        (≤S-stable (kl-le (λ i → val (proj₁ p i) y) (λ i → val (proj₁ q i) y) (λ i → α i +S ℓ̃ (draws y) i)
          (weights (draws y)) (val U y) (val V y) D (proj₁ (proj₂ p) y) (proj₁ (proj₂ q) y)
          (λ i → p-is i y) (λ i → q-is i y) (λ i → near-weights (draws y) i)))
