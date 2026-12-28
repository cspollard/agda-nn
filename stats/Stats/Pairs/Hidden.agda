{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N when a nuisance is shared by the data set and never
-- shown to a head (UAT.md, B22).  Each proof has the type of the same name
-- in Stats.Pairs.HiddenStatements:
--
--   near-loss      E KL(p ‖ r) ≤ (N H ζ)² × mass
--   near-final     E KL(p ‖ q) ≤ (N H ζ)² + κN
--   hidden-final   the same with ζ = C_J w / m, from a small loss at size M
--
-- Route.  t is within ζ of an affine function of tω, so Σ t within N ζ of
-- a function Ŝ of the pool, and the exponent of the likelihood within
-- N H ζ, at every ψ.  The integrals over ψ are then within a factor
-- e^{N H ζ} (Stats.Pairs.HiddenMarginal), so the head α + log m̂ is within
-- N H ζ of the log joint, and Stats.Pairs.HiddenBound does the rest.
-- hidden-final composes this with set-loss and head-near.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Hidden (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _*_; 1#)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _·_; Σ-cong; Σ-+) renaming (Σ to ΣS)
open ExpFamAlg signedRing using (sumV; scaleA; ·-sumV)
open ExpWeight lem₁ using (expW; atSg)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_) renaming (_≤_ to _≤F_; ≤-refl to ≤F-refl; ≤-trans to ≤F-trans;
  ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; 0≤+0≤; square-nonneg; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; 0≤∣x∣; x≤∣x∣; ∣∣-cong; ∣+∣≤; ∣*∣≤; ≈0⇒∣∣≤; ∣∣≤-mono; ∣x*y∣≈∣x∣*∣y∣; 0≤⇒∣x∣≈x)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_; con)

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; val; _⊕ᵗ_; _⊗ᵗ_; κᵗ; Σᵗ; val-+; val-*; val-κ; val-Σ)
open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.ProperPriors lem₁ using (exponent; likelihood-at)
open import Stats.Pairs.SplitStatements lem₁ using (Logs; Density; Normal; KLIs; Finite; pull; PoolPosterior)
open import Stats.Pairs.HiddenStatements lem₁
open import Stats.Pairs.HiddenSums lem₁
open import Stats.Pairs.HiddenHead lem₁ using (module Head)
open import Stats.Pairs.HiddenBound lem₁ using (bound-loss; bound-final)
open import Stats.Pairs.HiddenLoss lem₁ using (set-loss)
open import Stats.Pairs.HiddenNear lem₁ using (head-near)

private
  module R = CommutativeRing signedRing

module _ {Ψ : QBS S} {n k : ℕ}
         (η : Fin n → Fin k → SgT Ψ) (A-stat : Fin n → SgT Ψ)
         (finη : ∀ i → FinTs (η i)) (finA : ∀ i → FinT (A-stat i))
         (ρ : Fin n → C.Pre (XW Ψ)) (α : Fin n → Sg)
         {δ} {D : Set δ} (t : D → Vec k) (d′ : ℕ) (tω : D → Vec (suc d′))
         {N : ℕ} (ℓ : (Fin N → D) → Fin n → Sg)
         {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳)) where

  private
    d : ℕ
    d = suc d′

  module _ (marginals : Marginals η A-stat finη finA ρ α t ℓ)
           (coords : PoolCoords η A-stat finη finA ρ α t d′ tω ℓ sets T P)
           (x₀ : Pt 𝒳) (H ζ : Sg) (bound₁ : Bound₁ η A-stat finη finA ρ α t H)
           (near : StatisticNear η A-stat finη finA ρ α t d′ tω ζ) where

    private
      b : Vec k
      b = proj₁ near

      W : Fin k → Vec d
      W = proj₁ (proj₂ near)

      zᵗ : Fin d → FT 𝒵
      zᵗ = proj₁ coords

      -- N b + W z, in place of Σ t
      Ŝ : Fin k → FT 𝒵
      Ŝ a = κᵗ (scaleA N (b a)) ⊕ᵗ Σᵗ d (λ j → κᵗ (W a j) ⊗ᵗ zᵗ j)

      Σt : (Fin N → D) → Vec k
      Σt xs = sumV (λ m → t (xs m))

      eN : Sg
      eN = ∣ scaleA N ζ ∣ *S H

      abstract
        Ŝ-near : ∀ x a → ∣ val (Ŝ a) (map T ⟨$⟩ x) - Σt (sets x) a ∣ ≤F ∣ scaleA N ζ ∣
        Ŝ-near x a = ≤F-respˡ (∣∣-cong (R.sym flip)) (≤F-respˡ (R.sym (abs-flip _ _))
            (≤F-trans (sum-near N (λ m → t (xs m) a) (λ m → b a +S (W a · tω (xs m))) ζ
                         (λ m → proj₂ (proj₂ near) (xs m) a))
              (x≤∣x∣ (scaleA N ζ))))
          where
          open import Data.Real.Abstract.Field.Abs F L using (∣x-y∣≈∣y-x∣)

          xs : Fin N → D
          xs = sets x

          z : Pt 𝒵
          z = map T ⟨$⟩ x

          abs-flip : ∀ u v → ∣ u - v ∣ ≃ ∣ v - u ∣
          abs-flip = ∣x-y∣≈∣y-x∣

          value : val (Ŝ a) z ≃ ΣS N (λ m → b a +S (W a · tω (xs m)))
          value = R.trans (val-+ _ _ z)
            (R.trans (R.+-cong (val-κ (scaleA N (b a)) z)
              (R.trans (val-Σ d (λ j → κᵗ (W a j) ⊗ᵗ zᵗ j) z)
                (Σ-cong d (λ j → R.trans (val-* (κᵗ (W a j)) (zᵗ j) z)
                  (R.*-cong (val-κ (W a j) z) (proj₂ coords j x))))))
              (R.sym (R.trans (Σ-+ N (λ _ → b a) (λ m → W a · tω (xs m)))
                (R.+-cong R.refl (R.sym (·-sumV (W a) (λ m → tω (xs m))))))))

          flip : (val (Ŝ a) z - Σt xs a) ≃ (ΣS N (λ m → b a +S (W a · tω (xs m))) - Σt xs a)
          flip = R.+-cong value R.refl

      module Hd = Head η A-stat finη finA ρ α t ℓ marginals H bound₁ Ŝ (sets x₀)

      abstract
        head-close : ∀ i x → ∣ ℓ (sets x) i - val (Hd.logm i) (map T ⟨$⟩ x) ∣ ≤F eN
        head-close i x = Hd.head-close i (map T ⟨$⟩ x) (sets x) ∣ scaleA N ζ ∣ (0≤∣x∣ _) (Ŝ-near x)

      lin : Logs {n} 𝒵
      lin i = κᵗ (α i) ⊕ᵗ Hd.logm i

      abstract
        joint-close : ∀ (J : Logs {n} 𝒳) → (∀ i x → val (J i) x ≃ (α i +S ℓ (sets x) i)) →
          ∀ x i → ∣ val (J i) x - (val (lin i) (map T ⟨$⟩ x) +S 0S) ∣ ≤F eN
        joint-close J joint x i = ≤F-respˡ (∣∣-cong (R.sym (R.trans
            (R.+-cong (joint i x) (R.-‿cong (R.trans (R.+-identityʳ _)
              (R.trans (val-+ (κᵗ (α i)) (Hd.logm i) z) (R.+-cong (val-κ (α i) z) R.refl)))))
            (solve 3 (λ a l m → (a :+ l) :+ (:- (a :+ m)) := l :+ (:- m)) R.refl
              (α i) (ℓ (sets x) i) (val (Hd.logm i) z)))))
          (head-close i x)
          where
          z : Pt 𝒵
          z = map T ⟨$⟩ x

      sq : Sg
      sq = scaleA N (H *S ζ) *S scaleA N (H *S ζ)

    pool-loss : PoolLoss η A-stat finη finA ρ α t d′ tω ℓ sets T P H ζ
    pool-loss i₀ finite p r (Dp , Dr , post , J , joint , normal) kpr Kpr =
      bound-loss T P J lin (λ _ → 0S) eN sq (joint-close J joint) (square-nonneg _) (square-le N H ζ)
        i₀ finite p r Dp Dr post normal kpr Kpr

    pool-final : PoolFinal η A-stat finη finA ρ α t d′ tω ℓ sets T P H ζ
    pool-final i₀ mass≈1 p r (Dp , Dr , post , J , joint , normal) q Dq krq Krq κN 0≤κN mean kpq Kpq =
      bound-final T P J lin (λ _ → 0S) eN sq (joint-close J joint) (square-nonneg _) (square-le N H ζ)
        i₀ mass≈1 p r Dp Dr post normal q Dq krq Krq κN 0≤κN mean kpq Kpq

  near-loss : NearLoss η A-stat finη finA ρ α t d′ tω ℓ sets T P
  near-loss = pool-loss

  near-final : NearFinal η A-stat finη finA ρ α t d′ tω ℓ sets T P
  near-final = pool-final

  hidden-final : ∀ {M} (ℓᴹ : (Fin M → D) → Fin n → Sg) (h : Vec d → Fin n → Sg)
    (𝒯 : QBS S) (draws : Pt 𝒯 → Fin M → D) (Q : C.Pre (XW 𝒯)) →
    HiddenFinal η A-stat finη finA ρ α t d′ tω ℓ sets T P ℓᴹ h 𝒯 draws Q
  hidden-final ℓᴹ h 𝒯 draws Q marginalsᴹ marginals coords x₀ H bound₁ c e b κ kl training 0≤κ mean strict
               w minimal m′ J reach large =
    near-final marginals coords x₀ H _ bound₁
      (head-near η A-stat finη finA ρ α t d′ tω ℓᴹ h e w
        (set-loss η A-stat finη finA ρ α t d′ tω ℓᴹ h 𝒯 draws Q c e b κ kl training 0≤κ mean strict)
        minimal m′ J reach large)
