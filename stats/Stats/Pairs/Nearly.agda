{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N for a nearly exponential family with a hidden
-- nuisance (UAT.md, B25a).  Each proof has the type of the same name in
-- Stats.Pairs.NearlyStatements:
--
--   nearly-loss          E KL(p ‖ r) ≤ (N (H ζ + ε))² × mass
--   nearly-final         E KL(p ‖ q) ≤ (N (H ζ + ε))² + κN
--   nearly-hidden-final  the same with ζ = C_J w / m, from a small loss at
--                        size M on the true model
--
-- Route.  The log marginals of the true model are within N ε of those of
-- the family plus Σ c (Stats.Pairs.NearlyMarginal).  So
--   at size M   set-loss, which holds for any function of data sets, gives
--               a head within e of the ratios of the true marginals, hence
--               within e + 2 M ε of the family's; head-near applies to the
--               family and gives StatisticNear ζ
--   at size N   the family's head of Stats.Pairs.HiddenHead is within
--               N H ζ of the family's marginals, so within N (H ζ + ε) of
--               the true ones up to Σ c, and Stats.Pairs.HiddenBound does
--               the rest
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Nearly (lem₁ : LEM₁) where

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
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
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
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedOrderTotal lem₁ using (_<S_)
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
open import Stats.Pairs.NearlyStatements lem₁
open import Stats.Pairs.NearlyMarginal lem₁ using (marginal-near)
open import Stats.Pairs.HiddenLoss lem₁ using (set-loss)
open import Stats.Pairs.HiddenNear lem₁ using (head-near)

open import UAT.Pairs.NearlyArithmetic F L isNaturalExp using (tupleEps-nonneg)
open import UAT.Pairs.SmallStatements F L isNaturalExp using (sixtyfour)
open import UAT.Pairs.TuplesStable F L using (tupleEps)
private
  module R = CommutativeRing signedRing

  abstract
    -- over variables: an error δ of one marginal ratio and two of the other
    ratio : ∀ (l̃₁ l̃₂ l₁ l₂ C h₁ h₂ e B : Sg) → ∣ (l̃₁ - l̃₂) - (h₁ - h₂) ∣ ≤F e →
      ∣ l̃₁ - (l₁ +S C) ∣ ≤F B → ∣ l̃₂ - (l₂ +S C) ∣ ≤F B → ∣ (l₁ - l₂) - (h₁ - h₂) ∣ ≤F (e +S (B +S B))
    ratio l̃₁ l̃₂ l₁ l₂ C h₁ h₂ e B head near₁ near₂ = ≤F-respˡ (∣∣-cong (R.sym shape))
      (∣+∣≤ head (∣+∣≤ (≤F-respˡ (∣x-y∣≈∣y-x∣ l̃₁ (l₁ +S C)) near₁) near₂))
      where
      open import Data.Real.Abstract.Field.Abs F L using (∣x-y∣≈∣y-x∣)

      shape : ((l₁ - l₂) - (h₁ - h₂)) ≃
        (((l̃₁ - l̃₂) - (h₁ - h₂)) +S (((l₁ +S C) - l̃₁) +S (l̃₂ - (l₂ +S C))))
      shape = solve 7 (λ a b x y C u v → ((x :+ (:- y)) :+ (:- (u :+ (:- v)))) :=
        (((a :+ (:- b)) :+ (:- (u :+ (:- v)))) :+ (((x :+ C) :+ (:- a)) :+ (b :+ (:- (y :+ C))))))
        R.refl l̃₁ l̃₂ l₁ l₂ C h₁ h₂

    -- at size N: the true log joint against the family's head
    joined : ∀ (a l̃ l C g K B : Sg) → ∣ l̃ - (l +S C) ∣ ≤F B → ∣ l - g ∣ ≤F K →
      ∣ (a +S l̃) - ((a +S g) +S C) ∣ ≤F (K +S B)
    joined a l̃ l C g K B near head = ≤F-respˡ (∣∣-cong (R.sym shape)) (∣+∣≤ head near)
      where
      shape : ((a +S l̃) - ((a +S g) +S C)) ≃ ((l - g) +S (l̃ - (l +S C)))
      shape = solve 5 (λ a t l C g → ((a :+ t) :+ (:- ((a :+ g) :+ C))) :=
        ((l :+ (:- g)) :+ (t :+ (:- (l :+ C))))) R.refl a l̃ l C g

    scale-nonneg : ∀ N ζ → 0S ≤F ζ → 0S ≤F scaleA N ζ
    scale-nonneg zero    ζ 0≤ζ = ≤F-refl
    scale-nonneg (suc N) ζ 0≤ζ = 0≤+0≤ 0≤ζ (scale-nonneg N ζ 0≤ζ)

    -- the error at size N is N (H ζ + ε), for ζ ≥ 0
    error-is : ∀ N H ζ ε → 0S ≤F ζ → ((∣ scaleA N ζ ∣ *S H) +S scaleA N ε) ≃ scaleA N ((H *S ζ) +S ε)
    error-is N H ζ ε 0≤ζ = R.trans
      (R.+-cong (R.trans (R.*-cong (0≤⇒∣x∣≈x (scale-nonneg N ζ 0≤ζ)) R.refl) (R.sym (scale-* N H ζ))) R.refl)
      (R.sym (Σ-+ N (λ _ → H *S ζ) (λ _ → ε)))

module _ {Ψ : QBS S} {n k : ℕ}
         (η : Fin n → Fin k → SgT Ψ) (A-stat : Fin n → SgT Ψ)
         (finη : ∀ i → FinTs (η i)) (finA : ∀ i → FinT (A-stat i))
         (ρ : Fin n → C.Pre (XW Ψ)) (α : Fin n → Sg)
         {δ} {D : Set δ} (t : D → Vec k) (s̃ : Fin n → D → FT Ψ)
         (d′ : ℕ) (tω : D → Vec (suc d′))
         {N : ℕ} (ℓ ℓ̃ : (Fin N → D) → Fin n → Sg)
         {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳))
         (c : D → Sg) (ε : Sg) where

  private
    d : ℕ
    d = suc d′

  module _ (marginals : Marginals η A-stat finη finA ρ α t ℓ)
           (truly : TrueMarginals η A-stat finη finA ρ α t s̃ ℓ̃)
           (close : Close η A-stat finη finA ρ α t s̃ c ε)
           (coords : PoolCoords η A-stat finη finA ρ α t d′ tω ℓ̃ sets T P)
           (x₀ : Pt 𝒳) (H ζ : Sg) (bound₁ : Bound₁ η A-stat finη finA ρ α t H)
           (near : StatisticNear η A-stat finη finA ρ α t d′ tω ζ) (0≤ζ : 0S ≤F ζ) where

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
      eN = (∣ scaleA N ζ ∣ *S H) +S scaleA N ε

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
        head-close : ∀ i x → ∣ ℓ (sets x) i - val (Hd.logm i) (map T ⟨$⟩ x) ∣ ≤F (∣ scaleA N ζ ∣ *S H)
        head-close i x = Hd.head-close i (map T ⟨$⟩ x) (sets x) ∣ scaleA N ζ ∣ (0≤∣x∣ _) (Ŝ-near x)

      lin : Logs {n} 𝒵
      lin i = κᵗ (α i) ⊕ᵗ Hd.logm i

      B : Pt 𝒳 → Sg
      B x = ΣS N (λ m → c (sets x m))

      abstract
        joint-close : ∀ (J : Logs {n} 𝒳) → (∀ i x → val (J i) x ≃ (α i +S ℓ̃ (sets x) i)) →
          ∀ x i → ∣ val (J i) x - (val (lin i) (map T ⟨$⟩ x) +S B x) ∣ ≤F eN
        joint-close J joint x i = ≤F-respˡ (∣∣-cong (R.sym (R.+-cong (joint i x) (R.-‿cong (R.+-cong
            (R.trans (val-+ (κᵗ (α i)) (Hd.logm i) z) (R.+-cong (val-κ (α i) z) R.refl)) R.refl)))))
          (joined (α i) (ℓ̃ (sets x) i) (ℓ (sets x) i) (B x) (val (Hd.logm i) z)
            (∣ scaleA N ζ ∣ *S H) (scaleA N ε)
            (marginal-near η A-stat finη finA ρ α t s̃ c ε ℓ ℓ̃ marginals truly close (sets x) i)
            (head-close i x))
          where
          z : Pt 𝒵
          z = map T ⟨$⟩ x

      sq : Sg
      sq = scaleA N ((H *S ζ) +S ε) *S scaleA N ((H *S ζ) +S ε)

      abstract
        sq-le : (eN *S eN) ≤F sq
        sq-le = ≤F-respˡ (R.sym (R.*-cong same same)) ≤F-refl
          where
          same : eN ≃ scaleA N ((H *S ζ) +S ε)
          same = error-is N H ζ ε 0≤ζ

    pool-loss : PoolLossNear η A-stat finη finA ρ α t s̃ d′ tω ℓ ℓ̃ sets T P c ε H ζ
    pool-loss i₀ finite p r (Dp , Dr , post , J , joint , normal) kpr Kpr =
      bound-loss T P J lin B eN sq (joint-close J joint) (square-nonneg _) sq-le
        i₀ finite p r Dp Dr post normal kpr Kpr

    pool-final : PoolFinalNear η A-stat finη finA ρ α t s̃ d′ tω ℓ ℓ̃ sets T P c ε H ζ
    pool-final i₀ mass≈1 p r (Dp , Dr , post , J , joint , normal) q Dq krq Krq κN 0≤κN mean kpq Kpq =
      bound-final T P J lin B eN sq (joint-close J joint) (square-nonneg _) sq-le
        i₀ mass≈1 p r Dp Dr post normal q Dq krq Krq κN 0≤κN mean kpq Kpq

  nearly-loss : NearlyNearLoss η A-stat finη finA ρ α t s̃ d′ tω ℓ ℓ̃ sets T P c ε
  nearly-loss = pool-loss

  nearly-final : NearlyNearFinal η A-stat finη finA ρ α t s̃ d′ tω ℓ ℓ̃ sets T P c ε
  nearly-final = pool-final

  nearly-hidden-final : ∀ {M} (ℓᴹ ℓ̃ᴹ : (Fin M → D) → Fin n → Sg) (h : Vec d → Fin n → Sg)
    (𝒯 : QBS S) (draws : Pt 𝒯 → Fin M → D) (Q : C.Pre (XW 𝒯)) →
    NearlyHiddenFinal η A-stat finη finA ρ α t s̃ d′ tω ℓ ℓ̃ sets T P c ε ℓᴹ ℓ̃ᴹ h 𝒯 draws Q
  nearly-hidden-final {M} ℓᴹ ℓ̃ᴹ h 𝒯 draws Q marginalsᴹ marginals trulyᴹ truly close coords x₀ H bound₁
                      c₀ e b κ kl training 0≤κ mean strict w 0≤w minimal m′ J reach large =
    nearly-final marginals truly close coords x₀ H _ bound₁
      (head-near η A-stat finη finA ρ α t d′ tω ℓᴹ h e′ w family minimal m′ J reach large)
      (tupleEps-nonneg d′ m′ J w 0≤w)
    where
    B : Sg
    B = scaleA M ε

    e′ : Sg
    e′ = e +S (B +S B)

    trained : HeadAt η A-stat finη finA ρ α t d′ tω ℓ̃ᴹ h e
    trained = set-loss η A-stat finη finA ρ α t d′ tω ℓ̃ᴹ h 𝒯 draws Q c₀ e b κ kl training 0≤κ mean strict

    near-at : ∀ xs i → ∣ ℓ̃ᴹ xs i - (ℓᴹ xs i +S ΣS M (λ m → c (xs m))) ∣ ≤F B
    near-at = marginal-near η A-stat finη finA ρ α t s̃ c ε ℓᴹ ℓ̃ᴹ marginalsᴹ trulyᴹ close

    family : HeadAt η A-stat finη finA ρ α t d′ tω ℓᴹ h e′
    family = proj₁ trained , λ xs i j →
      ratio (ℓ̃ᴹ xs i) (ℓ̃ᴹ xs j) (ℓᴹ xs i) (ℓᴹ xs j) (ΣS M (λ m → c (xs m)))
        (h (sumV (λ m → tω (xs m))) i) (h (sumV (λ m → tω (xs m))) j) e B
        (proj₂ trained xs i j) (near-at xs i) (near-at xs j)
