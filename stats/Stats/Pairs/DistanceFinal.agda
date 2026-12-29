{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N for a nearly exponential family with a hidden
-- nuisance (Stats.Pairs.NearlyStatements), by the distance of
-- Upstream.Field.Distance.  The family's marginals at size N are not used.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.DistanceFinal (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (refl)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _·_; Σ-cong; Σ-+) renaming (Σ to ΣS)
open ExpFamAlg signedRing using (sumV; scaleA; ·-sumV)
open ExpWeight lem₁ using (atSg)
open SFinite (lemOf lem₁) using (module C; XW)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_; con)
open import Data.Integer.Base using (1ℤ)

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; val; test; _⊕ᵗ_; _⊗ᵗ_; κᵗ; Σᵗ; val-+; val-*; val-κ; val-Σ)
open import Stats.Pairs.SplitStatements lem₁ using (Logs)

open import Stats.Pairs.HiddenStatements lem₁
open import Stats.Pairs.HiddenSums lem₁ using (expo-near; abs-nonneg-sum; abs-sum)
open import Stats.Pairs.HiddenMarginal lem₁ using (module Surrogate)
open import Stats.Pairs.NearlyStatements lem₁
open import Stats.Pairs.Distance lem₁

open import Upstream.Field.Distance F L

private
  module R = CommutativeRing signedRing

  abstract
    -- the exponents of N data with one offset, summed
    sum-exponent : ∀ {k} N (u : Fin N → Vec k) (c : Vec k) (a : Sg) →
      ΣS N (λ m → (u m · c) +S -S a) ≃ ((sumV u · c) +S -S (scaleA N 1S *S a))
    sum-exponent {k} N u c a = R.trans (Σ-+ N (λ m → u m · c) (λ _ → -S a)) (R.+-cong dots (negs N))
      where
      comm : ∀ (v w : Vec k) → (v · w) ≃ (w · v)
      comm v w = Σ-cong k (λ i → R.*-comm (v i) (w i))

      dots : ΣS N (λ m → u m · c) ≃ (sumV u · c)
      dots = R.trans (Σ-cong N (λ m → comm (u m) c)) (R.trans (R.sym (·-sumV c u)) (comm c (sumV u)))

      negs : ∀ M → ΣS M (λ _ → -S a) ≃ (-S (scaleA M 1S *S a))
      negs zero = solve 1 (λ a → con Data.Integer.Base.0ℤ := :- (con Data.Integer.Base.0ℤ :* a)) R.refl a
      negs (suc M) = R.trans (R.+-cong R.refl (negs M))
        (solve 2 (λ a s → (:- a) :+ (:- (s :* a)) := :- ((con 1ℤ :+ s) :* a)) R.refl a (scaleA M 1S))

module _ {Ψ : QBS S} {n k : ℕ}
         (η : Fin n → Fin k → SgT Ψ) (A-stat : Fin n → SgT Ψ)
         (finη : ∀ i → FinTs (η i)) (finA : ∀ i → FinT (A-stat i))
         (ρ : Fin n → C.Pre (XW Ψ)) (α : Fin n → Sg)
         {δ} {D : Set δ} (t : D → Vec k) (s̃ : Fin n → D → FT Ψ)
         (d′ : ℕ) (tω : D → Vec (suc d′))
         {N : ℕ} (ℓ̃ : (Fin N → D) → Fin n → Sg)
         {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳))
         (c : D → Sg) (ε : Sg) where

  module _ (truly : TrueMarginals η A-stat finη finA ρ α t s̃ ℓ̃)
           (close : Close η A-stat finη finA ρ α t s̃ c ε)
           (coords : PoolCoords η A-stat finη finA ρ α t d′ tω ℓ̃ sets T P)
           (x₀ : Pt 𝒳) (H ζ : Sg) (bound₁ : Bound₁ η A-stat finη finA ρ α t H)
           (near : StatisticNear η A-stat finη finA ρ α t d′ tω ζ) (0≤ζ : 0S ≤F ζ) where

    private
      b : Vec k
      b = proj₁ near

      W : Fin k → Vec (suc d′)
      W = proj₁ (proj₂ near)

      zᵗ : Fin (suc d′) → FT 𝒵
      zᵗ = proj₁ coords

      t′ : D → Vec k
      t′ x a = b a +S (W a · tω x)

      -- N b + W z, in place of Σ t
      Ŝ : Fin k → FT 𝒵
      Ŝ a = κᵗ (scaleA N (b a)) ⊕ᵗ Σᵗ (suc d′) (λ j → κᵗ (W a j) ⊗ᵗ zᵗ j)

      e : Sg
      e = scaleA N ((H *S ζ) +S ε)

      E : ∀ i → FT (_×Q_ S 𝒵 Ψ)
      E i = Surrogate.exponentᵗ (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ

      eta : Fin n → Pt Ψ → Vec k
      eta i ψ = Surrogate.eta (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ ψ

      A₁ : Fin n → Pt Ψ → Sg
      A₁ i ψ = atSg (A-stat i) (finA i) ψ

      F̃ G : Pt 𝒳 → Fin n × Pt Ψ → Sg
      F̃ x (i , ψ) = val (Σᵗ N (λ m → s̃ i (sets x m))) ψ
      G x (i , ψ) = val (E i) (map T ⟨$⟩ x , ψ)

      -- E at z against any exponent with the statistic V
      E-near : ∀ i z ψ (V : Vec k) y K → y ≃ ((V · eta i ψ) +S -S (scaleA N 1S *S A₁ i ψ)) → 0S ≤F K →
        (∀ a → ∣ val (Ŝ a) z +S -S V a ∣ ≤F K) → ∣ val (E i) (z , ψ) +S -S y ∣ ≤F (K *S H)
      E-near i z ψ V y K y≃ 0≤K le = expo-near k (λ a → val (Ŝ a) z) V (eta i ψ) (scaleA N 1S *S A₁ i ψ)
        (val (E i) (z , ψ)) y K H (Surrogate.exponent-val (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ z ψ)
        y≃ 0≤K le (bound₁ i ψ)

      abstract
        value : ∀ x a → val (Ŝ a) (map T ⟨$⟩ x) ≃ ΣS N (λ m → t′ (sets x m) a)
        value x a = R.trans (val-+ _ _ z)
          (R.trans (R.+-cong (val-κ (scaleA N (b a)) z)
            (R.trans (val-Σ (suc d′) (λ j → κᵗ (W a j) ⊗ᵗ zᵗ j) z)
              (Σ-cong (suc d′) (λ j → R.trans (val-* (κᵗ (W a j)) (zᵗ j) z)
                (R.*-cong (val-κ (W a j) z) (proj₂ coords j x))))))
            (R.sym (R.trans (Σ-+ N (λ _ → b a) (λ m → W a · tω (sets x m)))
              (R.+-cong R.refl (R.sym (·-sumV (W a) (λ m → tω (sets x m))))))))
          where
          z : Pt 𝒵
          z = map T ⟨$⟩ x

        -- one datum: within ε of the family, which is within H ζ of its statistic b + W tω
        one : ∀ y → Near (ε +S (ζ *S H)) (λ (p : Fin n × Pt Ψ) → val (s̃ (proj₁ p) y) (proj₂ p))
          (λ p → (t′ y · eta (proj₁ p) (proj₂ p)) +S -S A₁ (proj₁ p) (proj₂ p))
        one y = near-trans {g = λ p → (t y · eta (proj₁ p) (proj₂ p)) +S -S A₁ (proj₁ p) (proj₂ p)}
          (c y , λ p → close (proj₁ p) y (proj₂ p))
          (near-pointwise (λ (i , ψ) → expo-near k (t y) (t′ y) (eta i ψ) (A₁ i ψ) _ _ ζ H R.refl R.refl 0≤ζ
            (proj₂ (proj₂ near) y) (bound₁ i ψ)))

        data-near : ∀ x → Near e (F̃ x) (G x)
        data-near x = near-resp (Σ-cong N (λ _ → R.trans (R.+-comm ε (ζ *S H)) (R.+-cong (R.*-comm ζ H) R.refl)))
          (λ (i , ψ) → R.sym (val-Σ N (λ m → s̃ i (sets x m)) ψ))
          (λ (i , ψ) → R.trans (sum-exponent N (λ m → t′ (sets x m)) (eta i ψ) (A₁ i ψ))
            (R.trans (R.+-cong (Σ-cong k (λ a → R.*-cong (R.sym (value x a)) R.refl)) R.refl)
              (R.sym (Surrogate.exponent-val (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ (map T ⟨$⟩ x) ψ))))
          (near-Σ N (λ m → one (sets x m)))

        between : ∀ i z → Between (ρ i) (E i) z
        between i z = between-near (ρ i) (E i) z (trueLik η A-stat finη finA ρ α t s̃ i (sets x₀))
          (λ ψ → F̃ x₀ (i , ψ)) ((K *S H) +S e) (ℓ̃ (sets x₀) i) (λ ψ → refl) (truly (sets x₀) i)
          (near-trans (near-pointwise (λ ψ → E-near i z ψ (λ a → val (Ŝ a) z₀) _ K
              (Surrogate.exponent-val (η i) (A-stat i) (finη i) (finA i) (ρ i) N Ŝ z₀ ψ)
              (abs-nonneg-sum k diff) (abs-sum k diff)))
            (near-sym (proj₁ (data-near x₀) , λ ψ → proj₂ (data-near x₀) (i , ψ))))
          where
          z₀ : Pt 𝒵
          z₀ = map T ⟨$⟩ x₀

          diff : Fin k → Sg
          diff a = val (Ŝ a) z +S -S val (Ŝ a) z₀

          K : Sg
          K = ΣS k (λ a → ∣ diff a ∣)

      logm : Fin n → FT 𝒵
      logm i = proj₁ (log-marginal (ρ i) (E i) (between i))

      lin : Logs {n} 𝒵
      lin i = κᵗ (α i) ⊕ᵗ logm i

      abstract
        joint-near : ∀ (J : Logs {n} 𝒳) → (∀ i x → val (J i) x ≃ (α i +S ℓ̃ (sets x) i)) →
          ∀ x → Near e (λ i → val (J i) x) (λ i → val (lin i) (map T ⟨$⟩ x))
        joint-near J joint x = near-resp R.refl (λ i → R.sym (joint i x))
          (λ i → R.sym (R.trans (val-+ (κᵗ (α i)) (logm i) z) (R.+-cong (val-κ (α i) z) R.refl)))
          (near-add α (near-marginal ρ (λ i → trueLik η A-stat finη finA ρ α t s̃ i (sets x))
            (λ i → slice (ρ i) (E i) z) (F̃ x) (G x) (ℓ̃ (sets x)) (λ i → val (logm i) z) e
            (λ i ψ → refl) (λ i ψ → refl) (truly (sets x)) (λ i → proj₂ (log-marginal (ρ i) (E i) (between i)) z)
            (data-near x)))
          where
          z : Pt 𝒵
          z = map T ⟨$⟩ x

    pool-loss : PoolLossNear η A-stat finη finA ρ α t s̃ d′ tω ℓ̃ ℓ̃ sets T P c ε H ζ
    pool-loss i₀ finite p r (Dp , Dr , post , J , joint , normal) =
      kl-loss T P J lin e (joint-near J joint) i₀ finite p r Dp Dr post normal

    pool-final : PoolFinalNear η A-stat finη finA ρ α t s̃ d′ tω ℓ̃ ℓ̃ sets T P c ε H ζ
    pool-final i₀ mass≈1 p r (Dp , Dr , post , J , joint , normal) =
      kl-final T P J lin e (joint-near J joint) i₀ mass≈1 p r Dp Dr post normal

  distance-loss : TrueMarginals η A-stat finη finA ρ α t s̃ ℓ̃ → Close η A-stat finη finA ρ α t s̃ c ε →
    PoolCoords η A-stat finη finA ρ α t d′ tω ℓ̃ sets T P → Pt 𝒳 → ∀ H ζ →
    Bound₁ η A-stat finη finA ρ α t H → StatisticNear η A-stat finη finA ρ α t d′ tω ζ → 0S ≤F ζ →
    PoolLossNear η A-stat finη finA ρ α t s̃ d′ tω ℓ̃ ℓ̃ sets T P c ε H ζ
  distance-loss = pool-loss

  distance-final : TrueMarginals η A-stat finη finA ρ α t s̃ ℓ̃ → Close η A-stat finη finA ρ α t s̃ c ε →
    PoolCoords η A-stat finη finA ρ α t d′ tω ℓ̃ sets T P → Pt 𝒳 → ∀ H ζ →
    Bound₁ η A-stat finη finA ρ α t H → StatisticNear η A-stat finη finA ρ α t d′ tω ζ → 0S ≤F ζ →
    PoolFinalNear η A-stat finη finA ρ α t s̃ d′ tω ℓ̃ ℓ̃ sets T P c ε H ζ
  distance-final = pool-final

  nearly-final : (ℓ : (Fin N → D) → Fin n → Sg) →
    NearlyNearFinal η A-stat finη finA ρ α t s̃ d′ tω ℓ ℓ̃ sets T P c ε
  nearly-final _ _ = distance-final
