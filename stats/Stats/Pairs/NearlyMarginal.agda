{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- For Stats.Pairs.Nearly: integrating the nuisance out keeps a bound on
-- the log-likelihoods.
--
--   logs-integrals   f and g weights of ψ with logs F and G, and
--                    ∣F − (G + C)∣ ≤ a at every ψ: the logs l₁ and l₂ of
--                    their integrals have ∣l₁ − (l₂ + C)∣ ≤ a
--   marginal-near    so for a model within ε per datum of a family plus
--                    c x, at size N: ∣ℓ̃ − (ℓ + Σ c)∣ ≤ N ε
--
-- The second is Surrogate.within of Stats.Pairs.HiddenMarginal for two
-- likelihoods, neither of them at a surrogate.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearlyMarginal (lem₁ : LEM₁) where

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
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _*_; 1#; sym; trans; *-cong; ≤-trans; ≤-reflexive)
  renaming (refl to ≈refl)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _·_; Σ-cong; Σ-+) renaming (Σ to ΣS)
open ExpFamAlg signedRing using (sumV; scaleA; ·-sumV)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-cong)
open ExpSieve lem₁ using (expW-mono)
open SignedOrderTotal lem₁ using (≤S-stable)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open Nuisance lem₁ using (∫ᴹ-≤)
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
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣-cong; ∣∣≤-intro; ∣∣≤-upper; ∣∣≤-lower)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_; con)

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; val; test; val-Σ)
open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.ProperPriors lem₁ using (likelihood-at)
open import Stats.Pairs.ProperPriors lem₁ using (exponent)
open import Data.Integer.Base using (1ℤ)
open import Stats.Pairs.HiddenStatements lem₁
open import Stats.Pairs.HiddenSums lem₁ using (sum-near; exponent-is)
open import Stats.Pairs.NearlyStatements lem₁
open import Stats.Pairs.AlmostMarginalBounded lem₁ using (logs-upper)

private
  module R = CommutativeRing signedRing

module _ {Ψ : QBS S} (ρ : C.Pre (XW Ψ)) where

  private
    -- weights within e^{a} have integrals within it
    integrals : ∀ (f g : Hom S Ψ WQ) (F G : Pt Ψ → Sg) (a : Sg) → (∀ ψ → (map f ⟨$⟩ ψ) ≈ expW (F ψ)) →
      (∀ ψ → (map g ⟨$⟩ ψ) ≈ expW (G ψ)) → (∀ ψ → F ψ ≤F (a +S G ψ)) →
      ∫ᴹ {Ψ} ρ f ≤ (expW a * ∫ᴹ {Ψ} ρ g)
    integrals f g F G a f≈ g≈ le = ≤-trans (∫ᴹ-≤ {Ψ} ρ f (mulH {Ψ} (constW {Ψ} (expW a)) g) pointwise)
      (≤-reflexive (cmul {Ψ} ρ (expW a) g))
      where
      pointwise : ∀ ψ → (map f ⟨$⟩ ψ) ≤ (expW a * (map g ⟨$⟩ ψ))
      pointwise ψ = ≤-trans (≤-reflexive (f≈ ψ)) (≤-trans (expW-mono (≤S-stable (le ψ)))
        (≤-reflexive (trans (expW-+ a (G ψ)) (*-cong (≈refl {expW a}) (sym (g≈ ψ))))))

    -- u ≤ (a + C) + v  and  v ≤ (a − C) + u  from  ∣u − (v + C)∣ ≤ a
    upper : ∀ (u v C a : Sg) → ∣ u - (v +S C) ∣ ≤F a → u ≤F ((a +S C) +S v)
    upper u v C a near = ≤F-respˡ (solve 3 (λ u v C → (v :+ C) :+ (u :+ (:- (v :+ C))) := u) R.refl u v C)
      (≤F-respʳ (solve 3 (λ v C a → (v :+ C) :+ a := (a :+ C) :+ v) R.refl v C a)
        (+-mono-≤ˡ (v +S C) (∣∣≤-lower near)))

    lower : ∀ (u v C a : Sg) → ∣ u - (v +S C) ∣ ≤F a → v ≤F ((a +S -S C) +S u)
    lower u v C a near = ≤F-respˡ (solve 3 (λ u v C → (u :+ (:- C)) :+ (:- (u :+ (:- (v :+ C)))) := v) R.refl u v C)
      (≤F-respʳ (solve 3 (λ u C a → (u :+ (:- C)) :+ a := (a :+ (:- C)) :+ u) R.refl u C a)
        (+-mono-≤ˡ (u +S -S C) (∣∣≤-upper near)))

  logs-integrals : ∀ (f g : Hom S Ψ WQ) (F G : Pt Ψ → Sg) (l₁ l₂ C a : Sg) →
    (∀ ψ → (map f ⟨$⟩ ψ) ≈ expW (F ψ)) → (∀ ψ → (map g ⟨$⟩ ψ) ≈ expW (G ψ)) →
    ∫ᴹ {Ψ} ρ f ≈ expW l₁ → ∫ᴹ {Ψ} ρ g ≈ expW l₂ → (∀ ψ → ∣ F ψ - (G ψ +S C) ∣ ≤F a) →
    ∣ l₁ - (l₂ +S C) ∣ ≤F a
  logs-integrals f g F G l₁ l₂ C a f≈ g≈ total₁ total₂ near = ∣∣≤-intro above below
    where
    up : (l₁ - l₂) ≤F (a +S C)
    up = logs-upper (∫ᴹ {Ψ} ρ f) (∫ᴹ {Ψ} ρ g) l₁ l₂ (a +S C) (sym total₁) (sym total₂)
      (integrals f g F G (a +S C) f≈ g≈ (λ ψ → upper (F ψ) (G ψ) C a (near ψ)))

    down : (l₂ - l₁) ≤F (a +S -S C)
    down = logs-upper (∫ᴹ {Ψ} ρ g) (∫ᴹ {Ψ} ρ f) l₂ l₁ (a +S -S C) (sym total₂) (sym total₁)
      (integrals g f G F (a +S -S C) g≈ f≈ (λ ψ → lower (F ψ) (G ψ) C a (near ψ)))

    above : (l₁ - (l₂ +S C)) ≤F a
    above = ≤F-respˡ (solve 3 (λ x y C → (:- C) :+ (x :+ (:- y)) := x :+ (:- (y :+ C))) R.refl l₁ l₂ C)
      (≤F-respʳ (solve 2 (λ a C → (:- C) :+ (a :+ C) := a) R.refl a C) (+-mono-≤ˡ (-S C) up))

    below : (-S (l₁ - (l₂ +S C))) ≤F a
    below = ≤F-respˡ (solve 3 (λ x y C → C :+ (y :+ (:- x)) := :- (x :+ (:- (y :+ C)))) R.refl l₁ l₂ C)
      (≤F-respʳ (solve 2 (λ a C → C :+ (a :+ (:- C)) := a) R.refl a C) (+-mono-≤ˡ C down))

module _ {Ψ : QBS S} {n k : ℕ}
         (η : Fin n → Fin k → SgT Ψ) (A-stat : Fin n → SgT Ψ)
         (finη : ∀ i → FinTs (η i)) (finA : ∀ i → FinT (A-stat i))
         (ρ : Fin n → C.Pre (XW Ψ)) (α : Fin n → Sg)
         {δ} {D : Set δ} (t : D → Vec k) (s̃ : Fin n → D → FT Ψ) (c : D → Sg) (ε : Sg)
         {N : ℕ} (ℓ ℓ̃ : (Fin N → D) → Fin n → Sg)
         (marginals : Marginals η A-stat finη finA ρ α t ℓ)
         (truly : TrueMarginals η A-stat finη finA ρ α t s̃ ℓ̃)
         (close : Close η A-stat finη finA ρ α t s̃ c ε) where

  private
    ηv : Fin n → Pt Ψ → Fin k → Sg
    ηv i ψ a = atSg (η i a) (finη i a) ψ

    Av : Fin n → Pt Ψ → Sg
    Av i ψ = atSg (A-stat i) (finA i) ψ

    -- the exponent of the family for one datum
    one : Fin n → Pt Ψ → D → Sg
    one i ψ x = (t x · ηv i ψ) - Av i ψ

    abstract
      comm : ∀ (u v : Vec k) → (u · v) ≃ (v · u)
      comm u v = Σ-cong k (λ a → R.*-comm (u a) (v a))

      -- and for the data set, with Σ c
      joint : ∀ i ψ (xs : Fin N → D) →
        ΣS N (λ m → one i ψ (xs m) +S c (xs m)) ≃
        (exponent {Ψ} (η i) (A-stat i) (finη i) (finA i) t xs ψ +S ΣS N (λ m → c (xs m)))
      joint i ψ xs = R.trans (Σ-+ N (λ m → one i ψ (xs m)) (λ m → c (xs m)))
        (R.+-cong (R.trans (Σ-+ N (λ m → t (xs m) · ηv i ψ) (λ _ → -S Av i ψ))
          (R.trans (R.+-cong dots offsets) (R.sym (exponent-is (η i) (A-stat i) (finη i) (finA i) t xs ψ))))
          R.refl)
        where
        dots : ΣS N (λ m → t (xs m) · ηv i ψ) ≃ (sumV (λ m → t (xs m)) · ηv i ψ)
        dots = R.trans (Σ-cong N (λ m → comm (t (xs m)) (ηv i ψ)))
          (R.trans (R.sym (·-sumV (ηv i ψ) (λ m → t (xs m)))) (comm (ηv i ψ) (sumV (λ m → t (xs m)))))

        offsets : ΣS N (λ _ → -S Av i ψ) ≃ (-S (scaleA N 1S *S Av i ψ))
        offsets = negs N
          where
          negs : ∀ m → ΣS m (λ _ → -S Av i ψ) ≃ (-S (scaleA m 1S *S Av i ψ))
          negs zero = R.sym (R.trans (R.-‿cong (R.zeroˡ (Av i ψ))) neg0)
            where
            neg0 : (-S 0S) ≃ 0S
            neg0 = R.trans (R.sym (R.+-identityˡ (-S 0S))) (R.-‿inverseʳ 0S)
          negs (suc m) = R.trans (R.+-cong R.refl (negs m))
            (solve 2 (λ a s → (:- a) :+ (:- (s :* a)) := :- ((con 1ℤ :+ s) :* a)) R.refl (Av i ψ) (scaleA m 1S))

  abstract
    marginal-near : ∀ xs i → ∣ ℓ̃ xs i - (ℓ xs i +S ΣS N (λ m → c (xs m))) ∣ ≤F scaleA N ε
    marginal-near xs i = logs-integrals (ρ i) (trueLik η A-stat finη finA ρ α t s̃ i xs)
      (likelihood {Ψ} (η i) (A-stat i) (finη i) (finA i) t (ρ i) xs)
      (λ ψ → ΣS N (λ m → val (s̃ i (xs m)) ψ)) (λ ψ → exponent {Ψ} (η i) (A-stat i) (finη i) (finA i) t xs ψ)
      (ℓ̃ xs i) (ℓ xs i) (ΣS N (λ m → c (xs m))) (scaleA N ε)
      (λ ψ → expW-cong (val-Σ {Ψ} N (λ m → s̃ i (xs m)) ψ))
      (λ ψ → likelihood-at {Ψ} (η i) (A-stat i) (finη i) (finA i) t (ρ i) xs ψ)
      (truly xs i) (marginals xs i)
      (λ ψ → ≤F-respˡ (∣∣-cong (R.+-cong R.refl (R.-‿cong (joint i ψ xs))))
        (sum-near N (λ m → val (s̃ i (xs m)) ψ) (λ m → one i ψ (xs m) +S c (xs m)) ε (λ m → close i (xs m) ψ)))
