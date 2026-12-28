{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A bounded nuisance has continuous log marginal likelihoods.  The proof
-- has the type of the same name in Stats.Pairs.AlmostMarginalStatements:
--
--   bounded-continuous   BoundedNuisance and marginal likelihoods in
--                        (0, ∞) give L with e^{L xs θ} the marginal
--                        likelihood, continuous in Σ tstar
--
-- Before it, for any measure and weights:
--
--   ∫-within      v ≤ e^a w pointwise gives ∫ v ≤ e^a ∫ w
--   logs-within   and then the logarithms differ by at most a, when the
--                 same holds with v and w exchanged
--
-- Route for bounded-continuous.  At (θ , ψ) the exponents of xs and ys
-- differ by ⟨Σ tstar ys − Σ tstar xs, η(θ,ψ)⟩, which is small uniformly in
-- ψ if η is bounded in ψ.  So are the logarithms of the two integrals
-- against ρ(θ).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AlmostMarginalBounded (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_*_ to _*ℕ_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong)
open OmegaSemiring A using (_≈_; _*_; refl; sym; trans; *-cong; ≤-trans; ≤-reflexive)
  renaming (_≤_ to _≤ᶜ_)
open SgLinAlg signedRing using (Vec; _·_)
open ExpFamAlg signedRing using (sumV; scaleA)
open ExpWeight lem₁ using (expW; atSg; expW-+; expW-cong; expW-pos; log-expW; expW-bnd)
open ExpSieve lem₁ using (expW-mono; logS-mono)
open ExpFamilyKL lem₁ using (expW-logS)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open Product (lemOf lem₁) using (cmul)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; TQ; ∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SignedLog lem₁ using (PosQ; logS)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-stable; ≤S-resp; ≤S-trans; ≃⇒≤S)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Nuisance lem₁ using (∫ᴹ-≤; marg-at)
open NuisanceStatements lem₁ using (Pt; Positive; marg)
open PosteriorContrast lem₁ using (pairPrior)
open Hom

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; ≤-refl to ≤F-refl)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣-cong; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper; ∣∣≤-nonneg; ∣∣≤-mono; ∣+∣≤; ∣*∣≤; x≤∣x∣; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]-⊗; fromℕ-*; fromℕ≤suc)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; :-_; _:*_; _:=_; con)

open import Stats.Pairs.Affine lem₁ using (_≤1/_)
open import Stats.Pairs.ProperPriors lem₁ using (exponent; likelihood-at)
open import Stats.Pairs.AlmostMarginalStatements lem₁
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)

private
  module R = CommutativeRing signedRing

  toS : ∀ {x y : Sg} → x ≤F y → x ≤S y
  toS = ≤S-stable

  ofS : ∀ {x y : Sg} → x ≤S y → x ≤F y
  ofS le lt = lt le

------------------------------------------------------------------------
-- Weights within a factor e^a

∫-within : ∀ {X : QBS S} (p : C.Pre (XW X)) (v w : Hom S X WQ) (a : Sg) →
  (∀ x → (map v ⟨$⟩ x) ≤ᶜ (expW a * (map w ⟨$⟩ x))) → ∫ᴹ {X} p v ≤ᶜ (expW a * ∫ᴹ {X} p w)
∫-within {X} p v w a le = ≤-trans (∫ᴹ-≤ {X} p v (mulH {X} (constW {X} (expW a)) w) le)
  (≤-reflexive (cmul {X} p (expW a) w))

-- s and t the logarithms of x and y
logs-upper : ∀ (x y : Cut) (s t a : Sg) → expW s ≈ x → expW t ≈ y → x ≤ᶜ (expW a * y) → (s +S -S t) ≤F a
logs-upper x y s t a es et le = ≤F-respʳ (R.trans (solve 2 (λ a t → (a :+ t) :+ (:- t) := a) R.refl a t) R.refl)
  (≤F-respˡ (R.refl {s +S -S t}) (ofS shifted))
  where
  weights : expW s ≤ᶜ expW (a +S t)
  weights = ≤-trans (≤-reflexive es) (≤-trans le (≤-reflexive
    (sym (trans (expW-+ a t) (*-cong (refl {expW a}) et)))))

  logs : s ≤S (a +S t)
  logs = ≤S-resp (log-expW s) (log-expW (a +S t))
    (logS-mono (expW-pos s) (expW-bnd s) (expW-pos (a +S t)) (expW-bnd (a +S t)) weights)

  shifted : (s +S -S t) ≤S ((a +S t) +S -S t)
  shifted = toS (≤F-respˡ (R.+-comm (-S t) s) (≤F-respʳ (R.+-comm (-S t) (a +S t)) (+-mono-≤ˡ (-S t) (ofS logs))))

logs-within : ∀ (x y : Cut) (s t a : Sg) → expW s ≈ x → expW t ≈ y →
  x ≤ᶜ (expW a * y) → y ≤ᶜ (expW a * x) → ∣ s +S -S t ∣ ≤F a
logs-within x y s t a es et le ge = ∣∣≤-intro (logs-upper x y s t a es et le)
  (≤F-respˡ (solve 2 (λ s t → t :+ (:- s) := :- (s :+ (:- t))) R.refl s t) (logs-upper y x t s a et es ge))

------------------------------------------------------------------------
-- The difference of two dot products

private
  dot-bound : ∀ k (a b c : Vec k) δ H → (∀ j → (a j +S -S b j) ≤1/ δ) → (∀ j → ∣ c j ∣ ≤F fromℕ H) →
    ∣ (a · c) +S -S (b · c) ∣ ≤F (fromℕ k *S (1/[1+ δ ] *S fromℕ H))
  dot-bound zero a b c δ H near bounded = ≈0⇒∣∣≤ (R.-‿inverseʳ 0S)
    (≤F-respʳ (R.sym (R.zeroˡ (1/[1+ δ ] *S fromℕ H))) ≤F-refl)
  dot-bound (suc k) a b c δ H near bounded =
    ≤F-respˡ (∣∣-cong (R.sym shape)) (≤F-respʳ (R.sym count)
      (∣+∣≤ (∣*∣≤ (near zero) (bounded zero))
        (dot-bound k (λ j → a (suc j)) (λ j → b (suc j)) (λ j → c (suc j)) δ H
          (λ j → near (suc j)) (λ j → bounded (suc j)))))
    where
    q : Sg
    q = 1/[1+ δ ] *S fromℕ H
    U V : Sg
    U = (λ j → a (suc j)) · (λ j → c (suc j))
    V = (λ j → b (suc j)) · (λ j → c (suc j))

    shape : (a · c) +S -S (b · c) ≃ ((a zero +S -S b zero) *S c zero) +S (U +S -S V)
    shape = solve 5 (λ x y z u v → (x :* z :+ u) :+ (:- (y :* z :+ v)) := (x :+ (:- y)) :* z :+ (u :+ (:- v)))
      R.refl (a zero) (b zero) (c zero) U V

    count : fromℕ (suc k) *S q ≃ q +S (fromℕ k *S q)
    count = R.trans (R.distribʳ q 1S (fromℕ k)) (R.+-cong (R.*-identityˡ q) R.refl)

  -- k H / (δ + 1) ≤ 1 / (n + 1)
  dot-small : ∀ k H n → (fromℕ k *S (1/[1+ n ⊗ (k *ℕ H) ] *S fromℕ H)) ≤F 1/[1+ n ]
  dot-small k H n = ≤F-respˡ (R.sym shape) (≤F-respʳ (1/[1+]-⊗ n C)
    (≤F-trans (x≤∣x∣ (fromℕ C *S q))
      (∣*∣≤ (∣∣≤-mono (∣∣≤-nonneg (0≤fromℕ C)) (fromℕ≤suc C)) (∣∣≤-nonneg (0≤1/[1+] (n ⊗ C))))))
    where
    C : ℕ
    C = k *ℕ H

    q : Sg
    q = 1/[1+ n ⊗ C ]

    shape : fromℕ k *S (q *S fromℕ H) ≃ fromℕ C *S q
    shape = R.trans (solve 3 (λ a b c → a :* (b :* c) := (a :* c) :* b) R.refl (fromℕ k) q (fromℕ H))
      (R.*-cong (R.sym (fromℕ-* k H)) (R.refl {q}))

------------------------------------------------------------------------
-- The theorem

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  (ρ : Hom S Θ (TQ Ψ)) {e} {D : Set e} (tstar : D → Vec k) (M : ℕ) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

    Data : Set e
    Data = Fin M → D

    E : Data → Pt ΘΨ → Sg
    E xs p = exponent {ΘΨ} η A-stat finη finA tstar xs p

    lk : Prior Θ → Data → Hom S ΘΨ WQ
    lk π xs = lik {Θ} {Ψ} η A-stat finη finA ρ tstar M π xs

    lk-at : ∀ π xs p → (map (lk π xs) ⟨$⟩ p) ≈ expW (E xs p)
    lk-at π xs p = likelihood-at {ΘΨ} η A-stat finη finA tstar (joint {Θ} {Ψ} η A-stat finη finA ρ tstar M π) xs p

    m-of : Prior Θ → Data → Pt Θ → Cut
    m-of π xs θ = marg {Θ} {Ψ} ρ (lk π xs) θ

    -- the marginal likelihood does not depend on the prior
    any-prior : ∀ π π′ xs θ → m-of π xs θ ≈ m-of π′ xs θ
    any-prior π π′ xs θ = trans (marg-at {Θ} {Ψ} ρ (lk π xs) θ)
      (trans (∫ᴹ-cong {Ψ} (map ρ ⟨$⟩ θ) {fixH {Θ} {Ψ} θ (lk π xs)} {fixH {Θ} {Ψ} θ (lk π′ xs)}
               (λ ψ → trans (lk-at π xs (θ , ψ)) (sym (lk-at π′ xs (θ , ψ)))))
        (sym (marg-at {Θ} {Ψ} ρ (lk π′ xs) θ)))

    -- exponents within a give marginal likelihoods within e^a
    marg-within : ∀ π xs ys θ a → (∀ ψ → E xs (θ , ψ) ≤F (a +S E ys (θ , ψ))) →
      m-of π xs θ ≤ᶜ (expW a * m-of π ys θ)
    marg-within π xs ys θ a le = ≤-trans (≤-reflexive (marg-at {Θ} {Ψ} ρ (lk π xs) θ))
      (≤-trans (∫-within {Ψ} (map ρ ⟨$⟩ θ) (fixH {Θ} {Ψ} θ (lk π xs)) (fixH {Θ} {Ψ} θ (lk π ys)) a pointwise)
        (≤-reflexive (*-cong (refl {expW a}) (sym (marg-at {Θ} {Ψ} ρ (lk π ys) θ)))))
      where
      pointwise : ∀ ψ → (map (lk π xs) ⟨$⟩ (θ , ψ)) ≤ᶜ (expW a * (map (lk π ys) ⟨$⟩ (θ , ψ)))
      pointwise ψ = ≤-trans (≤-reflexive (lk-at π xs (θ , ψ)))
        (≤-trans (expW-mono (toS (le ψ)))
          (≤-reflexive (trans (expW-+ a (E ys (θ , ψ))) (*-cong (refl {expW a}) (sym (lk-at π ys (θ , ψ)))))))

  abstract
    bounded-continuous : BoundedContinuous {Θ} {Ψ} η A-stat finη finA ρ tstar M
    bounded-continuous bounded positive = ℓ , log-marginal , continuous
      where
      π₀ : Pt Θ → Prior Θ
      π₀ θ = pairPrior {Θ} θ θ

      pos : ∀ xs θ → Positive (m-of (π₀ θ) xs θ)
      pos xs θ = positive (π₀ θ) xs θ

      bndQ : ∀ xs θ → BndQ (m-of (π₀ θ) xs θ)
      bndQ xs θ = bnd-rat (m-of (π₀ θ) xs θ) (proj₂ (pos xs θ))

      ℓ : Data → Pt Θ → Sg
      ℓ xs θ = logS (m-of (π₀ θ) xs θ) (proj₁ (pos xs θ)) (bndQ xs θ)

      ℓ-at : ∀ xs θ → expW (ℓ xs θ) ≈ m-of (π₀ θ) xs θ
      ℓ-at xs θ = expW-logS (m-of (π₀ θ) xs θ) (proj₁ (pos xs θ)) (bndQ xs θ)

      log-marginal : LogMarginal {Θ} {Ψ} η A-stat finη finA ρ tstar M ℓ
      log-marginal π xs θ = trans (any-prior π (π₀ θ) xs θ) (sym (ℓ-at xs θ))

      continuous : LogContinuous {Θ} {Ψ} η A-stat finη finA ρ tstar M ℓ
      continuous θ xs n = δ , close
        where
        H δ : ℕ
        H = proj₁ (bounded θ)
        δ = n ⊗ (k *ℕ H)

        close : ∀ ys → (∀ j → (sumV (λ i → tstar (ys i)) j +S -S sumV (λ i → tstar (xs i)) j) ≤1/ δ) →
          (ℓ ys θ +S -S ℓ xs θ) ≤1/ n
        close ys near = ≤F-trans (logs-within (m-of (π₀ θ) ys θ) (m-of (π₀ θ) xs θ) (ℓ ys θ) (ℓ xs θ) a
            (ℓ-at ys θ) (ℓ-at xs θ)
            (marg-within (π₀ θ) ys xs θ a (λ ψ → proj₁ (both ψ)))
            (marg-within (π₀ θ) xs ys θ a (λ ψ → proj₂ (both ψ))))
          (dot-small k H n)
          where
          a : Sg
          a = fromℕ k *S (1/[1+ δ ] *S fromℕ H)

          Tx Ty : Vec k
          Tx = sumV (λ i → tstar (xs i))
          Ty = sumV (λ i → tstar (ys i))

          both : ∀ ψ → Σ[ _ ∈ (E ys (θ , ψ) ≤F (a +S E xs (θ , ψ))) ] (E xs (θ , ψ) ≤F (a +S E ys (θ , ψ)))
          both ψ = step (E ys (θ , ψ)) (E xs (θ , ψ)) upper ,
            step (E xs (θ , ψ)) (E ys (θ , ψ)) (≤F-respˡ (flip (E ys (θ , ψ)) (E xs (θ , ψ))) lower)
            where
            c : Vec k
            c j = atSg (η j) (finη j) (θ , ψ)

            am : Sg
            am = scaleA M 1S *S atSg A-stat finA (θ , ψ)

            diff : E ys (θ , ψ) +S -S E xs (θ , ψ) ≃ (Ty · c) +S -S (Tx · c)
            diff = solve 3 (λ u v w → (u :+ (:- w)) :+ (:- (v :+ (:- w))) := u :+ (:- v)) R.refl (Ty · c) (Tx · c) am

            bound : ∣ E ys (θ , ψ) +S -S E xs (θ , ψ) ∣ ≤F a
            bound = ≤F-respˡ (∣∣-cong (≃-sym diff))
              (dot-bound k Ty Tx c δ H near (λ j → proj₂ (bounded θ) ψ j))

            upper : (E ys (θ , ψ) +S -S E xs (θ , ψ)) ≤F a
            upper = ∣∣≤-lower bound

            lower : (-S (E ys (θ , ψ) +S -S E xs (θ , ψ))) ≤F a
            lower = ∣∣≤-upper bound

            flip : ∀ u v → -S (u +S -S v) ≃ v +S -S u
            flip u v = solve 2 (λ u v → :- (u :+ (:- v)) := v :+ (:- u)) R.refl u v

            step : ∀ u v → (u +S -S v) ≤F a → u ≤F (a +S v)
            step u v h = ≤F-respˡ (solve 2 (λ u v → v :+ (u :+ (:- v)) := u) R.refl u v)
              (≤F-respʳ (R.+-comm v a) (+-mono-≤ˡ v h))
