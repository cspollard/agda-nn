{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sufficiently large networks, with any continuous activation that is
-- not a polynomial, are nearly sufficient.
--
-- The data are inputs in a box [ a , b ] of Sgᵖ, t is a statistic with k
-- coordinates, uniformly continuous on the box, and σ an activation that
-- is uniformly continuous on every interval (LocallyUC) and not a
-- polynomial (NonPoly).  A family is an exponential family over any Θ
-- with statistic t; H bounds its natural parameter in ℓ¹
-- (Stats.Pairs.Approximate).
--
--   network-posteriors  for every hidden depth D ≥ 1 and every n there is
--                       a σ-network with k outputs such that, for every
--                       family, sample size N, data and prior under
--                       which the true evidence is positive and finite,
--                       the posterior computed from the pooled outputs
--                       is within KL 2 · N · H/(n + 1) of the true one, in
--                       both directions.  The network depends on t, σ,
--                       the box, D and n only
--   network-posteriors-up-to   for all D, m, M, H one network with KL at
--                       most 1/(m + 1) for every N ≤ M
--   nearly-sufficient   two data sets of the same size with equal pooled
--                       outputs of that network have true posteriors
--                       within KL 4 · N · H/(n + 1) of each other
--   network-contrasts   for unbounded parameters: the log-likelihood
--                       ratio of θ₀ and θ₁ from the pooled outputs is
--                       within N/(n + 1) · ‖η(θ₀) − η(θ₁)‖₁ of the true one
--   two-point-posteriors   the hypothesis on the prior can be met: it
--                       holds for every δ_θ₀ + δ_θ₁
--   relu-posteriors, logistic-posteriors   σ = relu, σ = logistic
--
-- Route.  UAT.Pairs.Pooled gives a network whose pooled outputs are
-- within N/(n + 1) of the pooled statistic; Stats.Pairs.Approximate turns
-- close sums into close posteriors.
--
-- Excluded middle (lem₁) comes from qbs; the approximation half
-- (UAT.Pairs.Pooled) is constructive.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Universal (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; subst; sym)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; 0S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open SgLinAlg signedRing using (Vec; _≈V_; _·_; Σ; Σ-cong)
open ExpFamAlg signedRing using (sumV)
open SignedOrderTotal lem₁ using (≤S-stable)
open SignedLog lem₁ using (PosQ)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SFinite (lemOf lem₁) using (module C; XW)
open PosteriorContrast lem₁ using (Δη; pairPrior)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; ≤-refl; ≤-trans; ≤-respˡ-≈; ≤-respʳ-≈; 0<1; <⇒≤) renaming (_-_ to _−_)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣x-y∣≈∣y-x∣)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; bound-ℕ)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤-≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (∣-∣-tri; *-mono-≤ˡ; 0≤*0≤)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩; NonPoly; Cong)
open import UAT.Act.Continuity F L using (LocallyUC; differentiable⇒uc)
open import UAT.Act.Leshno F L using (leshno-⇐)
open import UAT.Act.Vector F L using (relu-nonpoly)
open import UAT.Base F L using (Point; _∈ᴮ[_,_]; IsUniformlyContinuousᴮ)
open import UAT.Net.Deep F L using (Deep)
open import UAT.Net.Shallow F L using (relu)
open import UAT.Pairs.Pooled F L using (continuous-pooled)
open import UAT.Poly.Bernstein F L using (0ᵖ; 1ᵖ)
import UAT.Act.Logistic F L as Logistic
import UAT.Act.LogisticSmooth F L as Smooth

open import Stats.Complete lem₁ using (signed-complete)
open import Stats.Pairs.Approximate lem₁
  using (KLBound; BoundedParameter; evidence; PosteriorsWithin; PosteriorsWithin-mono; pairPrior-evidence;
         posterior-close; contrast-close)
open import Stats.Pairs.Coordinates lem₁ using (ext; res; ≡⇒≃; all-fin; Σ-fin)
open import Stats.Pairs.Affine lem₁ using (ext-in)
open import Stats.Pairs.Logistic lem₁ using (logistic; exp-natural)
open import Stats.Pairs.Network lem₁ using (Input; embed)
open import Stats.Pairs.ReLU lem₁ using (relu-uc)

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = IsOrderedHeytingField.isCommutativeRing F }

open import Data.Real.Abstract.Solver.Ring CR

private
  regroup : ∀ H M e → (((H *S M) +S (H *S M)) *S e) ≃ ((H *S (M *S e)) +S (H *S (M *S e)))
  regroup H M e = solve 3 (λ H M e → (H :* M :+ H :* M) :* e := H :* (M :* e) :+ H :* (M :* e))
    (IsOrderedHeytingField.refl F) H M e

------------------------------------------------------------------------
-- Data indexed by Fin N, as a sequence of points

private
  pad : ∀ {N} → (Fin N → Point) → ℕ → Point
  pad {zero}  X _       = λ _ → 0S
  pad {suc N} X zero    = X zero
  pad {suc N} X (suc i) = pad (λ j → X (suc j)) i

  pad-toℕ : ∀ {N} (X : Fin N → Point) i → pad X (toℕ i) ≡ X i
  pad-toℕ X zero    = refl
  pad-toℕ X (suc i) = pad-toℕ (λ j → X (suc j)) i

  sum-pad : ∀ {N} (X : Fin N → Point) (h : Point → Sg) → (Σ[< N ] (λ i → h (pad X i))) ≃ Σ N (λ i → h (X i))
  sum-pad {N} X h = ≃-trans (Σ-fin N (λ i → h (pad X i))) (Σ-cong N (λ i → ≡⇒≃ (cong h (pad-toℕ X i))))

------------------------------------------------------------------------
-- The statistic, the networks and the statements

module _ {p k : ℕ} {a b : Vec p} (t : Point → Point)
  (t-uc : ∀ j → j <ℕ k → IsUniformlyContinuousᴮ p (ext a) (ext b) (λ x → t x j))
  {σ : Sg → Sg} (σ-uc : LocallyUC σ) (σ-np : NonPoly σ) where

  -- The statistics of a data set, and the outputs of a network on it.
  truth : ∀ {N} → (Fin N → Input a b) → Fin N → Vec k
  truth xs i = embed t (xs i)

  outputs : ∀ {D} → Deep p D k → ∀ {N} → (Fin N → Input a b) → Fin N → Vec k
  outputs N′ xs i = embed ⟦ N′ ⟧ᵈ⟨ σ ⟩ (xs i)

  -- The pooled outputs of N′ are within N/(n + 1) of the pooled
  -- statistic, at every sample size N.
  Approximates : ∀ {D} → Deep p D k → ℕ → Set₁
  Approximates N′ n = ∀ {N} (xs : Fin N → Input a b) j →
    ∣ sumV (truth xs) j − sumV (outputs N′ xs) j ∣ ≤ (fromℕ N *S 1/[1+ n ])

  -- The posterior from the outputs of N′ is within KL 2 · N · H/(n + 1)
  -- of the true one.
  Posteriors : ∀ {D} → Deep p D k → ℕ → Set₂
  Posteriors N′ n =
    ∀ {Θ : QBS S} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) (H : ℕ) →
    BoundedParameter {Θ} η A-stat finη finA H → ∀ {N} (xs : Fin N → Input a b) (μ : C.Pre (XW Θ)) →
    PosQ (evidence {Θ} η A-stat finη finA μ (truth xs)) → BndQ (evidence {Θ} η A-stat finη finA μ (truth xs)) →
    PosteriorsWithin {Θ} η A-stat finη finA μ (truth xs) (outputs N′ xs)
      ((fromℕ H *S (fromℕ N *S 1/[1+ n ])) +S (fromℕ H *S (fromℕ N *S 1/[1+ n ])))

  -- Data sets with equal pooled outputs have true posteriors within KL
  -- 4 · N · H/(n + 1).
  NearlySufficient : ∀ {D} → Deep p D k → ℕ → Set₂
  NearlySufficient N′ n =
    ∀ {Θ : QBS S} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) (H : ℕ) →
    BoundedParameter {Θ} η A-stat finη finA H → ∀ {N} (xs ys : Fin N → Input a b) →
    sumV (outputs N′ xs) ≈V sumV (outputs N′ ys) → ∀ (μ : C.Pre (XW Θ)) →
    PosQ (evidence {Θ} η A-stat finη finA μ (truth xs)) → BndQ (evidence {Θ} η A-stat finη finA μ (truth xs)) →
    PosteriorsWithin {Θ} η A-stat finη finA μ (truth xs) (truth ys)
      ((fromℕ H *S ((fromℕ N *S 1/[1+ n ]) +S (fromℕ N *S 1/[1+ n ]))) +S
       (fromℕ H *S ((fromℕ N *S 1/[1+ n ]) +S (fromℕ N *S 1/[1+ n ]))))

  -- The log-likelihood ratios from the pooled outputs, with no bound on
  -- the parameter.
  Contrasts : ∀ {D} → Deep p D k → ℕ → Set₂
  Contrasts N′ n =
    ∀ {Θ : QBS S} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
    {N} (xs : Fin N → Input a b) θ₀ θ₁ →
    ∣ (Δη {Θ} η A-stat finη finA θ₀ θ₁ · sumV (truth xs)) −
      (Δη {Θ} η A-stat finη finA θ₀ θ₁ · sumV (outputs N′ xs)) ∣
      ≤ ((fromℕ N *S 1/[1+ n ]) *S (Σ[< k ] (λ i → ∣ ext (Δη {Θ} η A-stat finη finA θ₀ θ₁) i ∣)))

  ----------------------------------------------------------------------
  -- Proofs

  private
    0≤error : ∀ N n → 0S ≤ (fromℕ N *S 1/[1+ n ])
    0≤error N n = 0≤*0≤ (0≤fromℕ N) (0≤1/[1+] n)

    pooled : ∀ D n → Σ[ N′ ∈ Deep p (suc D) k ] Approximates N′ n
    pooled D n = N′ , approximates
      where
      net = continuous-pooled isArchimedean signed-complete σ-uc σ-np p D k (ext a) (ext b) t t-uc n

      N′ : Deep p (suc D) k
      N′ = proj₁ net

      approximates : Approximates N′ n
      approximates {N} xs j = ∣∣≤-resp-≈
        (IsOrderedHeytingField.+-cong F (sum-pad X (λ z → t z (toℕ j)))
          (IsOrderedHeytingField.-‿cong F (sum-pad X (λ z → ⟦ N′ ⟧ᵈ⟨ σ ⟩ z (toℕ j)))))
        (proj₁ (proj₂ net) N (pad X) inside (toℕ j) (toℕ<n j))
        where
        X : Fin N → Point
        X i = ext (proj₁ (xs i))

        inside : ∀ i → i <ℕ N → _∈ᴮ[_,_] {p} (pad X i) (ext a) (ext b)
        inside = all-fin _ (λ i → subst (λ z → _∈ᴮ[_,_] {p} z (ext a) (ext b)) (sym (pad-toℕ X i))
          (ext-in (proj₁ (xs i)) (proj₂ (xs i))))

  network-posteriors : ∀ D n → Σ[ N′ ∈ Deep p (suc D) k ] Posteriors N′ n
  network-posteriors D n = proj₁ (pooled D n) , λ η A-stat finη finA H bounded {N} xs μ pos fin →
    posterior-close η A-stat finη finA H bounded (truth xs) (outputs (proj₁ (pooled D n)) xs) (0≤error N n)
      (proj₂ (pooled D n) xs) μ pos fin

  network-posteriors-up-to : ∀ D (m M H : ℕ) → Σ[ N′ ∈ Deep p (suc D) k ]
    (∀ {Θ : QBS S} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) →
     BoundedParameter {Θ} η A-stat finη finA H → ∀ {N} → N ℕ.≤ M → (xs : Fin N → Input a b) (μ : C.Pre (XW Θ)) →
     PosQ (evidence {Θ} η A-stat finη finA μ (truth xs)) → BndQ (evidence {Θ} η A-stat finη finA μ (truth xs)) →
     PosteriorsWithin {Θ} η A-stat finη finA μ (truth xs) (outputs N′ xs) 1/[1+ m ])
  network-posteriors-up-to D m M H = proj₁ net , λ η A-stat finη finA bounded {N} N≤M xs μ pos fin →
    PosteriorsWithin-mono η A-stat finη finA μ (truth xs) (outputs (proj₁ net) xs) (≤S-stable (small N N≤M))
      (proj₂ net η A-stat finη finA H bounded xs μ pos fin)
    where
    c : Sg
    c = (fromℕ H *S fromℕ M) +S (fromℕ H *S fromℕ M)

    K : ℕ
    K = proj₁ (bound-ℕ isArchimedean c)

    n : ℕ
    n = m ⊗ K

    net = network-posteriors D n

    small : ∀ N → N ℕ.≤ M →
      ((fromℕ H *S (fromℕ N *S 1/[1+ n ])) +S (fromℕ H *S (fromℕ N *S 1/[1+ n ]))) ≤ 1/[1+ m ]
    small N N≤M = ≤-trans (+-mono-≤-≤ one one)
      (≤-respˡ-≈ (regroup (fromℕ H) (fromℕ M) 1/[1+ n ])
        (*1/[1+]-⊗≤ K m (proj₂ (bound-ℕ isArchimedean c))))
      where
      one : (fromℕ H *S (fromℕ N *S 1/[1+ n ])) ≤ (fromℕ H *S (fromℕ M *S 1/[1+ n ]))
      one = *-mono-≤ˡ (0≤fromℕ H) (*-mono-≤-nonneg (0≤1/[1+] n) (fromℕ-mono-≤ N≤M))

  nearly-sufficient : ∀ D n → NearlySufficient (proj₁ (network-posteriors D n)) n
  nearly-sufficient D n η A-stat finη finA H bounded {N} xs ys equal μ pos fin =
    posterior-close η A-stat finη finA H bounded (truth xs) (truth ys)
      (IsOrderedHeytingField.≤-respˡ-≈ F (IsOrderedHeytingField.+-identityˡ F 0S)
        (+-mono-≤-≤ (0≤error N n) (0≤error N n)))
      close μ pos fin
    where
    N′ = proj₁ (pooled D n)

    close : ∀ j → ∣ sumV (truth xs) j − sumV (truth ys) j ∣
                  ≤ ((fromℕ N *S 1/[1+ n ]) +S (fromℕ N *S 1/[1+ n ]))
    close j = ∣-∣-tri (proj₂ (pooled D n) xs j)
      (∣∣≤-resp-≈ (IsOrderedHeytingField.+-cong F (≃-sym (equal j)) ≃-refl)
        (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (sumV (truth ys) j) (sumV (outputs N′ ys) j)) (proj₂ (pooled D n) ys j)))

  network-contrasts : ∀ D n → Contrasts (proj₁ (network-posteriors D n)) n
  network-contrasts D n η A-stat finη finA {N} xs θ₀ θ₁ =
    contrast-close η A-stat finη finA (truth xs) (outputs (proj₁ (pooled D n)) xs) (0≤error N n)
      (proj₂ (pooled D n) xs) θ₀ θ₁

  -- The hypothesis on the prior can be met: every two-point prior.
  two-point-posteriors : ∀ D n {Θ : QBS S} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η)
    (finA : FinT A-stat) (H : ℕ) → BoundedParameter {Θ} η A-stat finη finA H →
    ∀ {N} (xs : Fin N → Input a b) θ₀ θ₁ →
    PosteriorsWithin {Θ} η A-stat finη finA (pairPrior {Θ} θ₀ θ₁) (truth xs)
      (outputs (proj₁ (network-posteriors D n)) xs)
      ((fromℕ H *S (fromℕ N *S 1/[1+ n ])) +S (fromℕ H *S (fromℕ N *S 1/[1+ n ])))
  two-point-posteriors D n {Θ} η A-stat finη finA H bounded xs θ₀ θ₁ =
    proj₂ (network-posteriors D n) η A-stat finη finA H bounded xs (pairPrior {Θ} θ₀ θ₁)
      (proj₁ evidence-ok) (proj₂ evidence-ok)
    where
    evidence-ok = pairPrior-evidence η A-stat finη finA θ₀ θ₁ (truth xs)

------------------------------------------------------------------------
-- Two activations

module _ {p k : ℕ} {a b : Vec p} (t : Point → Point)
  (t-uc : ∀ j → j <ℕ k → IsUniformlyContinuousᴮ p (ext a) (ext b) (λ x → t x j)) where

  logistic-uc : LocallyUC logistic
  logistic-uc = differentiable⇒uc isArchimedean (Smooth.logistic-derivative exp-natural isArchimedean)

  logistic-nonpoly : NonPoly logistic
  logistic-nonpoly = leshno-⇐ logistic (Logistic.logistic-cong exp-natural) isArchimedean
    (Logistic.logistic-uat exp-natural isArchimedean 1 0ᵖ 1ᵖ)

  relu-posteriors : ∀ D n → Σ[ N′ ∈ Deep p (suc D) k ] Posteriors {a = a} {b} t t-uc relu-uc (relu-nonpoly isArchimedean) N′ n
  relu-posteriors = network-posteriors t t-uc relu-uc (relu-nonpoly isArchimedean)

  logistic-posteriors : ∀ D n → Σ[ N′ ∈ Deep p (suc D) k ] Posteriors {a = a} {b} t t-uc logistic-uc logistic-nonpoly N′ n
  logistic-posteriors = network-posteriors t t-uc logistic-uc logistic-nonpoly
