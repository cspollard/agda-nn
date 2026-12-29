{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The mean and the variance, over runs of training, of the KL divergence
-- at size N: the statements.  DRAFT: none of them is proved.  Those
-- on NormalMoments are superseded by UAT.Pairs.ScalingStatements, which is
-- proved; TiltKL, on one posterior, is still wanted (UAT.md,
-- "Mean and variance over runs, by hand").
--
-- A run r ends with a head whose p parameters are off by Δ r from the
-- true posterior's.  The mean KL divergence at size N is then nearly the
-- quadratic form ½ ⟨Δ, H N Δ⟩, where H N is the mean over data sets of size N
-- of the posterior covariance of the head's derivatives.
--
--   Law                 finitely many runs, with weights of sum 1
--   NormalMoments μ C   Δ has mean μ, covariance C, and the third and
--                       fourth central moments of a normal law
--   QuadraticMean       E Q = ½ ⟨μ, H μ⟩ + ½ tr (H C)
--   QuadraticVariance   Var Q = ½ tr (H C H C) + ⟨H μ, C H μ⟩
--   SpreadByMean        so Var Q ≤ 2 (E Q)², whatever μ, H and C are
--   AfterTraining       with μ = 0 and C = (H M)⁻¹ / S, for S simulated sets
--                       of size M: E Q = tr R / 2S and Var Q = tr R² / 2S²,
--                       R = H N (H M)⁻¹.  All of M is in R and S
--   NearQuadratic       for a loss within a factor 1 ± ρ of Q
--   TiltKL              such a factor, e^{± c}, for one posterior if the head's
--                       log-weight is off by at most c between any two θ
--   SplitSpread         loss = floor + excess, for a new head at size N on a
--                       frozen embedder
--
-- NOT claimed: that a training method has NormalMoments, or that
-- covariance.  They are the large-S limit for a head that contains the
-- true posterior and is trained to the optimum.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.SpreadStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_×_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Complete F using (1/[1+_])

open import UAT.Pairs.MetricStatements F L using (total)

private
  ½ : A
  ½ = 1/[1+ 1 ]

  sq : A → A
  sq x = x * x

------------------------------------------------------------------------
-- Weights on a finite set

record Law (R : ℕ) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    weight   : Fin R → A
    positive : ∀ r → 0# ≤ weight r
    one      : total R weight ≈ 1#

  mean : (Fin R → A) → A
  mean f = total R (λ r → weight r * f r)

  cov : (Fin R → A) → (Fin R → A) → A
  cov f g = mean (λ r → f r * g r) - (mean f * mean g)

  var : (Fin R → A) → A
  var f = cov f f

------------------------------------------------------------------------
-- Matrices

module _ (p : ℕ) where

  Vector Matrix : Set a
  Vector = Fin p → A
  Matrix = Fin p → Fin p → A

  form : Matrix → Vector → Vector → A
  form H x y = total p (λ i → total p (λ j → (x i * H i j) * y j))

  apply : Matrix → Vector → Vector
  apply H x i = total p (λ j → H i j * x j)

  _⊗_ : Matrix → Matrix → Matrix
  (H ⊗ G) i j = total p (λ k → H i k * G k j)

  trace : Matrix → A
  trace H = total p (λ i → H i i)

  Symmetric : Matrix → Set ℓ
  Symmetric H = ∀ i j → H i j ≈ H j i

  Nonnegative : Matrix → Set (a ⊔ˡ ℓ₃)
  Nonnegative H = ∀ x → 0# ≤ form H x x

  -- G is a right inverse of H; for symmetric H and G also a left one.
  Inverse : Matrix → Matrix → Set (a ⊔ˡ ℓ)
  Inverse H G = ∀ x i → apply H (apply G x) i ≈ x i

  module _ {R : ℕ} (law : Law R) (Δ : Fin R → Vector) where

    open Law law

    record NormalMoments (μ : Vector) (C : Matrix) : Set ℓ where
      off : Fin R → Vector
      off r i = Δ r i - μ i
      field
        first  : ∀ i → mean (λ r → off r i) ≈ 0#
        second : ∀ i j → mean (λ r → off r i * off r j) ≈ C i j
        third  : ∀ i j k → mean (λ r → (off r i * off r j) * off r k) ≈ 0#
        fourth : ∀ i j k n → mean (λ r → (off r i * off r j) * (off r k * off r n)) ≈
                   ((C i j * C k n) + ((C i k * C j n) + (C i n * C j k)))

    Q : Matrix → Fin R → A
    Q H r = ½ * form H (Δ r) (Δ r)

    QuadraticMean QuadraticVariance SpreadByMean : Set _
    QuadraticMean     = ∀ μ C → NormalMoments μ C → ∀ H → Symmetric H →
      mean (Q H) ≈ ((½ * form H μ μ) + (½ * trace (H ⊗ C)))
    QuadraticVariance = ∀ μ C → NormalMoments μ C → ∀ H → Symmetric H →
      var (Q H) ≈ ((½ * trace ((H ⊗ C) ⊗ (H ⊗ C))) + form C (apply H μ) (apply H μ))
    SpreadByMean      = ∀ μ C → NormalMoments μ C → ∀ H → Symmetric H → Nonnegative H →
      var (Q H) ≤ (sq (mean (Q H)) + sq (mean (Q H)))

    -- S = 1 + S′ simulated sets of size M, G the inverse of H M.
    AfterTraining : Set _
    AfterTraining = ∀ (H : ℕ → Matrix) → (∀ n → Symmetric (H n)) → ∀ N M S′ G → Inverse (H M) G →
      NormalMoments (λ _ → 0#) (λ i j → 1/[1+ S′ ] * G i j) →
      let T = H N ⊗ G in
      (mean (Q (H N)) ≈ (½ * (1/[1+ S′ ] * trace T))) ×
      (var (Q (H N)) ≈ (½ * (sq 1/[1+ S′ ] * trace (T ⊗ T))))

    NearQuadratic : Set _
    NearQuadratic = ∀ H ρ (loss : Fin R → A) → Nonnegative H → 0# ≤ ρ → ρ ≤ 1# →
      (∀ r → (((1# - ρ) * Q H r) ≤ loss r) × (loss r ≤ ((1# + ρ) * Q H r))) →
      let q = mean (Q H); q₂ = mean (λ r → sq (Q H r)); lo = sq (1# - ρ); hi = sq (1# + ρ) in
      ((((1# - ρ) * q) ≤ mean loss) × (mean loss ≤ ((1# + ρ) * q))) ×
      ((((lo * q₂) - (hi * sq q)) ≤ var loss) × (var loss ≤ ((hi * q₂) - (lo * sq q))))

------------------------------------------------------------------------
-- A new head at size N on a frozen embedder.  floor is the loss of the
-- best head for that embedder (split-law of Stats.Pairs.Split).

SplitSpread : Set _
SplitSpread = ∀ R (law : Law R) (floor excess loss : Fin R → A) → (∀ r → loss r ≈ (floor r + excess r)) →
  let open Law law in
  (mean loss ≈ (mean floor + mean excess)) ×
  (var loss ≈ ((var floor + var excess) + (cov floor excess + cov floor excess)))

------------------------------------------------------------------------
-- One posterior: p over n parameters, and the head's, proportional to
-- p eᵘ.  With e^z = E_p eᵘ, KL (p ‖ p e^{u − z}) = z − E_p u.

module _ (exp : Op₁ A) where

  TiltKL : Set _
  TiltKL = ∀ n (p : Law n) (u : Fin n → A) z c → let open Law p in
    exp z ≈ mean (λ i → exp (u i)) → (∀ i j → (u i - u j) ≤ c) →
    ((½ * (exp (- c) * var u)) ≤ (z - mean u)) × ((z - mean u) ≤ (½ * (exp c * var u)))
