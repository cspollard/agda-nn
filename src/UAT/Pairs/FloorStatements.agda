{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- What an embedder loses at large N, by how well its outputs explain the
-- sufficient statistic linearly and in mean square: the statements
-- (UAT.md, "Why the paper's Figure 1 works").  No box, no bound on the
-- number of outputs, no training size, and a loss that does not grow
-- with N.  All are proved:
--
--   UAT.Pairs.Floor           FitSplit, FitBest
--   UAT.Pairs.FloorVariance   FloorConstant, HiddenFree, HiddenShare
--   UAT.Pairs.FloorGap        MeanKL, GapBound
--
-- The model is linear-Gaussian, the limit of a smooth model for large N
-- (that limit is NOT proved here).  A datum has scores T (k of them, for
-- the target θ) and U (n, for a nuisance ψ that is integrated out), and
-- the embedder has l outputs φ, all centred, under a law of one datum
-- on R points.  The prior precision has a block for θ and one for ψ.
--
--   Fitted          the parts of T and U that are linear in φ, by the
--                   normal equations; φ may have dependent outputs
--   FitBest         no other linear function of φ is closer
--   FitSplit        energy of the score = that of the fit + that of the
--                   residual
--   Variance Q c v  v is the posterior variance of ⟨c, θ⟩ if the precision of
--                   (θ, ψ) is the form Q: v = sup 2⟨c, x⟩ − Q x y
--   full, pooled    the precision after N data, from the data and from
--                   their pool
--   FloorConstant   residuals of at most a share ρ in every direction:
--                   v ≤ u and (1 − ρ) u ≤ v at every N, for the variances v
--                   from the data and u from the pool
--   HiddenShare     a share ρ for θ, and only ρ′ < 1 for ψ, if the scores of θ
--                   and ψ are uncorrelated: (1 − ρ/(1 − ρ′)) u ≤ v
--   HiddenFree      with ρ = 0 nothing is lost, whatever happens to ψ
--   Gap g v u       2 g = log (u / v)
--   MeanKL          the mean KL divergence from the one posterior of ⟨c, θ⟩ to
--                   the other is then g
--   GapBound        so e^{−2g} ≥ 1 − ρ, that is g ≤ − ½ log (1 − ρ), at every N
--
-- In the paper's Figure 1, θ is the mean of a normal law and ψ its
-- covariance: the scores are uncorrelated, and T is linear in x.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.FloorStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law; Matrix; Symmetric; Nonnegative; form)

private
  sq : A → A
  sq x = x * x

------------------------------------------------------------------------
-- Linear fits

module _ {R : ℕ} (law : Law R) where

  open Law law using (mean)

  energy : (Fin R → A) → A
  energy f = mean (λ r → sq (f r))

  -- ⟨ x , T r ⟩
  along : ∀ {k} → (Fin k → A) → (Fin k → Fin R → A) → Fin R → A
  along {k} x T r = total k (λ i → x i * T i r)

  module _ {l : ℕ} (φ : Fin l → Fin R → A) where

    record Fitted {k} (T T̂ : Fin k → Fin R → A) : Set (a ⊔ˡ ℓ) where
      field
        weight : Fin k → Fin l → A
        linear : ∀ i r → T̂ i r ≈ along (weight i) φ r
        normal : ∀ i j → mean (λ r → φ j r * (T i r - T̂ i r)) ≈ 0#

    FitBest FitSplit : Set _
    FitBest  = ∀ {k} (T T̂ : Fin k → Fin R → A) → Fitted T T̂ → ∀ x (w : Fin l → A) →
      energy (λ r → along x T r - along x T̂ r) ≤ energy (λ r → along x T r - along w φ r)
    FitSplit = ∀ {k} (T T̂ : Fin k → Fin R → A) → Fitted T T̂ → ∀ x →
      energy (along x T) ≈ (energy (along x T̂) + energy (λ r → along x T r - along x T̂ r))

------------------------------------------------------------------------
-- Posterior variances

  module _ (k n : ℕ) where

    Precision : Set a
    Precision = (Fin k → A) → (Fin n → A) → A

    Variance : Precision → (Fin k → A) → A → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
    Variance Q c v = (∀ x y → value x y ≤ v) × (Σ[ x ∈ (Fin k → A) ] Σ[ y ∈ (Fin n → A) ] (value x y ≈ v))
      where
      value : Precision
      value x y = (total k (λ i → c i * x i) + total k (λ i → c i * x i)) - Q x y

    -- N data with scores T and U, on a prior of precisions Pθ and Pψ
    after : Matrix k → Matrix n → (T : Fin k → Fin R → A) (U : Fin n → Fin R → A) → ℕ → Precision
    after Pθ Pψ T U N x y =
      (form k Pθ x x + form n Pψ y y) + (fromℕ N * energy (λ r → along x T r + along y U r))

    module _ {l : ℕ} (φ : Fin l → Fin R → A) where

      record Model : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
        field
          Pθ     : Matrix k
          Pψ     : Matrix n
          symθ   : Symmetric k Pθ
          symψ   : Symmetric n Pψ
          posθ   : Nonnegative k Pθ
          posψ   : Nonnegative n Pψ
          T T̂    : Fin k → Fin R → A
          U Û    : Fin n → Fin R → A
          fitT   : Fitted φ T T̂
          fitU   : Fitted φ U Û

        full pooled : ℕ → Precision
        full   = after Pθ Pψ T U
        pooled = after Pθ Pψ T̂ Û

        Uncorrelated : Set ℓ
        Uncorrelated = ∀ i j → mean (λ r → T i r * U j r) ≈ 0#

        -- At most a share ρ of every direction of S is not linear in φ.
        Within : ∀ {m} → A → (S Ŝ : Fin m → Fin R → A) → Set (a ⊔ˡ ℓ₃)
        Within ρ S Ŝ = ∀ x → energy (λ r → along x S r - along x Ŝ r) ≤ (ρ * energy (along x S))

      module _ (M : Model) where

        open Model M

        FloorConstant HiddenShare HiddenFree : Set _
        FloorConstant = ∀ ρ → 0# ≤ ρ → ρ < 1# →
          (∀ x y → energy (λ r → (along x T r + along y U r) - (along x T̂ r + along y Û r)) ≤
                   (ρ * energy (λ r → along x T r + along y U r))) →
          ∀ N c v u → Variance (full N) c v → Variance (pooled N) c u → (v ≤ u) × (((1# - ρ) * u) ≤ v)
        HiddenShare   = Uncorrelated → ∀ ρ ρ′ → 0# ≤ ρ → 0# ≤ ρ′ → ρ′ < 1# → Within ρ T T̂ → Within ρ′ U Û →
          ∀ N c v u → Variance (full N) c v → Variance (pooled N) c u →
          (v ≤ u) × ((((1# - ρ′) - ρ) * u) ≤ ((1# - ρ′) * v))
        HiddenFree    = Uncorrelated → Within 0# T T̂ →
          ∀ N c v u → Variance (full N) c v → Variance (pooled N) c u → v ≈ u

------------------------------------------------------------------------
-- From variances to the KL divergence

module _ (exp : Op₁ A) where

  Gap : A → A → A → Set ℓ
  Gap g v u = (exp (g + g) * v) ≈ u

  -- 2 u KL (N (m , v) ‖ N (m′ , u)), for 2 g = log (u / v) and m − m′ = e
  klTimes : A → A → A → A → A
  klTimes g v u e = ((u * (g + g)) + (v + sq e)) - u

  -- t is ⟨c, θ⟩; m and m′ its posterior means from the data and from the pool.
  -- m − m′ depends on the data only, so t − m is uncorrelated with it.
  MeanKL : Set _
  MeanKL = ∀ {R} (law : Law R) (t m m′ : Fin R → A) g v u → let open Law law in
    Gap g v u →
    mean (λ r → sq (t r - m r)) ≈ v → mean (λ r → sq (t r - m′ r)) ≈ u →
    mean (λ r → (t r - m r) * (m r - m′ r)) ≈ 0# →
    mean (λ r → klTimes g v u (m r - m′ r)) ≈ (u * (g + g))

  GapBound : Set _
  GapBound = ∀ g v u ρ → (∀ s → 0# < exp s) → (∀ s → (exp s * exp (- s)) ≈ 1#) → 0# < v → Gap g v u →
    ((1# - ρ) * u) ≤ v → (1# - ρ) ≤ exp (- (g + g))
