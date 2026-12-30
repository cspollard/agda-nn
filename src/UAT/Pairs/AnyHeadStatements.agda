{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- From size M to size N with ANY head at M, for any model with a hidden
-- nuisance: the statements (UAT.md, B31h-2g).
--
-- ω is a truth (θ, ψ); law ω is a finite law of one datum, power (law ω) M that
-- of M independent data.  q is the estimate that the head makes from M data: any
-- function, scaled so that E q θ = E θ².
--
--   Fit         such an estimate, and the Statistic it is: the block of M data
--               counts as one datum
--   error       u = E (q − θ)², the mean square error at size M
--   Trained     u = b + w, with b = E (E [q | ω] − θ)²
--   Blocks      N = (1 + n) M data in 1 + n blocks, a head that sees the pool of
--               each block and is as good as the best normal law with a mean
--               linear in the average of q over the blocks:
--               exp (2 D) ≤ P σ² C if 1 ≤ C and I (u + n b) ≤ C, where
--               P + (1 + n) I bounds the information
--   Coarse      b ≤ u, so (1 + n) C does if I u ≤ C: with no knowledge of b, at
--               most ½ log (N / M) is lost
--   Close       ONE pool.  g is a function of one datum, for example a linear
--               combination of the embedder's outputs, scaled like q, and δ the
--               mean square distance of q from the average of g over the M data.
--               Then g has error at most (1 + r) u + (1 + 1/r) δ at size M, and
--               its b is at most (1 + r) b + (1 + 1/r) δ
--   Pooled      so a head at N = M + j that sees only the pool of all N data, and
--               is as good as the best normal law with a mean linear in the
--               average of g, has exp (2 D) ≤ P σ² C if 1 ≤ C and
--               I ((1 + r) (M u + j b) + (1 + 1/r) N δ) ≤ C, I now per datum
--   Through     the average of a linear combination of outputs is that linear
--               combination of the pool
--
-- NOT claimed: that δ is small.  It does not follow from a small loss at M: an
-- embedder may encode every set of M data and lose nearly all at N
-- (build/scratch/any_head.py).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.AnyHeadStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _^_) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (_×_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.SandwichStatements F L using (Posterior)
open import UAT.Pairs.LinearHeadStatements F L using (Statistic; AtMost)
open import UAT.Pairs.PowerLaw F L using (power; sum; 0≤var)

private
  sq : A → A
  sq x = x * x

  variable
    w₁ w₂ : Level

module _ {Ω : Set w₁} (Π : Expectation Ω) (θ : Ω → A) where

  open Expectation Π

  record Fit {K : ℕ} (law : Ω → Law K) (q : Fin K → A) : Set (a ⊔ˡ w₁ ⊔ˡ ℓ) where
    field
      ok-θθ    : Ok (λ ω → θ ω * θ ω)
      ok-mθ    : Ok (λ ω → Law.mean (law ω) q * θ ω)
      ok-mm    : Ok (λ ω → Law.mean (law ω) q * Law.mean (law ω) q)
      ok-noise : Ok (λ ω → Law.var (law ω) q)
      scaled   : mean (λ ω → Law.mean (law ω) q * θ ω) ≈ mean (λ ω → θ ω * θ ω)

    m noise : Ω → A
    m ω = Law.mean (law ω) q
    noise ω = Law.var (law ω) q

    statistic : Statistic Π
    statistic = record
      { θ = θ ; m = m ; noise = noise ; ok-θθ = ok-θθ ; ok-mθ = ok-mθ ; ok-mm = ok-mm ; ok-noise = ok-noise
      ; 0≤noise = λ ω → 0≤var (law ω) q ; scaled = scaled }

    error : A
    error = mean (λ ω → Law.mean (law ω) (λ z → sq (q z - θ ω)))

    open Statistic statistic public using (σ²; b; w; T; risk)

  module _ {K : ℕ} (law : Ω → Law K) (q : Fin K → A) (fit : Fit law q) where

    open Fit fit

    Trained : Set _
    Trained = Ok (λ ω → Law.mean (law ω) (λ z → sq (q z - θ ω))) × (error ≈ (b + w))

    module _ (exp : Op₁ A) {Δ : Set w₂} (E : Expectation Δ) (X : Posterior exp E) where

      Blocks Coarse : Set _
      Blocks = Exp exp → ∀ n t s P I D → (t * fromℕ (suc n)) ≈ 1# → 0# ≤ t → 0# < σ² → (s * (σ² + T t)) ≈ σ² →
        Expectation.mean E (Posterior.info X) ≤ (P + (fromℕ (suc n) * I)) → AtMost Π statistic exp E X D (risk t s) →
        1# ≤ (P * σ²) → ∀ C → 1# ≤ C → (I * (error + (fromℕ n * b))) ≤ C → exp (D + D) ≤ ((P * σ²) * C)
      Coarse = Exp exp → ∀ n t s P I D → (t * fromℕ (suc n)) ≈ 1# → 0# ≤ t → 0# < σ² → (s * (σ² + T t)) ≈ σ² →
        Expectation.mean E (Posterior.info X) ≤ (P + (fromℕ (suc n) * I)) → AtMost Π statistic exp E X D (risk t s) →
        1# ≤ (P * σ²) → 0# ≤ I → ∀ C → 1# ≤ C → (I * error) ≤ C → exp (D + D) ≤ ((P * σ²) * (fromℕ (suc n) * C))

  -- one datum has the law law ω, and M data make the block of q
  module _ {R : ℕ} (law : Ω → Law R) (g : Fin R → A) (M : ℕ) (q : Fin (R ^ M) → A) (tM : A)
    (fg : Fit law g) (fq : Fit (λ ω → power (law ω) M) q) where

    private
      module G = Fit fg
      module Q = Fit fq

    average : Ω → Fin (R ^ M) → A
    average ω z = tM * sum (law ω) g M z

    distance : Ω → A
    distance ω = Law.mean (power (law ω) M) (λ z → sq (average ω z - q z))

    record Near (δ r r′ : A) : Set (a ⊔ˡ w₁ ⊔ˡ ℓ ⊔ˡ ℓ₃) where
      field
        size    : (tM * fromℕ M) ≈ 1#
        0≤tM    : 0# ≤ tM
        ok-far  : Ok distance
        ok-m    : Ok (λ ω → sq (G.m ω - Q.m ω))
        near    : mean distance ≤ δ
        0≤r     : 0# ≤ r
        0≤r′    : 0# ≤ r′
        inverse : (r * r′) ≈ 1#

    Close : Set _
    Close = ∀ δ r r′ → Near δ r r′ →
      (G.T tM ≤ (((1# + r) * Q.error) + ((1# + r′) * δ))) × (G.b ≤ (((1# + r) * Q.b) + ((1# + r′) * δ)))

    module _ (exp : Op₁ A) {Δ : Set w₂} (E : Expectation Δ) (X : Posterior exp E) where

      Pooled : Set _
      Pooled = Exp exp → ∀ δ r r′ → Near δ r r′ →
        ∀ j t s P I D → (t * fromℕ (M +ℕ j)) ≈ 1# → 0# ≤ t → 0# < G.σ² → (s * (G.σ² + G.T t)) ≈ G.σ² →
        Expectation.mean E (Posterior.info X) ≤ (P + (fromℕ (M +ℕ j) * I)) → AtMost Π G.statistic exp E X D (G.risk t s) →
        1# ≤ (P * G.σ²) → 0# ≤ I → ∀ C → 1# ≤ C →
        (I * (((1# + r) * ((fromℕ M * Q.error) + (fromℕ j * Q.b))) + ((1# + r′) * (fromℕ (M +ℕ j) * δ)))) ≤ C →
        exp (D + D) ≤ ((P * G.σ²) * C)

Through : Set _
Through = ∀ {R} (law : Law R) k (c : Fin k → A) (φ : Fin k → Fin R → A) M tM z →
  (tM * sum law (λ x → total k (λ i → c i * φ i x)) M z) ≈ total k (λ i → c i * (tM * sum law (φ i) M z))
