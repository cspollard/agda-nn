{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Likelihoods with no sufficient statistic of fixed size, that the
-- outputs of an embedder approximate, as in Barron and Sheu: the
-- statements (UAT.md, "No sufficient statistic").  Proofs: section 1 in
-- UAT.Pairs.MisfitShare, section 2 in UAT.Pairs.MisfitRuns.
--
-- Near a truth t, what a datum says about the parameters is its score at t.
-- The scores change with t, so there need be no one statistic for all t.
-- One set of outputs φ then has to approximate the scores at every t.
--
-- 1. The outputs, one truth after the other.
--   Close εε     each combination z of the scores is within εε ∣z∣² in mean square of
--                some linear function of φ
--   Share        then a share ρ = εε / ι of it at most is not linear in φ, if the
--                information is at least ι in every direction
--   EveryTruth   so (1 − ρ) u ≤ v for the posterior variances v from the data and
--                u from the pool, at every truth and every N, with one ρ.  By
--                GapBound of UAT.Pairs.FloorStatements the mean KL divergence for
--                one coordinate is then at most − ½ log (1 − ρ), constant in N
--   Cells        a histogram: if φ tells the cell of a datum, and all scores in a
--                cell are within ε of its centre (εε = ε²), the scores are Close.
--                For scores with Lipschitz constant l and (1 + m)ᵈ cells, ε is of
--                order l / (1 + m)
--
-- 2. The misfit as an error of its own.  The model is that of
--    UAT.Pairs.GaussianStatements; m x is what the best use of k outputs gets
--    wrong on one datum, whatever the training.
--   Young        loss n (e + m) ≤ (1 + t) loss n e + (1 + s) loss n m, with s t = 1
--   MisfitLimit  if m has mean square at most εε and a bias of square at most ββ at
--                every truth, then limit n m ≤ ½ κ (n ββ + εε), κ a bound for the inverse
--                information.  With ββ = εε this is n ε², as for Barron and
--                Sheu; with no bias it is constant in n
--   FourErrors   over runs, with a new head at N:
--                E loss ≤ (1 + t) c E embedder + (1 + s) ½ κ (N ββ + εε) + E headN,
--                embedder being the loss at size M of what training loses beyond
--                m, and c the factor of ReuseFair
--
-- NOT claimed: that a smooth model is close to its linear-Gaussian one at t
-- for large N (Bernstein–von Mises), nor that an embedder found by training
-- is Close.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.MisfitStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])

open import UAT.Pairs.SpreadStatements F L using (Law; Matrix; Inverse; form)
open import UAT.Pairs.FloorStatements F L using (energy; along; Model; Variance)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
import UAT.Pairs.GaussianStatements F L as G
open G using (dot)

private
  ½ : A
  ½ = 1/[1+ 1 ]

  variable
    w w₂ w₃ w₄ : Level

------------------------------------------------------------------------
-- 1. One truth: a law on R points, scores T for θ and U for ψ

module _ {R : ℕ} (law : Law R) (k n : ℕ) {l : ℕ} (φ : Fin l → Fin R → A) where

  -- the score in the direction (x , y)
  toward : (Fin k → Fin R → A) → (Fin n → Fin R → A) → (Fin k → A) → (Fin n → A) → Fin R → A
  toward T U x y r = along law x T r + along law y U r

  size² : (Fin k → A) → (Fin n → A) → A
  size² x y = dot k x x + dot n y y

  Close : A → (Fin k → Fin R → A) → (Fin n → Fin R → A) → Set (a ⊔ˡ ℓ₃)
  Close εε T U = ∀ x y → Σ[ weight ∈ (Fin l → A) ]
    (energy law (λ r → toward T U x y r - along law weight φ r) ≤ (εε * size² x y))

  Informative : A → (Fin k → Fin R → A) → (Fin n → Fin R → A) → Set (a ⊔ˡ ℓ₃)
  Informative ι T U = ∀ x y → (ι * size² x y) ≤ energy law (toward T U x y)

  -- at most a share ρ of any score is not linear in φ, for the fits of M
  Shares : A → Model law k n φ → Set (a ⊔ˡ ℓ₃)
  Shares ρ M = let open Model M in ∀ x y →
    energy law (λ r → toward T U x y r - toward T̂ Û x y r) ≤ (ρ * energy law (toward T U x y))

  Share : Set _
  Share = ∀ (M : Model law k n φ) → let open Model M in ∀ εε ι ρ → 0# ≤ ρ → (ρ * ι) ≈ εε →
    Close εε T U → Informative ι T U → Shares ρ M

  -- φ tells the cell, and linear functions of φ are the functions of the cell
  OneHot : (Fin R → Fin l) → Set (a ⊔ˡ ℓ)
  OneHot cell = ∀ weight r → along law weight φ r ≈ weight (cell r)

  Cells : Set _
  Cells = ∀ cell → OneHot cell → ∀ T U (cT : Fin l → Fin k → A) (cU : Fin l → Fin n → A) εε →
    (∀ r → size² (λ i → T i r - cT (cell r) i) (λ j → U j r - cU (cell r) j) ≤ εε) → Close εε T U

-- The same outputs φ on the same R points, for every truth t
EveryTruth : ∀ {𝒯 : Set w} {R : ℕ} (law : 𝒯 → Law R) (k n : ℕ) {l : ℕ} (φ : Fin l → Fin R → A) → Set _
EveryTruth law k n φ = ∀ (M : ∀ t → Model (law t) k n φ) εε ι ρ → 0# ≤ ρ → ρ < 1# → (ρ * ι) ≈ εε →
  (∀ t → Close (law t) k n φ εε (Model.T (M t)) (Model.U (M t))) →
  (∀ t → Informative (law t) k n φ ι (Model.T (M t)) (Model.U (M t))) →
  ∀ t N c v u → Variance (law t) k n (Model.full (M t) N) c v → Variance (law t) k n (Model.pooled (M t) N) c u →
  (v ≤ u) × (((1# - ρ) * u) ≤ v)

------------------------------------------------------------------------
-- 2. The misfit in the bounds over runs

module _ {X : Set w} {𝒯 : Set w₂} (truth : Expectation 𝒯) (datum : 𝒯 → Expectation X) (k : ℕ) where

  private
    module 𝐃 τ = Expectation (datum τ)

  open G using () renaming (Error to Errorᴳ)

  Error : Set _
  Error = Errorᴳ truth datum k

  Usable Fair : Error → Set _
  Usable = G.Usable truth datum k
  Fair   = G.Fair truth datum k

  loss limit : ℕ → Matrix k → Error → A
  loss  = G.loss truth datum k
  limit = G.limit truth datum k

  _⊞_ : Error → Error → Error
  (e ⊞ m) x i = e x i + m x i

  -- m has mean square at most εε, and its mean has square at most ββ, at every truth
  Misfit : A → A → Error → Set _
  Misfit ββ εε m = ∀ τ → (dot k (G.bias truth datum k m τ) (G.bias truth datum k m τ) ≤ ββ) ×
    (𝐃.mean τ (λ x → dot k (m x) (m x)) ≤ εε)

  module _ (P I : Matrix k) (π : A) where

    Young MisfitLimit : Set _
    Young = G.Informed truth datum k P I π → ∀ n S → G.Covariance truth datum k P I π n S →
      ∀ e m → Usable e → Usable m → Usable (e ⊞ m) → ∀ s t → 0# ≤ s → 0# ≤ t → (s * t) ≈ 1# →
      loss n S (e ⊞ m) ≤ (((1# + t) * loss n S e) + ((1# + s) * loss n S m))
    MisfitLimit = G.Informed truth datum k P I π → ∀ J κ → Inverse k I J → 0# ≤ κ →
      (∀ x → form k J x x ≤ (κ * dot k x x)) →
      ∀ m ββ εε → Usable m → Misfit ββ εε m → ∀ n → limit n J m ≤ (½ * (κ * ((fromℕ n * ββ) + εε)))

    -- In run r the fair head of the embedder is off by trained r ⊞ m, with m the same for all runs.
    FourErrors : ∀ {Ω : Set w₃} (E : Expectation Ω) {ℋ : Set w₄} (err : Ω → ℋ → Error) → Set _
    FourErrors {Ω = Ω} E {ℋ} err = G.Informed truth datum k P I π → (∀ r h → Usable (err r h)) →
      ∀ M′ more → let M = suc M′; N = M +ℕ more in
      ∀ S S′ J κ → G.Covariance truth datum k P I π M S → G.Covariance truth datum k P I π N S′ →
      Inverse k I J → 0# ≤ κ → (∀ x → form k J x x ≤ (κ * dot k x x)) →
      ∀ c → ((fromℕ M * (π + fromℕ N)) * c) ≈ (fromℕ N * (π + fromℕ M)) →
      ∀ (best headN : Ω → ℋ) floorN → G.Best truth datum k P I π E err N S′ floorN →
      ∀ (trained : Ω → Error) m ββ εε → (∀ r x i → err r (best r) x i ≈ (trained r x i + m x i)) →
      (∀ r → Usable (trained r)) → (∀ r → Fair (trained r)) → Usable m → Misfit ββ εε m →
      ∀ s t → 0# ≤ s → 0# ≤ t → (s * t) ≈ 1# →
      let open Expectation E
          embedder = λ r → loss M S (trained r)
          lossN    = λ r → loss N S′ (err r (headN r)) in
      Ok embedder → Ok lossN → Ok (λ r → lossN r - floorN r) →
      mean lossN ≤ ((((1# + t) * (c * mean embedder)) + ((1# + s) * (½ * (κ * ((fromℕ N * ββ) + εε))))) +
                    mean (λ r → lossN r - floorN r))
