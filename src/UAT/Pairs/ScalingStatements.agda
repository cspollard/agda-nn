{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The mean and the variance over runs of the KL divergence, with one
-- parameter for each thing that can be scaled: the statements
-- (UAT.md, "How to parameterize the scaling").  All are proved:
--
--   UAT.Pairs.ScalingSizes      Capacity, LargeSize
--   UAT.Pairs.ScalingMeans      FiniteLaw, RemainderMean, RemainderVariance,
--                               TwoStages, ThreeErrors
--   UAT.Pairs.ScalingQuadratic  MeanLaw, VarianceLaw
--   UAT.Pairs.ScalingSpread     SpreadByMean, Transfer
--
-- They replace those of UAT.Pairs.SpreadStatements on NormalMoments,
-- which fix a normal law, a well-specified head and an inverse of H M.
--
-- The error of a run is  u = u₀ + Σ ξᵢ uᵢ,  a function of θ and the data up
-- to a function of the data: u₀ is common to all runs, ξ is random.  The
-- KL divergence is nearly ½ H (u , u), for a form H that depends on the
-- model, the prior, the truth and the size, and not on the training.
-- Only the values H (uᵢ , uⱼ) matter, so H is a matrix on Fin (1 + p).
--
--   Expectation     a mean over runs, for the functions that have one; a
--                   finite Law is one, and a probability law of qbs should be
--   Moments C K₃ K₄ ξ has mean 0, covariance C, third moments K₃, and K₄ is
--                   what its fourth moments have beyond a normal law's
--   MeanLaw         E Q   = ½ H₀₀ + ½ tr (H C): bias + spread
--   VarianceLaw     Var Q = that of a normal law + terms in K₃ and K₄
--   SpreadByMean    the normal part is at most 2 (E Q)²
--   RemainderMean, RemainderVariance
--                   a loss that differs from Q by a remainder: what the
--                   quadratic form leaves out enters by its mean and its
--                   mean square, not by a bound for all runs
--   TwoStages       an embedder, then a head: the variance is the mean over
--                   embedders of that over heads, plus the variance over
--                   embedders of the mean over heads
--   ThreeErrors     the loss at size N from three errors, each random and with
--                   any law: that of the embedder (the loss at size M of its
--                   best head), that of the head trained at M, and that of
--                   the head trained at N.  With c the price of going from M
--                   to N and rest what the quadratic form leaves out,
--                   E loss ≤ c (E embedder + E headM) + E headN + E rest, and
--                   a bound for the mean square, so for the variance
--   Transfer        if H ≤ c H′ then E Q ≤ c E Q′: from one size to another
--   Capacity        if H n = V + n Σ βₐβₐᵀ, with d vectors β, and G is an inverse
--                   of H M, or less (a ridge, a pseudo-inverse), then
--                   tr (H N G) ≤ tr (H M G) + d (N − M) / M.
--                   So only d directions, as many as θ has coordinates, pay
--                   for a larger N, however many parameters there are
--   LargeSize       (P + N I) q = N (N b + v) gives I q ≤ N b + v: per datum, an
--                   error b that is the same for all data costs a KL that
--                   grows with N; one that averages out costs a constant
--
-- NOT claimed: any law of C, K₃ and K₄ for a training method, nor that H n
-- has the form in Capacity but in the limit of large sizes.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.ScalingStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_; suc to sucˡ)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L
  using (Law; Vector; Matrix; Symmetric; Nonnegative; form; apply; trace; _⊗_)

private
  ½ : A
  ½ = 1/[1+ 1 ]

  sq : A → A
  sq x = x * x

  variable
    w w₂ : Level

------------------------------------------------------------------------
-- Means.  Ok f: f has a mean; mean f means nothing otherwise.

record Expectation (Ω : Set w) : Set (sucˡ (a ⊔ˡ w) ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    Ok       : (Ω → A) → Set (a ⊔ˡ w)
    mean     : (Ω → A) → A
    ok-cong  : ∀ {f g} → (∀ r → f r ≈ g r) → Ok f → Ok g
    ok-const : ∀ c → Ok (λ _ → c)
    ok-+     : ∀ {f g} → Ok f → Ok g → Ok (λ r → f r + g r)
    ok-*     : ∀ c {f} → Ok f → Ok (λ r → c * f r)
    mean-const : ∀ c → mean (λ _ → c) ≈ c
    mean-+     : ∀ {f g} → Ok f → Ok g → mean (λ r → f r + g r) ≈ (mean f + mean g)
    mean-*     : ∀ c {f} → Ok f → mean (λ r → c * f r) ≈ (c * mean f)
    mean-mono  : ∀ {f g} → Ok f → Ok g → (∀ r → f r ≤ g r) → mean f ≤ mean g

  var : (Ω → A) → A
  var f = mean (λ r → sq (f r)) - sq (mean f)

FiniteLaw : Set _
FiniteLaw = ∀ R (law : Law R) → Σ[ E ∈ Expectation (Fin R) ]
  ((∀ f → Expectation.Ok E f) × (∀ f → Expectation.mean E f ≈ Law.mean law f))

------------------------------------------------------------------------
-- One form, one stage

module _ {Ω : Set w} (E : Expectation Ω) (p : ℕ) (ξ : Ω → Fin p → A) where

  open Expectation E

  record Moments (C : Matrix p) (K₃ : Fin p → Matrix p) (K₄ : Fin p → Fin p → Matrix p) :
                 Set (a ⊔ˡ w ⊔ˡ ℓ) where
    field
      ok₁    : ∀ i → Ok (λ r → ξ r i)
      ok₂    : ∀ i j → Ok (λ r → ξ r i * ξ r j)
      ok₃    : ∀ i j k → Ok (λ r → (ξ r i * ξ r j) * ξ r k)
      ok₄    : ∀ i j k n → Ok (λ r → (ξ r i * ξ r j) * (ξ r k * ξ r n))
      first  : ∀ i → mean (λ r → ξ r i) ≈ 0#
      second : ∀ i j → mean (λ r → ξ r i * ξ r j) ≈ C i j
      third  : ∀ i j k → mean (λ r → (ξ r i * ξ r j) * ξ r k) ≈ K₃ i j k
      fourth : ∀ i j k n → mean (λ r → (ξ r i * ξ r j) * (ξ r k * ξ r n)) ≈
                 (((C i j * C k n) + ((C i k * C j n) + (C i n * C j k))) + K₄ i j k n)

  -- u₀ + Σ ξᵢ uᵢ
  run : Ω → Fin (suc p) → A
  run r zero    = 1#
  run r (suc i) = ξ r i

  Q : Matrix (suc p) → Ω → A
  Q H r = ½ * form (suc p) H (run r) (run r)

  -- the values of H on u₀ and uᵢ, and on the uᵢ
  mixed : Matrix (suc p) → Vector p
  mixed H i = H zero (suc i)

  inner : Matrix (suc p) → Matrix p
  inner H i j = H (suc i) (suc j)

  normalPart : Matrix (suc p) → Matrix p → A
  normalPart H C = let T = _⊗_ p (inner H) C in
    (½ * trace p (_⊗_ p T T)) + form p C (mixed H) (mixed H)

  MeanLaw VarianceLaw SpreadByMean Transfer : Set _
  MeanLaw = ∀ C K₃ K₄ → Moments C K₃ K₄ → ∀ H → Symmetric (suc p) H →
    mean (Q H) ≈ (½ * (H zero zero + trace p (_⊗_ p (inner H) C)))
  VarianceLaw = ∀ C K₃ K₄ → Moments C K₃ K₄ → ∀ H → Symmetric (suc p) H →
    var (Q H) ≈ ((normalPart H C +
      total p (λ i → mixed H i * total p (λ j → total p (λ k → inner H j k * K₃ i j k)))) +
      (sq ½ * total p (λ i → total p (λ j → inner H i j *
                total p (λ k → total p (λ n → inner H k n * K₄ i j k n))))))
  SpreadByMean = ∀ C K₃ K₄ → Moments C K₃ K₄ → ∀ H → Symmetric (suc p) H → Nonnegative (suc p) H →
    normalPart H C ≤ (sq (mean (Q H)) + sq (mean (Q H)))
  Transfer = ∀ C K₃ K₄ → Moments C K₃ K₄ → ∀ H H′ c →
    (∀ x → form (suc p) H x x ≤ (c * form (suc p) H′ x x)) → mean (Q H) ≤ (c * mean (Q H′))

------------------------------------------------------------------------
-- What the quadratic form leaves out

module _ {Ω : Set w} (E : Expectation Ω) where

  open Expectation E

  RemainderMean RemainderVariance : Set _
  RemainderMean = ∀ f g e → Ok f → Ok g → Ok e →
    (∀ r → ((f r - g r) ≤ e r) × ((g r - f r) ≤ e r)) →
    ((mean f - mean g) ≤ mean e) × ((mean g - mean f) ≤ mean e)
  RemainderVariance = ∀ f g → Ok f → Ok g → Ok (λ r → sq (f r)) → Ok (λ r → sq (g r)) →
    Ok (λ r → f r * g r) → ∀ s t → 0# ≤ s → 0# ≤ t → (s * t) ≈ 1# →
    var f ≤ (((1# + t) * var g) + ((1# + s) * mean (λ r → sq (f r - g r))))

------------------------------------------------------------------------
-- An embedder ω, then a head given ω

TwoStages : ∀ {Ω₁ : Set w} {Ω₂ : Set w₂} → Expectation Ω₁ → (Ω₁ → Expectation Ω₂) → Set _
TwoStages {Ω₁ = Ω₁} {Ω₂} E₁ E₂ = ∀ (f : Ω₁ → Ω₂ → A) →
  let m = λ ω → E.mean (E₂ ω) (f ω); s = λ ω → E.mean (E₂ ω) (λ r → sq (f ω r)) in
  E.Ok E₁ m → E.Ok E₁ s → E.Ok E₁ (λ ω → sq (m ω)) →
  (E.mean E₁ s - sq (E.mean E₁ m)) ≈ (E.mean E₁ (λ ω → E.var (E₂ ω) (f ω)) + E.var E₁ m)
  where module E = Expectation

------------------------------------------------------------------------
-- Sizes

Capacity : Set _
Capacity = ∀ p d (V G : Matrix p) (β : Fin d → Vector p) →
  let H = λ n i j → V i j + (fromℕ n * total d (λ e → β e i * β e j)) in
  Nonnegative p V → Symmetric p G → Nonnegative p G → ∀ M →
  (∀ x → form p (H M) (apply p G x) (apply p G x) ≤ form p G x x) → ∀ more →
  (fromℕ M * trace p (_⊗_ p (H (M +ℕ more)) G)) ≤
  ((fromℕ M * trace p (_⊗_ p (H M) G)) + (fromℕ d * fromℕ more))

LargeSize : Set _
LargeSize = ∀ P I b v q N′ → let N = fromℕ (suc N′) in
  0# ≤ P → 0# ≤ I → 0# ≤ q → ((P + (N * I)) * q) ≈ (N * ((N * b) + v)) → (I * q) ≤ ((N * b) + v)

------------------------------------------------------------------------
-- The loss at size N from the errors of the embedder, of the head trained
-- at M and of the head trained at N.  An empirical law for the size of an
-- error is a bound for its mean or mean square.

module _ {Ω : Set w} (E : Expectation Ω) where

  open Expectation E

  record Errors (c : A) (loss embedder headM headN rest : Ω → A) : Set (a ⊔ˡ w ⊔ˡ ℓ ⊔ˡ ℓ₃) where
    field
      floor reused : Ω → A                       -- at size N: the best head, and the head trained at M
      split   : ∀ r → loss r ≈ (floor r + headN r)
      best    : ∀ r → floor r ≤ reused r
      moved   : ∀ r → reused r ≤ ((c * (embedder r + headM r)) + rest r)
      nonneg  : ∀ r → 0# ≤ loss r
      okLoss  : Ok loss × Ok (λ r → sq (loss r))
      okEmb   : Ok embedder × Ok (λ r → sq (embedder r))
      okM     : Ok headM × Ok (λ r → sq (headM r))
      okN     : Ok headN × Ok (λ r → sq (headN r))
      okRest  : Ok rest × Ok (λ r → sq (rest r))

  ThreeErrors : Set _
  ThreeErrors = ∀ c loss embedder headM headN rest → Errors c loss embedder headM headN rest →
    (mean loss ≤ (((c * (mean embedder + mean headM)) + mean headN) + mean rest)) ×
    (mean (λ r → sq (loss r)) ≤ (fromℕ 4 *
      (((sq c * (mean (λ r → sq (embedder r)) + mean (λ r → sq (headM r)))) +
        mean (λ r → sq (headN r))) + mean (λ r → sq (rest r))))) ×
    (var loss ≤ mean (λ r → sq (loss r)))
