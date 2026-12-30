{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An embedder trained at size m and used at size N, with a nuisance ψ
-- integrated out: the statements (UAT.md, B31d).
--
-- The model is that of UAT.Pairs.FloorStatements, with any prior, any numbers
-- of coordinates of θ and ψ and any number of outputs.  For a direction c of
-- θ, v is the posterior variance from the data and u that from the pool, at
-- size m or N.
--
--   Share m N λ     λ = m / N, at most 1
--   Risk n c g ρ    the mean square error of Σ g (x i) over n data, as an
--                   estimate of ⟨c, θ⟩, is ρ: n E g², and the variance under the
--                   prior of what is left of ⟨c, θ⟩
--   RiskLeast       v ≤ ρ for every g, and u ≤ ρ if g is linear in the outputs
--   Reused          w is the risk at N of the best estimate from m data, times λ.
--                   So w − vN is what is lost at N by being perfect at m: the
--                   mismatch of the sizes
--   SizeTransfer    uN ≤ vN + (1 + s) (w − vN) + (1 + s′) (um − vm), for s s′ = 1.
--                   The loss at m does not grow, but vN is smaller than vm:
--   Shrink          λ vm ≤ vN
--   SameSize        w = vN if N = m
--   NoPrior         w = vN if the best estimate at m makes no use of the prior
--   NoMismatch      so also if θ has a flat prior, and either ψ has one too, or the
--                   scores of θ and ψ are uncorrelated (or there is no ψ)
--   MismatchPrior   w − vN ≤ (1 − λ) spent, the part of vm that is due to the prior
--   MismatchQuarter for a flat prior on θ, w − vN ≤ ¼ (free − known): the variances at
--                   m with a flat prior on ψ, and with ψ known.  This is for any prior
--                   on ψ, and needs neither eigenvalues nor a correlation
--   Carries         together: if um ≤ (1 + η) vm and free ≤ (1 + t) known, then
--                   uN ≤ (1 + (N/m) ((1 + s) t/4 + (1 + s′) η)) vN
--   CarriesLoss     so for the mean KL divergences κ at m and g at N (Gap):
--                   2 g ≤ (N/m) ((1 + s) t/4 + (1 + s′) (e^{2κ} − 1))
--   CarriesFree     with no mismatch, 2 g ≤ (N/m) (e^{2κ} − 1)
--
-- NOT covered: the divergence for several coordinates of θ at once (½ log det);
-- models that are not linear-Gaussian.  With a proper prior on θ the mismatch
-- includes the shrinking of the estimate, so NoMismatch and what follows from
-- MismatchQuarter need a flat one.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.SizeTransferStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (_⊎_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law; form)
open import UAT.Pairs.FloorStatements F L using (energy; along; Model; Variance; Gap)

record Share (m N : ℕ) (λ′ : A) : Set (ℓ ⊔ˡ ℓ₃) where
  field
    0≤λ : 0# ≤ λ′
    λ≤1 : λ′ ≤ 1#
    λN  : (λ′ * fromℕ N) ≈ fromℕ m

module _ {R : ℕ} (law : Law R) (k n : ℕ) {l : ℕ} (φ : Fin l → Fin R → A) (M : Model law k n φ) where

  open Law law using (mean)
  open Model M

  private
    four : A
    four = (1# + 1#) + (1# + 1#)

    dot : (Fin k → A) → (Fin k → A) → A
    dot c x = total k (λ i → c i * x i)

  -- the score in the direction (x , y), and the prior precision there
  toward : (Fin k → A) → (Fin n → A) → Fin R → A
  toward x y r = along law x T r + along law y U r

  prior : (Fin k → A) → (Fin n → A) → A
  prior x y = form k Pθ x x + form n Pψ y y

  Risk : ℕ → (Fin k → A) → (Fin R → A) → A → Set _
  Risk N c g ρ = (∀ x y → value x y ≤ ρ) × (Σ[ x ∈ (Fin k → A) ] Σ[ y ∈ (Fin n → A) ] (value x y ≈ ρ))
    where
    left value : (Fin k → A) → (Fin n → A) → A
    left x y  = dot c x - (fromℕ N * mean (λ r → g r * toward x y r))
    value x y = (fromℕ N * energy law g) + ((left x y + left x y) - prior x y)

  RiskLeast : Set _
  RiskLeast = ∀ N c g ρ → Risk N c g ρ →
    (∀ v → Variance law k n (full N) c v → v ≤ ρ) ×
    (∀ w → (∀ r → g r ≈ along law w φ r) → ∀ u → Variance law k n (pooled N) c u → u ≤ ρ)

  -- what the best estimate from N data adds up over them, and what it owes to the prior
  best : ∀ N c v → Variance law k n (full N) c v → Fin R → A
  best _ _ _ (_ , x , y , _) = toward x y

  spent : ∀ N c v → Variance law k n (full N) c v → A
  spent _ _ _ (_ , x , y , _) = prior x y

  Reused : A → ∀ m c v → Variance law k n (full m) c v → ℕ → A → Set _
  Reused λ′ m c v var N w = Risk N c (λ r → λ′ * best m c v var r) w

  SizeTransfer Shrink SameSize NoPrior MismatchPrior : Set _
  SizeTransfer = ∀ m N λ′ → Share m N λ′ → ∀ c vm um vN uN w →
    (var : Variance law k n (full m) c vm) → Variance law k n (pooled m) c um →
    Variance law k n (full N) c vN → Variance law k n (pooled N) c uN → Reused λ′ m c vm var N w →
    ∀ s s′ → 0# ≤ s → 0# ≤ s′ → (s * s′) ≈ 1# →
    uN ≤ (vN + (((1# + s) * (w - vN)) + ((1# + s′) * (um - vm))))
  Shrink = ∀ m N λ′ → Share m N λ′ → ∀ c vm vN →
    Variance law k n (full m) c vm → Variance law k n (full N) c vN → (λ′ * vm) ≤ vN
  SameSize = ∀ N c v w (var : Variance law k n (full N) c v) → Reused 1# N c v var N w → w ≈ v
  NoPrior = ∀ m N λ′ → Share m N λ′ → ∀ c vm vN w (var : Variance law k n (full m) c vm) →
    Variance law k n (full N) c vN → Reused λ′ m c vm var N w → spent m c vm var ≈ 0# → w ≈ vN
  MismatchPrior = ∀ m N λ′ → Share m N λ′ → ∀ c vm vN w (var : Variance law k n (full m) c vm) →
    Variance law k n (full N) c vN → Reused λ′ m c vm var N w → (w - vN) ≤ ((1# - λ′) * spent m c vm var)

  Flatθ Flatψ : Set ℓ
  Flatθ = ∀ i j → Pθ i j ≈ 0#
  Flatψ = ∀ i j → Pψ i j ≈ 0#

  NoMismatch : Set _
  NoMismatch = Flatθ → Flatψ ⊎ Uncorrelated → ∀ m N λ′ → Share m N λ′ → ∀ c vm vN w
    (var : Variance law k n (full m) c vm) → Variance law k n (full N) c vN → Reused λ′ m c vm var N w → w ≈ vN

  -- the variance if ψ has a flat prior, and if ψ is known
  Free Known : ℕ → (Fin k → A) → A → Set _
  Free  N c = Variance law k n (λ x y → form k Pθ x x + (fromℕ N * energy law (toward x y))) c
  Known N c = Variance law k 0 (λ x _ → form k Pθ x x + (fromℕ N * energy law (along law x T))) c

  MismatchQuarter : Set _
  MismatchQuarter = Flatθ → ∀ m N λ′ → Share m N λ′ → ∀ c vm vN w free known
    (var : Variance law k n (full m) c vm) → Variance law k n (full N) c vN → Reused λ′ m c vm var N w →
    Free m c free → Known m c known → (four * (w - vN)) ≤ (free - known)

  -- ratio is N / m, and q is t / 4
  Carries : Set _
  Carries = Flatθ → ∀ m N λ′ ratio → Share m N λ′ → 0# ≤ ratio → (ratio * λ′) ≈ 1# →
    ∀ c vm um vN uN w free known → (var : Variance law k n (full m) c vm) → Variance law k n (pooled m) c um →
    Variance law k n (full N) c vN → Variance law k n (pooled N) c uN → Reused λ′ m c vm var N w →
    Free m c free → Known m c known →
    ∀ q η → 0# ≤ q → 0# ≤ η → free ≤ ((1# + (four * q)) * known) → um ≤ ((1# + η) * vm) →
    ∀ s s′ → 0# ≤ s → 0# ≤ s′ → (s * s′) ≈ 1# →
    uN ≤ ((1# + (ratio * (((1# + s) * q) + ((1# + s′) * η)))) * vN)

  module _ (exp : Op₁ A) (above : ∀ x → (1# + x) ≤ exp x) where

    CarriesLoss CarriesFree : Set _
    CarriesLoss = Flatθ → ∀ m N λ′ ratio → Share m N λ′ → 0# ≤ ratio → (ratio * λ′) ≈ 1# →
      ∀ c vm um vN uN w free known → (var : Variance law k n (full m) c vm) → Variance law k n (pooled m) c um →
      Variance law k n (full N) c vN → Variance law k n (pooled N) c uN → Reused λ′ m c vm var N w →
      Free m c free → Known m c known →
      ∀ q κ g → 0# ≤ q → 0# ≤ κ → free ≤ ((1# + (four * q)) * known) →
      0# < vN → Gap exp κ vm um → Gap exp g vN uN →
      ∀ s s′ → 0# ≤ s → 0# ≤ s′ → (s * s′) ≈ 1# →
      (g + g) ≤ (ratio * (((1# + s) * q) + ((1# + s′) * (exp (κ + κ) - 1#))))
    CarriesFree = Flatθ → Flatψ ⊎ Uncorrelated → ∀ m N λ′ ratio → Share m N λ′ → 0# ≤ ratio → (ratio * λ′) ≈ 1# →
      ∀ c vm um vN uN → Variance law k n (full m) c vm → Variance law k n (pooled m) c um →
      Variance law k n (full N) c vN → Variance law k n (pooled N) c uN →
      ∀ κ g → 0# ≤ κ → 0# < vN → Gap exp κ vm um → Gap exp g vN uN →
      (g + g) ≤ (ratio * (exp (κ + κ) - 1#))
