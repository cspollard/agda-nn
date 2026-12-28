{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An embedder that is right for θ on small sets and wrong on larger ones,
-- because of a nuisance ψ shared by the whole data set and integrated out
-- (UAT.md, B22): the statements.  So the exact theorem needs the
-- statistic to be minimal at the size of training, and an approximate one
-- a quantitative form of that.
--
-- A datum is a pair (y , b), y a scalar and b a Boolean.  θ and ψ are
-- Booleans.  Given (θ , ψ) the data are independent, with likelihood
--   e^{⟨θ⟩ y} · (rate θ ψ if b, 1 − rate θ ψ if not),  ⟨false⟩ = 0, ⟨true⟩ = 1.
-- With s = 1/5 the prior weight of ψ (not normalised) and the rate are
--   θ = false:  weight 1, rate s     and  weight 3, rate 3 s
--   θ = true:   weight 3, rate 2 s   and  weight 1, rate 4 s.
-- The two laws of the rate have the same mass 4 and the same first and
-- second moments, but not the same third one.  The embedder keeps y only.
--
--   Marginal          the likelihood of a data set given θ, ψ summed out
--   SameRatio xs ys   the marginal likelihood ratios of θ agree, written
--                     without division
--   SufficientAt N    data sets of size N with equal Σ y have SameRatio
--   Small             so it is at sizes 0, 1 and 2
--   Large             and not at size 3
--   Fills             every scalar is an embedding (so they fill any box)
--
-- The proofs are in UAT.Pairs.HiddenFail.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module UAT.Pairs.HiddenFailStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
open import Data.Product.Base using (Σ-syntax; _×_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F using (_-_)

Datum : Set a
Datum = A × Bool

embed : Datum → A
embed = proj₁

private
  two three four : A
  two   = 1# + 1#
  three = 1# + two
  four  = 1# + three

-- s is meant to be 1/5
module _ (s : A) where

  Fifth : Set ℓ
  Fifth = ((1# + four) * s) ≈ 1#

  weight rate : Bool → Bool → A
  weight false false = 1#
  weight false true  = three
  weight true  false = three
  weight true  true  = 1#
  rate false false = s
  rate false true  = three * s
  rate true  false = two * s
  rate true  true  = four * s

  shift : Bool → A → A
  shift false y = 0#
  shift true  y = y

  coin : A → Bool → A
  coin r true  = r
  coin r false = 1# - r

  likelihood : Bool → Bool → Datum → A
  likelihood θ ψ x = exp (shift θ (proj₁ x)) * coin (rate θ ψ) (proj₂ x)

  product : ∀ {N} → (Fin N → A) → A
  product {zero}  f = 1#
  product {suc N} f = f zero * product (λ i → f (suc i))

  sum : ∀ {N} → (Fin N → A) → A
  sum {zero}  f = 0#
  sum {suc N} f = f zero + sum (λ i → f (suc i))

  Marginal : Bool → ∀ {N} → (Fin N → Datum) → A
  Marginal θ xs = (weight θ false * product (λ i → likelihood θ false (xs i))) +
                  (weight θ true * product (λ i → likelihood θ true (xs i)))

  SameRatio : ∀ {N} → (Fin N → Datum) → (Fin N → Datum) → Set ℓ
  SameRatio xs ys = (Marginal true xs * Marginal false ys) ≈ (Marginal false xs * Marginal true ys)

  SufficientAt : ℕ → Set (a ⊔ˡ ℓ)
  SufficientAt N = ∀ (xs ys : Fin N → Datum) →
    sum (λ i → embed (xs i)) ≈ sum (λ i → embed (ys i)) → SameRatio xs ys

  -- every rate lies strictly between 0 and 1, so every datum is possible
  Possible : Set ℓ₃
  Possible = ∀ θ ψ → (0# < rate θ ψ) × (rate θ ψ < 1#)

  Small : Set (a ⊔ˡ ℓ)
  Small = Fifth → ∀ N → N ≤ 2 → SufficientAt N

  Large : Set (a ⊔ˡ ℓ)
  Large = Fifth → SufficientAt 3 → ⊥

  Fills : Set (a ⊔ˡ ℓ)
  Fills = ∀ z → Σ[ x ∈ Datum ] (embed x ≈ z)
