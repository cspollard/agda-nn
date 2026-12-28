{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The best head is the posterior given the pool (UAT.md, "B12, by
-- hand"): the statements that need only an ordered Heyting field with a
-- natural exponential.  The measures are in stats/
-- (Stats.Pairs.SplitStatements).
--
-- a, b and c are the logs of probabilities on a finite set, those of the
-- true posterior, of a head and of the posterior given the pool.
--
--   Density a    Σ e^{a} = 1
--   kl a b       Σ e^{a} (a − b), the KL divergence of e^{a} from e^{b}
--   Parts        u − w = c − b at each point: u and w are nonnegative
--                parts of log (c / b), if they are its positive and
--                negative part
--   Split        kl a b + Σ e^{a} w = kl a c + Σ e^{a} u
--   SplitSelf    kl c b + Σ e^{c} w = Σ e^{c} u  (the case a = c)
--   NegBound     Σ e^{c} w ≤ 1 if w ≤ e^{b − c}.  So the negative part of
--                log (c / b) has a mean at most 1, whatever b and c are:
--                no finite mean need be assumed
--   PartBound    t ≤ e^{t} and 0 ≤ e^{t}
--   SameZero     kl a c = 0 if a = c at each point
--
-- The proofs are in UAT.Pairs.SplitAlgebra.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module UAT.Pairs.SplitStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import UAT.Pairs.SmallStatements F L E using (sumᶠ; mean)

Density : ∀ {n} → (Fin n → A) → Set ℓ
Density a = sumᶠ (λ i → exp (a i)) ≈ 1#

-- the mean of w under e^{a}
under : ∀ {n} → (Fin n → A) → (Fin n → A) → A
under a w = mean (λ i → exp (a i)) w

kl : ∀ {n} → (Fin n → A) → (Fin n → A) → A
kl a b = under a (λ i → a i - b i)

Parts : ∀ {n} (b c u w : Fin n → A) → Set ℓ
Parts b c u w = ∀ i → (u i - w i) ≈ (c i - b i)

Split : Set (a ⊔ˡ ℓ)
Split = ∀ {n} (a b c u w : Fin n → A) → Parts b c u w →
  (kl a b + under a w) ≈ (kl a c + under a u)

SplitSelf : Set (a ⊔ˡ ℓ)
SplitSelf = ∀ {n} (b c u w : Fin n → A) → Parts b c u w → (kl c b + under c w) ≈ under c u

NegBound : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
NegBound = ∀ {n} (b c w : Fin n → A) → Density b → (∀ i → w i ≤ exp (b i - c i)) → under c w ≤ 1#

PartBound : Set (a ⊔ˡ ℓ₃)
PartBound = ∀ t → (t ≤ exp t) × (0# ≤ exp t)

SameZero : Set (a ⊔ˡ ℓ)
SameZero = ∀ {n} (a c : Fin n → A) → (∀ i → a i ≈ c i) → kl a c ≈ 0#
