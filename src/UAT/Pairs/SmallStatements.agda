{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A small training loss gives every size (UAT.md, "B9, by hand"): the
-- statements that need only an ordered Heyting field with a natural
-- exponential.  The model is in stats/ (Stats.Pairs.SmallStatements).
--
-- p is a probability on a finite set and l a log-ratio of densities: the
-- other probability is p e^{−l}.  So mean p l = Σ p l is the KL
-- divergence of p from it.
--
--   Tilted       p ≥ 0, Σ p = 1 and Σ p e^{−l} = 1
--   ExpSquare    t² + 4 ≤ 4 (e^{−t} + t) for t ≤ 1
--   Gibbs        then 0 ≤ Σ p l
--   SecondMoment if l ≤ 1 (one side only): Σ p l² ≤ 4 Σ p l
--   RatioSquare  and if every p i ≥ c ≥ 0: c (l i − l j)² ≤ 16 Σ p l
--   Far          if 2 ∣f − v∣ ≤ η < ∣v∣ then η² ≤ 4 f²
--   Shifted      if l = g − δ with 0 ≤ δ ≤ ε, then ∣l∣ ≤ ε and Σ p l ≤ ε
--                (used by the example)
--   Unique, Posteriors, Cancel   for the posteriors e^{a − u} and
--                e^{b − v} of two log-weights a and b
--
-- The proofs are in UAT.Pairs.SmallSquare.  Nothing here is about
-- measures, data or posteriors.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module UAT.Pairs.SmallStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (_×_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

sumᶠ : ∀ {n} → (Fin n → A) → A
sumᶠ {zero}  f = 0#
sumᶠ {suc n} f = f zero + sumᶠ (λ i → f (suc i))

four sixteen : A
four    = (1# + 1#) + (1# + 1#)
sixteen = four * four

sixtyfour : A
sixtyfour = four * sixteen

mean second : ∀ {n} → (Fin n → A) → (Fin n → A) → A
mean   p l = sumᶠ (λ i → p i * l i)
second p l = sumᶠ (λ i → p i * (l i * l i))

Tilted : ∀ {n} → (Fin n → A) → (Fin n → A) → Set (ℓ ⊔ˡ ℓ₃)
Tilted p l = (∀ i → 0# ≤ p i) × (sumᶠ p ≈ 1#) × (sumᶠ (λ i → p i * exp (- l i)) ≈ 1#)

ExpSquare : Set (a ⊔ˡ ℓ₃)
ExpSquare = ∀ t → t ≤ 1# → ((t * t) + four) ≤ (four * (exp (- t) + t))

Gibbs : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
Gibbs = ∀ {n} (p l : Fin n → A) → Tilted p l → 0# ≤ mean p l

SecondMoment : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
SecondMoment = ExpSquare → ∀ {n} (p l : Fin n → A) → Tilted p l → (∀ i → l i ≤ 1#) →
  second p l ≤ (four * mean p l)

RatioSquare : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
RatioSquare = ExpSquare → ∀ {n} (p l : Fin n → A) → Tilted p l → (∀ i → l i ≤ 1#) → ∀ c → 0# ≤ c → (∀ i → c ≤ p i) →
  ∀ i j → (c * ((l i - l j) * (l i - l j))) ≤ (sixteen * mean p l)

Far : Set (a ⊔ˡ ℓ₃)
Far = ∀ f v η → (∣ f - v ∣ + ∣ f - v ∣) ≤ η → η < ∣ v ∣ → (η * η) ≤ (four * (f * f))

Shifted : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
Shifted = ∀ {n} (p δ : Fin n → A) (g ε : A) → Tilted p (λ i → g - δ i) → (∀ i → 0# ≤ δ i) → (∀ i → δ i ≤ ε) →
  (∀ i → ∣ g - δ i ∣ ≤ ε) × (mean p (λ i → g - δ i) ≤ ε)

------------------------------------------------------------------------
-- Two posteriors on a finite set, from their log-weights a and b.  u is a
-- log-evidence of a: it normalises e^{a}.

Normalises : ∀ {n} → (Fin n → A) → A → Set ℓ
Normalises a u = sumᶠ (λ i → exp (a i - u)) ≈ 1#

posterior : ∀ {n} → (Fin n → A) → A → Fin n → A
posterior a u i = exp (a i - u)

logodds : ∀ {n} → (Fin n → A) → A → (Fin n → A) → A → Fin n → A
logodds a u b v i = (a i - u) - (b i - v)

-- a log-evidence is unique, the two posteriors are Tilted, and in a
-- difference of two log-odds the evidences cancel.
Unique : Set (a ⊔ˡ ℓ)
Unique = ∀ {n} (a : Fin n → A) u u′ → Normalises a u → Normalises a u′ → u ≈ u′

Posteriors : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
Posteriors = ∀ {n} (a b : Fin n → A) u v → Normalises a u → Normalises b v →
  Tilted (posterior a u) (logodds a u b v)

Cancel : Set (a ⊔ˡ ℓ)
Cancel = ∀ {n} (a b : Fin n → A) u v i j →
  (logodds a u b v i - logodds a u b v j) ≈ ((a i - a j) - (b i - b j))
