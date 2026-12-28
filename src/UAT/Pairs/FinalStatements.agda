{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N (UAT.md, B13): the statements that need only an
-- ordered Heyting field with a natural exponential.  The model is in
-- stats/ (Stats.Pairs.FinalStatements).
--
--   CoshSquare   (e^{x} + e^{−x})² ≤ 4 e^{x²}, proved in agda-reals for
--                Archimedean fields
--   KLSquare     if two log-weights a and b on a finite set differ by at
--                most e, up to a constant c, then the KL divergence of
--                their posteriors is at most e²
--
-- By hand.  Let u, v be the log-evidences, p = e^{a − u}, X = e^{a − b − c}
-- and K the divergence.  Then e^{K} ≤ Σ p e^{(a − u) − (b − v)}
-- = (Σ p X) (Σ p / X), by e^{t} ≥ e^{K} (1 + t − K) and as the evidences
-- are Σ e^{a} and Σ e^{b}.  X lies in [e^{−e} , e^{e}], so
-- X + 1/X ≤ e^{e} + e^{−e}, and the two means add up to at most that.
-- Hence 4 e^{K} ≤ (e^{e} + e^{−e})² ≤ 4 e^{e²}.
--
-- The proofs are in UAT.Pairs.FinalAlgebra.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module UAT.Pairs.FinalStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

open import Data.Fin.Base using (Fin)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import UAT.Pairs.SmallStatements F L E using (four; mean; Normalises; posterior; logodds)

CoshSquare : Set (a ⊔ˡ ℓ₃)
CoshSquare = ∀ x → ((exp x + exp (- x)) * (exp x + exp (- x))) ≤ (four * exp (x * x))

KLSquare : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
KLSquare = CoshSquare → ∀ {n} (a b : Fin n → A) (u v c e : A) → Normalises a u → Normalises b v →
  (∀ i → ∣ a i - (b i + c) ∣ ≤ e) → mean (posterior a u) (logodds a u b v) ≤ (e * e)
