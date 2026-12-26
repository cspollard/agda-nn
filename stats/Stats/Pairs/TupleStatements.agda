{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem when the embeddings contain no box, but the sums of m
-- embeddings do: statements, as types.  So the embedder may have more
-- outputs than the data have dimensions, and the statement says how large the
-- training sets must be: one size M ≥ 2m gives every size.
--
--   tuple-sum          the sum of the embeddings of m data
--   TuplePairs         the theorem, for data any two of which are joined by
--                      small steps
--   TupleOnePrior      the same from one proper prior
--   NetworkTuples      for a deep network, if its Jacobians at m interior
--                      inputs, side by side, have a right inverse, which needs
--                      at most m p outputs for inputs of dimension p
--   NetworkTuplePairs  the conclusion of TuplePairs for a network with a
--                      TupleBox
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TupleStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _≤_; _+_; _*_) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; signedRing)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (sumV)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Continuity F L using (LocallyUC)
open import UAT.Net.Deep F L using (Deep)
open import UAT.Pairs.Fold F L using (beside)
open import UAT.Pairs.Jacobian F L using (SlopesAt; jacobian)
open import UAT.Pairs.Newton F L using (RightInverse)
open import UAT.Pairs.Strict F L using (Matrix)

open import Stats.Pairs.Affine lem₁ using (ContainsBox; ChainConnected)
open import Stats.Pairs.CorollaryStatements lem₁ using (Proper; SufficientUnder; EverySize)
open import Stats.Pairs.Coordinates lem₁ using (ext)
open import Stats.Pairs.Network lem₁ using (Input; embed)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt)

tuple-sum : ∀ {e} {D : Set e} {n} m → (D → Vec n) → (Fin m → D) → Vec n
tuple-sum m tω v = sumV (λ i → tω (v i))

-- A box with l < u in the sums of m embeddings.
TupleBox : ∀ {e} {D : Set e} {n} → ℕ → (D → Vec n) → Set (lsuc 0ℓ ⊔ˡ e)
TupleBox {n = n} m tω = Σ[ l ∈ Vec n ] Σ[ u ∈ Vec n ] (∀ i → l i <S u i) × ContainsBox (tuple-sum m tω) l u

module _ {e} {D : Set e} {n : ℕ} (m : ℕ) (tω : D → Vec n) where

  TuplePairs : Set (lsuc (lsuc 0ℓ) ⊔ˡ e)
  TuplePairs = 1 ≤ m → TupleBox m tω → ChainConnected tω →
    ∀ {Θ : QBS S} {k} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) (tstar : D → Vec k) →
    ∀ {M} → m + m ≤ M → SufficientAt {Θ} η A-stat finη finA tstar tω M → EverySize {Θ} η A-stat finη finA tstar tω

  TupleOnePrior : Set (lsuc (lsuc 0ℓ) ⊔ˡ e)
  TupleOnePrior = 1 ≤ m → TupleBox m tω → ChainConnected tω →
    ∀ {Θ : QBS S} {k} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) (tstar : D → Vec k) →
    ∀ {M} → m + m ≤ M → ∀ μ → Proper {Θ} η A-stat finη finA tstar μ M →
    SufficientUnder {Θ} η A-stat finη finA tstar tω μ M → EverySize {Θ} η A-stat finη finA tstar tω

module _ {p D d : ℕ} (N : Deep p D d) {a b : Vec p} (σ : Sg → Sg) (m : ℕ) where

  -- The box; TuplePairs and TupleOnePrior then apply, since a network on a
  -- box of inputs is chain-connected.
  NetworkTuples : Set₁
  NetworkTuples = LocallyUC σ → (x₀ : ℕ → Vec p) → (∀ i → i <ℕ m → ∀ e → (a e <S x₀ i e) × (x₀ i e <S b e)) →
    (τ : ℕ → ℕ → ℕ → Sg) → (∀ i → i <ℕ m → SlopesAt σ (τ i) N (ext (x₀ i))) →
    ∀ {R : Matrix} → RightInverse (m * p) d (beside m p (λ i → jacobian (τ i) N)) R →
    TupleBox m (embed {a = a} {b} {d} ⟦ N ⟧ᵈ⟨ σ ⟩)

  private
    net : Input a b → Vec d
    net = embed ⟦ N ⟧ᵈ⟨ σ ⟩

  -- A network on a box of inputs is chain-connected, so only the box is
  -- asked of it.
  NetworkTuplePairs : Set₂
  NetworkTuplePairs = LocallyUC σ → 1 ≤ m → TupleBox m net →
    ∀ {Θ : QBS S} {k} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
    (tstar : Input a b → Vec k) → ∀ {M} → m + m ≤ M →
    SufficientAt {Θ} η A-stat finη finA tstar net M → EverySize {Θ} η A-stat finη finA tstar net
