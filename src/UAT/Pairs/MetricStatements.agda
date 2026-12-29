{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- What the distance Near of Upstream.Field.Distance gives for pools of N
-- data and a nuisance: the statements.  Functions I → A are log-weights,
-- and constants added to them do not matter, as posteriors are normalised.
--
--   Sum, Repeated   errors add over data: N errors of ε make N ε
--   SupTopical      the supremum over a nuisance ψ, where it exists, is
--                   topical, so profiling ψ out does not expand Near.  The
--                   integral over ψ is too: Stats.Pairs.MetricStatements
--   Budget          errors per datum of the model (ε) and of what a head
--                   can compute (ζ), through a sum over N data and any
--                   topical map: N (ε + ζ)
--
-- The proofs are in UAT.Pairs.Metric.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.MetricStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁)
open import Function.Base using (_∘_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Upstream.Field.Distance F L using (Near; IsTopical)

total : ∀ N → (Fin N → A) → A
total zero    f = 0#
total (suc N) f = f zero + total N (f ∘ suc)

module _ {i} (I : Set i) where

  Sum : Set _
  Sum = ∀ N {d : Fin N → A} {f g : Fin N → I → A} → (∀ m → Near (d m) (f m) (g m)) →
    Near (total N d) (λ i → total N (λ m → f m i)) (λ i → total N (λ m → g m i))

  Repeated : Set _
  Repeated = ∀ N {d} {f g : Fin N → I → A} → (∀ m → Near d (f m) (g m)) →
    Near (fromℕ N * d) (λ i → total N (λ m → f m i)) (λ i → total N (λ m → g m i))

------------------------------------------------------------------------
-- Removing a nuisance

module _ {i j q} {I : Set i} {J : Set j} (D : (I → A) → Set q) (M : ∀ f → D f → J → A) where

  -- w: log prior; ℓ: the true model; fam: the family; lin: what a head can compute
  Budget : Set _
  Budget = IsTopical D M → ∀ N (w : I → A) (ℓ fam lin : Fin N → I → A) {ε ζ} →
    (∀ m → Near ε (ℓ m) (fam m)) → (∀ m → Near ζ (fam m) (lin m)) →
    ∀ (Dℓ : D (λ i → w i + total N (λ m → ℓ m i))) (Dlin : D (λ i → w i + total N (λ m → lin m i))) →
    Near (fromℕ N * (ε + ζ)) (M _ Dℓ) (M _ Dlin)

module _ {t p} (Θ : Set t) (Ψ : Set p) where

  -- f has a supremum over ψ at every θ
  HasSup : (Θ × Ψ → A) → Set _
  HasSup f = Σ[ m ∈ (Θ → A) ] (∀ θ → (∀ ψ → f (θ , ψ) ≤ m θ) × (∀ b → (∀ ψ → f (θ , ψ) ≤ b) → m θ ≤ b))

  SupTopical : Set _
  SupTopical = IsTopical HasSup (λ _ → proj₁)
