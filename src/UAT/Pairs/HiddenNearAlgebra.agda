------------------------------------------------------------------------
-- UAT.Pairs.TuplesStable for several functions at once, in the form that
-- Stats.Pairs.HiddenNear applies.  Every coordinate of t : D → I → A has
-- defect δ at size M, and the sums of m = 1 + m′ embeddings fill a box
-- for each; then each coordinate is within tupleEps of an affine function
-- of tω.
--
--   near-coordinates
--
-- (Stated over an abstract field: applied to the values of qbs inside a
-- larger proof, Agda is slow to compare these terms.)
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.HiddenNearAlgebra
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ℕ_; _<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec) renaming (replicate to constant)

open IsOrderedHeytingField F using (_-_)
  renaming (_≤_ to _≤F_)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)

open import UAT.Base F L using (Point)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.StableStatements F L using (Defect; Filled; InBox; steps)
open import UAT.Pairs.Tuples F L using (tuple-sum)
open import UAT.Pairs.TuplesStable F L
  using (tupleEps; tuple-value; tuple-stable; single-intercept; single-slope)

near-coordinates : IsArchimedean → ∀ {e e′} {D : Set e} {I : Set e′} (d′ : ℕ) (tω : D → Point) (t : D → I → A)
  (m′ J M : ℕ) (w : A) (l u : Point) → (∀ i → i <ℕ suc d′ → l i < u i) →
  (∀ c → Filled d′ (tuple-sum (suc d′) tω (suc m′)) (tuple-value (λ x → t x c)) l u) →
  (∀ c → Σ[ B ∈ A ] (∀ v → InBox d′ (tuple-sum (suc d′) tω (suc m′)) (tuple-value (λ x → t x c)) l u v →
     ∣ tuple-value (λ x → t x c) v ∣ ≤F B)) →
  (joined : JoinedToBox (suc d′) (tuple-sum (suc d′) tω (suc m′)) l u) →
  (∀ x → steps (proj₂ (proj₂ (joined (constant (suc m′) x)))) ≤ℕ J) →
  (suc m′ +ℕ suc m′) ≤ℕ M → (∀ c → Defect (suc d′) tω (λ x → t x c) M w) →
  Σ[ b ∈ (I → A) ] Σ[ s ∈ (I → Point) ]
    (∀ x c → ∣ t x c - (b c + (Σ[< suc d′ ] (λ i → s c i * tω x i))) ∣ ≤F tupleEps d′ m′ J w)
near-coordinates arch d′ tω t m′ J M w l u l<u fill bounded joined short large defect =
  (λ c → single-intercept d′ tω (λ x → t x c) m′ l u l<u (fill c)) ,
  (λ c → single-slope d′ tω (λ x → t x c) m′ l u l<u (fill c)) ,
  (λ x c → tuple-stable d′ tω (λ y → t y c) m′ l u l<u (fill c) arch M w
    (record { large = large ; defect = defect c ; bounded = proj₁ (bounded c)
            ; bound = proj₂ (bounded c) ; joined = joined }) J short x)
