{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Pooling: what a set of inputs gets from an approximation of each.
--
-- If g is within ε of f at every point of a box, in each of k
-- coordinates, then for inputs xs 0, …, xs (N − 1) in the box
--
--   pooled-sum     the sums of g over the inputs are within N · ε of
--                  those of f
--   pooled-mean    the means are within ε
--
-- and with UAT.Act.Vector, for an activation σ that is uniformly
-- continuous on every interval and not a polynomial,
--
--   continuous-pooled   for every depth D ≥ 1 and every n there is one
--                       σ-network with k outputs such that, for every N
--                       and all inputs, its pooled sum is within
--                       N/(n + 1) of that of f, and its mean within
--                       1/(n + 1).  The network depends on neither N nor
--                       the inputs.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Pooled
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; IsCauchyComplete)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣*∣≤; 0≤⇒∣x∣≈x)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ--; Σ-bound-const)

open import UAT.Base F L using (Point; _∈ᴮ[_,_]; IsUniformlyContinuousᴮ)
open import UAT.Net.Deep F L using (Deep)
open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩; NonPoly)
open import UAT.Act.Continuity F L using (LocallyUC)
open import UAT.Act.Vector F L using (continuous-uat)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

module _ {p k : ℕ} {l u : Point} {f g : Point → Point} {ε : A}
  (close : ∀ x → _∈ᴮ[_,_] {p} x l u → ∀ j → j <ℕ k → ∣ f x j - g x j ∣ ≤ ε) where

  pooled-sum : ∀ N (xs : ℕ → Point) → (∀ i → i <ℕ N → _∈ᴮ[_,_] {p} (xs i) l u) → ∀ j → j <ℕ k →
               ∣ (Σ[< N ] (λ i → f (xs i) j)) - (Σ[< N ] (λ i → g (xs i) j)) ∣ ≤ (fromℕ N * ε)
  pooled-sum N xs inside j j<k = ∣∣≤-resp-≈ (Σ-- (λ i → f (xs i) j) (λ i → g (xs i) j) N)
    (Σ-bound-const N (λ i i<N → close (xs i) (inside i i<N) j j<k))

  pooled-mean : ∀ N (xs : ℕ → Point) → (∀ i → i <ℕ suc N → _∈ᴮ[_,_] {p} (xs i) l u) → ∀ j → j <ℕ k →
                ∣ (1/[1+ N ] * (Σ[< suc N ] (λ i → f (xs i) j))) -
                  (1/[1+ N ] * (Σ[< suc N ] (λ i → g (xs i) j))) ∣ ≤ ε
  pooled-mean N xs inside j j<k = ∣∣≤-resp-≈
    (solve 3 (λ c s t → c :* (s :- t) := c :* s :- c :* t) refl 1/[1+ N ] S T)
    (≤-respʳ-≈ cancel
      (∣*∣≤ (≤-reflexive (0≤⇒∣x∣≈x (0≤1/[1+] N))) (pooled-sum (suc N) xs inside j j<k)))
    where
    S T : A
    S = Σ[< suc N ] (λ i → f (xs i) j)
    T = Σ[< suc N ] (λ i → g (xs i) j)

    cancel : (1/[1+ N ] * (fromℕ (suc N) * ε)) ≈ ε
    cancel = trans (sym (*-assoc _ _ _))
      (trans (*-cong (trans (*-comm _ _) (1/[1+]-inverse N)) refl) (*-identityˡ ε))

------------------------------------------------------------------------
-- Networks

continuous-pooled : IsArchimedean → IsCauchyComplete → ∀ {σ} → LocallyUC σ → NonPoly σ →
  ∀ p D k l u (f : Point → Point) → (∀ j → j <ℕ k → IsUniformlyContinuousᴮ p l u (λ x → f x j)) →
  ∀ n → Σ[ N′ ∈ Deep p (suc D) k ]
    (∀ N (xs : ℕ → Point) → (∀ i → i <ℕ N → _∈ᴮ[_,_] {p} (xs i) l u) → ∀ j → j <ℕ k →
       ∣ (Σ[< N ] (λ i → f (xs i) j)) - (Σ[< N ] (λ i → ⟦ N′ ⟧ᵈ⟨ σ ⟩ (xs i) j)) ∣ ≤ (fromℕ N * 1/[1+ n ]))
    × (∀ N (xs : ℕ → Point) → (∀ i → i <ℕ suc N → _∈ᴮ[_,_] {p} (xs i) l u) → ∀ j → j <ℕ k →
       ∣ (1/[1+ N ] * (Σ[< suc N ] (λ i → f (xs i) j))) -
         (1/[1+ N ] * (Σ[< suc N ] (λ i → ⟦ N′ ⟧ᵈ⟨ σ ⟩ (xs i) j))) ∣ ≤ 1/[1+ n ])
continuous-pooled arch CC loc np p D k l u f uc n =
  proj₁ net , pooled-sum (proj₂ net) , pooled-mean (proj₂ net)
  where net = continuous-uat arch CC loc np p D k l u f uc n
