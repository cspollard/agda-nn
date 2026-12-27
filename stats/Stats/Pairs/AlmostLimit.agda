{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The limit argument of Stats.Pairs.Almost, at qbs's signed values,
-- with x ≤1/ n for ∣ x ∣ ≤ 1/(n+1):
--
--   near-refl    a ≃ b is near at every precision
--   near-sym     nearness is symmetric
--   near-+       a sum of two pairs that are near at n ⊗ 1 is near at n
--   near-all     values near at every precision are equal
--   sum-near     sums of M vectors are near if the vectors are
--   defect       if a + d and b + c are near a′ + d′ and b′ + c′, and
--                a′ + d′ ≃ b′ + c′, then a + d and b + c are near
--
-- Route: the halving 1/[1+]-half of agda-reals' moduli and the triangle
-- inequality; near-all is Upstream.Complete's Within-all⇒≈, since the
-- signed values are Archimedean.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AlmostLimit (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)

open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁))
  using (Sg; _≃_; _+S_; -S_; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong; -S-cong)
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (sumV)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (≤-respˡ-≈; ≤-respʳ-≈; -‿inverseʳ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; mkWithin)
open import Data.Real.Abstract.Field.Abs F L using (∣∣-cong; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper; ∣+∣≤; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]-half; shrink-ˡ; shrink-ʳ)
open import Data.Real.Abstract.Solver.Ring signedRing
open import Upstream.Complete F using (Within-all⇒≈)

open import Stats.Pairs.Affine lem₁ using (_≤1/_)

private
  module R = CommutativeRing signedRing

  flip : ∀ a b → -S (a +S -S b) ≃ b +S -S a
  flip a b = solve 2 (λ a b → :- (a :+ (:- b)) := b :+ (:- a)) R.refl a b

near-resp : ∀ {a a′ b b′ n} → a ≃ a′ → b ≃ b′ → (a +S -S b) ≤1/ n → (a′ +S -S b′) ≤1/ n
near-resp e f = ≤-respˡ-≈ (∣∣-cong (+S-cong e (-S-cong f)))

near-refl : ∀ {a b} → a ≃ b → ∀ n → (a +S -S b) ≤1/ n
near-refl {a} {b} e n = ≈0⇒∣∣≤ (≃-trans (+S-cong e ≃-refl) (-‿inverseʳ b)) (0≤1/[1+] n)

near-sym : ∀ {a b n} → (a +S -S b) ≤1/ n → (b +S -S a) ≤1/ n
near-sym {a} {b} {n} h = ∣∣≤-intro (≤-respˡ-≈ (flip a b) (∣∣≤-upper h))
  (≤-respˡ-≈ (≃-sym (flip b a)) (∣∣≤-lower h))

near-+ : ∀ {a a′ b b′} n → (a +S -S a′) ≤1/ (n ⊗ 1) → (b +S -S b′) ≤1/ (n ⊗ 1) →
  ((a +S b) +S -S (a′ +S b′)) ≤1/ n
near-+ {a} {a′} {b} {b′} n h k = ≤-respˡ-≈ (∣∣-cong (R.sym shape)) (≤-respʳ-≈ (1/[1+]-half n) (∣+∣≤ h k))
  where
  shape : (a +S b) +S -S (a′ +S b′) ≃ (a +S -S a′) +S (b +S -S b′)
  shape = solve 4 (λ a b c d → (a :+ b) :+ (:- (c :+ d)) := (a :+ (:- c)) :+ (b :+ (:- d))) R.refl a b a′ b′

near-all : ∀ {a b} → (∀ n → (a +S -S b) ≤1/ n) → a ≃ b
near-all h = Within-all⇒≈ isArchimedean (λ n → mkWithin (∣∣≤-lower (h n)) (∣∣≤-lower (near-sym (h n))))

defect : ∀ {a b c d a′ b′ c′ d′} n →
  (a +S -S a′) ≤1/ ((n ⊗ 1) ⊗ 1) → (b +S -S b′) ≤1/ ((n ⊗ 1) ⊗ 1) →
  (c +S -S c′) ≤1/ ((n ⊗ 1) ⊗ 1) → (d +S -S d′) ≤1/ ((n ⊗ 1) ⊗ 1) →
  a′ +S d′ ≃ b′ +S c′ → ((a +S d) +S -S (b +S c)) ≤1/ n
defect {a} {b} {c} {d} {a′} {b′} {c′} {d′} n ha hb hc hd zero′ =
  ≤-respˡ-≈ (∣∣-cong (R.sym shape)) (≤-respʳ-≈ (1/[1+]-half n) (∣+∣≤ left right))
  where
  left : ((a +S d) +S -S (a′ +S d′)) ≤1/ (n ⊗ 1)
  left = near-+ (n ⊗ 1) ha hd

  right : ((b′ +S c′) +S -S (b +S c)) ≤1/ (n ⊗ 1)
  right = near-sym (near-+ (n ⊗ 1) hb hc)

  shape : (a +S d) +S -S (b +S c) ≃ ((a +S d) +S -S (a′ +S d′)) +S ((b′ +S c′) +S -S (b +S c))
  shape = ≃-trans
    (solve 3 (λ x y z → x :+ (:- y) := (x :+ (:- z)) :+ (z :+ (:- y))) R.refl (a +S d) (b +S c) (a′ +S d′))
    (+S-cong ≃-refl (+S-cong zero′ ≃-refl))

sum-near : ∀ {k} M n → Σ[ δ ∈ ℕ ] (∀ (a b : Fin M → Vec k) → (∀ i j → (a i j +S -S b i j) ≤1/ δ) →
  ∀ j → (sumV a j +S -S sumV b j) ≤1/ n)
sum-near zero    n = 0 , λ a b close j → near-refl ≃-refl n
sum-near (suc M) n = (n ⊗ 1) +ℕ proj₁ rest , λ a b close j → near-+ n
  (shrink-ˡ (n ⊗ 1) (proj₁ rest) (close zero j))
  (proj₂ rest (λ i → a (suc i)) (λ i → b (suc i)) (λ i j′ → shrink-ʳ (n ⊗ 1) (proj₁ rest) (close (suc i) j′)) j)
  where rest = sum-near M (n ⊗ 1)
