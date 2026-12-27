{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The head (Stats.Pairs.TrainedStatements).
--
--   linear-head    LinearHead: N a + ⟨w, pool⟩, from qbs's head-exists and
--                  separated-posterior-sq (step B1)
--   head-defect    HeadDefect: a head within η of the log-likelihood
--                  ratio on pairs gives defect 2η on pairs, for every θ
--
-- Route.  Two pairs of data with equal pools have the same value of the
-- head; the triangle inequality does the rest.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TrainedHead (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.EmbeddingSize using (module EmbeddingSize)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; signedRing; ≃-sym)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT)
open ExpWeight lem₁ using (atSg)
open EmbeddingSizeStatements lem₁ using (at)
open EmbeddingSize lem₁ using (head-exists)
open EmbeddingSizeReals lem₁ using (separated-posterior-sq)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_; _-_; trans; sym; refl; +-cong; -‿cong; +-identityˡ; +-identityʳ; isCommutativeRing)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣-∣-tri; ∣x-y∣≈∣y-x∣)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)

open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

open import Stats.Pairs.Coordinates lem₁ using (ext; ≡⇒≃; Σ-fin; ext-toℕ)
open import Stats.Pairs.TrainedStatements lem₁

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  Σ2 : (g : ℕ → Sg) → (Σ[< 2 ] g) ≃ (g 0 +S g 1)
  Σ2 g = +-cong (+-identityˡ (g 0)) refl

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) where

  linear-head : LinearHead s fin
  linear-head w a fw fa =
    (λ N z → proj₁ (head-exists s fin w a fw fa N z)) ,
    (λ N z → proj₁ (proj₂ (head-exists s fin w a fw fa N z))) ,
    (λ N z → proj₂ (proj₂ (head-exists s fin w a fw fa N z))) ,
    λ T b ε sep {N} xs μ pos bnd →
      let h = head-exists s fin w a fw fa N (pool s fin T xs)
      in separated-posterior-sq s fin w a fw fa T b ε sep xs (proj₁ h) (proj₁ (proj₂ h)) (proj₂ (proj₂ h)) μ pos bnd

  module _ (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : QBS.∣_∣ Θ) where

    private
      d : ℕ
      d = suc d′

    head-defect : HeadDefect s fin d′ tω θ₀
    head-defect η trained θ xs ys equal =
      ∣∣≤-resp-≈ (sym (+-cong sum-x (-‿cong sum-y))) (∣-∣-tri close-x close-y)
      where
      open TrainedHead trained

      z : (ℕ → D) → Vec d
      z w j = tω (w 0) j +S tω (w 1) j

      H : (ℕ → D) → Sg
      H w = atSg (head (z w)) (head-fin (z w)) θ - atSg (head (z w)) (head-fin (z w)) θ₀

      E : (ℕ → D) → Sg
      E w = ((at s fin (w 0) θ +S at s fin (w 1) θ) - at s fin (w 0) θ₀) - at s fin (w 1) θ₀

      sum-E : ∀ w → (Σ[< 2 ] (λ n → ratio s fin d′ tω θ₀ θ (w n))) ≃ E w
      sum-E w = trans (Σ2 (λ n → ratio s fin d′ tω θ₀ θ (w n)))
        (solve 4 (λ a b c e → (a :+ (:- b)) :+ (c :+ (:- e)) := ((a :+ c) :- b) :- e) refl
          (at s fin (w 0) θ) (at s fin (w 0) θ₀) (at s fin (w 1) θ) (at s fin (w 1) θ₀))

      sum-x : (Σ[< 2 ] (λ n → ratio s fin d′ tω θ₀ θ (xs n))) ≃ E xs
      sum-x = sum-E xs

      sum-y : (Σ[< 2 ] (λ n → ratio s fin d′ tω θ₀ θ (ys n))) ≃ E ys
      sum-y = sum-E ys

      coordinate : ∀ (w : ℕ → D) j → (Σ[< 2 ] (λ n → ext (tω (w n)) (toℕ j))) ≃ z w j
      coordinate w j = trans (Σ2 (λ n → ext (tω (w n)) (toℕ j)))
        (+-cong (≡⇒≃ (ext-toℕ (tω (w 0)) j)) (≡⇒≃ (ext-toℕ (tω (w 1)) j)))

      pools : ∀ j → z xs j ≃ z ys j
      pools j = trans (sym (coordinate xs j)) (trans (equal (toℕ j) (toℕ<n j)) (coordinate ys j))

      same : H xs ≃ H ys
      same = +-cong (head-resp (z xs) (z ys) pools θ) (-‿cong (head-resp (z xs) (z ys) pools θ₀))

      close-x : ∣ E xs - H xs ∣ ≤ η
      close-x = head-close (xs 0) (xs 1) θ

      close-y : ∣ H xs - E ys ∣ ≤ η
      close-y = ∣∣≤-resp-≈ (sym (+-cong same refl))
        (IsOrderedHeytingField.≤-respˡ-≈ F (∣x-y∣≈∣y-x∣ (E ys) (H ys)) (head-close (ys 0) (ys 1) θ))
