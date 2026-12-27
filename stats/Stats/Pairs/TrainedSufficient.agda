{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sufficiency at one size from the defect (used by Stats.Pairs.TrainedPairs).
--
--   sufficient   if every log-likelihood ratio has defect N e at size N,
--                two data sets of size N with equal pools have posteriors
--                within KL (N e)²
--
-- Route.  The defect says that the two log-likelihoods are within N e up
-- to a constant in θ; qbs's quadratic-KL-sq and KLWithin-shift turn this
-- into the KL bound.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TrainedSufficient (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeAux using (module EmbeddingSizeAux)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_) renaming (Σ to ΣS; Σ-cong to ΣS-cong)
open ExpFamAlg signedRing using (scaleA)
open SignedTest lem₁ using (SgT; FinT; constT; _+T_; FinT-+T; FinT-constT)
open ExpFamilyPostAux lem₁ using (atSg-+; atSg-const)
open ExpWeight lem₁ using (atSg)
open SignedLog lem₁ using (PosQ)
open SFinite (lemOf lem₁) using (module C; XW)
open EmbeddingSizeStatements lem₁
open EmbeddingSizeAux lem₁ using (FinT-sumT; atSg-sumT; KLWithin-shift)
open EmbeddingSizeReals lem₁ using (quadratic-KL-sq)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; _-_; trans; sym; refl; +-cong; -‿cong; *-cong; *-identityˡ; zeroˡ; distribʳ; ≤-respʳ-≈; isCommutativeRing)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣-cong)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ--)

open import UAT.Base F L using (Point)
open import UAT.Pairs.StableStatements F L using (Defect)

open import Stats.Pairs.Coordinates lem₁ using (ext; ext-toℕ; all-fin; ≡⇒≃; Σ-fin)
open import Stats.Pairs.TrainedStatements lem₁
open import Stats.Pairs.TrainedCoefficients lem₁ using (both)

open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  fromℕ-scale : ∀ N e → (fromℕ N *S e) ≃ scaleA N e
  fromℕ-scale zero    e = zeroˡ e
  fromℕ-scale (suc N) e = trans (distribʳ e _ (fromℕ N)) (+-cong (*-identityˡ e) (fromℕ-scale N e))

  -- A data set as a sequence, with x₀ past its end.
  pad : ∀ {e} {D : Set e} {N} → (Fin N → D) → D → ℕ → D
  pad {N = zero}  xs x₀ _       = x₀
  pad {N = suc N} xs x₀ zero    = xs zero
  pad {N = suc N} xs x₀ (suc n) = pad (λ j → xs (suc j)) x₀ n

  pad-toℕ : ∀ {e} {D : Set e} {N} (xs : Fin N → D) x₀ j → pad xs x₀ (toℕ j) ≡ xs j
  pad-toℕ xs x₀ zero    = ≡.refl
  pad-toℕ xs x₀ (suc j) = pad-toℕ (λ i → xs (suc i)) x₀ j

  sum-pad : ∀ {e} {D : Set e} {N} (xs : Fin N → D) x₀ (h : D → Sg) →
            (Σ[< N ] (λ n → h (pad xs x₀ n))) ≃ ΣS N (λ j → h (xs j))
  sum-pad {N = N} xs x₀ h = trans (Σ-fin N (λ n → h (pad xs x₀ n)))
    (ΣS-cong N (λ j → ≡⇒≃ (≡.cong h (pad-toℕ xs x₀ j))))

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : QBS.∣_∣ Θ) where

  private
    d : ℕ
    d = suc d′

    finL : ∀ {N} (xs : Fin N → D) → FinT (loglik s fin xs)
    finL {N} xs = FinT-sumT N (λ i → s (xs i)) (λ i → fin (xs i))

    L-at : ∀ {N} → (Fin N → D) → QBS.∣_∣ Θ → Sg
    L-at xs θ = atSg (loglik s fin xs) (finL xs) θ

    loglik-at : ∀ {N} (xs : Fin N → D) x₀ θ → (Σ[< N ] (λ n → at s fin (pad xs x₀ n) θ)) ≃ L-at xs θ
    loglik-at {N} xs x₀ θ = trans (sum-pad xs x₀ (λ x → at s fin x θ))
      (sym (atSg-sumT N (λ i → s (xs i)) (λ i → fin (xs i)) θ))

    ratio-sum : ∀ {N} (xs : Fin N → D) x₀ θ →
      (Σ[< N ] (λ n → ratio s fin d′ tω θ₀ θ (pad xs x₀ n))) ≃ (L-at xs θ - L-at xs θ₀)
    ratio-sum {N} xs x₀ θ =
      trans (Σ-- (λ n → at s fin (pad xs x₀ n) θ) (λ n → at s fin (pad xs x₀ n) θ₀) N)
            (+-cong (loglik-at xs x₀ θ) (-‿cong (loglik-at xs x₀ θ₀)))

  -- Sufficiency at size N from the defect at size N.  x₀ is any datum.
  sufficient : ∀ e {N} → (∀ θ → Defect d (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) N (fromℕ N *S e)) →
    D → ∀ (xs ys : Fin N → D) → pool s fin tω xs ≈V pool s fin tω ys → ∀ (μ : C.Pre (XW Θ)) →
    PosQ (mass μ (loglik s fin xs)) → BndQ (mass μ (loglik s fin xs)) →
    KLWithin μ (loglik s fin xs) (loglik s fin ys) (scaleA N e *S scaleA N e)
  sufficient e {N} defect x₀ xs ys equal μ pos bnd =
    KLWithin-shift μ (loglik s fin xs) (loglik s fin ys) g′ (finL ys) fg′ B (scaleA N e *S scaleA N e) g′-at
      (quadratic-KL-sq μ (loglik s fin xs) g′ (finL xs) fg′ (scaleA N e) near pos bnd)
    where
    B : Sg
    B = L-at xs θ₀ +S (-S L-at ys θ₀)

    g′ : SgT Θ
    g′ = loglik s fin ys +T constT B

    fg′ : FinT g′
    fg′ = FinT-+T {f = loglik s fin ys} {constT B} (finL ys) (FinT-constT B)

    g′-at : ∀ θ → atSg g′ fg′ θ ≃ (L-at ys θ +S B)
    g′-at θ = trans (atSg-+ (finL ys) (FinT-constT B) θ) (+-cong (refl {L-at ys θ}) (atSg-const {Θ} B θ))

    pooled : ∀ (zs : Fin N → D) (c : Fin d) →
      (Σ[< N ] (λ n → tωᴾ s fin d′ tω θ₀ (pad zs x₀ n) (toℕ c))) ≃ pool s fin tω zs c
    pooled zs c = trans (sum-pad zs x₀ (λ x → ext (tω x) (toℕ c)))
      (ΣS-cong N (λ j → ≡⇒≃ (ext-toℕ (tω (zs j)) c)))

    same : ∀ i → i <ℕ d →
      (Σ[< N ] (λ n → tωᴾ s fin d′ tω θ₀ (pad xs x₀ n) i)) ≃ (Σ[< N ] (λ n → tωᴾ s fin d′ tω θ₀ (pad ys x₀ n) i))
    same = all-fin _ (λ c → trans (pooled xs c) (trans (equal c) (sym (pooled ys c))))

    near : Within (loglik s fin xs) g′ (finL xs) fg′ (scaleA N e)
    near θ = both residue bound
      where
      r : Sg
      r = (L-at xs θ - L-at xs θ₀) - (L-at ys θ - L-at ys θ₀)

      bound : ∣ r ∣ ≤ scaleA N e
      bound = ≤-respʳ-≈ (fromℕ-scale N e)
        (IsOrderedHeytingField.≤-respˡ-≈ F
          (∣∣-cong
            (+-cong (ratio-sum xs x₀ θ) (-‿cong (ratio-sum ys x₀ θ))))
          (defect θ (pad xs x₀) (pad ys x₀) same))

      residue : r ≃ (L-at xs θ - atSg g′ fg′ θ)
      residue = trans
        (solve 4 (λ a a₀ b b₀ → (a :- a₀) :- (b :- b₀) := a :- (b :+ (a₀ :+ (:- b₀)))) refl
           (L-at xs θ) (L-at xs θ₀) (L-at ys θ) (L-at ys θ₀))
        (+-cong (refl {L-at xs θ}) (-‿cong (sym (g′-at θ))))
