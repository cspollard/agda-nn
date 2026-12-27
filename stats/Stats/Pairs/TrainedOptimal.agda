{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- PAIRS is nearly optimal (UAT.md, "Approximation quality under PAIRS
-- training", step B7), in the setting of Stats.Pairs.TrainedStatements.
-- T* is any embedder with any number k of outputs under which s is
-- Separated within ε by some a, w and b.
--
--   separated-pairs   SeparatedPairs: T* has defect 8ε on pairs
--   near-optimal      NearOptimal: if tω has defect δ + η on pairs
--                     whenever T* has δ, then, under the box and chain
--                     hypotheses of trained-pairs, Posteriors and
--                     NearlySufficientAt with chainEps J (8ε + η)
--
-- T* and ε are arbitrary, so no infimum over embedders is needed: the
-- bound holds with the best ε that any embedder attains.
--
-- Route.  Each ratio θ = s · θ − s · θ₀ is within 2ε of
-- (a θ − a θ₀) + ⟨w θ − w θ₀, T* ·⟩, as b cancels; affine-defect at
-- N = 2 gives 2 (2ε + 2ε).  The rest is TrainedPairs.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TrainedOptimal (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; signedRing)
open SgLinAlg signedRing using (Vec; _·_) renaming (Σ-cong to ΣS-cong)
open ExpFamAlg signedRing using (scaleA)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open ExpWeight lem₁ using (atSg)
open SignedOrderTotal lem₁ using (_≤S_; ≤S⇒≯S)
open EmbeddingSizeStatements lem₁ using (at; Separated; weightsAt)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; _-_; trans; sym; refl; +-cong; -‿cong; *-cong; ≤-respˡ-≈; ≤-respʳ-≈; isCommutativeRing;
         zeroˡ; distribʳ; *-identityˡ)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; ∣∣-cong; ∣-∣≤)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ--)

open import UAT.Base F L using (Point)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.StableStatements F L using (Defect)
open import UAT.Pairs.StableDefect F L using (affine-defect)

open import Stats.Pairs.Coordinates lem₁ using (ext; Σ-ext; ≡⇒≃; ext-toℕ)
open import Stats.Pairs.TrainedStatements lem₁
open import Stats.Pairs.TrainedPairs lem₁ using (approximate-pairs; nearly-sufficient-at)

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  -- x ≤ y + e gives x − y ≤ e.
  to-diff : ∀ {x y e} → x ≤S (y +S e) → (x - y) ≤ e
  to-diff {x} {y} {e} le =
    ≤-respˡ-≈ (solve 2 (λ x y → :- y :+ x := x :- y) refl x y)
      (≤-respʳ-≈ (solve 2 (λ y e → :- y :+ (y :+ e) := e) refl y e)
        (+-mono-≤ˡ (-S y) (≤S⇒≯S le)))

  abs-diff : ∀ {x t e} → x ≤S (t +S e) → t ≤S (x +S e) → ∣ x - t ∣ ≤ e
  abs-diff {x} {t} p q =
    ∣∣≤-intro (to-diff p) (≤-respˡ-≈ (solve 2 (λ x t → t :- x := :- (x :- t)) refl x t) (to-diff q))

  fromℕ-scale : ∀ N e → (fromℕ N *S e) ≃ scaleA N e
  fromℕ-scale zero    e = zeroˡ e
  fromℕ-scale (suc N) e = trans (distribʳ e _ (fromℕ N)) (+-cong (*-identityˡ e) (fromℕ-scale N e))

  -- No numerals are given to the solver: its constants are not fromℕ on the nose.
  eight : ∀ e → (fromℕ 2 *S ((e +S e) +S (e +S e))) ≃ (fromℕ 8 *S e)
  eight e = trans (fromℕ-scale 2 ((e +S e) +S (e +S e)))
    (trans (solve 1 (λ e → let y = (e :+ e) :+ (e :+ e) in
                       y :+ (y :+ con (+ 0))
                       := e :+ (e :+ (e :+ (e :+ (e :+ (e :+ (e :+ (e :+ con (+ 0)))))))))
                    refl e)
           (sym (fromℕ-scale 8 e)))

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         (θ₀ : QBS.∣_∣ Θ) where

  ----------------------------------------------------------------------
  -- Statements

  -- PairsDefect of TrainedStatements, for an embedder with any number of
  -- outputs.  At k = 1 + d′ it is that definition.
  PairsDefectOf : ∀ {k} → (D → Vec k) → Sg → Set (δ ⊔ˡ lsuc 0ℓ)
  PairsDefectOf {k} T η =
    ∀ θ → Defect k (λ x → ext (T x)) (λ x → at s fin x θ +S (-S at s fin x θ₀)) 2 η

  SeparatedPairs : Set (δ ⊔ˡ lsuc 0ℓ)
  SeparatedPairs = ∀ {k} (T* : D → Vec k) (a : SgT Θ) (w : Fin k → SgT Θ) (fa : FinT a) (fw : FinTs w)
    (b : D → Sg) (ε : Sg) → Separated s fin w a fw fa T* b ε → PairsDefectOf T* (fromℕ 8 *S ε)

  NearOptimal : Set (δ ⊔ˡ lsuc 0ℓ)
  NearOptimal = ∀ {k} (T* : D → Vec k) (a : SgT Θ) (w : Fin k → SgT Θ) (fa : FinT a) (fw : FinTs w)
    (b : D → Sg) (ε : Sg) → Separated s fin w a fw fa T* b ε →
    (d′ : ℕ) (tω : D → Vec (suc d′)) (η : Sg) →
    (∀ δ₂ → PairsDefectOf T* δ₂ → PairsDefect s fin d′ tω θ₀ (δ₂ +S η)) →
    (l u : Point) (box : Box s fin d′ tω θ₀ l u) →
    (joined : JoinedToBox (suc d′) (tωᴾ s fin d′ tω θ₀) l u) →
    ∀ J → Short s fin d′ tω θ₀ l u box joined J →
    Posteriors s fin tω (chainEps s fin d′ tω θ₀ l u box J ((fromℕ 8 *S ε) +S η)) ×
    NearlySufficientAt s fin tω (chainEps s fin d′ tω θ₀ l u box J ((fromℕ 8 *S ε) +S η))

  ----------------------------------------------------------------------
  -- Proofs

  separated-pairs : SeparatedPairs
  separated-pairs {k} T* a w fa fw b ε sep θ xs ys same =
    ≤-respʳ-≈ (eight ε) (affine-defect k T̂ f (ε +S ε) (c , w̄ , near) 2 xs ys same)
    where
    T̂ : D → Point
    T̂ x = ext (T* x)

    f : D → Sg
    f x = at s fin x θ +S (-S at s fin x θ₀)

    W : QBS.∣_∣ Θ → Vec k
    W = weightsAt s fin w a fw fa

    A : QBS.∣_∣ Θ → Sg
    A = atSg a fa

    c : Sg
    c = A θ - A θ₀

    w̄ : Point
    w̄ i = ext (W θ) i - ext (W θ₀) i

    -- s x θ − (a θ + b x + ⟨w θ, T* x⟩)
    r : QBS.∣_∣ Θ → D → Sg
    r θ′ x = at s fin x θ′ - ((A θ′ +S b x) +S (W θ′ · T* x))

    small : ∀ θ′ x → ∣ r θ′ x ∣ ≤ ε
    small θ′ x = abs-diff (proj₁ (sep x θ′)) (proj₂ (sep x θ′))

    paired : ∀ x → (Σ[< k ] (λ i → w̄ i *S T̂ x i)) ≃ ((W θ · T* x) - (W θ₀ · T* x))
    paired x =
      trans (Σ-cong k (λ i → solve 3 (λ p q t → (p :- q) :* t := p :* t :- q :* t) refl
                                (ext (W θ) i) (ext (W θ₀) i) (T̂ x i)))
      (trans (Σ-- (λ i → ext (W θ) i *S T̂ x i) (λ i → ext (W θ₀) i *S T̂ x i) k)
        (+-cong (dot θ) (-‿cong (dot θ₀))))
      where
      dot : ∀ θ′ → (Σ[< k ] (λ i → ext (W θ′) i *S T̂ x i)) ≃ (W θ′ · T* x)
      dot θ′ = trans (Σ-ext (ext (W θ′)) (T* x))
        (ΣS-cong k (λ j → *-cong (≡⇒≃ (ext-toℕ (W θ′) j)) (refl {T* x j})))

    near : ∀ x → ∣ f x - (c +S (Σ[< k ] (λ i → w̄ i *S T̂ x i))) ∣ ≤ (ε +S ε)
    near x = IsOrderedHeytingField.≤-respˡ-≈ F (∣∣-cong (sym split))
               (∣-∣≤ (small θ x) (small θ₀ x))
      where
      split : (f x - (c +S (Σ[< k ] (λ i → w̄ i *S T̂ x i)))) ≃ (r θ x - r θ₀ x)
      split = trans (+-cong (refl {f x}) (-‿cong (+-cong (refl {c}) (paired x))))
        (solve 7 (λ p p₀ a a₀ b m m₀ →
             (p :+ (:- p₀)) :- ((a :- a₀) :+ (m :- m₀)) := (p :- ((a :+ b) :+ m)) :- (p₀ :- ((a₀ :+ b) :+ m₀)))
           refl (at s fin x θ) (at s fin x θ₀) (A θ) (A θ₀) (b x) (W θ · T* x) (W θ₀ · T* x))

  near-optimal : NearOptimal
  near-optimal T* a w fa fw b ε sep d′ tω η whenever l u box joined J short =
    approximate-pairs s fin d′ tω θ₀ l u box _ defect joined J short ,
    nearly-sufficient-at s fin d′ tω θ₀ l u box _ defect joined J short
    where
    defect : PairsDefect s fin d′ tω θ₀ ((fromℕ 8 *S ε) +S η)
    defect = whenever (fromℕ 8 *S ε) (separated-pairs T* a w fa fw b ε sep)
