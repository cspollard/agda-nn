{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The box of Stats.Pairs.TuplesExample, and the walks that join every
-- pair of data to it.  Apart from that module to keep each within 2 GB.
--
--   attains₂   every point of the box is a sum of two embeddings
--   joined     a pair (a , b) is joined to the section of the box's lower
--              corner by moving both data along segments
--              (joined-to-box, UAT.Pairs.TuplesSegments)
--   short      in at most J = K + 3 steps, with 32 / (K + 1) at most the
--              widths of the box
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TuplesExampleBox (lem₁ : LEM₁) where

open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; -S_; signedRing)
open SgLinAlg signedRing using () renaming (Vec to Vecˢ; Σ-cong to ΣS-cong)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open ExpFamAlg signedRing using (sumV)
open SignedOrderTotal lem₁ using (_<S_)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; trans; sym; refl; <⇒≤; ≤-refl; ≤-respˡ-≈; ≤-respʳ-≈)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)

import UAT.Pairs.TuplesSegments
open import UAT.Base F L using (Point)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.StableStatements F L using (steps)

open import Stats.Pairs.Affine lem₁ using (ContainsBox; res-in; ext-<)
open import Stats.Pairs.Coordinates lem₁ using (ext; res; ext-toℕ; all-fin; ≡⇒≃)
open import Stats.Pairs.Parabola lem₁ using (Interval; parabola)
open import Stats.Pairs.TupleStatements lem₁ using (tuple-sum)

private
  module Seg = UAT.Pairs.TuplesSegments F L

  -- The datum z.
  datum : (z : Sg) → z ∈[ -S Seg.two , Seg.two ] → Interval
  datum z z∈ = (λ _ → z) , λ _ → z∈

  value : Interval → Sg
  value x = proj₁ x zero

  inside : ∀ x → value x ∈[ -S Seg.two , Seg.two ]
  inside x = proj₂ x zero

embT : Vec Interval 2 → Vecˢ 2
embT v = sumV (λ i → parabola (lookup v i))

module Geometry (l u : Vecˢ 2) (l<u : ∀ i → l i <S u i)
  (box : ContainsBox (tuple-sum 2 parabola) l u) where

  open ContainsBox box

  section₂ : Point → Vec Interval 2
  section₂ y = tabulate (section (res y))

  attains₂ : ∀ y → (∀ i → i <ℕ 2 → y i ∈[ ext l i , ext u i ]) → ∀ i → i <ℕ 2 → ext (embT (section₂ y)) i ≃ y i
  attains₂ y y∈ = all-fin (λ i → ext (embT (section₂ y)) i ≃ y i) (λ j →
    trans (≡⇒≃ (ext-toℕ (embT (section₂ y)) j))
    (trans (ΣS-cong 2 (λ k → ≡⇒≃ (≡.cong (λ x → parabola x j) (lookup∘tabulate (section (res y)) k))))
           (attains (res y) (res-in y y∈) j)))

  corner∈ : ∀ i → i <ℕ 2 → ext l i ∈[ ext l i , ext u i ]
  corner∈ i i<2 = mk∈ ≤-refl (<⇒≤ (ext-< l<u i i<2))

  corner : ∀ i → i <ℕ 2 → ext (embT (section₂ (ext l))) i ∈[ ext l i , ext u i ]
  corner i i<2 = mk∈ (≤-respʳ-≈ (sym (attains₂ (ext l) corner∈ i i<2)) ≤-refl)
                     (≤-respˡ-≈ (sym (attains₂ (ext l) corner∈ i i<2)) (<⇒≤ (ext-< l<u i i<2)))

  private
    walk : Σ[ J ∈ ℕ ] Σ[ joined ∈ JoinedToBox 2 (λ v → ext (embT v)) (ext l) (ext u) ]
      (∀ v → steps (proj₂ (proj₂ (joined v))) ≤ℕ J)
    walk = Seg.joined-to-box value inside datum (λ _ _ → refl) (λ v → ext (embT v)) (λ _ _ → refl , refl)
      isArchimedean (ext l) (ext u) (ext-< l<u)
      (section (res (ext l)) zero) (section (res (ext l)) (suc zero)) corner

  J : ℕ
  J = proj₁ walk

  joined : JoinedToBox 2 (λ v → ext (embT v)) (ext l) (ext u)
  joined = proj₁ (proj₂ walk)

  short : ∀ v → steps (proj₂ (proj₂ (joined v))) ≤ℕ J
  short = proj₂ (proj₂ walk)
