{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An instance of the approximate theorem for training sets of size
-- M ≥ 2m (Stats.Pairs.TuplesTrained): the data are the inputs in [ −2 , 2 ],
-- the embedder is x ↦ (x , x²) and m = 2.  The embeddings contain no box
-- (parabola-no-box, Stats.Pairs.Parabola), so the theorems on pairs do
-- not apply; sums of two embeddings contain one (parabola-box).
--
--   parabola-stable    there is a number J of steps, from the box alone,
--                      such that for every Θ and log-likelihood whose
--                      ratios are bounded on the data: defect η at a size
--                      M ≥ 4 gives Conclusions (C_J η / 2), C_J = 3 + 7 J
--   parabola-trained   the same from a head within η at size M, with 2η
--
-- J is the same for all data and all Θ, but it is not a number one can
-- read off: it comes from the widths of the box of parabola-box (given by
-- the inverse function theorem) and the Archimedean property.  The bound
-- on the ratios (which may depend on θ) gives the bound on the box that
-- the theorem asks for.  The defect η must be uniform in θ.  By hand, not
-- proved here: ratios affine in (x , x²) have defect 0, and ratios
-- bounded by C uniformly in θ have defect 2 M C.
--
-- Route.  A tuple (a , b) is joined to the section of the box's lower
-- corner by moving both data along segments (UAT.Pairs.TuplesSegments),
-- in K + 3 steps with 32 / (K + 1) at most the widths of the box.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TuplesExample (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)


------------------------------------------------------------------------
-- The instance

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeAux using (module EmbeddingSizeAux)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _*S_; _+S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using () renaming (Vec to Vecˢ; Σ-cong to ΣS-cong)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open ExpFamAlg signedRing using (sumV)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT)
open EmbeddingSizeStatements lem₁ using (at)
open EmbeddingSizeAux lem₁ using (atSg-sumT)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; _-_; trans; sym; refl; +-cong; *-cong; -‿cong; <⇒≤; ≤-refl; ≤-trans; ≤-respˡ-≈; ≤-respʳ-≈; isCommutativeRing)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣+∣≤; ≤⇒0≤-)
open import Data.Real.Abstract.Field.Properties F using (x<y⇔0<y-x)
open import Function.Bundles using (module Equivalence)

import UAT.Pairs.TuplesSegments
open import UAT.Base F L using (Point)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.StableStatements F L using (steps; Filled)
open import UAT.Pairs.TuplesStable F L using (tupleEps)

open import Stats.Pairs.Affine lem₁ using (InBox; ContainsBox; res-in; ext-<)
open import Stats.Pairs.Coordinates lem₁ using (ext; res; ext-toℕ; all-fin; ≡⇒≃)
open import Stats.Pairs.Parabola lem₁ using (Interval; parabola; parabola-box)
open import Stats.Pairs.TupleStatements lem₁ using (tuple-sum)
open import Stats.Pairs.TrainedStatements lem₁ using (ratio; tωᴾ; Box; Short)
open import Stats.Pairs.TuplesTrainedStatements lem₁
open import Stats.Pairs.TuplesTrained lem₁ using (approximate-tuples; head-defects)

private
  module Seg = UAT.Pairs.TuplesSegments F L

  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  -- The datum z.
  datum : (z : Sg) → z ∈[ -S Seg.two , Seg.two ] → Interval
  datum z z∈ = (λ _ → z) , λ _ → z∈

  value : Interval → Sg
  value x = proj₁ x zero

  inside : ∀ x → value x ∈[ -S Seg.two , Seg.two ]
  inside x = proj₂ x zero

  embT : Vec Interval 2 → Vecˢ 2
  embT v = sumV (λ i → parabola (lookup v i))

  module Instance (l u : Vecˢ 2) (l<u : ∀ i → l i <S u i)
    (box : ContainsBox (tuple-sum 2 parabola) l u) where

    open ContainsBox box

    private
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

      width : ℕ → Sg
      width i = ext u i - ext l i

      module C = Seg.Chains value inside datum (λ _ _ → refl) (λ v → ext (embT v)) width
        (λ i i<2 → Equivalence.to x<y⇔0<y-x (ext-< l<u i i<2)) isArchimedean (λ _ _ → refl , refl)

    J : ℕ
    J = suc (suc (suc C.K))

    joined : JoinedToBox 2 (λ v → ext (embT v)) (ext l) (ext u)
    joined (a ∷ b ∷ []) =
      section₂ (ext l) , corner ,
      proj₁ (C.Walk.chain a b (section (res (ext l)) zero) (section (res (ext l)) (suc zero)))

    short : ∀ v → steps (proj₂ (proj₂ (joined v))) ≤ℕ J
    short (a ∷ b ∷ []) =
      ℕP.≤-reflexive (proj₂ (C.Walk.chain a b (section (res (ext l)) zero) (section (res (ext l)) (suc zero))))

    module _ {Θ : QBS S} (s : Interval → SgT Θ) (fin : ∀ x → FinT (s x)) (θ₀ : QBS.∣_∣ Θ)
      (bound : QBS.∣_∣ Θ → Sg) (bounded : ∀ x θ → ∣ ratio s fin 1 parabola θ₀ θ x ∣ ≤ bound θ) where

      private
        sᵀ : Vec Interval 2 → SgT Θ
        sᵀ = tuple-s s fin 1 parabola θ₀ 1

        finᵀ : ∀ v → FinT (sᵀ v)
        finᵀ = tuple-fin s fin 1 parabola θ₀ 1

        at-pair : ∀ a b θ → at sᵀ finᵀ (a ∷ b ∷ []) θ ≃ (at s fin a θ +S (at s fin b θ +S 0S))
        at-pair a b θ = atSg-sumT 2 (λ i → s (lookup (a ∷ b ∷ []) i)) (λ i → fin (lookup (a ∷ b ∷ []) i)) θ

        bounded₂ : ∀ θ v → ∣ ratio sᵀ finᵀ 1 embT θ₀ θ v ∣ ≤ (bound θ +S bound θ)
        bounded₂ θ (a ∷ b ∷ []) = ∣∣≤-resp-≈ (sym split) (∣+∣≤ (bounded a θ) (bounded b θ))
          where
          split : ratio sᵀ finᵀ 1 embT θ₀ θ (a ∷ b ∷ []) ≃
                  (ratio s fin 1 parabola θ₀ θ a +S ratio s fin 1 parabola θ₀ θ b)
          split = trans (+-cong (at-pair a b θ) (-‿cong (at-pair a b θ₀)))
            (solve 4 (λ p q p₀ q₀ → (p :+ (q :+ con (+ 0))) :- (p₀ :+ (q₀ :+ con (+ 0))) := (p :- p₀) :+ (q :- q₀))
               refl (at s fin a θ) (at s fin b θ) (at s fin a θ₀) (at s fin b θ₀))

      tuple-box : Box sᵀ finᵀ 1 embT θ₀ (ext l) (ext u)
      tuple-box = record
        { l<u     = ext-< l<u
        ; fill    = record { section = section₂ ; attains = attains₂ }
        ; bounded = λ θ → (bound θ +S bound θ) , (λ v _ → bounded₂ θ v)
        }

      conclude : ∀ M η → 4 ≤ℕ M → PairsDefectAt s fin 1 parabola θ₀ 1 M η →
        Conclusions s fin 1 parabola θ₀ 1 (tupleEps 1 1 J η)
      conclude M η large defect =
        approximate-tuples s fin 1 parabola θ₀ 1 (ext l) (ext u) tuple-box M η large defect joined J short

------------------------------------------------------------------------
-- Statements

ParabolaStable : Set (lsuc (lsuc 0ℓ))
ParabolaStable = Σ[ J ∈ ℕ ] (∀ {Θ : QBS S} (s : Interval → SgT Θ) (fin : ∀ x → FinT (s x)) (θ₀ : QBS.∣_∣ Θ)
  (bound : QBS.∣_∣ Θ → Sg) → (∀ x θ → ∣ ratio s fin 1 parabola θ₀ θ x ∣ ≤ bound θ) →
  ∀ M η → 4 ≤ℕ M → PairsDefectAt s fin 1 parabola θ₀ 1 M η → Conclusions s fin 1 parabola θ₀ 1 (tupleEps 1 1 J η))

ParabolaTrained : Set (lsuc (lsuc 0ℓ))
ParabolaTrained = Σ[ J ∈ ℕ ] (∀ {Θ : QBS S} (s : Interval → SgT Θ) (fin : ∀ x → FinT (s x)) (θ₀ : QBS.∣_∣ Θ)
  (bound : QBS.∣_∣ Θ → Sg) → (∀ x θ → ∣ ratio s fin 1 parabola θ₀ θ x ∣ ≤ bound θ) →
  ∀ M η → 4 ≤ℕ M → TrainedAt s fin 1 parabola θ₀ 1 M η →
  Conclusions s fin 1 parabola θ₀ 1 (tupleEps 1 1 J (η +S η)))

------------------------------------------------------------------------
-- Proofs

parabola-stable : ParabolaStable
parabola-stable =
  let l , u , l<u , box = parabola-box
  in Instance.J l u l<u box , λ s fin θ₀ bound bounded → Instance.conclude l u l<u box s fin θ₀ bound bounded

parabola-trained : ParabolaTrained
parabola-trained =
  let J , stable = parabola-stable
  in J , λ s fin θ₀ bound bounded M η large trained →
       stable s fin θ₀ bound bounded M (η +S η) large (head-defects s fin 1 parabola θ₀ 1 M η trained)
