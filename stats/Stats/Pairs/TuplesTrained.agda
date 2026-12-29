{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Approximate PAIRS for posteriors from training sets of size M ≥ 2m
-- (Stats.Pairs.TuplesTrainedStatements, B6).
--
--   head-defects        HeadDefects: a head within η at size M gives
--                       defect 2η at size M
--   tuple-pairs-defect  the tuple problem has defect η on pairs
--   approximate-tuples  ApproximateTuples
--   trained-tuples      TrainedTuples
--
-- Route.  UAT.Pairs.TuplesStable turns the defect at size M into the
-- defect on pairs of tuples.  UAT.Pairs.StableChain bounds the residual
-- of each tuple ratio, and TrainedCoefficients makes the coefficients
-- tests (the intercept is then divided by m).  At the constant tuple the
-- residual is m times that of one datum.  TrainedHead gives the head and
-- TrainedSufficient the KL bound for two data sets.
--
-- Stats.Pairs.AnySize and AnySizeTests also use head-defects,
-- ratio-tuples and conclusions.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TuplesTrained (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Nat.Base using (ℕ; zero; suc; _+_) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; toList) renaming (replicate to constant)
open import Data.Vec.Properties using (lookup-replicate)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeAux using (module EmbeddingSizeAux)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; signedRing)
open SgLinAlg signedRing using (_·_; Σ-cong) renaming (Vec to Vecˢ; Σ to ΣS)
open ExpFamAlg signedRing using (sumV)
open SignedTest lem₁ using (SgT; FinT; FinTs; scaleT; FinT-scaleT)
open ExpFamilyPostAux lem₁ using (atSg-scale)
open ExpWeight lem₁ using (atSg)
open EmbeddingSizeStatements lem₁ using (at; Separated)
open EmbeddingSizeAux lem₁ using (atSg-sumT)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; _-_; trans; sym; refl; +-cong; -‿cong; *-cong; *-comm; -‿inverseʳ; ≤-respˡ-≈; isCommutativeRing)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣-∣-tri; ∣x-y∣≈∣y-x∣)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ--) renaming (Σ-cong to Σ<-cong)

open import UAT.Base F L using (Point)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.StableStatements F L using (Defect; Filled; InBox; residual)
open import UAT.Pairs.StableChain F L using (uniform-stable)
open import UAT.Pairs.StableDefect F L using (affine-defect)
open import UAT.Pairs.Tuples F L using (tuple-sum)
open import UAT.Pairs.TuplesStable F L
  using (tupleEps; sum; tuple-value; pool-sum; tuple-defect; tuple-transfer)

open import Stats.Pairs.Coordinates lem₁ using (ext; ext-toℕ; all-fin; ≡⇒≃; Σ-fin; Σ-ext)
open import Stats.Pairs.TrainedStatements lem₁
open import Stats.Pairs.TrainedHead lem₁ using (linear-head)
open import Stats.Pairs.TrainedCoefficients lem₁ using (both; separates)
open import Stats.Pairs.TrainedSufficient lem₁ using (sufficient)
open import Stats.Pairs.TuplesTrainedStatements lem₁

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  -- The defect depends only on the values of tω below d and of f.
  Defect-resp : ∀ {e} {D : Set e} d (t t′ : D → Point) (f f′ : D → Sg) N δ →
    (∀ x i → i <ℕ d → t x i ≃ t′ x i) → (∀ x → f x ≃ f′ x) →
    Defect d t f N δ → Defect d t′ f′ N δ
  Defect-resp d t t′ f f′ N δ same-t same-f defect xs ys equal =
    ∣∣≤-resp-≈ (+-cong (Σ<-cong N (λ n → same-f (xs n))) (-‿cong (Σ<-cong N (λ n → same-f (ys n)))))
      (defect xs ys (λ i i<d → trans (Σ<-cong N (λ n → same-t (xs n) i i<d))
        (trans (equal i i<d) (sym (Σ<-cong N (λ n → same-t (ys n) i i<d))))))

  -- A sum over a tuple, by the list or by the positions.
  sum-lookup : ∀ {e} {D : Set e} (g : D → Sg) {n} (v : Vec D n) →
    ΣS n (λ i → g (lookup v i)) ≃ tuple-value g v
  sum-lookup g []      = refl
  sum-lookup g (x ∷ v) = +-cong (refl {g x}) (sum-lookup g v)

------------------------------------------------------------------------
-- The conclusions from a bound ε on the residuals after affine
-- functions c θ + ⟨ w′ θ , tω x ⟩ whose coefficients are the values of
-- finite tests.  Everything is a variable here: at the instance ε holds
-- the inverse of m, a large term, and Agda is slow to compare it.

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
  (d′ : ℕ) (tω : D → Vecˢ (suc d′)) (θ₀ : QBS.∣_∣ Θ) (m′ : ℕ)
  (c : QBS.∣_∣ Θ → Sg) (w′ : QBS.∣_∣ Θ → Point) (ε : Sg)
  (close : ∀ θ x → ∣ residual (suc d′) (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) (c θ) (w′ θ) x ∣ ≤ ε)
  (datum : D)
  (a : SgT Θ) (w : Fin (suc d′) → SgT Θ) (fa : FinT a) (fw : FinTs w)
  (a-at : ∀ θ → atSg a fa θ ≃ c θ) (w-at : ∀ θ j → atSg (w j) (fw j) θ ≃ w′ θ (toℕ j)) where

  private
   separated : Separated s fin w a fw fa tω (λ x → at s fin x θ₀) ε
   separated x θ = both eq (close θ x)
     where
     W : Vecˢ (suc d′)
     W j = atSg (w j) (fw j) θ

     paired : (Σ[< suc d′ ] (λ i → w′ θ i *S tωᴾ s fin d′ tω θ₀ x i)) ≃ (W · tω x)
     paired = trans (Σ-ext (w′ θ) (tω x)) (Σ-cong (suc d′) (λ j → *-cong (sym (w-at θ j)) (refl {tω x j})))

     eq : residual (suc d′) (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) (c θ) (w′ θ) x ≃
          (at s fin x θ - ((atSg a fa θ +S at s fin x θ₀) +S (W · tω x)))
     eq = trans (+-cong (refl {ratio s fin d′ tω θ₀ θ x}) (-‿cong (+-cong (sym (a-at θ)) paired)))
       (solve 4 (λ p p₀ a m → (p :+ (:- p₀)) :- (a :+ m) := p :- ((a :+ p₀) :+ m)) refl
          (at s fin x θ) (at s fin x θ₀) (atSg a fa θ) (W · tω x))

  conclusions : Conclusions s fin d′ tω θ₀ m′ ε
  conclusions = (a , w , fa , fw , separated) , posteriors , sufficient-at
    where
    posteriors : Posteriors s fin tω ε
    posteriors =
      let G , finG , _ , kl = linear-head s fin w a fw fa
      in G , finG , λ xs μ pos bnd → kl tω (λ x → at s fin x θ₀) ε separated xs μ pos bnd

    sufficient-at : NearlySufficientAt s fin tω ε
    sufficient-at {N} = sufficient s fin d′ tω θ₀ (ε +S ε) {N} (λ θ →
      affine-defect (suc d′) (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) ε (c θ , w′ θ , close θ) N) datum

------------------------------------------------------------------------
-- The tuple problem as a variable.  Comparing the statements of
-- TrainedCoefficients and StableChain at the instance, where the
-- log-likelihoods are sums, does not finish in minutes; at variables it
-- takes seconds.
--
-- D′ is the type of data of the tuple problem, rep x the constant tuple
-- at x, and the last two hypotheses say that its ratio and embedding are
-- m times those of x.

private
  module Generic {δ δ′} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
    (d′ : ℕ) (tω : D → Vecˢ (suc d′)) (θ₀ : QBS.∣_∣ Θ) (m′ : ℕ)
    {D′ : Set δ′} (sᵀ : D′ → SgT Θ) (finᵀ : ∀ v → FinT (sᵀ v)) (tωᵀ : D′ → Vecˢ (suc d′))
    (rep : D → D′) (datum-of : D′ → D)
    (ratio-rep : ∀ θ x → ratio sᵀ finᵀ d′ tωᵀ θ₀ θ (rep x) ≃
       tuple-value (ratio s fin d′ tω θ₀ θ) (constant (suc m′) x))
    (embed-rep : ∀ x i → i <ℕ suc d′ → tωᴾ sᵀ finᵀ d′ tωᵀ θ₀ (rep x) i ≃
       tuple-sum (suc d′) (tωᴾ s fin d′ tω θ₀) (suc m′) (constant (suc m′) x) i)
    (l u : Point) (box : Box sᵀ finᵀ d′ tωᵀ θ₀ l u) where

    open Box box

    private
      d m : ℕ
      d = suc d′
      m = suc m′

      datum : D
      datum = datum-of (Filled.section fill l)

    closeᵀ : ∀ η → PairsDefect sᵀ finᵀ d′ tωᵀ θ₀ η → ∀ joined J → Short sᵀ finᵀ d′ tωᵀ θ₀ l u box joined J →
      ∀ θ v → ∣ residual d (tωᴾ sᵀ finᵀ d′ tωᵀ θ₀) (ratio sᵀ finᵀ d′ tωᵀ θ₀ θ)
                  (interceptAt sᵀ finᵀ d′ tωᵀ θ₀ l u box θ) (slopeAt sᵀ finᵀ d′ tωᵀ θ₀ l u box θ) v ∣
              ≤ chainEps sᵀ finᵀ d′ tωᵀ θ₀ l u box J η
    closeᵀ η pairs joined J short θ v =
      uniform-stable d′ (tωᴾ sᵀ finᵀ d′ tωᵀ θ₀) (ratio sᵀ finᵀ d′ tωᵀ θ₀ θ) l u l<u (refill sᵀ finᵀ d′ tωᵀ θ₀ l u box θ)
        isArchimedean η (pairs θ) (proj₁ (bounded θ)) (proj₂ (bounded θ)) joined J short v

    approximate : ∀ η → PairsDefect sᵀ finᵀ d′ tωᵀ θ₀ η →
      (joined : JoinedToBox d (tωᴾ sᵀ finᵀ d′ tωᵀ θ₀) l u) → ∀ J → Short sᵀ finᵀ d′ tωᵀ θ₀ l u box joined J →
      Conclusions s fin d′ tω θ₀ m′ (tupleEps d′ m′ J η)
    approximate η pairs joined J short =
      from (separates sᵀ finᵀ d′ tωᵀ θ₀ l u box (chainEps sᵀ finᵀ d′ tωᵀ θ₀ l u box J η)
             (closeᵀ η pairs joined J short))
      where
      from : Separates sᵀ finᵀ d′ tωᵀ θ₀ l u box (chainEps sᵀ finᵀ d′ tωᵀ θ₀ l u box J η) →
             Conclusions s fin d′ tω θ₀ m′ (tupleEps d′ m′ J η)
      from (a′ , w , fa′ , fw , a′-at , w-at , _) =
        conclusions s fin d′ tω θ₀ m′
          (λ θ → (interceptAt sᵀ finᵀ d′ tωᵀ θ₀ l u box θ) *S 1/[1+ m′ ])
          (λ θ → (slopeAt sᵀ finᵀ d′ tωᵀ θ₀ l u box θ))
          (tupleEps d′ m′ J η)
          (λ θ x → tuple-transfer d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ) m′
                     (tωᴾ sᵀ finᵀ d′ tωᵀ θ₀)
                     (ratio sᵀ finᵀ d′ tωᵀ θ₀ θ)
                     rep (ratio-rep θ) embed-rep
                     (interceptAt sᵀ finᵀ d′ tωᵀ θ₀ l u box θ)
                     (slopeAt sᵀ finᵀ d′ tωᵀ θ₀ l u box θ)
                     J η x (closeᵀ η pairs joined J short θ (rep x)))
          datum (scaleT 1/[1+ m′ ] a′) w (FinT-scaleT 1/[1+ m′ ] {a′} fa′) fw
          (λ θ → trans (atSg-scale 1/[1+ m′ ] fa′ θ)
                   (trans (*-cong (refl {1/[1+ m′ ]}) (a′-at θ))
                          (*-comm 1/[1+ m′ ] (interceptAt sᵀ finᵀ d′ tωᵀ θ₀ l u box θ))))
          w-at

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         (d′ : ℕ) (tω : D → Vecˢ (suc d′)) (θ₀ : QBS.∣_∣ Θ) (m′ : ℕ) where

  private
    d m : ℕ
    d = suc d′
    m = suc m′

    r : QBS.∣_∣ Θ → D → Sg
    r = ratio s fin d′ tω θ₀

    t : D → Point
    t = tωᴾ s fin d′ tω θ₀

    sᵀ : Vec D m → SgT Θ
    sᵀ = tuple-s s fin d′ tω θ₀ m′

    finᵀ : ∀ v → FinT (sᵀ v)
    finᵀ = tuple-fin s fin d′ tω θ₀ m′

    tωᵀ : Vec D m → Vecˢ d
    tωᵀ = tuple-tω s fin d′ tω θ₀ m′

    rᵀ : QBS.∣_∣ Θ → Vec D m → Sg
    rᵀ = ratio sᵀ finᵀ d′ tωᵀ θ₀

    tᵀ : Vec D m → Point
    tᵀ = tωᴾ sᵀ finᵀ d′ tωᵀ θ₀

    at-tuple : ∀ v θ → at sᵀ finᵀ v θ ≃ tuple-value (λ x → at s fin x θ) v
    at-tuple v θ = trans (atSg-sumT m (λ i → s (lookup v i)) (λ i → fin (lookup v i)) θ)
                         (sum-lookup (λ x → at s fin x θ) v)

    sum-minus : ∀ (g g′ : D → Sg) {n} (v : Vec D n) →
      (tuple-value g v - tuple-value g′ v) ≃ tuple-value (λ x → g x - g′ x) v
    sum-minus g g′ []      = -‿inverseʳ _
    sum-minus g g′ (x ∷ v) =
      trans (solve 4 (λ a b c e → (a :+ b) :- (c :+ e) := (a :- c) :+ (b :- e)) refl
               (g x) (tuple-value g v) (g′ x) (tuple-value g′ v))
            (+-cong (refl {g x - g′ x}) (sum-minus g g′ v))

    -- The tuple problem of qbs is that of UAT.Pairs.TuplesStable.
    ratio-tuple : ∀ θ v → rᵀ θ v ≃ tuple-value (r θ) v
    ratio-tuple θ v = trans (+-cong (at-tuple v θ) (-‿cong (at-tuple v θ₀)))
                            (sum-minus (λ x → at s fin x θ) (λ x → at s fin x θ₀) v)

    embed-tuple : ∀ v i → i <ℕ d → tᵀ v i ≃ tuple-sum d t m v i
    embed-tuple v = all-fin _ (λ j → trans (≡⇒≃ (ext-toℕ (tωᵀ v) j))
      (trans (Σ-cong m (λ k → ≡⇒≃ (≡.sym (ext-toℕ (tω (lookup v k)) j))))
      (trans (sum-lookup (λ x → t x (toℕ j)) v) (sym (pool-sum d′ t (r θ₀) m′ (toList v) (toℕ j))))))

  -- Public for Stats.Pairs.AnySize.
  ratio-tuples : ∀ θ v → rᵀ θ v ≃ tuple-value (r θ) v
  ratio-tuples = ratio-tuple

  head-defects : HeadDefects s fin d′ tω θ₀ m′
  head-defects M η trained θ xs ys equal =
    ∣∣≤-resp-≈ (sym (+-cong (ratios xs) (-‿cong (ratios ys)))) (∣-∣-tri close-x close-y)
    where
    open TrainedAt trained

    on : (ℕ → D) → Fin M → D
    on u i = u (toℕ i)

    z : (ℕ → D) → Vecˢ d
    z u = sumV (λ i → tω (on u i))

    E H : (ℕ → D) → Sg
    E u = ΣS M (λ i → at s fin (on u i) θ) - ΣS M (λ i → at s fin (on u i) θ₀)
    H u = atSg (head (z u)) (head-fin (z u)) θ - atSg (head (z u)) (head-fin (z u)) θ₀

    ratios : ∀ u → (Σ[< M ] (λ n → r θ (u n))) ≃ E u
    ratios u = trans (Σ-- (λ n → at s fin (u n) θ) (λ n → at s fin (u n) θ₀) M)
      (+-cong (Σ-fin M (λ n → at s fin (u n) θ)) (-‿cong (Σ-fin M (λ n → at s fin (u n) θ₀))))

    coordinate : ∀ u j → (Σ[< M ] (λ n → t (u n) (toℕ j))) ≃ z u j
    coordinate u j = trans (Σ-fin M (λ n → t (u n) (toℕ j)))
      (Σ-cong M (λ i → ≡⇒≃ (ext-toℕ (tω (on u i)) j)))

    pools : ∀ j → z xs j ≃ z ys j
    pools j = trans (sym (coordinate xs j)) (trans (equal (toℕ j) (toℕ<n j)) (coordinate ys j))

    same : H xs ≃ H ys
    same = +-cong (head-resp (z xs) (z ys) pools θ) (-‿cong (head-resp (z xs) (z ys) pools θ₀))

    close-x : ∣ E xs - H xs ∣ ≤ η
    close-x = head-close (on xs) θ

    close-y : ∣ H xs - E ys ∣ ≤ η
    close-y = ∣∣≤-resp-≈ (sym (+-cong same refl))
      (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (E ys) (H ys)) (head-close (on ys) θ))

  tuple-pairs-defect : ∀ M η → (m + m) ≤ℕ M → PairsDefectAt s fin d′ tω θ₀ m′ M η →
    PairsDefect sᵀ finᵀ d′ tωᵀ θ₀ η
  tuple-pairs-defect M η large defect θ =
    Defect-resp d (tuple-sum d t m) tᵀ (tuple-value (r θ)) (rᵀ θ) 2 η
      (λ v i i<d → sym (embed-tuple v i i<d)) (λ v → sym (ratio-tuple θ v))
      (tuple-defect d′ t (r θ) m′ M η large (defect θ))

  approximate-tuples : ApproximateTuples s fin d′ tω θ₀ m′
  approximate-tuples l u box M η large defect =
    Generic.approximate s fin d′ tω θ₀ m′ sᵀ finᵀ tωᵀ (constant m) first
      (λ θ x → ratio-tuple θ (constant m x)) (λ x → embed-tuple (constant m x))
      l u box η (tuple-pairs-defect M η large defect)
    where
    first : Vec D m → D
    first (x ∷ _) = x

  trained-tuples : TrainedTuples s fin d′ tω θ₀ m′
  trained-tuples l u box M η large trained =
    approximate-tuples l u box M (η +S η) large (head-defects M η trained)
