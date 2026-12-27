{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- PAIRS for likelihood ratios, the statements (UAT.md, "B19").
--
-- D is a type of data and Θ a type of parameters, both with no
-- structure, s θ x the log-likelihood of the datum x at θ, and
-- tω : D → Aᵈ the embedder.  No exponential family, no measure, no
-- prior and no total order.
--
--   SameRatios N xs ys   two data sets of size N have the same
--                        log-likelihood ratios, for all θ₀, θ₁
--   Sufficient N         equal pools of N data give SameRatios
--   SufficientListsAt N  the same for lists (UAT.Exchange.Base)
--
-- Exact statements (proofs in UAT.Pairs.Ratio)
--
--   ListsAgree     the two forms of sufficiency agree
--   BoxSizes       Sufficient 2 gives Sufficient N for all N, if the
--                  embeddings contain a box and every datum is joined to it
--   FilledSizes    the same if the embeddings are a box
--   ConnectedSizes   the same if they contain a box and the data are connected
--   BoxDataSizes     the same if the data are parametrised by a box
--   TupleSizes     one size M ≥ 2m gives every size, if the sums of m
--                  embeddings contain a box
--   OneSize        one size M ≥ 2 gives every size, as BoxSizes
--
-- Where pairs fail (proofs in UAT.Pairs.RatioFail), for data x in A, the
-- embedder x ↦ (x , exp x) and s θ x = c θ + η₁ θ x + η₂ θ x² + h x
--
--   ExpSmallSizes      Sufficient 1 and Sufficient 2
--   ExpLargeSizes      if η₂ θ₀ # η₂ θ₁ there are, at every size N ≥ 3,
--                      data sets with equal pools whose log-ratios are
--                      apart; so Sufficient N holds for no N ≥ 3
--
-- Approximate statements (proofs in UAT.Pairs.RatioStable).  Now tω has
-- 1 + d′ outputs, θ₀ ∈ Θ and ratio θ x = s θ x − s θ₀ x.
--
--   TrainedHead η   a head h θ z of the pool z that is within η of the
--                   log-ratio to θ₀ of every pair of data
--   HeadDefect      then every ratio θ has defect 2η on pairs
--   Conclusions ε   at every size N: equal pools give log-ratios to θ₀
--                   within N (2ε), and between any two parameters within
--                   twice that; and one head affine in the pool is within
--                   N ε of the true log-ratio to θ₀
--   ApproximatePairs   defect η on pairs gives Conclusions (C_J η),
--                   C_J = (2k − 1) + J (4k − 1), k = 1 + d′, J a bound on
--                   the lengths of the chains to the box
--   TrainedPairs    a head within η on pairs gives Conclusions (C_J (2η))
--   InBoxPairs      if all embeddings lie in the box: (2k − 1) η
--   SeparatedPairs  an embedder T* under which s is within ε of
--                   a θ + b x + ⟨w θ , T* x⟩ has defect 8ε on pairs
--   NearOptimal     if tω has defect δ + η on pairs whenever T* has δ,
--                   then Conclusions (C_J (8ε + η))
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.RatioStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.List.Base using (List; foldr)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Nullary.Negation.Core using (¬_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Exchange.Base using (SufficientAt)
open import UAT.Exchange.Box F L using (Points)
open import UAT.Pairs.Connected F L using (JoinedToBox; ChainConnected; FromBox)
open import UAT.Pairs.StableStatements F L using (steps; Defect)
open import UAT.Pairs.Tuples F L using (TupleBox)

-- The sum of g over a list.
sumᴸ : ∀ {e} {D : Set e} → (D → A) → List D → A
sumᴸ g = foldr (λ x m → g x + m) 0#

-- Every point of the box [ l , u ] of dimension d is an embedding.
record Covers {e} {D : Set e} (d : ℕ) (tω : D → Point) (l u : Point) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e) where
  field
    section : Point → D
    attains : ∀ y → _∈ᴮ[_,_] {d} y l u → ∀ i → i <ℕ d → tω (section y) i ≈ y i

module _ {e t} {D : Set e} {Θ : Set t} (s : Θ → D → A) where

  ----------------------------------------------------------------------
  -- Likelihood ratios, for lists and for sequences

  SameRatiosᴸ : Rel (List D) (ℓ ⊔ˡ t)
  SameRatiosᴸ xs ys = ∀ θ₀ θ₁ → (sumᴸ (s θ₀) xs - sumᴸ (s θ₁) xs) ≈ (sumᴸ (s θ₀) ys - sumᴸ (s θ₁) ys)

  logRatio : ℕ → (ℕ → D) → Θ → Θ → A
  logRatio N xs θ₀ θ₁ = (Σ[< N ] (λ n → s θ₀ (xs n))) - (Σ[< N ] (λ n → s θ₁ (xs n)))

  SameRatios : ℕ → (xs ys : ℕ → D) → Set (ℓ ⊔ˡ t)
  SameRatios N xs ys = ∀ θ₀ θ₁ → logRatio N xs θ₀ θ₁ ≈ logRatio N ys θ₀ θ₁

  module _ (d : ℕ) (tω : D → Point) where

    EqualPools : ℕ → (xs ys : ℕ → D) → Set ℓ
    EqualPools N xs ys = ∀ i → i <ℕ d → (Σ[< N ] (λ n → tω (xs n) i)) ≈ (Σ[< N ] (λ n → tω (ys n) i))

    Sufficient : ℕ → Set (ℓ ⊔ˡ e ⊔ˡ t)
    Sufficient N = ∀ xs ys → EqualPools N xs ys → SameRatios N xs ys

    SufficientListsAt : ℕ → Set (ℓ ⊔ˡ e ⊔ˡ t)
    SufficientListsAt = SufficientAt (Points d) tω SameRatiosᴸ

    ListsAgree : Set (ℓ ⊔ˡ e ⊔ˡ t)
    ListsAgree = ∀ N → (Sufficient N → SufficientListsAt N) × (SufficientListsAt N → Sufficient N)

    --------------------------------------------------------------------
    -- Exact statements

    BoxSizes : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    BoxSizes = ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → Covers d tω l u → JoinedToBox d tω l u →
      Sufficient 2 → ∀ N → Sufficient N

    FilledSizes : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    FilledSizes = ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → Covers d tω l u → (∀ x → _∈ᴮ[_,_] {d} (tω x) l u) →
      Sufficient 2 → ∀ N → Sufficient N

    ConnectedSizes : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    ConnectedSizes = IsArchimedean → ∀ l u → (∀ i → i <ℕ d → l i < u i) → Covers d tω l u →
      ChainConnected d tω → Sufficient 2 → ∀ N → Sufficient N

    BoxDataSizes : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    BoxDataSizes = IsArchimedean → ∀ l u → (∀ i → i <ℕ d → l i < u i) → Covers d tω l u →
      ∀ {p l₀ u₀} → FromBox d tω p l₀ u₀ → Sufficient 2 → ∀ N → Sufficient N

    TupleSizes : ∀ m → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    TupleSizes m = 1 ≤ℕ m → ∀ l u → TupleBox d tω m l u →
      ∀ {M} → (m ℕ.+ m) ≤ℕ M → Sufficient M → ∀ N → Sufficient N

    OneSize : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    OneSize = ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → Covers d tω l u → JoinedToBox d tω l u →
      ∀ {M} → 2 ≤ℕ M → Sufficient M → ∀ N → Sufficient N

  ----------------------------------------------------------------------
  -- Approximate statements

  module _ (d′ : ℕ) (tω : D → Point) (θ₀ : Θ) where

    private
      d : ℕ
      d = suc d′

    ratio : Θ → D → A
    ratio θ x = s θ x - s θ₀ x

    record TrainedHead (η : A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t) where
      field
        head       : Θ → Point → A
        head-resp  : ∀ θ z z′ → (∀ i → i <ℕ d → z i ≈ z′ i) → head θ z ≈ head θ z′
        head-close : ∀ x₁ x₂ θ →
          ∣ (ratio θ x₁ + ratio θ x₂) - head θ (λ i → tω x₁ i + tω x₂ i) ∣ ≤ η

    PairsDefect : A → Set (ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    PairsDefect η = ∀ θ → Defect d tω (ratio θ) 2 η

    HeadDefect : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    HeadDefect = ∀ η → TrainedHead η → PairsDefect (η + η)

    -- Equal pools of N data give log-ratios to θ₀ within ε.
    NearTo : ℕ → A → Set (ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    NearTo N ε = ∀ xs ys → EqualPools d tω N xs ys → ∀ θ →
      ∣ logRatio N xs θ θ₀ - logRatio N ys θ θ₀ ∣ ≤ ε

    -- The same between any two parameters.
    NearBetween : ℕ → A → Set (ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    NearBetween N ε = ∀ xs ys → EqualPools d tω N xs ys → ∀ θ₁ θ₂ →
      ∣ logRatio N xs θ₁ θ₂ - logRatio N ys θ₁ θ₂ ∣ ≤ ε

    record Box (l u : Point) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t) where
      field
        l<u     : ∀ i → i <ℕ d → l i < u i
        covers  : Covers d tω l u
        bounded : ∀ θ → Σ[ B ∈ A ] (∀ x → _∈ᴮ[_,_] {d} (tω x) l u → ∣ ratio θ x ∣ ≤ B)

    -- (2k − 1) η and ((2k − 1) + J (4k − 1)) η.
    boxEps : A → A
    boxEps η = fromℕ (2 ℕ.* d′ ℕ.+ 1) * η

    chainEps : ℕ → A → A
    chainEps J η = fromℕ ((2 ℕ.* d′ ℕ.+ 1) ℕ.+ J ℕ.* (4 ℕ.* d′ ℕ.+ 3)) * η

    -- Every datum is joined to the box in at most J steps.
    Short : ∀ {l u} → JoinedToBox d tω l u → ℕ → Set e
    Short joined J = ∀ x → steps (proj₂ (proj₂ (joined x))) ≤ℕ J

    -- The head N a θ + ⟨ w θ , z ⟩ is within N ε of the log-ratio.
    AffineHead : (intercept : Θ → A) (slope : Θ → Point) → A → Set (ℓ₃ ⊔ˡ e ⊔ˡ t)
    AffineHead intercept slope ε = ∀ N (xs : ℕ → D) θ →
      ∣ logRatio N xs θ θ₀ -
        ((fromℕ N * intercept θ) + (Σ[< d ] (λ i → slope θ i * (Σ[< N ] (λ n → tω (xs n) i))))) ∣
        ≤ (fromℕ N * ε)

    record Conclusions (ε : A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t) where
      field
        near-to      : ∀ N → NearTo N (fromℕ N * (ε + ε))
        near-between : ∀ N → NearBetween N ((fromℕ N * (ε + ε)) + (fromℕ N * (ε + ε)))
        intercept    : Θ → A
        slope        : Θ → Point
        affine-head  : AffineHead intercept slope ε

    ApproximatePairs : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    ApproximatePairs = IsArchimedean → ∀ l u → Box l u → ∀ η → PairsDefect η →
      (joined : JoinedToBox d tω l u) → ∀ J → Short joined J → Conclusions (chainEps J η)

    TrainedPairs : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    TrainedPairs = IsArchimedean → ∀ l u → Box l u → ∀ η → TrainedHead η →
      (joined : JoinedToBox d tω l u) → ∀ J → Short joined J → Conclusions (chainEps J (η + η))

    InBoxPairs : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    InBoxPairs = IsArchimedean → ∀ l u → Box l u → ∀ η → PairsDefect η →
      (∀ x → _∈ᴮ[_,_] {d} (tω x) l u) → Conclusions (boxEps η)

    -- Near-optimality.  T* is any embedder, with any number k of outputs.
    Separated : ∀ k (T* : D → Point) (a₀ : Θ → A) (w : Θ → Point) (b : D → A) (ε : A) → Set (ℓ₃ ⊔ˡ e ⊔ˡ t)
    Separated k T* a₀ w b ε = ∀ θ x → ∣ s θ x - ((a₀ θ + b x) + (Σ[< k ] (λ i → w θ i * T* x i))) ∣ ≤ ε

    SeparatedPairs : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    SeparatedPairs = ∀ k T* a₀ w b ε → Separated k T* a₀ w b ε →
      ∀ θ → Defect k T* (ratio θ) 2 (fromℕ 8 * ε)

    NearOptimal : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    NearOptimal = IsArchimedean → ∀ k T* a₀ w b ε → Separated k T* a₀ w b ε →
      ∀ η → (∀ δ₂ → (∀ θ → Defect k T* (ratio θ) 2 δ₂) → PairsDefect (δ₂ + η)) →
      ∀ l u → Box l u → (joined : JoinedToBox d tω l u) → ∀ J → Short joined J →
      Conclusions (chainEps J ((fromℕ 8 * ε) + η))

----------------------------------------------------------------------
-- Pairs can fail: the embedder x ↦ (x , exp x)

module _ (exp : Op₁ A) where

  expEmbed : A → Point
  expEmbed x zero    = x
  expEmbed x (suc _) = exp x

module _ {t} {Θ : Set t} (c η₁ η₂ : Θ → A) (h : A → A) where

  quadratic : Θ → A → A
  quadratic θ x = ((c θ + (η₁ θ * x)) + (η₂ θ * (x * x))) + h x

  module _ (exp : Op₁ A) where

    ExpSmallSizes : Set (a ⊔ˡ ℓ ⊔ˡ t)
    ExpSmallSizes = Sufficient quadratic 2 (expEmbed exp) 1 × Sufficient quadratic 2 (expEmbed exp) 2

    ExpLargeSizes : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₂ ⊔ˡ t)
    ExpLargeSizes = ∀ θ₀ θ₁ → η₂ θ₀ # η₂ θ₁ → ∀ n →
      (Σ[ xs ∈ (ℕ → A) ] Σ[ ys ∈ (ℕ → A) ]
         (EqualPools quadratic 2 (expEmbed exp) (3 ℕ.+ n) xs ys ×
          (logRatio quadratic (3 ℕ.+ n) xs θ₀ θ₁ # logRatio quadratic (3 ℕ.+ n) ys θ₀ θ₁)))
      × (¬ Sufficient quadratic 2 (expEmbed exp) (3 ℕ.+ n))
