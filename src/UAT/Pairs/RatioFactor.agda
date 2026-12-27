{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The categorical view (UAT.Exchange.CategoricalStatements) of the
-- likelihood ratios (UAT.Pairs.RatioStatements): P is the function that
-- sends a data set to all its log-likelihood ratios.
--
--   SyntacticRatios   its syntactic congruence is just "same size, same
--                     ratios", as ratios add up over the data
--   PairsFactor       under the hypotheses of BoxSizes and Sufficient 2,
--                     at every size the ratios factorise through the
--                     image of the pool, equal size and pool give ≈ₛ,
--                     and from the image of the pool of (1 , tω) there is
--                     exactly one homomorphism to data sets modulo ≈ₛ
--                     that commutes with the embedders
--
-- Proofs: syntactic-ratios, pairs-factor.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.RatioFactor
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.List.Base using (List; length)
open import Data.List.Base as List using ()
import Data.List.Relation.Binary.Permutation.Setoid as Permutation
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PermutationProperties
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
open import Data.Nat.Base using (ℕ) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
import Relation.Binary.PropositionalEquality.Properties as ≡ₚ

open IsOrderedHeytingField F

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Exchange.Box F L using (Points)
open import UAT.Exchange.CategoricalStatements hiding (Sufficient)
open import UAT.Exchange.Factor using (factors-iff)
open import UAT.Exchange.Syntactic using (sufficient-iff; quotient-monoid; image-monoid; terminal; contained)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.RatioStatements F L
open import UAT.Pairs.Ratio F L using (congruent; box-sizes; to-lists)

module _ {e t} {D : Set e} {Θ : Set t} (s : Θ → D → A) where

  private
    X : Setoid e e
    X = ≡ₚ.setoid D

    open Permutation X using (_↭_; refl; prep; swap; trans)
    module Prop = PermutationProperties X

  -- All the log-likelihood ratios, compared parameter by parameter.
  Ratios : Setoid (a ⊔ˡ t) (ℓ ⊔ˡ t)
  Ratios = record
    { Carrier = Θ → Θ → A
    ; _≈_     = λ u v → ∀ θ₀ θ₁ → u θ₀ θ₁ ≈ v θ₀ θ₁
    ; isEquivalence = record
      { refl  = λ _ _ → IsOrderedHeytingField.refl F
      ; sym   = λ p θ₀ θ₁ → sym (p θ₀ θ₁)
      ; trans = λ p q θ₀ θ₁ → IsOrderedHeytingField.trans F (p θ₀ θ₁) (q θ₀ θ₁)
      }
    }

  private
    ratios-of : List D → Θ → Θ → A
    ratios-of xs θ₀ θ₁ = sumᴸ (s θ₀) xs - sumᴸ (s θ₁) xs

    pointwise-≡ : ∀ {xs ys : List D} → Pointwise _≡_ xs ys → xs ≡ ys
    pointwise-≡ []            = ≡.refl
    pointwise-≡ (≡.refl ∷ es) = ≡.cong (_ List.∷_) (pointwise-≡ es)

    -- Sums respect the permutations of the setoid (≡).
    sum-↭ : (g : D → A) → ∀ {xs ys} → xs ↭ ys → sumᴸ g xs ≈ sumᴸ g ys
    sum-↭ g (refl es) = reflexive (≡.cong (sumᴸ g) (pointwise-≡ es))
    sum-↭ g (prep ≡.refl p) = +-cong (IsOrderedHeytingField.refl F) (sum-↭ g p)
    sum-↭ g (swap ≡.refl ≡.refl p) =
      IsOrderedHeytingField.trans F
        (+-cong (IsOrderedHeytingField.refl F) (+-cong (IsOrderedHeytingField.refl F) (sum-↭ g p)))
        (IsOrderedHeytingField.trans F (sym (+-assoc _ _ _))
          (IsOrderedHeytingField.trans F (+-cong (+-comm _ _) (IsOrderedHeytingField.refl F)) (+-assoc _ _ _)))
    sum-↭ g (trans p q) = IsOrderedHeytingField.trans F (sum-↭ g p) (sum-↭ g q)

  ratios : Func (CommutativeMonoid.setoid (FX X)) Ratios
  ratios = record
    { to   = ratios-of
    ; cong = λ p θ₀ θ₁ → +-cong (sum-↭ (s θ₀) p) (-‿cong (sum-↭ (s θ₁) p))
    }

  SyntacticRatios : Set (ℓ ⊔ˡ e ⊔ˡ t)
  SyntacticRatios = ∀ xs ys →
    (_≈ₛ_ X Ratios ratios xs ys → length xs ≡ length ys × SameRatiosᴸ s xs ys) ×
    (length xs ≡ length ys × SameRatiosᴸ s xs ys → _≈ₛ_ X Ratios ratios xs ys)

  syntactic-ratios : SyntacticRatios
  syntactic-ratios xs ys = to , from
    where
    to : _≈ₛ_ X Ratios ratios xs ys → length xs ≡ length ys × SameRatiosᴸ s xs ys
    to = contained X Ratios ratios {xs} {ys}

    from : length xs ≡ length ys × SameRatiosᴸ s xs ys → _≈ₛ_ X Ratios ratios xs ys
    from (len , same) = len , λ zs →
      congruent s (Points 0) (length xs) xs ys zs len ℕP.≤-refl same

  module _ (d : ℕ) (tω : D → Point) where

    embedder : Func X (CommutativeMonoid.setoid (Points d))
    embedder = record
      { to   = tω
      ; cong = λ e → CommutativeMonoid.reflexive (Points d) (≡.cong tω e)
      }

    record Factors : Set (a ⊔ˡ ℓ ⊔ˡ e ⊔ˡ t) where
      field
        factorisation : ∀ n → Factorisation X (Points d) embedder Ratios ratios-of n
        pools-give    : PoolsGive X Ratios ratios (Points d) embedder
        unique-map    : Terminal X (Points d) embedder Ratios ratios (quotient-monoid X Ratios ratios)
          (image-monoid X (Sizes×M X (Points d) embedder) (sized X (Points d) embedder))

    PairsFactor : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    PairsFactor = ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → Covers d tω l u → JoinedToBox d tω l u →
      Sufficient s d tω 2 → Factors

    pairs-factor : PairsFactor
    pairs-factor l u l≤u cov joined suff = record
      { factorisation = λ n → proj₁ (factors-iff X (Points d) embedder Ratios ratios-of n) (every n)
      ; pools-give    = gives
      ; unique-map    = terminal X (Points d) embedder Ratios ratios (quotient-monoid X Ratios ratios)
          (image-monoid X (Sizes×M X (Points d) embedder) (sized X (Points d) embedder))
      }
      where
      every : ∀ n → SufficientListsAt s d tω n
      every n = to-lists s d tω n (box-sizes s d tω l u l≤u cov joined suff n)

      gives : PoolsGive X Ratios ratios (Points d) embedder
      gives = proj₁ (sufficient-iff X Ratios ratios (Points d) embedder) every
