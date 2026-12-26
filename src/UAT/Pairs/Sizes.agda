{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sufficiency on sets of size 2 gives it at every size, with no
-- continuity: the embeddings contain a box (possibly degenerate), and
-- every datum is joined to it by steps no longer than the box is wide.
-- Neither the Archimedean property nor a total order is needed.
--
--   EveryPosterior   any posterior relation with a minimal sufficient sum
--                    tstar, for which tω is sufficient up to size 2, has tω
--                    sufficient at every size
--   PoolSufficient   equal pools of tω over lists of the same length give
--                    equal pools of tstar
--   PairsToLists, PairsToSums   PairSufficient gives PoolSufficient, and
--                    SumSufficient (sums Σ[< N ] in place of pools)
--
-- UAT.Pairs.Connected has SumSufficient too, by way of an affine tstar; that
-- needs tstar uniformly continuous in tω on the box.  Here tstar need not
-- be affine in tω: an additive function that is not linear is allowed.
--
-- Route: box-sufficient (UAT.Exchange.Box), for the relation "equal pools
-- of tstar".  It asks the relation to be congruent and cancellative up to
-- size 2: both follow from the minimal sum, as addition in Aᵏ cancels.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Sizes
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (module CommutativeMonoid)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)

open IsOrderedHeytingField F using (_≤_; trans; sym; +-cong; +-comm; +-identityʳ; +-isGroup)
  renaming (refl to ≈refl)
open import Algebra.Properties.Group (record { isGroup = +-isGroup })
  using (∙-cancelˡ)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)
open import UAT.Base F L using (Point)
open import UAT.Exchange.Base using (IsPosterior; SufficientAt; SufficientUpTo; pool)
open import UAT.Exchange.Box F L using (Points; box-sufficient)
open import UAT.Exchange.Chains using (pool-↭)
open import UAT.Exchange.Statements using (MinimalSufficient)
open import UAT.Exchange.Theorem using (minimal-congruent)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.Embedder F L using (CoversBox; PairSufficient; SumSufficient; single-sufficient)

------------------------------------------------------------------------
-- Statements

module _ {e} {D : Set e} (d k : ℕ) (tω tstar : D → Point) where

  SamePool : Rel (List D) ℓ
  SamePool xs ys = CommutativeMonoid._≈_ (Points k) (pool (Points k) tstar xs) (pool (Points k) tstar ys)

  PoolSufficient : Set (ℓ ⊔ˡ e)
  PoolSufficient = ∀ n → SufficientAt (Points d) tω SamePool n

  EveryPosterior : ∀ r → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ lsuc r)
  EveryPosterior r = ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → CoversBox d 0 tω tω l u → JoinedToBox d tω l u →
    (_~_ : Rel (List D) r) → IsPosterior (Points d) _~_ → MinimalSufficient (Points d) tω (Points k) tstar _~_ →
    SufficientUpTo (Points d) tω _~_ 2 → ∀ n → SufficientAt (Points d) tω _~_ n

  PairsToLists : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
  PairsToLists = ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → CoversBox d 0 tω tω l u → JoinedToBox d tω l u →
    PairSufficient d k tω tstar → PoolSufficient

  PairsToSums : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
  PairsToSums = ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → CoversBox d 0 tω tω l u → JoinedToBox d tω l u →
    PairSufficient d k tω tstar → SumSufficient d k tω tstar

------------------------------------------------------------------------
-- Proofs

module _ {e} {D : Set e} (d k : ℕ) (tω tstar : D → Point) where

  -- The minimal sum makes _~_ congruent and cancellative, so
  -- box-sufficient applies.
  every-posterior : ∀ {r} → EveryPosterior d k tω tstar r
  every-posterior l u l≤u cov joined _~_ post ms suff =
    box-sufficient d tω l u l≤u cov joined _~_ post (proj₁ mc 2)
      (proj₂ mc (λ x y z p i h → ∙-cancelˡ (x i) (y i) (z i) (p i h))) suff
    where mc = minimal-congruent (Points d) tω (Points k) tstar _~_ ms

  private
    module K = CommutativeMonoid (Points k)

  -- Equal pools of tstar are a posterior relation, with tstar minimal.
  same-posterior : IsPosterior (Points d) (SamePool d k tω tstar)
  same-posterior = record
    { isEquiv = record
      { refl  = λ {xs} → K.refl {pool (Points k) tstar xs}
      ; sym   = λ p i h → sym (p i h)
      ; trans = λ p q i h → trans (p i h) (q i h)
      }
    ; reorder = pool-↭ (Points k) tstar
    }

  same-minimal : MinimalSufficient (Points d) tω (Points k) tstar (SamePool d k tω tstar)
  same-minimal = record { sufficient = λ _ _ _ p → p ; minimal = λ _ _ _ p → p }

  private
    -- A pool of one datum or two has a 0 at the end.
    drop0 : ∀ {x y} → (x + 0#) ≈ (y + 0#) → x ≈ y
    drop0 p = trans (sym (+-identityʳ _)) (trans p (+-identityʳ _))

    add0 : ∀ {x y} → x ≈ y → (x + 0#) ≈ (y + 0#)
    add0 p = +-cong p ≈refl

    in2 : ∀ {x y x′ y′} → (x + y) ≈ (x′ + y′) → (x + (y + 0#)) ≈ (x′ + (y′ + 0#))
    in2 p = trans (+-cong ≈refl (+-identityʳ _)) (trans p (+-cong ≈refl (sym (+-identityʳ _))))

    out2 : ∀ {x y x′ y′} → (x + (y + 0#)) ≈ (x′ + (y′ + 0#)) → (x + y) ≈ (x′ + y′)
    out2 p = trans (+-cong ≈refl (sym (+-identityʳ _))) (trans p (+-cong ≈refl (+-identityʳ _)))

    -- Sizes 0, 1 and 2 of the pair condition.
    up-to-two : PairSufficient d k tω tstar → SufficientUpTo (Points d) tω (SamePool d k tω tstar) 2
    up-to-two suff zero _ [] [] _ _ _ _ _ = ≈refl
    up-to-two suff (suc zero) _ (x ∷ []) (y ∷ []) _ _ p i h =
      add0 (single-sufficient d k tω tstar suff x y (λ j q → drop0 (p j q)) i h)
    up-to-two suff (suc (suc zero)) _ (x ∷ y ∷ []) (x′ ∷ y′ ∷ []) _ _ p i h =
      in2 (suff x y x′ y′ (λ j q → out2 (p j q)) i h)
    up-to-two suff (suc (suc (suc _))) (s≤s (s≤s ()))

  pairs-to-lists : PairsToLists d k tω tstar
  pairs-to-lists l u l≤u cov joined suff =
    every-posterior l u l≤u cov joined (SamePool d k tω tstar) same-posterior same-minimal (up-to-two suff)

  private
    -- The first n data of a sequence, the last one first, as Σ[< n ] adds.
    first : (ℕ → D) → ℕ → List D
    first xs zero    = []
    first xs (suc n) = xs n ∷ first xs n

    length-first : ∀ xs n → length (first xs n) ≡ n
    length-first xs zero    = refl
    length-first xs (suc n) = cong suc (length-first xs n)

    pool-first : ∀ {m} (t : D → Point) xs n i → pool (Points m) t (first xs n) i ≈ (Σ[< n ] (λ j → t (xs j) i))
    pool-first t xs zero    i = ≈refl
    pool-first {m} t xs (suc n) i = trans (+-cong ≈refl (pool-first {m} t xs n i)) (+-comm _ _)

  pairs-to-sums : PairsToSums d k tω tstar
  pairs-to-sums l u l≤u cov joined suff N xs ys same j j<k =
    trans (sym (pool-first {k} tstar xs N j))
    (trans (pairs-to-lists l u l≤u cov joined suff N (first xs N) (first ys N)
             (length-first xs N) (length-first ys N)
             (λ i i<d → trans (pool-first {d} tω xs N i)
                        (trans (same i i<d) (sym (pool-first {d} tω ys N i))))
             j j<k)
           (pool-first {k} tstar ys N j))
