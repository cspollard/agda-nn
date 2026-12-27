{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- PAIRS for likelihood ratios, the exact statements
-- (UAT.Pairs.RatioStatements).
--
--   posterior, congruent, cancellative
--                     SameRatiosᴸ, as a posterior relation of
--                     UAT.Exchange.Base
--   lists-agree       the list and sequence forms of sufficiency agree
--   box-sizes         sizes 2 gives every size, from a box in the image
--   filled-sizes, connected-sizes, box-data-sizes
--   tuple-sizes       one size M ≥ 2m, from a box in the sums of m
--   one-size          one size M ≥ 2
--
-- Route.  SameRatiosᴸ ignores order, and common data can be added and
-- removed, so it is a relation of the exchange theorems: box-sufficient
-- (UAT.Exchange.Box) gives box-sizes, and stably-linked-theorem with
-- tuples-linked (UAT.Pairs.Tuples) gives tuple-sizes.  Smaller sizes by
-- adding copies of one datum.  No minimal statistic is needed.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Ratio
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing; CommutativeMonoid)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Binary.Structures using (IsEquivalence)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Derivative.Base F L using (mk∈)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-split)
open import Algebra.Properties.Group (record { isGroup = +-isGroup }) using (∙-cancelʳ)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Exchange.Base using (IsPosterior; Congruent; Cancellative; SufficientAt; SufficientUpTo; pool)
open import UAT.Exchange.Box F L using (Points; box-sufficient)
import UAT.Exchange.Chains as Chains
open import UAT.Exchange.Theorem using (smaller-sizes; stably-linked-theorem)
open import UAT.Pairs.Connected F L using (JoinedToBox; in-box⇒joined; connected⇒joined; from-box⇒connected)
open import UAT.Pairs.Embedder F L using (CoversBox; section-in-box)
open import UAT.Pairs.Tuples F L using (tuples-linked)
open import UAT.Pairs.RatioStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  +M : CommutativeMonoid a ℓ
  +M = CommutativeRing.+-commutativeMonoid CR

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Sums over lists

module _ {e} {D : Set e} (g : D → A) where

  sumᴸ-++ : ∀ xs ys → sumᴸ g (xs ++ ys) ≈ (sumᴸ g xs + sumᴸ g ys)
  sumᴸ-++ = Chains.pool-++ +M g

  sumᴸ-↭ : ∀ {xs ys} → xs ↭ ys → sumᴸ g xs ≈ sumᴸ g ys
  sumᴸ-↭ = Chains.pool-↭ +M g

  -- The first n data of a sequence, the last one first, as Σ[< n ] adds.
  prefix : (ℕ → D) → ℕ → List D
  prefix xs zero    = []
  prefix xs (suc n) = xs n ∷ prefix xs n

  length-prefix : ∀ xs n → length (prefix xs n) ≡ n
  length-prefix xs zero    = ≡.refl
  length-prefix xs (suc n) = ≡.cong suc (length-prefix xs n)

  sum-prefix : ∀ xs n → sumᴸ g (prefix xs n) ≈ (Σ[< n ] (λ i → g (xs i)))
  sum-prefix xs zero    = refl
  sum-prefix xs (suc n) = trans (+-cong refl (sum-prefix xs n)) (+-comm _ _)

  -- A list as a sequence, with x₀ past its end.
  nth : D → List D → ℕ → D
  nth x₀ []       _       = x₀
  nth x₀ (x ∷ xs) zero    = x
  nth x₀ (x ∷ xs) (suc i) = nth x₀ xs i

  sum-nth : ∀ x₀ xs → (Σ[< length xs ] (λ i → g (nth x₀ xs i))) ≈ sumᴸ g xs
  sum-nth x₀ []       = refl
  sum-nth x₀ (x ∷ xs) =
    trans (Σ-split (λ i → g (nth x₀ (x ∷ xs) i)) 1 (length xs))
          (+-cong (+-identityˡ (g x)) (sum-nth x₀ xs))

  sum-nth-at : ∀ x₀ xs {n} → length xs ≡ n → (Σ[< n ] (λ i → g (nth x₀ xs i))) ≈ sumᴸ g xs
  sum-nth-at x₀ xs ≡.refl = sum-nth x₀ xs

------------------------------------------------------------------------
-- SameRatiosᴸ as a posterior relation

-- The monoid is a parameter of UAT.Exchange.Base that these three do
-- not mention.
module _ {e t} {D : Set e} {Θ : Set t} (s : Θ → D → A) {c m} (M : CommutativeMonoid c m) where

  private
    Same = SameRatiosᴸ s

  posterior : IsPosterior M Same
  posterior = record
    { isEquiv = record
      { refl  = λ _ _ → refl
      ; sym   = λ p θ₀ θ₁ → sym (p θ₀ θ₁)
      ; trans = λ p q θ₀ θ₁ → trans (p θ₀ θ₁) (q θ₀ θ₁)
      }
    ; reorder = λ p θ₀ θ₁ → +-cong (sumᴸ-↭ (s θ₀) p) (-‿cong (sumᴸ-↭ (s θ₁) p))
    }

  private
    split : ∀ xs zs θ₀ θ₁ →
      (sumᴸ (s θ₀) (xs ++ zs) - sumᴸ (s θ₁) (xs ++ zs)) ≈
      ((sumᴸ (s θ₀) xs - sumᴸ (s θ₁) xs) + (sumᴸ (s θ₀) zs - sumᴸ (s θ₁) zs))
    split xs zs θ₀ θ₁ =
      trans (+-cong (sumᴸ-++ (s θ₀) xs zs) (-‿cong (sumᴸ-++ (s θ₁) xs zs)))
            (solve 4 (λ p q u v → (p :+ q) :- (u :+ v) := (p :- u) :+ (q :- v)) refl
                   (sumᴸ (s θ₀) xs) (sumᴸ (s θ₀) zs) (sumᴸ (s θ₁) xs) (sumᴸ (s θ₁) zs))

  congruent : ∀ d → Congruent M Same d
  congruent d as bs zs _ _ p θ₀ θ₁ =
    trans (split as zs θ₀ θ₁) (trans (+-cong (p θ₀ θ₁) refl) (sym (split bs zs θ₀ θ₁)))

  cancellative : Cancellative M Same
  cancellative as bs zs _ p θ₀ θ₁ =
    ∙-cancelʳ (sumᴸ (s θ₀) zs - sumᴸ (s θ₁) zs) _ _
      (trans (sym (split as zs θ₀ θ₁)) (trans (p θ₀ θ₁) (split bs zs θ₀ θ₁)))

------------------------------------------------------------------------
-- The statements

module _ {e t} {D : Set e} {Θ : Set t} (s : Θ → D → A) (d : ℕ) (tω : D → Point) where

  private
    Same = SameRatiosᴸ s

    pool-at : ∀ xs i → pool (Points d) tω xs i ≈ sumᴸ (λ x → tω x i) xs
    pool-at []       i = refl
    pool-at (x ∷ xs) i = +-cong refl (pool-at xs i)

  to-lists : ∀ N → Sufficient s d tω N → SufficientListsAt s d tω N
  to-lists .0 suff [] [] ≡.refl _ _ θ₀ θ₁ = refl
  to-lists _ suff [] (y ∷ ys) ≡.refl () _
  to-lists _ suff (x ∷ xs) [] ≡.refl () _
  to-lists N suff (x ∷ xs) (y ∷ ys) lx ly equal θ₀ θ₁ =
    trans (sym (+-cong (sum-nth-at (s θ₀) x (x ∷ xs) lx) (-‿cong (sum-nth-at (s θ₁) x (x ∷ xs) lx))))
    (trans (suff (nth (s θ₀) x (x ∷ xs)) (nth (s θ₀) y (y ∷ ys)) pools θ₀ θ₁)
           (+-cong (sum-nth-at (s θ₀) y (y ∷ ys) ly) (-‿cong (sum-nth-at (s θ₁) y (y ∷ ys) ly))))
    where
    pools : EqualPools s d tω N (nth (s θ₀) x (x ∷ xs)) (nth (s θ₀) y (y ∷ ys))
    pools i i<d =
      trans (sum-nth-at (λ z → tω z i) x (x ∷ xs) lx)
      (trans (sym (pool-at (x ∷ xs) i))
      (trans (equal i i<d)
      (trans (pool-at (y ∷ ys) i) (sym (sum-nth-at (λ z → tω z i) y (y ∷ ys) ly)))))

  from-lists : ∀ N → SufficientListsAt s d tω N → Sufficient s d tω N
  from-lists N suff xs ys equal θ₀ θ₁ =
    trans (sym (+-cong (sum-prefix (s θ₀) xs N) (-‿cong (sum-prefix (s θ₁) xs N))))
    (trans (suff (prefix (s θ₀) xs N) (prefix (s θ₀) ys N) (length-prefix (s θ₀) xs N) (length-prefix (s θ₀) ys N)
              (λ i i<d → trans (side xs i) (trans (equal i i<d) (sym (side ys i)))) θ₀ θ₁)
           (+-cong (sum-prefix (s θ₀) ys N) (-‿cong (sum-prefix (s θ₁) ys N))))
    where
    -- prefix does not depend on the function it is given.
    same-prefix : ∀ (g h : D → A) zs n → prefix g zs n ≡ prefix h zs n
    same-prefix g h zs zero    = ≡.refl
    same-prefix g h zs (suc n) = ≡.cong (zs n ∷_) (same-prefix g h zs n)

    side : ∀ zs i → pool (Points d) tω (prefix (s θ₀) zs N) i ≈ (Σ[< N ] (λ n → tω (zs n) i))
    side zs i = ≡.subst (λ w → pool (Points d) tω w i ≈ (Σ[< N ] (λ n → tω (zs n) i)))
      (same-prefix (λ z → tω z i) (s θ₀) zs N)
      (trans (pool-at (prefix (λ z → tω z i) zs N) i) (sum-prefix (λ z → tω z i) zs N))

  lists-agree : ListsAgree s d tω
  lists-agree N = to-lists N , from-lists N

  private
    smaller : ∀ {m n} → D → m ≤ℕ n → SufficientListsAt s d tω n → SufficientListsAt s d tω m
    smaller x₀ = smaller-sizes (Points d) tω Same x₀ (cancellative s (Points d))

    up-to : ∀ {M n} → D → M ≤ℕ n → SufficientListsAt s d tω n → SufficientUpTo (Points d) tω Same M
    up-to x₀ M≤n suff m m≤M = smaller x₀ (ℕP.≤-trans m≤M M≤n) suff

    box : ∀ {l u} → Covers d tω l u → CoversBox d 0 tω tω l u
    box cov = record
      { section = Covers.section cov
      ; attains = Covers.attains cov
      ; modulus = λ n → n
      ; continuous = λ _ _ _ _ _ _ _ ()
      ; sufficient = λ _ _ _ _ _ _ ()
      }

    box-lists : ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → Covers d tω l u → JoinedToBox d tω l u →
      SufficientListsAt s d tω 2 → ∀ n → SufficientListsAt s d tω n
    box-lists l u l≤u cov joined suff =
      box-sufficient d tω l u l≤u (box cov) joined Same (posterior s (Points d)) (congruent s (Points d) 2) (cancellative s (Points d))
        (up-to (Covers.section cov l) ℕP.≤-refl suff)

  box-sizes : BoxSizes s d tω
  box-sizes l u l≤u cov joined suff N =
    from-lists N (box-lists l u l≤u cov joined (to-lists 2 suff) N)

  filled-sizes : FilledSizes s d tω
  filled-sizes l u l≤u cov inside = box-sizes l u l≤u cov (in-box⇒joined d tω inside)

  private
    ≤-of : ∀ {l u : Point} → (∀ i → i <ℕ d → l i < u i) → ∀ i → i <ℕ d → l i ≤ u i
    ≤-of l<u i i<d = <⇒≤ (l<u i i<d)

  connected-sizes : ConnectedSizes s d tω
  connected-sizes arch l u l<u cov conn = box-sizes l u (≤-of l<u) cov
    (connected⇒joined d tω arch l<u (Covers.section cov l)
      (section-in-box d 0 tω tω (box cov) l (λ i i<d → mk∈ ≤-refl (≤-of l<u i i<d))) conn)

  box-data-sizes : BoxDataSizes s d tω
  box-data-sizes arch l u l<u cov data-box =
    connected-sizes arch l u l<u cov (from-box⇒connected d tω arch data-box)

  tuple-sizes : ∀ m → TupleSizes s d tω m
  tuple-sizes m 1≤m l u tbox {M} m≤M suff N = from-lists N
    (stably-linked-theorem (Points d) tω Same (posterior s (Points d)) (congruent s (Points d) (m ℕ.+ m)) (cancellative s (Points d)) small N
      (tuples-linked d tω m 1≤m l u tbox N))
    where
    lists : SufficientListsAt s d tω M
    lists = to-lists M suff

    small : SufficientUpTo (Points d) tω Same (m ℕ.+ m)
    small zero    _  []       []      _  _  _ _ _ = refl
    small zero    _  (_ ∷ _)  _       () _  _
    small zero    _  []       (_ ∷ _) _  () _
    small (suc j) _  []       _       () _  _
    small (suc j) le (x ∷ xs) ys      lx ly eq = smaller x (ℕP.≤-trans le m≤M) lists (x ∷ xs) ys lx ly eq

  one-size : OneSize s d tω
  one-size l u l≤u cov joined {M} 2≤M suff N = box-sizes l u l≤u cov joined
    (from-lists 2 (smaller (Covers.section cov l) 2≤M (to-lists M suff))) N
