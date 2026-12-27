{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorems for likelihood ratios restated categorically
-- (UAT.md, "B20g"), beside UAT.Pairs.Ratio and RatioFail.  The general
-- form is UAT.Exchange.Restated.
--
-- s θ x is the log-likelihood of the datum x at θ.  A datum has the
-- ratios (θ₀ , θ₁) ↦ s θ₀ x − s θ₁ x in the group of functions
-- Θ → Θ → A, and the ratios of a data set are their pool.  So they are a
-- homomorphism and ignore order by construction, and as Θ → Θ → A is a
-- group they cancel.
--
--   Factorised      there is exactly one homomorphism from the image of
--                   the pool of (1 , tω) to Θ → Θ → A that commutes with
--                   the embedders
--   BoxGenerates    (2) embeddings that contain a box, with the data
--                   joined to it: the pairs generate "same size and pool"
--                   up to cancellation
--   BoxFactor       (1) then Sufficient 2 gives Factorised
--   OneSizeFactor   (3) one size M ≥ 2 gives Factorised
--   TupleFactor     (3) one size M ≥ 2m, with a box in the sums of m
--   FactorSizes     Factorised gives Sufficient N for every N
--   LinearRatios    (5) embeddings in 1 + d′ outputs, bounded ratios to θ₀
--                   on the box: each is a θ + ⟨ w θ , tω x ⟩ exactly, and
--                   for a data set N a θ + ⟨ w θ , pool ⟩.  Archimedean
--   ExpNotLinked    (6) for x ↦ (x , eˣ) and every N ≥ 3 the pairs do not
--                   stably link all sets of size N with equal pools
--
-- (7), a nuisance, is UAT.Exchange.Settled and has no ratio form.
--
-- Proofs: box-generates, box-factor, one-size-factor, tuple-factor,
-- factor-sizes, linear-ratios, exp-not-linked; and box-sizes′, one-size′
-- and tuple-sizes′ prove BoxSizes, OneSize and TupleSizes directly.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module UAT.Pairs.RatioRestated
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing; CommutativeMonoid)
open import Algebra.Definitions using (LeftCancellative)
import Algebra.Construct.Pointwise as Pointwise
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base as ℕ using (ℕ; suc; z≤n; s≤s) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Func)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
import Relation.Binary.PropositionalEquality.Properties as ≡ₚ
open import Relation.Nullary.Negation.Core using (¬_)

open IsOrderedHeytingField F
open import Algebra.Properties.Group (record { isGroup = +-isGroup }) using (∙-cancelˡ; x∙y⁻¹≈ε⇒x≈y)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-zero)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-lower; ∣∣≤-upper; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Field.Properties F using (-‿anti-≤)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ-+; Σ--; Σ-zero)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Exchange.Base using (StablyLinkedAt)
open import UAT.Exchange.Box F L using (Points; box-linked)
open import UAT.Exchange.CategoricalStatements using (poolₜ)
open import UAT.Exchange.Restated
open import UAT.Exchange.RestatedProofs using (agree-at; factor; factor-only; linked-generates)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.Embedder F L using (CoversBox)
open import UAT.Pairs.RatioStatements F L
open import UAT.Pairs.Ratio F L using (to-lists; from-lists)
import UAT.Pairs.RatioFail
open import UAT.Pairs.StableChain F L using (joined-stable)
open import UAT.Pairs.StableStatements F L using (Defect; Filled; intercept; slope)
open import UAT.Pairs.Tuples F L using (TupleBox; tuples-linked)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  +M : CommutativeMonoid a ℓ
  +M = CommutativeRing.+-commutativeMonoid CR

open import Data.Real.Abstract.Solver.Ring CR

private
  -- A box of the statements as a box of UAT.Exchange.Box.
  boxed : ∀ {e} {D : Set e} {d} {tω : D → Point} {l u} → Covers d tω l u → CoversBox d 0 tω tω l u
  boxed cov = record
    { section = Covers.section cov ; attains = Covers.attains cov ; modulus = λ n → n
    ; continuous = λ _ _ _ _ _ _ _ () ; sufficient = λ _ _ _ _ _ _ () }

module _ {e t} {D : Set e} {Θ : Set t} (s : Θ → D → A) where

  -- Θ → Θ → A with pointwise addition.
  Ratios : CommutativeMonoid (t ⊔ˡ a) (t ⊔ˡ ℓ)
  Ratios = Pointwise.commutativeMonoid Θ (Pointwise.commutativeMonoid Θ +M)

  ratio₁ : Func (≡ₚ.setoid D) (CommutativeMonoid.setoid Ratios)
  ratio₁ = record
    { to   = λ x θ₀ θ₁ → s θ₀ x - s θ₁ x
    ; cong = λ e θ₀ θ₁ → reflexive (≡.cong (λ x → s θ₀ x - s θ₁ x) e)
    }

  -- The pool of ratio₁ is the ratios of the data set.
  pool-ratio : ∀ xs θ₀ θ₁ → poolₜ (≡ₚ.setoid D) Ratios ratio₁ xs θ₀ θ₁ ≈ (sumᴸ (s θ₀) xs - sumᴸ (s θ₁) xs)
  pool-ratio []       θ₀ θ₁ = sym (-‿inverseʳ 0#)
  pool-ratio (x ∷ xs) θ₀ θ₁ = trans (+-cong refl (pool-ratio xs θ₀ θ₁))
    (solve 4 (λ p q u v → (p :- q) :+ (u :- v) := (p :+ u) :- (q :+ v)) refl
       (s θ₀ x) (s θ₁ x) (sumᴸ (s θ₀) xs) (sumᴸ (s θ₁) xs))

  private
    cancel : LeftCancellative (CommutativeMonoid._≈_ Ratios) (CommutativeMonoid._∙_ Ratios)
    cancel x y z h θ₀ θ₁ = ∙-cancelˡ (x θ₀ θ₁) (y θ₀ θ₁) (z θ₀ θ₁) (h θ₀ θ₁)

  module _ (d : ℕ) (tω : D → Point) where

    embedder : Func (≡ₚ.setoid D) (CommutativeMonoid.setoid (Points d))
    embedder = record { to = tω ; cong = λ e i _ → reflexive (≡.cong (λ x → tω x i) e) }

    private
      Agreeˢ = Agree (≡ₚ.setoid D) (Points d) embedder Ratios ratio₁

    agreement : ∀ N → Sufficient s d tω N → Agreeˢ N
    agreement N suff xs ys lx ly e θ₀ θ₁ =
      trans (pool-ratio xs θ₀ θ₁) (trans (to-lists s d tω N suff xs ys lx ly e θ₀ θ₁) (sym (pool-ratio ys θ₀ θ₁)))

    sufficiency : ∀ N → Agreeˢ N → Sufficient s d tω N
    sufficiency N agree = from-lists s d tω N λ xs ys lx ly e θ₀ θ₁ →
      trans (sym (pool-ratio xs θ₀ θ₁)) (trans (agree xs ys lx ly e θ₀ θ₁) (pool-ratio ys θ₀ θ₁))

    --------------------------------------------------------------------
    -- Statements

    Factorised : Set (a ⊔ˡ ℓ ⊔ˡ e ⊔ˡ t)
    Factorised = UniqueFactor (≡ₚ.setoid D) (Points d) embedder Ratios ratio₁

    BoxGenerates : ∀ r → Set _
    BoxGenerates r = ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → Covers d tω l u → JoinedToBox d tω l u →
      Generates (Points d) tω 2 r

    BoxFactor : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    BoxFactor = ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → Covers d tω l u → JoinedToBox d tω l u →
      Sufficient s d tω 2 → Factorised

    OneSizeFactor : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    OneSizeFactor = ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → Covers d tω l u → JoinedToBox d tω l u →
      ∀ {M} → 2 ≤ℕ M → Sufficient s d tω M → Factorised

    TupleFactor : ∀ m → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    TupleFactor m = 1 ≤ℕ m → ∀ l u → TupleBox d tω m l u →
      ∀ {M} → (m ℕ.+ m) ≤ℕ M → Sufficient s d tω M → Factorised

    FactorSizes : Set (a ⊔ˡ ℓ ⊔ˡ e ⊔ˡ t)
    FactorSizes = Factorised → ∀ N → Sufficient s d tω N

    --------------------------------------------------------------------
    -- Proofs

    private
      factorise = factor (≡ₚ.setoid D) (Points d) embedder Ratios ratio₁ cancel

    box-generates : ∀ r → BoxGenerates r
    box-generates r l u l≤u cov joined =
      linked-generates (Points d) tω r 2 (box-linked d tω l u l≤u (boxed cov) joined)

    one-size-factor : OneSizeFactor
    one-size-factor l u l≤u cov joined {M} 2≤M suff =
      factorise 2≤M (box-linked d tω l u l≤u (boxed cov) joined) (agreement M suff)

    box-factor : BoxFactor
    box-factor l u l≤u cov joined = one-size-factor l u l≤u cov joined ℕP.≤-refl

    tuple-factor : ∀ m → TupleFactor m
    tuple-factor m 1≤m l u box {M} 2m≤M suff =
      factorise 2m≤M (tuples-linked d tω m 1≤m l u box) (agreement M suff)

    factor-sizes : FactorSizes
    factor-sizes (h , commutes , _) N =
      sufficiency N (factor-only (≡ₚ.setoid D) (Points d) embedder Ratios ratio₁ h commutes N)

    -- The statements of UAT.Pairs.Ratio, without the homomorphism: linked
    -- pools and one size K ≥ k are enough.
    private
      sizes : ∀ {k K} → k ≤ℕ K → (∀ n → StablyLinkedAt (Points d) tω k n) → Sufficient s d tω K →
        ∀ N → Sufficient s d tω N
      sizes {K = K} k≤K linked suff N = sufficiency N
        (agree-at (≡ₚ.setoid D) (Points d) embedder Ratios ratio₁ cancel k≤K (linked N) (agreement K suff))

    box-sizes′ : BoxSizes s d tω
    box-sizes′ l u l≤u cov joined = sizes ℕP.≤-refl (box-linked d tω l u l≤u (boxed cov) joined)

    one-size′ : OneSize s d tω
    one-size′ l u l≤u cov joined 2≤M = sizes 2≤M (box-linked d tω l u l≤u (boxed cov) joined)

    tuple-sizes′ : ∀ m → TupleSizes s d tω m
    tuple-sizes′ m 1≤m l u box 2m≤M = sizes 2m≤M (tuples-linked d tω m 1≤m l u box)

  ----------------------------------------------------------------------
  -- (5)  The ratios are linear

  module _ (d′ : ℕ) (tω : D → Point) (θ₀ : Θ) where

    private
      d : ℕ
      d = suc d′

    LinearRatios : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
    LinearRatios = IsArchimedean → ∀ l u → (∀ i → i <ℕ d → l i < u i) → Covers d tω l u →
      (∀ θ → Σ[ B ∈ A ] (∀ x → _∈ᴮ[_,_] {d} (tω x) l u → ∣ s θ x - s θ₀ x ∣ ≤ B)) →
      JoinedToBox d tω l u → Sufficient s d tω 2 →
      Σ[ c ∈ (Θ → A) ] Σ[ w ∈ (Θ → Point) ]
        ((∀ θ x → (s θ x - s θ₀ x) ≈ (c θ + (Σ[< d ] (λ i → w θ i * tω x i)))) ×
         (∀ θ xs → (sumᴸ (s θ) xs - sumᴸ (s θ₀) xs) ≈
                   ((fromℕ (length xs) * c θ) + (Σ[< d ] (λ i → w θ i * sumᴸ (λ x → tω x i) xs)))))

    private
      -- A linear function of the embedding and the size pools.
      pooled-linear : ∀ (f : D → A) c (w : Point) → (∀ x → f x ≈ (c + (Σ[< d ] (λ i → w i * tω x i)))) →
        ∀ xs → sumᴸ f xs ≈ ((fromℕ (length xs) * c) + (Σ[< d ] (λ i → w i * sumᴸ (λ x → tω x i) xs)))
      pooled-linear f c w at []       =
        sym (trans (+-cong (trans (*-cong fromℕ-zero refl) (zeroˡ c))
                           (trans (Σ-cong d (λ i → zeroʳ (w i))) (Σ-zero d))) (+-identityʳ 0#))
      pooled-linear f c w at (x ∷ xs) =
        trans (+-cong (at x) (pooled-linear f c w at xs))
        (trans (solve 4 (λ c n p q → (c :+ p) :+ (n :* c :+ q) := (con (+ 1) :+ n) :* c :+ (p :+ q)) refl _ _ _ _)
               (+-cong refl (sym (trans (Σ-cong d (λ i → distribˡ (w i) (tω x i) _)) (Σ-+ _ _ d)))))

      zero-bound : ∀ {x c} → ∣ x ∣ ≤ (c * 0#) → x ≈ 0#
      zero-bound {x} {c} h = ≤-antisym (≤-respʳ-≈ (zeroʳ c) (∣∣≤-lower h))
        (≤-respˡ-≈ -0#≈0# (≤-respʳ-≈ (-‿involutive x)
          (-‿anti-≤ (≤-respʳ-≈ (zeroʳ c) (∣∣≤-upper h)))))
        where
        open import Algebra.Properties.Ring (record { isRing = isRing }) using (-0#≈0#; -‿involutive)

    linear-ratios : LinearRatios
    linear-ratios arch l u l<u cov bounded joined suff =
      c , w , single , λ θ xs → trans (sym (split θ xs))
        (pooled-linear (λ x → s θ x - s θ₀ x) (c θ) (w θ) (single θ) xs)
      where
      fill : ∀ θ → Filled d′ tω (λ x → s θ x - s θ₀ x) l u
      fill θ = record { section = Covers.section cov ; attains = Covers.attains cov }

      c : Θ → A
      c θ = intercept d′ tω _ l u l<u (fill θ)

      w : Θ → Point
      w θ = slope d′ tω _ l u l<u (fill θ)

      split : ∀ θ xs → sumᴸ (λ x → s θ x - s θ₀ x) xs ≈ (sumᴸ (s θ) xs - sumᴸ (s θ₀) xs)
      split θ []       = sym (-‿inverseʳ 0#)
      split θ (x ∷ xs) = trans (+-cong refl (split θ xs))
        (solve 4 (λ p q u v → (p :- q) :+ (u :- v) := (p :+ u) :- (q :+ v)) refl _ _ _ _)

      -- Sufficiency on pairs is a defect of 0 on pairs.
      defect : ∀ θ → Defect d tω (λ x → s θ x - s θ₀ x) 2 0#
      defect θ xs ys equal = ≈0⇒∣∣≤ (trans (+-cong
        (trans (Σ-- (λ n → s θ (xs n)) (λ n → s θ₀ (xs n)) 2)
          (trans (suff xs ys equal θ θ₀) (sym (Σ-- (λ n → s θ (ys n)) (λ n → s θ₀ (ys n)) 2)))) refl) (-‿inverseʳ _)) ≤-refl

      -- The stable theorem with defect 0.
      single : ∀ θ x → (s θ x - s θ₀ x) ≈ (c θ + (Σ[< d ] (λ i → w θ i * tω x i)))
      single θ x = x∙y⁻¹≈ε⇒x≈y _ _ (zero-bound
        (joined-stable d′ tω _ l u l<u (fill θ) arch 0# (defect θ) (proj₁ (bounded θ)) (proj₂ (bounded θ)) joined x))

----------------------------------------------------------------------
-- (6)  Pairs can fail

module _ {exp : Op₁ A} (N : IsNaturalExp F exp)
         {t} {Θ : Set t} (c η₁ η₂ : Θ → A) (h : A → A) where

  open UAT.Pairs.RatioFail F L N using (exp-small-sizes; exp-large-sizes)

  private
    s : Θ → A → A
    s = quadratic c η₁ η₂ h

  ExpNotLinked : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₂ ⊔ˡ t)
  ExpNotLinked = ∀ la lb → exp la ≈ (1# + 1#) → exp lb ≈ (((1# + 1#) + (1# + 1#)) + 1#) →
    ∀ θ₀ θ₁ → η₂ θ₀ # η₂ θ₁ → ∀ n → ¬ StablyLinkedAt (Points 2) (expEmbed exp) 2 (3 ℕ.+ n)

  -- Linked pairs would, by the algebra, give sufficiency at size 3 + n.
  exp-not-linked : ExpNotLinked
  exp-not-linked la lb ea eb θ₀ θ₁ apart n linked =
    proj₂ (exp-large-sizes c η₁ η₂ h la lb ea eb θ₀ θ₁ apart n)
      (sufficiency s 2 (expEmbed exp) (3 ℕ.+ n)
        (agree-at (≡ₚ.setoid A) (Points 2) (embedder s 2 (expEmbed exp)) (Ratios s) (ratio₁ s)
          (λ x y z p θ θ′ → ∙-cancelˡ (x θ θ′) (y θ θ′) (z θ θ′) (p θ θ′))
          ℕP.≤-refl linked (agreement s 2 (expEmbed exp) 2 (proj₂ (exp-small-sizes c η₁ η₂ h)))))
