{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An embedder sufficient on sets of size 2 determines an affine
-- statistic.  This is the embedder half of the PAIRS theorem
-- (Wehenkel, Kagan, Heinrich and Pollard, 2026).  The statistical half,
-- that tstar ≈ M · tω + b gives equal posteriors at every sample size,
-- is qbs's Inference.PairsTheorem.  The two are joined in the library
-- stats/ (Stats.Pairs.Theorem); this one does not depend on qbs.
--
-- D is a type of data, with no structure; tω : D → Aᵈ is the embedder
-- and tstar : D → Aᵏ the statistic.  The hypotheses (records below) are
-- that the image of tω is a box, that tstar is uniformly continuous in
-- tω, and that sums of two embeddings determine the sums of the two
-- statistics.
--
--   single-sufficient       size 1 follows from size 2 (x₁ = x₂), so it
--                           is not a separate hypothesis
--   embedder-affine         tstar x j ≈ β j + Σᵢ<d M j i · tω x i
--   embedder-sum-sufficient equal Σₙ<N tω xₙ gives equal Σₙ<N tstar xₙ,
--                           for every N
--   linear-continuous       a linear combination Σⱼ<k eⱼ · tstar x j is again
--                           uniformly continuous in tω, with a modulus
--   embedder-affine-on-box  the image need only CONTAIN the box: then
--                           tstar is affine in tω on the data that tω
--                           sends into it.  UAT.Pairs.Connected carries
--                           this to all data joined to the box by chains
--                           of small steps
--
-- Sufficiency at every size N, without the affine form, needs no
-- continuity (UAT.Pairs.Sizes).
--
-- Route: g y = tstar (s y), for a section s of tω over the box,
-- satisfies the pair condition of UAT.Pairs.Affine.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Embedder
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣-cong; ∣∣≤-resp-≈; ∣*∣≤)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-+; Σ--; Σ-*ˡ; Σ-*ʳ; Σ-swap; Σ-∣∣≤; Σ-mono<)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; bound-ℕ)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)

open import UAT.Base F L using (Point; _∈ᴮ[_,_]; IsUniformlyContinuousᴮ)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import UAT.Pairs.Affine F L using (PairConditionᵛ; pair⇒affineᵛ)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

module _ {e} {D : Set e} (d k : ℕ) (tω tstar : D → Point) where

  ----------------------------------------------------------------------
  -- Statements

  -- Sufficiency on sets of size 2: the sum of two embeddings
  -- (coordinates i < d) determines the sum of the two statistics
  -- (coordinates j < k).
  PairSufficient : Set (ℓ ⊔ˡ e)
  PairSufficient = ∀ x₁ x₂ x₁′ x₂′ →
    (∀ i → i <ℕ d → (tω x₁ i + tω x₂ i) ≈ (tω x₁′ i + tω x₂′ i)) →
    ∀ j → j <ℕ k → (tstar x₁ j + tstar x₂ j) ≈ (tstar x₁′ j + tstar x₂′ j)

  -- The hypotheses other than where the embeddings lie.
  record CoversBox (l u : Point) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e) where
    field
      -- Every point of the box is an embedding: a section of tω.  Its
      -- values off the box are never looked at.
      section    : Point → D
      attains    : ∀ y → _∈ᴮ[_,_] {d} y l u → ∀ i → i <ℕ d → tω (section y) i ≈ y i
      -- On the data sent into the box, tstar is uniformly continuous as
      -- a function of tω, with a modulus, in the ℓ∞ distance on both
      -- sides.  Nothing is asked of tstar on the other data.
      modulus    : ℕ → ℕ
      continuous : ∀ n x x′ → _∈ᴮ[_,_] {d} (tω x) l u → _∈ᴮ[_,_] {d} (tω x′) l u →
                   (∀ i → i <ℕ d → ∣ tω x i - tω x′ i ∣ ≤ 1/[1+ modulus n ]) →
                   ∀ j → j <ℕ k → ∣ tstar x j - tstar x′ j ∣ ≤ 1/[1+ n ]
      -- Sufficiency on sets of size 2.
      sufficient : PairSufficient

  -- The image of tω is the box: it also lies in it.
  record BoxEmbedder (l u : Point) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e) where
    field
      covers : CoversBox l u
      in-box : ∀ x → _∈ᴮ[_,_] {d} (tω x) l u
    open CoversBox covers public

  -- M j i is the coefficient of tω x i in tstar x j; affine on the
  -- data satisfying P.
  AffineOn : ∀ {p} → (D → Set p) → Set (a ⊔ˡ ℓ ⊔ˡ e ⊔ˡ p)
  AffineOn P = Σ[ M ∈ (ℕ → ℕ → A) ] Σ[ β ∈ (ℕ → A) ]
    (∀ x → P x → ∀ j → j <ℕ k → tstar x j ≈ (β j + (Σ[< d ] (λ i → M j i * tω x i))))

  IsAffine : Set (a ⊔ˡ ℓ ⊔ˡ e)
  IsAffine = Σ[ M ∈ (ℕ → ℕ → A) ] Σ[ β ∈ (ℕ → A) ]
    (∀ x j → j <ℕ k → tstar x j ≈ (β j + (Σ[< d ] (λ i → M j i * tω x i))))

  -- Sufficiency at every sample size N.
  SumSufficient : Set (ℓ ⊔ˡ e)
  SumSufficient = ∀ N (xs ys : ℕ → D) →
    (∀ i → i <ℕ d → (Σ[< N ] (λ n → tω (xs n) i)) ≈ (Σ[< N ] (λ n → tω (ys n) i))) →
    ∀ j → j <ℕ k → (Σ[< N ] (λ n → tstar (xs n) j)) ≈ (Σ[< N ] (λ n → tstar (ys n) j))

  -- tstar is uniformly continuous as a function of tω.
  ContinuousIn : (ℕ → ℕ) → Set (ℓ₃ ⊔ˡ e)
  ContinuousIn ω = ∀ n x x′ → (∀ i → i <ℕ d → ∣ tω x i - tω x′ i ∣ ≤ 1/[1+ ω n ]) →
                   ∀ j → j <ℕ k → ∣ tstar x j - tstar x′ j ∣ ≤ 1/[1+ n ]

  ----------------------------------------------------------------------
  -- Proofs

  linear-continuous : IsArchimedean → ∀ {ω} → ContinuousIn ω → (c : ℕ → A) → Σ[ ω′ ∈ (ℕ → ℕ) ]
    (∀ n x x′ → (∀ i → i <ℕ d → ∣ tω x i - tω x′ i ∣ ≤ 1/[1+ ω′ n ]) →
      ∣ (Σ[< k ] (λ j → c j * tstar x j)) - (Σ[< k ] (λ j → c j * tstar x′ j)) ∣ ≤ 1/[1+ n ])
  linear-continuous arch {ω} cont c = (λ n → ω (n ⊗ B)) , est
    where
    C : A
    C = Σ[< k ] (λ j → ∣ c j ∣)

    B : ℕ
    B = proj₁ (bound-ℕ arch C)

    est : ∀ n x x′ → (∀ i → i <ℕ d → ∣ tω x i - tω x′ i ∣ ≤ 1/[1+ ω (n ⊗ B) ]) →
      ∣ (Σ[< k ] (λ j → c j * tstar x j)) - (Σ[< k ] (λ j → c j * tstar x′ j)) ∣ ≤ 1/[1+ n ]
    est n x x′ close =
      ∣∣≤-resp-≈ (trans (Σ-cong k (λ j → solve 3 (λ c p q → c :* (p :- q) := c :* p :- c :* q) refl
                                             (c j) (tstar x j) (tstar x′ j)))
                        (Σ-- (λ j → c j * tstar x j) (λ j → c j * tstar x′ j) k))
      (≤-trans (Σ-∣∣≤ (λ j → c j * (tstar x j - tstar x′ j)) k)
      (≤-trans (Σ-mono< k (λ j j<k → ∣*∣≤ (≤-refl {∣ c j ∣}) (cont (n ⊗ B) x x′ close j j<k)))
      (≤-respˡ-≈ (sym (Σ-*ʳ 1/[1+ n ⊗ B ] (λ j → ∣ c j ∣) k))
        (*1/[1+]-⊗≤ B n (proj₂ (bound-ℕ arch C))))))

  -- Sufficiency at size 1.
  single-sufficient : PairSufficient → ∀ x x′ → (∀ i → i <ℕ d → tω x i ≈ tω x′ i) →
                      ∀ j → j <ℕ k → tstar x j ≈ tstar x′ j
  single-sufficient suff x x′ same j j<k =
    trans (sym (halve (tstar x j)))
          (trans (*-cong refl (suff x x x′ x′ (λ i i<d → +-cong (same i i<d) (same i i<d)) j j<k))
                 (halve (tstar x′ j)))
    where
    ½ : A
    ½ = 1/[1+ 1 ]

    halve : ∀ t → (½ * (t + t)) ≈ t
    halve t =
      trans (solve 2 (λ h t → h :* (t :+ t) := ((con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* h) :* t)
                   refl ½ t)
      (trans (*-cong (1/[1+]-inverse 1) refl) (*-identityˡ t))

  -- The section sends the box into the box.
  section-in-box : ∀ {l u} (cov : CoversBox l u) y → _∈ᴮ[_,_] {d} y l u →
                   _∈ᴮ[_,_] {d} (tω (CoversBox.section cov y)) l u
  section-in-box cov y y∈ i i<d = mk∈ (≤-respʳ-≈ (sym (attains y y∈ i i<d)) (_∈[_,_].lo (y∈ i i<d)))
                                      (≤-respˡ-≈ (sym (attains y y∈ i i<d)) (_∈[_,_].hi (y∈ i i<d)))
    where open CoversBox cov

  -- Affine in the embedding wherever the embedding is in the box.
  embedder-affine-on-box : IsArchimedean → ∀ l u → (∀ i → i <ℕ d → l i < u i) →
    CoversBox l u → AffineOn (λ x → _∈ᴮ[_,_] {d} (tω x) l u)
  embedder-affine-on-box arch l u l<u cov = M , β , on-data
    where
    open CoversBox cov

    g : Point → Point
    g y = tstar (section y)

    g-uc : ∀ j → j <ℕ k → IsUniformlyContinuousᴮ d l u (λ y → g y j)
    g-uc j j<k = record
      { ω   = modulus
      ; est = λ n y y′ y∈ y′∈ close →
          continuous n (section y) (section y′) (section-in-box cov y y∈) (section-in-box cov y′ y′∈)
            (λ i i<d → ≤-respˡ-≈ (∣∣-cong (+-cong (sym (attains y y∈ i i<d))
                                                    (-‿cong (sym (attains y′ y′∈ i i<d)))))
                                 (close i i<d))
            j j<k
      }

    g-pair : PairConditionᵛ d k l u g
    g-pair y₁ y₂ z₁ z₂ y₁∈ y₂∈ z₁∈ z₂∈ same =
      sufficient (section y₁) (section y₂) (section z₁) (section z₂) (λ i i<d →
        trans (+-cong (attains y₁ y₁∈ i i<d) (attains y₂ y₂∈ i i<d))
        (trans (same i i<d)
               (sym (+-cong (attains z₁ z₁∈ i i<d) (attains z₂ z₂∈ i i<d)))))

    aff = pair⇒affineᵛ arch d k l u l<u g g-uc g-pair

    M : ℕ → ℕ → A
    M = proj₁ aff

    β : ℕ → A
    β = proj₁ (proj₂ aff)

    on-data : ∀ x → _∈ᴮ[_,_] {d} (tω x) l u → ∀ j → j <ℕ k →
              tstar x j ≈ (β j + (Σ[< d ] (λ i → M j i * tω x i)))
    on-data x x∈ j j<k =
      trans (single-sufficient sufficient x (section (tω x))
               (λ i i<d → sym (attains (tω x) x∈ i i<d)) j j<k)
            (proj₂ (proj₂ aff) (tω x) x∈ j j<k)

  -- The image of tω is the box.
  embedder-affine : IsArchimedean → ∀ l u → (∀ i → i <ℕ d → l i < u i) →
    BoxEmbedder l u → IsAffine
  embedder-affine arch l u l<u emb = proj₁ aff , proj₁ (proj₂ aff) , λ x → proj₂ (proj₂ aff) x (in-box x)
    where
    open BoxEmbedder emb
    aff = embedder-affine-on-box arch l u l<u covers

  -- An affine statistic has sums determined by the sums of embeddings.
  affine⇒sum-sufficient : IsAffine → SumSufficient
  affine⇒sum-sufficient (M , β , aff) N xs ys same j j<k =
    trans (expand xs)
    (trans (+-cong refl (Σ-cong< d (λ i i<d → *-cong refl (same i i<d))))
           (sym (expand ys)))
    where
    expand : ∀ zs → (Σ[< N ] (λ n → tstar (zs n) j))
                    ≈ ((Σ[< N ] (λ _ → β j))
                       + (Σ[< d ] (λ i → M j i * (Σ[< N ] (λ n → tω (zs n) i)))))
    expand zs =
      trans (Σ-cong N (λ n → aff (zs n) j j<k))
      (trans (Σ-+ (λ _ → β j) (λ n → Σ[< d ] (λ i → M j i * tω (zs n) i)) N)
             (+-cong refl
               (trans (Σ-swap (λ n i → M j i * tω (zs n) i) N d)
                      (Σ-cong d (λ i → Σ-*ˡ (M j i) (λ n → tω (zs n) i) N)))))

  embedder-sum-sufficient : IsArchimedean → ∀ l u → (∀ i → i <ℕ d → l i < u i) →
    BoxEmbedder l u → SumSufficient
  embedder-sum-sufficient arch l u l<u emb =
    affine⇒sum-sufficient (embedder-affine arch l u l<u emb)
