{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Stability on a box (UAT.Pairs.StableStatements, B4): if the
-- embeddings fill a box of dimension d and sets of size 2 with equal
-- pools have sums of f within δ, then on the box f is within (2d − 1) δ
-- of intercept + ⟨ slope , tω ⟩.
--
--   edge-stable   the error is at most δ on every edge at the lower corner
--   box-stable    BoxStable
--
-- Route.  The error e = f − (intercept + ⟨ slope , tω ⟩) has the same
-- pair defect as f and vanishes at the corner and its neighbours, so it
-- is at most δ on the edges (UAT.Pairs.StableInterval).  Let y be in
-- the box and y⁽ʲ⁾ agree with y below the coordinate j and with the
-- corner from j on.  Then y⁽ʲ⁺¹⁾ and the corner have the pool of y⁽ʲ⁾
-- and a point of the edge j, so each coordinate adds at most 2δ, the
-- first only δ.  The last step takes any datum at y, not only the
-- section's.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.StableBox
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; _≢_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-zero)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; x≤∣x∣; -x≤∣x∣; 0≤∣x∣; ∣∣≤-intro; ∣∣≤-resp-≈; ∣+∣≤; ∣*∣≤; ∣-x∣≈∣x∣; 0≤bound)
open import Data.Real.Abstract.Field.Properties F
  using (_⁻¹[_]; ⁻¹-inverseˡ; -‿anti-≤; x≤x+y)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong<; Σ-+; Σ-∣∣≤; Σ-mono<; δ; Σ-δ; δ-refl; δ-≢)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Pairs.StableStatements F L
open import UAT.Pairs.StableDefect F L using (defect⇒pairs; residual-pairs)
open import UAT.Pairs.StableInterval F L using (segment-stable)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Points differing in one coordinate

put-case : ∀ {p} (Q : A → Set p) y i v j → (i ≡ j → Q v) → (i ≢ j → Q (y j)) → Q (put y i v j)
put-case Q y i v j = go (i ℕP.≟ j)
  where
  go : (dec : Dec (i ≡ j)) → (i ≡ j → Q v) → (i ≢ j → Q (y j)) → Q (choose dec v (y j))
  go (yes i≡j) at other = at i≡j
  go (no i≢j)  at other = other i≢j

put-at : ∀ y i v → put y i v i ≈ v
put-at y i v = put-case (_≈ v) y i v i (λ _ → refl) (λ i≢i → ⊥-elim (i≢i ≡.refl))

put-other : ∀ y i v j → i ≢ j → put y i v j ≈ y j
put-other y i v j i≢j = put-case (_≈ y j) y i v j (λ i≡j → ⊥-elim (i≢j i≡j)) (λ _ → refl)

-- y below the coordinate j, l from j on.
mix : (l : Point) → ℕ → Point → Point
mix l zero    y = l
mix l (suc j) y = put (mix l j y) j (y j)

mix-beyond : ∀ l y j k → j ≤ℕ k → mix l j y k ≈ l k
mix-beyond l y zero    k _   = refl
mix-beyond l y (suc j) k j<k =
  trans (put-other (mix l j y) j (y j) k (ℕP.<⇒≢ j<k)) (mix-beyond l y j k (ℕP.<⇒≤ j<k))

mix-below : ∀ l y j k → k <ℕ j → mix l j y k ≈ y k
mix-below l y (suc j) k (s≤s k≤j) =
  put-case (_≈ y k) (mix l j y) j (y j) k
    (λ j≡k → reflexive≈ (≡.cong y j≡k))
    (λ j≢k → mix-below l y j k (ℕP.≤∧≢⇒< k≤j (λ k≡j → j≢k (≡.sym k≡j))))
  where
  reflexive≈ : ∀ {s t} → s ≡ t → s ≈ t
  reflexive≈ ≡.refl = refl

------------------------------------------------------------------------
-- The box

module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Point) (f : D → A)
         (l u : Point) (l<u : ∀ i → i <ℕ suc d′ → l i < u i) (fill : Filled d′ tω f l u) where

  open Filled fill

  private
    d : ℕ
    d = suc d′

    x₀ : D
    x₀ = corner d′ tω f l u l<u fill

    xᵢ : ℕ → D
    xᵢ = neighbour d′ tω f l u l<u fill

    w : Point
    w = slope d′ tω f l u l<u fill

    c : A
    c = intercept d′ tω f l u l<u fill

    r : D → A
    r = residual d tω f c w

    Box : Point → Set ℓ₃
    Box y = _∈ᴮ[_,_] {d} y l u

    S : Point → A
    S y = Σ[< d ] (λ i → w i * y i)

  slope-width : ∀ i → i <ℕ d → (w i * (u i - l i)) ≈ (f (xᵢ i) - f x₀)
  slope-width i i<d = go (i ℕP.<? d)
    where
    go : (dec : Dec (i <ℕ d)) → (slope-at d′ tω f l u l<u fill i dec * (u i - l i)) ≈ (f (xᵢ i) - f x₀)
    go (yes p) = trans (*-assoc _ _ _)
                 (trans (*-cong refl (⁻¹-inverseˡ (width#0 d′ tω f l u l<u fill i p))) (*-identityʳ _))
    go (no ¬p) = ⊥-elim (¬p i<d)

  -- The slope, intercept and residual in forms that a user with its own
  -- operations (finite tests over qbs's signed values) can rebuild.
  slope-inverse : ∀ i → i <ℕ d → ∀ v → ((u i - l i) * v) ≈ 1# → w i ≈ (v * (f (xᵢ i) - f x₀))
  slope-inverse i i<d v inverse =
    trans (sym (*-identityʳ (w i)))
    (trans (*-cong refl (sym inverse))
    (trans (sym (*-assoc (w i) (u i - l i) v))
    (trans (*-cong (slope-width i i<d) refl) (*-comm _ v))))

  intercept-with : ∀ (m : Point) → (∀ i → i <ℕ d → m i ≈ w i) → c ≈ (f x₀ - (Σ[< d ] (λ i → l i * m i)))
  intercept-with m values =
    +-cong refl (-‿cong (Σ-cong< d (λ i i<d → trans (*-comm (w i) (l i)) (*-cong refl (sym (values i i<d))))))

  residual-with : ∀ a₀ (m : Point) → a₀ ≈ c → (∀ i → i <ℕ d → m i ≈ w i) → ∀ x →
    r x ≈ (f x - (a₀ + (Σ[< d ] (λ i → m i * tω x i))))
  residual-with a₀ m a₀-value values x =
    +-cong refl (-‿cong (+-cong (sym a₀-value) (Σ-cong< d (λ i i<d → *-cong (sym (values i i<d)) refl))))

  l∈ : Box l
  l∈ i i<d = mk∈ ≤-refl (<⇒≤ (l<u i i<d))

  put-∈ : ∀ {y} i v → Box y → (i <ℕ d → v ∈[ l i , u i ]) → Box (put y i v)
  put-∈ {y} i v y∈ v∈ j j<d = put-case (_∈[ l j , u j ]) y i v j
    (λ i≡j → ≡.subst (λ k → v ∈[ l k , u k ]) i≡j (v∈ (≡.subst (_<ℕ d) (≡.sym i≡j) j<d)))
    (λ _ → y∈ j j<d)

  -- A datum with its embedding at a point of the box is sent into the box.
  at-box : ∀ {y} x → Box y → (∀ i → i <ℕ d → tω x i ≈ y i) → InBox d′ tω f l u x
  at-box x y∈ at i i<d = mk∈ (≤-respʳ-≈ (sym (at i i<d)) (_∈[_,_].lo (y∈ i i<d)))
                             (≤-respˡ-≈ (sym (at i i<d)) (_∈[_,_].hi (y∈ i i<d)))

  private
    hits : ∀ y → Box y → InBox d′ tω f l u (section y)
    hits y y∈ = at-box (section y) y∈ (attains y y∈)

  S-put : ∀ i v → i <ℕ d → S (put l i v) ≈ (S l + (w i * (v - l i)))
  S-put i v i<d =
    trans (Σ-cong< d (λ j _ → term j))
    (trans (Σ-+ (λ j → w j * l j) (λ j → δ i j * (w j * (v - l i))) d)
           (+-cong refl (Σ-δ d i (λ j → w j * (v - l i)) i<d)))
    where
    coordinate : ∀ j → put l i v j ≈ (l j + (δ i j * (v - l i)))
    coordinate j = put-case (_≈ (l j + (δ i j * (v - l i)))) l i v j
      (λ i≡j → ≡.subst (λ k → v ≈ (l k + (δ i k * (v - l i)))) i≡j
        (sym (trans (+-cong refl (trans (*-cong (δ-refl i) refl) (*-identityˡ _)))
                    (solve 2 (λ v l → l :+ (v :- l) := v) refl v (l i)))))
      (λ i≢j → sym (trans (+-cong refl (trans (*-cong (δ-≢ i≢j) refl) (zeroˡ _))) (+-identityʳ _)))

    term : ∀ j → (w j * put l i v j) ≈ ((w j * l j) + (δ i j * (w j * (v - l i))))
    term j = trans (*-cong refl (coordinate j))
      (solve 4 (λ w l t h → w :* (l :+ t :* h) := w :* l :+ t :* (w :* h)) refl (w j) (l j) (δ i j) (v - l i))

  r-corner : r x₀ ≈ 0#
  r-corner = trans (+-cong refl (-‿cong (+-cong refl (Σ-cong< d (λ i i<d → *-cong refl (attains l l∈ i i<d))))))
                   (solve 2 (λ v s → v :- ((v :- s) :+ s) := con (+ 0)) refl (f x₀) (S l))

  r-neighbour : ∀ i → i <ℕ d → r (xᵢ i) ≈ 0#
  r-neighbour i i<d =
    trans (+-cong refl (-‿cong (+-cong refl
            (trans (Σ-cong< d (λ j j<d → *-cong refl (attains _ far∈ j j<d)))
            (trans (S-put i (u i) i<d) (+-cong refl (slope-width i i<d)))))))
          (solve 3 (λ v v₀ s → v :- ((v₀ :- s) :+ (s :+ (v :- v₀))) := con (+ 0)) refl (f (xᵢ i)) (f x₀) (S l))
    where
    far∈ : Box (put l i (u i))
    far∈ = put-∈ i (u i) l∈ (λ i<d → mk∈ (<⇒≤ (l<u i i<d)) ≤-refl)

  module _ (arch : IsArchimedean) (η : A) (defect : Defect d tω f 2 η)
           (B : A) (bounded : ∀ x → InBox d′ tω f l u x → ∣ f x ∣ ≤ B) where

    r-pairs : PairDefect d tω r η
    r-pairs = residual-pairs d tω f η c w (defect⇒pairs d tω f η defect)

    0≤η : 0# ≤ η
    0≤η = 0≤bound (r-pairs x₀ x₀ x₀ x₀ (λ _ _ → refl))

    private
      M : A
      M = B + (∣ c ∣ + (Σ[< d ] (λ i → ∣ w i ∣ * (∣ l i ∣ + ∣ u i ∣))))

      r-bounded : ∀ x → InBox d′ tω f l u x → ∣ r x ∣ ≤ M
      r-bounded x x∈ = ∣+∣≤ (bounded x x∈)
        (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ _)) (∣+∣≤ ≤-refl
          (≤-trans (Σ-∣∣≤ (λ i → w i * tω x i) d)
                   (Σ-mono< d (λ i i<d → ∣*∣≤ ≤-refl (size i i<d))))))
        where
        size : ∀ i → i <ℕ d → ∣ tω x i ∣ ≤ (∣ l i ∣ + ∣ u i ∣)
        size i i<d = ∣∣≤-intro
          (≤-trans (_∈[_,_].hi (x∈ i i<d))
            (≤-trans (x≤∣x∣ (u i))
              (≤-respʳ-≈ (+-comm _ _) (x≤x+y (0≤∣x∣ (l i))))))
          (≤-trans (-‿anti-≤ (_∈[_,_].lo (x∈ i i<d)))
            (≤-trans (-x≤∣x∣ (l i)) (x≤x+y (0≤∣x∣ (u i)))))

    -- The data with all coordinates but i at the corner.
    Edge : ℕ → D → Set (ℓ ⊔ˡ ℓ₃)
    Edge i x = (∀ j → j <ℕ d → i ≢ j → tω x j ≈ l j) × InBox d′ tω f l u x

    on-edge : ∀ i v → i <ℕ d → v ∈[ l i , u i ] → Edge i (section (put l i v))
    on-edge i v i<d v∈ =
      (λ j j<d i≢j → trans (attains _ p∈ j j<d) (put-other l i v j i≢j)) , hits _ p∈
      where
      p∈ : Box (put l i v)
      p∈ = put-∈ i v l∈ (λ _ → v∈)

    edge-stable : ∀ i → i <ℕ d → ∀ x → Edge i x → ∣ r x ∣ ≤ η
    edge-stable i i<d = segment-stable arch segment (λ x Px → r-bounded x (proj₂ Px))
      where
      far∈ : u i ∈[ l i , u i ]
      far∈ = mk∈ (<⇒≤ (l<u i i<d)) ≤-refl

      segment : Segment (λ x → tω x i) r (Edge i) (l i) (u i) η
      segment = record
        { within  = λ x Px → proj₂ Px i i<d
        ; section = λ v → section (put l i v)
        ; on      = λ v v∈ → on-edge i v i<d v∈
        ; attains = λ v v∈ → trans (attains _ (put-∈ i v l∈ (λ _ → v∈)) i i<d) (put-at l i v)
        ; x₀      = x₀
        ; x₁      = xᵢ i
        ; P-x₀    = (λ j j<d _ → attains l l∈ j j<d) , hits l l∈
        ; P-x₁    = on-edge i (u i) i<d far∈
        ; s-x₀    = attains l l∈ i i<d
        ; s-x₁    = trans (attains _ (put-∈ i (u i) l∈ (λ _ → far∈)) i i<d) (put-at l i (u i))
        ; g-x₀    = r-corner
        ; g-x₁    = r-neighbour i i<d
        ; pairs   = λ y₁ y₂ z₁ z₂ P₁ P₂ Q₁ Q₂ same → r-pairs y₁ y₂ z₁ z₂ (λ j j<d →
            put-case (λ _ → (tω y₁ j + tω y₂ j) ≈ (tω z₁ j + tω z₂ j)) l i 0# j
              (λ i≡j → ≡.subst (λ k → (tω y₁ k + tω y₂ k) ≈ (tω z₁ k + tω z₂ k)) i≡j same)
              (λ i≢j → trans (+-cong (proj₁ P₁ j j<d i≢j) (proj₁ P₂ j j<d i≢j))
                             (sym (+-cong (proj₁ Q₁ j j<d i≢j) (proj₁ Q₂ j j<d i≢j)))))
        }

    -- The data at y⁽ᵐ⁺¹⁾.
    private
      climb : ∀ y → Box y → ∀ m → m <ℕ d → ∀ x → (∀ k → k <ℕ d → tω x k ≈ mix l (suc m) y k) →
              ∣ r x ∣ ≤ (fromℕ (2 ℕ.* m ℕ.+ 1) * η)

    mix-∈ : ∀ y → Box y → ∀ j → j ≤ℕ d → Box (mix l j y)
    mix-∈ y y∈ zero    _   = l∈
    mix-∈ y y∈ (suc j) j<d = put-∈ j (y j) (mix-∈ y y∈ j (ℕP.<⇒≤ j<d)) (λ _ → y∈ j j<d)

    climb y y∈ zero 0<d x at =
      ≤-respʳ-≈ (sym (trans (*-cong (trans (+-cong refl fromℕ-zero) (+-identityʳ 1#)) refl) (*-identityˡ η)))
        (edge-stable 0 0<d x
          ( (λ k k<d 0≢k → trans (at k k<d) (put-other l 0 (y 0) k 0≢k))
          , at-box x (mix-∈ y y∈ 1 0<d) at ))
    climb y y∈ (suc m) j<d x at =
      ≤-respʳ-≈ (sym count)
        (∣∣≤-resp-≈ (sym split)
          (∣+∣≤ (r-pairs x x₀ p q pools)
                (∣+∣≤ (climb y y∈ m (ℕP.<⇒≤ j<d) p (attains _ p∈))
                      (edge-stable j j<d q (on-edge j (y j) j<d (y∈ j j<d))))))
      where
      j : ℕ
      j = suc m

      p∈ : Box (mix l j y)
      p∈ = mix-∈ y y∈ j (ℕP.<⇒≤ j<d)

      q∈ : Box (put l j (y j))
      q∈ = put-∈ j (y j) l∈ (λ _ → y∈ j j<d)

      p q : D
      p = section (mix l j y)
      q = section (put l j (y j))

      pools : EqualPairs d tω x x₀ p q
      pools k k<d =
        trans (+-cong (at k k<d) (attains l l∈ k k<d))
        (trans coordinate (sym (+-cong (attains _ p∈ k k<d) (attains _ q∈ k k<d))))
        where
        coordinate : (put (mix l j y) j (y j) k + l k) ≈ (mix l j y k + put l j (y j) k)
        coordinate = put-case (λ _ → (put (mix l j y) j (y j) k + l k) ≈ (mix l j y k + put l j (y j) k))
          l j 0# k
          (λ j≡k → ≡.subst (λ k → (put (mix l j y) j (y j) k + l k) ≈ (mix l j y k + put l j (y j) k)) j≡k
            (trans (+-cong (put-at (mix l j y) j (y j)) refl)
            (trans (+-comm (y j) (l j))
                   (sym (+-cong (mix-beyond l y j j ℕP.≤-refl) (put-at l j (y j)))))))
          (λ j≢k → trans (+-cong (put-other (mix l j y) j (y j) k j≢k) refl)
                         (+-cong refl (sym (put-other l j (y j) k j≢k))))

      split : r x ≈ (((r x + r x₀) - (r p + r q)) + (r p + r q))
      split = sym (trans (solve 2 (λ s t → (s :- t) :+ t := s) refl (r x + r x₀) (r p + r q))
                         (trans (+-cong refl r-corner) (+-identityʳ (r x))))

      count : (fromℕ (2 ℕ.* j ℕ.+ 1) * η) ≈ (η + ((fromℕ (2 ℕ.* m ℕ.+ 1) * η) + η))
      count = trans (*-cong (reflexive≈ (≡.cong fromℕ two-more)) refl)
        (solve 2 (λ n h → (con (+ 1) :+ (con (+ 1) :+ n)) :* h := h :+ (n :* h :+ h)) refl
               (fromℕ (2 ℕ.* m ℕ.+ 1)) η)
        where
        two-more : 2 ℕ.* j ℕ.+ 1 ≡ suc (suc (2 ℕ.* m ℕ.+ 1))
        two-more = ≡.cong (ℕ._+ 1) (ℕP.*-suc 2 m)

        reflexive≈ : ∀ {s t} → s ≡ t → s ≈ t
        reflexive≈ ≡.refl = refl

    inside : ∀ x → InBox d′ tω f l u x → ∣ r x ∣ ≤ boxBound d′ tω f l u l<u fill η
    inside x x∈ = climb (tω x) x∈ d′ ℕP.≤-refl x (λ k k<d → sym (mix-below l (tω x) d k k<d))

  box-stable : BoxStable d′ tω f l u l<u fill
  box-stable arch η defect B bounded x x∈ = inside arch η defect B bounded x x∈
