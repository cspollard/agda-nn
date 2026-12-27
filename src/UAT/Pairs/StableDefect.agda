{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- How the defect depends on the size (UAT.Pairs.StableStatements, B2).
--
--   defect-multiple   Defect (n · M) δ ⇒ n · (the defect at M) ≤ δ
--   affine-defect     NearlyAffine η ⇒ Defect N (N · (η + η))
--
-- and two facts about pairs that the later steps use:
--
--   defect⇒pairs      Defect 2 δ, pair by pair
--   residual-pairs    subtracting an affine function of tω keeps the
--                     defect on pairs
--
-- Route: repeat a data set of size M n times.  For affine functions,
-- equal pools give equal sums, so only the errors remain.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.StableDefect
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (_,_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ; fromℕ-zero; 0≤fromℕ)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-resp-≈; ∣∣-cong; ∣+∣≤; ∣-x∣≈∣x∣; ∣x*y∣≈∣x∣*∣y∣; 0≤⇒∣x∣≈x)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-+; Σ--; Σ-*ˡ; Σ-swap; Σ-split; Σ-bound-const)

open import UAT.Base F L using (Point)
open import UAT.Pairs.StableStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

module _ {e} {D : Set e} (d : ℕ) (tω : D → Point) where

  private
    -- The first m data of xs, then ys.
    join : ℕ → (ℕ → D) → (ℕ → D) → ℕ → D
    join zero    xs ys k       = ys k
    join (suc m) xs ys zero    = xs 0
    join (suc m) xs ys (suc k) = join m (λ j → xs (suc j)) ys k

    join-< : ∀ m xs ys k → k <ℕ m → ∀ (h : D → A) → h (join m xs ys k) ≈ h (xs k)
    join-< (suc m) xs ys zero    _         h = refl
    join-< (suc m) xs ys (suc k) (s≤s k<m) h = join-< m (λ j → xs (suc j)) ys k k<m h

    join-+ : ∀ m xs ys k (h : D → A) → h (join m xs ys (m ℕ.+ k)) ≈ h (ys k)
    join-+ zero    xs ys k h = refl
    join-+ (suc m) xs ys k h = join-+ m (λ j → xs (suc j)) ys k h

    repeated : ℕ → ℕ → (ℕ → D) → ℕ → D
    repeated M zero    xs = xs
    repeated M (suc n) xs = join M xs (repeated M n xs)

    Σ-repeated : ∀ M n xs (h : D → A) →
      (Σ[< n ℕ.* M ] (λ k → h (repeated M n xs k))) ≈ (fromℕ n * (Σ[< M ] (λ m → h (xs m))))
    Σ-repeated M zero    xs h = trans (sym (zeroˡ _)) (*-cong (sym fromℕ-zero) refl)
    Σ-repeated M (suc n) xs h =
      trans (Σ-split (λ k → h (repeated M (suc n) xs k)) M (n ℕ.* M))
      (trans (+-cong (Σ-cong< M (λ k k<M → join-< M xs (repeated M n xs) k k<M h))
                     (trans (Σ-cong (n ℕ.* M) (λ k → join-+ M xs (repeated M n xs) k h))
                            (Σ-repeated M n xs h)))
             (solve 2 (λ s t → s :+ t :* s := (con (+ 1) :+ t) :* s) refl (Σ[< M ] (λ m → h (xs m))) (fromℕ n)))

  defect-multiple : ∀ f → DefectMultiple d tω f
  defect-multiple f n M δ defect xs ys same =
    ≤-respˡ-≈ (trans (∣∣-cong factor)
              (trans (∣x*y∣≈∣x∣*∣y∣ (fromℕ n) (S xs - S ys)) (*-cong (0≤⇒∣x∣≈x (0≤fromℕ n)) refl)))
      (defect (repeated M n xs) (repeated M n ys) pools)
    where
    S : (ℕ → D) → A
    S zs = Σ[< M ] (λ m → f (zs m))

    R : (ℕ → D) → A
    R zs = Σ[< n ℕ.* M ] (λ k → f (repeated M n zs k))

    factor : (R xs - R ys) ≈ (fromℕ n * (S xs - S ys))
    factor = trans (+-cong (Σ-repeated M n xs f) (-‿cong (Σ-repeated M n ys f)))
                   (solve 3 (λ t p q → t :* p :- t :* q := t :* (p :- q)) refl (fromℕ n) (S xs) (S ys))

    pools : ∀ i → i <ℕ d → (Σ[< n ℕ.* M ] (λ k → tω (repeated M n xs k) i))
                           ≈ (Σ[< n ℕ.* M ] (λ k → tω (repeated M n ys k) i))
    pools i i<d = trans (Σ-repeated M n xs (λ x → tω x i))
                  (trans (*-cong refl (same i i<d)) (sym (Σ-repeated M n ys (λ x → tω x i))))

  affine-defect : ∀ f → AffineDefect d tω f
  affine-defect f η (c , w , near) N xs ys same =
    ≤-respʳ-≈ (solve 2 (λ t h → t :* h :+ t :* h := t :* (h :+ h)) refl (fromℕ N) η)
      (∣∣≤-resp-≈ (sym split)
        (∣+∣≤ (bound xs) (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ _)) (bound ys))))
    where
    r : D → A
    r = residual d tω f c w

    Aff : D → A
    Aff x = c + (Σ[< d ] (λ i → w i * tω x i))

    bound : ∀ zs → ∣ Σ[< N ] (λ n → r (zs n)) ∣ ≤ (fromℕ N * η)
    bound zs = Σ-bound-const N (λ n _ → near (zs n))

    expand : ∀ zs → (Σ[< N ] (λ n → Aff (zs n)))
                    ≈ ((Σ[< N ] (λ _ → c)) + (Σ[< d ] (λ i → w i * (Σ[< N ] (λ n → tω (zs n) i)))))
    expand zs =
      trans (Σ-+ (λ _ → c) (λ n → Σ[< d ] (λ i → w i * tω (zs n) i)) N)
            (+-cong refl (trans (Σ-swap (λ n i → w i * tω (zs n) i) N d)
                                (Σ-cong d (λ i → Σ-*ˡ (w i) (λ n → tω (zs n) i) N))))

    equal : (Σ[< N ] (λ n → Aff (xs n))) ≈ (Σ[< N ] (λ n → Aff (ys n)))
    equal = trans (expand xs)
            (trans (+-cong refl (Σ-cong< d (λ i i<d → *-cong refl (same i i<d)))) (sym (expand ys)))

    parts : ∀ zs → (Σ[< N ] (λ n → f (zs n)))
                   ≈ ((Σ[< N ] (λ n → r (zs n))) + (Σ[< N ] (λ n → Aff (zs n))))
    parts zs = trans (Σ-cong N (λ n → solve 2 (λ v t → v := (v :- t) :+ t) refl (f (zs n)) (Aff (zs n))))
                     (Σ-+ (λ n → r (zs n)) (λ n → Aff (zs n)) N)

    split : ((Σ[< N ] (λ n → f (xs n))) - (Σ[< N ] (λ n → f (ys n))))
            ≈ ((Σ[< N ] (λ n → r (xs n))) + (- (Σ[< N ] (λ n → r (ys n)))))
    split = trans (+-cong (parts xs) (-‿cong (trans (parts ys) (+-cong refl (sym equal)))))
                  (solve 3 (λ p q t → (p :+ t) :- (q :+ t) := p :+ (:- q)) refl
                         (Σ[< N ] (λ n → r (xs n))) (Σ[< N ] (λ n → r (ys n))) (Σ[< N ] (λ n → Aff (xs n))))

  defect⇒pairs : ∀ f δ → Defect d tω f 2 δ → PairDefect d tω f δ
  defect⇒pairs f δ defect x₁ x₂ y₁ y₂ same =
    ∣∣≤-resp-≈ (+-cong (two f x₁ x₂) (-‿cong (two f y₁ y₂)))
      (defect (pair x₁ x₂) (pair y₁ y₂) (λ i i<d →
        trans (two (λ x → tω x i) x₁ x₂) (trans (same i i<d) (sym (two (λ x → tω x i) y₁ y₂)))))
    where
    pair : D → D → ℕ → D
    pair x y zero    = x
    pair x y (suc _) = y

    two : ∀ (h : D → A) x y → (Σ[< 2 ] (λ n → h (pair x y n))) ≈ (h x + h y)
    two h x y = +-cong (+-identityˡ (h x)) refl

  residual-pairs : ∀ f δ c w → PairDefect d tω f δ → PairDefect d tω (residual d tω f c w) δ
  residual-pairs f δ c w defect x₁ x₂ y₁ y₂ same =
    ∣∣≤-resp-≈ (sym cancelled) (defect x₁ x₂ y₁ y₂ same)
    where
    S : D → A
    S x = Σ[< d ] (λ i → w i * tω x i)

    sums : (S x₁ + S x₂) ≈ (S y₁ + S y₂)
    sums = trans (sym (Σ-+ (λ i → w i * tω x₁ i) (λ i → w i * tω x₂ i) d))
           (trans (Σ-cong< d (λ i i<d →
                     trans (sym (distribˡ (w i) (tω x₁ i) (tω x₂ i)))
                     (trans (*-cong refl (same i i<d)) (distribˡ (w i) (tω y₁ i) (tω y₂ i)))))
                  (Σ-+ (λ i → w i * tω y₁ i) (λ i → w i * tω y₂ i) d))

    cancelled : ((residual d tω f c w x₁ + residual d tω f c w x₂)
                 - (residual d tω f c w y₁ + residual d tω f c w y₂))
                ≈ ((f x₁ + f x₂) - (f y₁ + f y₂))
    cancelled =
      trans (solve 9 (λ p q r s c P Q R S →
                ((p :- (c :+ P)) :+ (q :- (c :+ Q))) :- ((r :- (c :+ R)) :+ (s :- (c :+ S)))
                := ((p :+ q) :- (r :+ s)) :+ ((R :+ S) :- (P :+ Q)))
              refl (f x₁) (f x₂) (f y₁) (f y₂) c (S x₁) (S x₂) (S y₁) (S y₂))
      (trans (+-cong refl (trans (+-cong (sym sums) refl) (-‿inverseʳ _))) (+-identityʳ _))
