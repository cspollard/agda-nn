{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Training sets of size M ≥ m + 1 (UAT.Pairs.AnySizeStatements): the
-- tuple sums obey Cauchy's equation on the inner box, up to m δ.
--
--   exchange      a tuple and one datum may be exchanged for another
--                 tuple and datum with the same pool, at the cost δ
--   walk          a move of the box, made one datum at a time
--   pair-defect   so S z₁ + S z₂ is within m δ of S z₁′ + S z₂′ when
--                 z₁ + z₂ = z₁′ + z₂′, S z the sum of f on the section
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.AnySizeExchange
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; _++_; length; replicate)
open import Data.List.Properties using (length-++; length-replicate)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; z≤n; s≤s) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Vec.Base using (Vec; []; _∷_; toList)
open import Data.Vec.Properties using (length-toList)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; fromℕ-zero)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣+∣≤; 0≤bound)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Pairs.StableStatements F L using (Defect; Filled)
open import UAT.Pairs.Tuples F L using (tuple-sum)
open import UAT.Pairs.TuplesStable F L using (tuple-value; sum; nth; sum-++; sum-nth; pool-sum)
open import UAT.Pairs.AnySizeStatements F L using (moved; Steady)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Point) (f : D → A) (m′ : ℕ)
         {l u l₀ u₀ : Point} (st : Steady d′ tω f m′ l u l₀ u₀)
         (x₀ : D) (M : ℕ) (δ : A) (large : suc (suc m′) ≤ℕ M) (defect : Defect (suc d′) tω f M δ) where

  open Steady st

  private
    d m : ℕ
    d = suc d′
    m = suc m′

    tsum : Vec D m → Point
    tsum = tuple-sum d tω m

    Box Box₀ : Point → Set ℓ₃
    Box  z = _∈ᴮ[_,_] {d} z l u
    Box₀ z = _∈ᴮ[_,_] {d} z l₀ u₀

    -- The sum of f over the data of the section, and of one coordinate.
    S : Point → A
    S z = tuple-value f (section z)

    tsumᵢ : ∀ {k} → ℕ → Vec D k → A
    tsumᵢ i = tuple-value (λ x → tω x i)

  -- The sum of the section at z has embedding sum z.
  section-sum : ∀ z → Box₀ z → ∀ i → i <ℕ d → tsumᵢ i (section z) ≈ z i
  section-sum z z∈ i i<d =
    trans (sym (pool-sum d′ tω f m′ (toList (section z)) i)) (attains z z∈ i i<d)

  exchange : ∀ z z′ x y → Box₀ z → Box₀ z′ → (∀ i → i <ℕ d → (z i + tω x i) ≈ (z′ i + tω y i)) →
             ∣ (S z + f x) - (S z′ + f y) ∣ ≤ δ
  exchange z z′ x y z∈ z′∈ same = ∣∣≤-resp-≈ (sym cancelled) (defect (long z x) (long z′ y) pools)
    where
    rest : ℕ
    rest = M ∸ suc m

    pad : List D
    pad = replicate rest x₀

    list : Point → D → List D
    list w v = toList (section w) ++ (v ∷ pad)

    long : Point → D → ℕ → D
    long w v = nth x₀ (list w v)

    size : ∀ w v → length (list w v) ≡ M
    size w v = ≡.trans (length-++ (toList (section w)))
      (≡.trans (≡.cong₂ ℕ._+_ (length-toList (section w)) (≡.cong suc (length-replicate rest)))
      (≡.trans (ℕP.+-suc m rest) (ℕP.m+[n∸m]≡n large)))

    split : ∀ (g : D → A) w v → (Σ[< M ] (λ n → g (long w v n))) ≈
            ((tuple-value g (section w) + g v) + sum g pad)
    split g w v =
      trans (sum-nth g x₀ (list w v) M (size w v))
      (trans (sum-++ g (toList (section w)) (v ∷ pad)) (sym (+-assoc _ _ _)))

    pools : ∀ i → i <ℕ d → (Σ[< M ] (λ n → tω (long z x n) i)) ≈ (Σ[< M ] (λ n → tω (long z′ y n) i))
    pools i i<d = trans (split (λ v → tω v i) z x)
      (trans (+-cong (trans (+-cong (section-sum z z∈ i i<d) refl)
                     (trans (same i i<d) (+-cong (sym (section-sum z′ z′∈ i i<d)) refl))) refl)
             (sym (split (λ v → tω v i) z′ y)))

    cancelled : ((S z + f x) - (S z′ + f y)) ≈
                ((Σ[< M ] (λ n → f (long z x n))) - (Σ[< M ] (λ n → f (long z′ y n))))
    cancelled = sym (trans (+-cong (split f z x) (-‿cong (split f z′ y)))
      (solve 3 (λ p q c → (p :+ c) :- (q :+ c) := p :- q) refl (S z + f x) (S z′ + f y) (sum f pad)))

  0≤δ : (z : Point) → Box₀ z → 0# ≤ δ
  0≤δ z z∈ = 0≤bound (exchange z z x₀ x₀ z∈ z∈ (λ _ _ → refl))

  private
    one-more : ∀ n → (δ + (fromℕ n * δ)) ≈ (fromℕ (suc n) * δ)
    one-more n = solve 2 (λ h n → h :+ n :* h := (con (+ 1) :+ n) :* h) refl δ (fromℕ n)

    single : δ ≈ (fromℕ 1 * δ)
    single = sym (trans (*-cong (trans (+-cong refl fromℕ-zero) (+-identityʳ 1#)) refl) (*-identityˡ δ))

  -- From c to e, where the last datum goes straight to e.
  walk : ∀ k (v v′ : Vec D (suc k)) c e → Box₀ e → (∀ n → n ≤ℕ k → Box₀ (moved d′ tω f m′ c v v′ n)) →
         (∀ i → i <ℕ d → (e i + tsumᵢ i v) ≈ (c i + tsumᵢ i v′)) →
         ∣ (S e - S c) - (tuple-value f v′ - tuple-value f v) ∣ ≤ (fromℕ (suc k) * δ)
  walk zero (x ∷ []) (y ∷ []) c e e∈ inside₀ same =
    ≤-respʳ-≈ single
      (∣∣≤-resp-≈ (solve 4 (λ p q s t → (p :+ s) :- (q :+ t) := (p :- q) :- ((t :+ con (+ 0)) :- (s :+ con (+ 0))))
                            refl (S e) (S c) (f x) (f y))
        (exchange e c x y e∈ (inside₀ 0 z≤n) (λ i i<d →
          trans (+-cong refl (sym (+-identityʳ _))) (trans (same i i<d) (+-cong refl (+-identityʳ _))))))
  walk (suc k) (x ∷ a₁ ∷ v) (y ∷ b₁ ∷ v′) c e e∈ inside₀ same =
    ≤-respʳ-≈ (one-more (suc k))
      (∣∣≤-resp-≈ split (∣+∣≤ first
        (walk k (a₁ ∷ v) (b₁ ∷ v′) c₁ e e∈ (λ n n≤k → inside₀ (suc n) (s≤s n≤k)) same₁)))
    where
    c₁ : Point
    c₁ i = c i + (tω y i - tω x i)

    c₁∈ : Box₀ c₁
    c₁∈ = inside₀ 1 (s≤s z≤n)

    first : ∣ (S c₁ + f x) - (S c + f y) ∣ ≤ δ
    first = exchange c₁ c x y c₁∈ (inside₀ 0 z≤n) (λ i _ →
      solve 3 (λ c x y → (c :+ (y :- x)) :+ x := c :+ y) refl (c i) (tω x i) (tω y i))

    same₁ : ∀ i → i <ℕ d → (e i + tsumᵢ i (a₁ ∷ v)) ≈ (c₁ i + tsumᵢ i (b₁ ∷ v′))
    same₁ i i<d =
      trans (solve 3 (λ e x s → e :+ s := (e :+ (x :+ s)) :- x) refl (e i) (tω x i) (tsumᵢ i (a₁ ∷ v)))
      (trans (+-cong (same i i<d) refl)
             (solve 4 (λ c x y t → (c :+ (y :+ t)) :- x := (c :+ (y :- x)) :+ t) refl
                    (c i) (tω x i) (tω y i) (tsumᵢ i (b₁ ∷ v′))))

    split : (((S c₁ + f x) - (S c + f y)) + ((S e - S c₁) - (tuple-value f (b₁ ∷ v′) - tuple-value f (a₁ ∷ v))))
            ≈ ((S e - S c) - (tuple-value f (y ∷ b₁ ∷ v′) - tuple-value f (x ∷ a₁ ∷ v)))
    split = solve 7 (λ p q r s t g h → ((p :+ s) :- (q :+ t)) :+ ((r :- p) :- (h :- g))
                                       := (r :- q) :- ((t :+ h) :- (s :+ g)))
                    refl (S c₁) (S c) (S e) (f x) (f y) (tuple-value f (a₁ ∷ v)) (tuple-value f (b₁ ∷ v′))

  pair-defect : ∀ z₁ z₂ z₁′ z₂′ → Box z₁ → Box z₂ → Box z₁′ → Box z₂′ →
                (∀ i → i <ℕ d → (z₁ i + z₂ i) ≈ (z₁′ i + z₂′ i)) →
                ∣ (S z₁ + S z₂) - (S z₁′ + S z₂′) ∣ ≤ (fromℕ m * δ)
  pair-defect z₁ z₂ z₁′ z₂′ z₁∈ z₂∈ z₁′∈ z₂′∈ same =
    ∣∣≤-resp-≈ (solve 4 (λ p q r s → (p :- r) :- (s :- q) := (p :+ q) :- (r :+ s)) refl
                       (S z₁) (S z₂) (S z₁′) (S z₂′))
      (walk m′ (section z₂) (section z₂′) z₁′ z₁ (inside z₁ z₁∈)
            (λ n n≤m′ → steady z₁′ z₂ z₂′ z₁′∈ z₂∈ z₂′∈ far∈ n (ℕP.m≤n⇒m≤1+n n≤m′))
            ends)
    where
    far∈ : Box (λ i → z₁′ i + (z₂′ i - z₂ i))
    far∈ i i<d = mk∈ (≤-respʳ-≈ (far i i<d) (_∈[_,_].lo (z₁∈ i i<d)))
                     (≤-respˡ-≈ (far i i<d) (_∈[_,_].hi (z₁∈ i i<d)))
      where
      far : ∀ i → i <ℕ d → z₁ i ≈ (z₁′ i + (z₂′ i - z₂ i))
      far i i<d = trans (solve 2 (λ p q → p := (p :+ q) :- q) refl (z₁ i) (z₂ i))
        (trans (+-cong (same i i<d) refl)
               (solve 3 (λ r s q → (r :+ s) :- q := r :+ (s :- q)) refl (z₁′ i) (z₂′ i) (z₂ i)))

    ends : ∀ i → i <ℕ d → (z₁ i + tsumᵢ i (section z₂)) ≈ (z₁′ i + tsumᵢ i (section z₂′))
    ends i i<d = trans (+-cong refl (section-sum z₂ (inside z₂ z₂∈) i i<d))
      (trans (same i i<d) (+-cong refl (sym (section-sum z₂′ (inside z₂′ z₂′∈) i i<d))))
