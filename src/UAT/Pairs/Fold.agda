{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The strict derivative of the sum map (x₁ , … , x_m) ↦ Σ φ xᵢ, from Aᵐᵖ to
-- Aᵈ.  By UAT.Pairs.Newton its image contains a box if the Jacobians of φ at
-- m points, side by side, have a right inverse; so d ≤ m p is enough room,
-- where φ alone needs d ≤ p.
--
--   block p i x      the i-th of the blocks of length p of x
--   fold m p φ       the sum map
--   beside m p Js    the matrices Js 0 , … , Js (m − 1) side by side
--   FoldStrict       its strict derivative
--   FoldBox          so a box round the sum of the φ xᵢ, attained near them
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Fold
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _<ᵇ_; s≤s; z≤n) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Level using () renaming (_⊔_ to _⊔ˡ_)
import Relation.Binary.PropositionalEquality.Core as ≡
open ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣+∣≤; ≈0⇒∣∣≤; 0≤*0≤)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]-half; shrink-ˡ; shrink-ʳ)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ-cong<; Σ-split)
open import UAT.Base F L using (Point; Close)
open import UAT.Pairs.Newton F L using (RightInverse; BoxNear; strict⇒box)
open import UAT.Pairs.Strict F L using (Matrix; StrictDerivative)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Statements

shift : ℕ → Point → Point
shift p x i = x (p ℕ.+ i)

block : ℕ → ℕ → Point → Point
block p zero    x = x
block p (suc i) x = block p i (shift p x)

fold : (m p : ℕ) → (Point → Point) → Point → Point
fold zero    p φ x j = 0#
fold (suc m) p φ x j = φ x j + fold m p φ (shift p x) j

beside : (m p : ℕ) → (ℕ → Matrix) → Matrix
beside zero    p Js j i = 0#
beside (suc m) p Js j i = if i <ᵇ p then Js 0 j i else beside m p (λ n → Js (suc n)) j (i ∸ p)

FoldStrict : Set (a ⊔ˡ ℓ₃)
FoldStrict = ∀ m {p d} {φ : Point → Point} {Js : ℕ → Matrix} {x₀ : Point} →
  (∀ i → i <ℕ m → StrictDerivative p d φ (Js i) (block p i x₀)) →
  StrictDerivative (m ℕ.* p) d (fold m p φ) (beside m p Js) x₀

FoldBox : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
FoldBox = IsArchimedean → IsCauchyComplete → ∀ m {p d} {φ : Point → Point} {Js : ℕ → Matrix} {R : Matrix} {x₀ : Point} →
  (∀ i → i <ℕ m → StrictDerivative p d φ (Js i) (block p i x₀)) → RightInverse (m ℕ.* p) d (beside m p Js) R →
  ∀ ρ → BoxNear (m ℕ.* p) d (fold m p φ) x₀ 1/[1+ ρ ]

-- The points f 0 , … , f (m − 1) of Aᵖ, one after another.
blocks : (m p : ℕ) → (ℕ → Point) → Point
blocks zero    p f j = 0#
blocks (suc m) p f j = if j <ᵇ p then f 0 j else blocks m p (λ n → f (suc n)) (j ∸ p)

------------------------------------------------------------------------
-- Proofs

private
  <ᵇ-low : ∀ {i p} → i <ℕ p → (i <ᵇ p) ≡ true
  <ᵇ-low {zero}  (s≤s _) = ≡.refl
  <ᵇ-low {suc i} (s≤s h) = <ᵇ-low h

  <ᵇ-high : ∀ p i → (p ℕ.+ i <ᵇ p) ≡ false
  <ᵇ-high zero    zero    = ≡.refl
  <ᵇ-high zero    (suc i) = ≡.refl
  <ᵇ-high (suc p) i       = <ᵇ-high p i

  -- The first p of a concatenation, and the rest.
  if-low : ∀ {c} {C : Set c} {i p} (x y : C) → i <ℕ p → (if i <ᵇ p then x else y) ≡ x
  if-low x y h = ≡.cong (λ b → if b then x else y) (<ᵇ-low h)

  if-high : ∀ {c} {C : Set c} p i (x y : C) → (if p ℕ.+ i <ᵇ p then x else y) ≡ y
  if-high p i x y = ≡.cong (λ b → if b then x else y) (<ᵇ-high p i)

  beside-high : ∀ m p Js j i → beside (suc m) p Js j (p ℕ.+ i) ≡ beside m p (λ n → Js (suc n)) j i
  beside-high m p Js j i = ≡.trans (if-high p i _ _)
    (≡.cong (beside m p (λ n → Js (suc n)) j) (ℕP.m+n∸m≡n p i))

  blocks-high : ∀ m p f i → blocks (suc m) p f (p ℕ.+ i) ≡ blocks m p (λ n → f (suc n)) i
  blocks-high m p f i = ≡.trans (if-high p i _ _)
    (≡.cong (blocks m p (λ n → f (suc n))) (ℕP.m+n∸m≡n p i))

  block-cong : ∀ p i {x y} → (∀ k → x k ≡ y k) → ∀ j → block p i x j ≡ block p i y j
  block-cong p zero    h j = h j
  block-cong p (suc i) h j = block-cong p i (λ k → h (p ℕ.+ k)) j

block-blocks : ∀ m p f i → i <ℕ m → ∀ j → j <ℕ p → block p i (blocks m p f) j ≡ f i j
block-blocks zero    p f i       ()
block-blocks (suc m) p f zero    _         j j<p = if-low _ _ j<p
block-blocks (suc m) p f (suc i) (s≤s i<m) j j<p =
  ≡.trans (block-cong p i (blocks-high m p f) j) (block-blocks m p (λ n → f (suc n)) i i<m j j<p)

block-close : ∀ m {p r x y} i → i <ℕ m → Close (m ℕ.* p) r x y → Close p r (block p i x) (block p i y)
block-close zero        i       ()
block-close (suc m) {p} zero    _         close j j<p = close j (ℕP.≤-trans j<p (ℕP.m≤m+n p (m ℕ.* p)))
block-close (suc m) {p} (suc i) (s≤s i<m) close =
  block-close m i i<m (λ j h → close (p ℕ.+ j) (ℕP.+-monoʳ-< p h))

-- A strict derivative depends only on the coordinates < p of its point.
strict-point : ∀ {p d φ J z z′} → (∀ i → i <ℕ p → z i ≈ z′ i) →
               StrictDerivative p d φ J z → StrictDerivative p d φ J z′
strict-point {p} z≈ D = record
  { ω   = ω
  ; est = λ n x y t x∈ y∈ → est n x y t (move x∈) (move y∈)
  }
  where
  open StrictDerivative D
  move : ∀ {r x} → Close p r _ x → Close p r _ x
  move x∈ i i<p = ∣∣≤-resp-≈ (+-cong (sym (z≈ i i<p)) refl) (x∈ i i<p)

fold-strict : FoldStrict
fold-strict zero _ = record
  { ω   = λ _ → 0
  ; est = λ n x y t _ _ 0≤t _ j _ →
      ≈0⇒∣∣≤ (solve 0 ((con (+ 0) :- con (+ 0)) :- con (+ 0) := con (+ 0)) refl) (0≤*0≤ (0≤1/[1+] n) 0≤t)
  }
fold-strict (suc m) {p} {d} {φ} {Js} {x₀} D = record { ω = radius ; est = est }
  where
  module D₀ = StrictDerivative (D 0 (s≤s z≤n))
  module D₁ = StrictDerivative (fold-strict m {p} {d} {φ} {λ n → Js (suc n)} {shift p x₀}
                (λ i i<m → D (suc i) (s≤s i<m)))

  radius : ℕ → ℕ
  radius n = D₀.ω (n ⊗ 1) ℕ.+ D₁.ω (n ⊗ 1)

  low : ∀ {i} → i <ℕ p → i <ℕ suc m ℕ.* p
  low i<p = ℕP.≤-trans i<p (ℕP.m≤m+n p (m ℕ.* p))

  high : ∀ {i} → i <ℕ m ℕ.* p → p ℕ.+ i <ℕ suc m ℕ.* p
  high = ℕP.+-monoʳ-< p

  sums : ∀ x y j → (Σ[< suc m ℕ.* p ] (λ i → beside (suc m) p Js j i * (x i - y i))) ≈
         ((Σ[< p ] (λ i → Js 0 j i * (x i - y i)))
           + (Σ[< m ℕ.* p ] (λ i → beside m p (λ n → Js (suc n)) j i * (shift p x i - shift p y i))))
  sums x y j = trans (Σ-split (λ i → beside (suc m) p Js j i * (x i - y i)) p (m ℕ.* p))
    (+-cong (Σ-cong< p (λ i i<p → *-cong (reflexive (if-low _ _ i<p)) refl))
            (Σ-cong (m ℕ.* p) (λ i → *-cong (reflexive (beside-high m p Js j i)) refl)))

  est : ∀ n x y t → Close (suc m ℕ.* p) 1/[1+ radius n ] x₀ x → Close (suc m ℕ.* p) 1/[1+ radius n ] x₀ y →
        0# ≤ t → Close (suc m ℕ.* p) t x y → ∀ j → j <ℕ d →
        ∣ (fold (suc m) p φ x j - fold (suc m) p φ y j)
          - (Σ[< suc m ℕ.* p ] (λ i → beside (suc m) p Js j i * (x i - y i))) ∣ ≤ (1/[1+ n ] * t)
  est n x y t x∈ y∈ 0≤t close j j<d =
    ∣∣≤-resp-≈ (sym (trans (+-cong refl (-‿cong (sums x y j)))
        (solve 6 (λ a b a′ b′ u v → ((a :+ b) :- (a′ :+ b′)) :- (u :+ v) := ((a :- a′) :- u) :+ ((b :- b′) :- v)) refl
          (φ x j) (fold m p φ (shift p x) j) (φ y j) (fold m p φ (shift p y) j)
          (Σ[< p ] (λ i → Js 0 j i * (x i - y i)))
          (Σ[< m ℕ.* p ] (λ i → beside m p (λ n → Js (suc n)) j i * (shift p x i - shift p y i))))))
      (≤-respʳ-≈ (trans (sym (distribʳ t 1/[1+ n ⊗ 1 ] 1/[1+ n ⊗ 1 ])) (*-cong (1/[1+]-half n) refl))
        (∣+∣≤
          (D₀.est (n ⊗ 1) x y t (near₀ x∈) (near₀ y∈) 0≤t (λ i i<p → close i (low i<p)) j j<d)
          (D₁.est (n ⊗ 1) (shift p x) (shift p y) t (near₁ x∈) (near₁ y∈) 0≤t (λ i h → close (p ℕ.+ i) (high h)) j j<d)))
    where
    near₀ : ∀ {z} → Close (suc m ℕ.* p) 1/[1+ radius n ] x₀ z → Close p 1/[1+ D₀.ω (n ⊗ 1) ] x₀ z
    near₀ z∈ i i<p = shrink-ˡ (D₀.ω (n ⊗ 1)) _ (z∈ i (low i<p))

    near₁ : ∀ {z} → Close (suc m ℕ.* p) 1/[1+ radius n ] x₀ z →
            Close (m ℕ.* p) 1/[1+ D₁.ω (n ⊗ 1) ] (shift p x₀) (shift p z)
    near₁ z∈ i h = shrink-ʳ (D₀.ω (n ⊗ 1)) _ (z∈ (p ℕ.+ i) (high h))

fold-box : FoldBox
fold-box arch CC m D inverse = strict⇒box arch CC (fold-strict m D) inverse
