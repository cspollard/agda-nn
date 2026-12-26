{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Where pairs do not link everything, and where they do.
--
-- Two embedders with two sets of size 3 that have equal pools but are
-- not linked by exchanges of size 2, each shown by an invariant of those
-- exchanges:
--
--   ThreeElement  two points of the cyclic group of order 3: three of
--                 one and three of the other
--   Antichain     two incomparable points of an idempotent monoid
--
-- With UAT.Exchange.Theorem.sharp, each gives a posterior relation that
-- is congruent, for which t is sufficient up to size 2 but not at 3.
--
-- Positive instances of UAT.Exchange.Linked and Product: the maximum on
-- ℕ, sums and products of natural numbers, and maximum with sum.
------------------------------------------------------------------------

module UAT.Exchange.Examples where

open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Construct.DirectProduct as Direct
open import Data.Bool.Base using (Bool; true; false; _∨_)
open import Data.Bool.Properties using (∨-commutativeMonoid; ∨-idem)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties
  using (m≤n⇒m≤1+n; ≤-trans; ≤-reflexive;
         +-0-commutativeMonoid; *-1-commutativeMonoid; ⊔-0-commutativeMonoid; ⊔-sel)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using (Level; _⊔_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Negation.Core using (¬_)

import UAT.Exchange.Base as Base
import UAT.Exchange.Statements as S
open import UAT.Exchange.Theorem using (sharp; invariant)
open import UAT.Exchange.Linked using (submonoid-linked; selective-linked)
open import UAT.Exchange.Product using (product-linked)

private
  variable
    c ℓ x : Level

------------------------------------------------------------------------
-- What an unlinked pair of sets means

module _ (M : CommutativeMonoid c ℓ) {X : Set x} (t : X → CommutativeMonoid.Carrier M) where
  open Base M

  -- A posterior relation, congruent, for which t is sufficient up to d
  -- but not at n.
  Insufficient : ℕ → ℕ → Set _
  Insufficient d n = Σ[ _~_ ∈ Rel (List X) (x ⊔ ℓ) ]
    (IsPosterior _~_ × (∀ k → Congruent _~_ k) × SufficientUpTo t _~_ d × ¬ SufficientAt t _~_ n)

  unlinked⇒insufficient : ∀ {d n} → ¬ LinkedAt t d n → Insufficient d n
  unlinked⇒insufficient {d} {n} unlinked =
    let post , cong′ , suff , back = sharp M t d
    in Linked t d , post , cong′ , suff , λ h → unlinked (back n h)

private
  ℕ+ = +-0-commutativeMonoid

------------------------------------------------------------------------
-- (a) two points of the cyclic group of order 3

module ThreeElement where

  data ℤ₃ : Set where
    𝟘 𝟙 𝟚 : ℤ₃

  private
    next : ℤ₃ → ℤ₃
    next 𝟘 = 𝟙
    next 𝟙 = 𝟚
    next 𝟚 = 𝟘

  infixl 6 _⊕_
  _⊕_ : ℤ₃ → ℤ₃ → ℤ₃
  𝟘 ⊕ y = y
  𝟙 ⊕ y = next y
  𝟚 ⊕ y = next (next y)

  private
    next³ : ∀ z → next (next (next z)) ≡ z
    next³ 𝟘 = refl
    next³ 𝟙 = refl
    next³ 𝟚 = refl

    next-⊕ : ∀ y z → next y ⊕ z ≡ next (y ⊕ z)
    next-⊕ 𝟘 z = refl
    next-⊕ 𝟙 z = refl
    next-⊕ 𝟚 z = sym (next³ z)

    ⊕-assoc : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
    ⊕-assoc 𝟘 y z = refl
    ⊕-assoc 𝟙 y z = next-⊕ y z
    ⊕-assoc 𝟚 y z = trans (next-⊕ (next y) z) (cong next (next-⊕ y z))

    ⊕-identityʳ : ∀ x → x ⊕ 𝟘 ≡ x
    ⊕-identityʳ 𝟘 = refl
    ⊕-identityʳ 𝟙 = refl
    ⊕-identityʳ 𝟚 = refl

    ⊕-comm : ∀ x y → x ⊕ y ≡ y ⊕ x
    ⊕-comm 𝟘 y = sym (⊕-identityʳ y)
    ⊕-comm 𝟙 𝟘 = refl
    ⊕-comm 𝟙 𝟙 = refl
    ⊕-comm 𝟙 𝟚 = refl
    ⊕-comm 𝟚 𝟘 = refl
    ⊕-comm 𝟚 𝟙 = refl
    ⊕-comm 𝟚 𝟚 = refl

  M : CommutativeMonoid _ _
  M = record
    { Carrier = ℤ₃ ; _≈_ = _≡_ ; _∙_ = _⊕_ ; ε = 𝟘
    ; isCommutativeMonoid = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record { isEquivalence = record { refl = refl ; sym = sym ; trans = trans } ; ∙-cong = cong₂ _⊕_ }
          ; assoc = ⊕-assoc
          }
        ; identity = (λ _ → refl) , ⊕-identityʳ
        }
      ; comm = ⊕-comm
      }
    }

  t : Bool → ℤ₃
  t false = 𝟘
  t true  = 𝟙

  private
    open Base M using () renaming (pool to poolᵗ)
    open Base ℕ+ using (pool)

    ones : Bool → ℕ
    ones false = 0
    ones true  = 1

    class : ℕ → ℤ₃
    class zero    = 𝟘
    class (suc n) = next (class n)

    pool-class : ∀ as → poolᵗ t as ≡ class (pool ones as)
    pool-class []           = refl
    pool-class (false ∷ as) = pool-class as
    pool-class (true ∷ as)  = cong next (pool-class as)

    ones≤length : ∀ as → pool ones as ≤ length as
    ones≤length []           = z≤n
    ones≤length (false ∷ as) = m≤n⇒m≤1+n (ones≤length as)
    ones≤length (true ∷ as)  = s≤s (ones≤length as)

    class-injective : ∀ {m n} → m ≤ 2 → n ≤ 2 → class m ≡ class n → m ≡ n
    class-injective z≤n             z≤n             _ = refl
    class-injective (s≤s z≤n)       (s≤s z≤n)       _ = refl
    class-injective (s≤s (s≤s z≤n)) (s≤s (s≤s z≤n)) _ = refl
    class-injective z≤n             (s≤s z≤n)       ()
    class-injective z≤n             (s≤s (s≤s z≤n)) ()
    class-injective (s≤s z≤n)       z≤n             ()
    class-injective (s≤s z≤n)       (s≤s (s≤s z≤n)) ()
    class-injective (s≤s (s≤s z≤n)) z≤n             ()
    class-injective (s≤s (s≤s z≤n)) (s≤s z≤n)       ()

    small : ∀ as bs → length as ≡ length bs → length as ≤ 2 → poolᵗ t as ≡ poolᵗ t bs → pool ones as ≡ pool ones bs
    small as bs len le e = class-injective
      (≤-trans (ones≤length as) le)
      (≤-trans (ones≤length bs) (≤-trans (≤-reflexive (sym len)) le))
      (trans (sym (pool-class as)) (trans e (pool-class bs)))

  xs ys : List Bool
  xs = false ∷ false ∷ false ∷ []
  ys = true ∷ true ∷ true ∷ []

  equal-pools : poolᵗ t xs ≡ poolᵗ t ys
  equal-pools = refl

  unlinked : ¬ Base.LinkedAt M t 2 3
  unlinked linked = 0≢3 (invariant M t ℕ+ ones small (linked xs ys refl refl equal-pools))
    where
    0≢3 : ¬ pool ones xs ≡ pool ones ys
    0≢3 ()

  insufficient : Insufficient M t 2 3
  insufficient = unlinked⇒insufficient M t unlinked

------------------------------------------------------------------------
-- (b) an antichain in an idempotent monoid

module Antichain where

  M : CommutativeMonoid _ _
  M = Direct.commutativeMonoid ∨-commutativeMonoid ∨-commutativeMonoid

  t : Bool → Bool × Bool
  t false = true , false
  t true  = false , true

  idempotent : ∀ m → CommutativeMonoid._≈_ M (CommutativeMonoid._∙_ M m m) m
  idempotent (a , b) = ∨-idem a , ∨-idem b

  private
    open Base M using () renaming (pool to poolᵗ)
    open Base ℕ+ using (pool)

    ones : Bool → ℕ
    ones false = 0
    ones true  = 1

    small : ∀ as bs → length as ≡ length bs → length as ≤ 2 →
            CommutativeMonoid._≈_ M (poolᵗ t as) (poolᵗ t bs) → pool ones as ≡ pool ones bs
    small []               []                       _ _ _ = refl
    small (false ∷ [])         (false ∷ [])         _ _ _ = refl
    small (true ∷ [])          (true ∷ [])          _ _ _ = refl
    small (false ∷ [])         (true ∷ [])          _ _ (() , _)
    small (true ∷ [])          (false ∷ [])         _ _ (() , _)
    small (false ∷ false ∷ []) (false ∷ false ∷ []) _ _ _ = refl
    small (false ∷ false ∷ []) (false ∷ true ∷ [])  _ _ (_ , ())
    small (false ∷ false ∷ []) (true ∷ false ∷ [])  _ _ (_ , ())
    small (false ∷ false ∷ []) (true ∷ true ∷ [])   _ _ (() , _)
    small (false ∷ true ∷ [])  (false ∷ false ∷ []) _ _ (_ , ())
    small (false ∷ true ∷ [])  (false ∷ true ∷ [])  _ _ _ = refl
    small (false ∷ true ∷ [])  (true ∷ false ∷ [])  _ _ _ = refl
    small (false ∷ true ∷ [])  (true ∷ true ∷ [])   _ _ (() , _)
    small (true ∷ false ∷ [])  (false ∷ false ∷ []) _ _ (_ , ())
    small (true ∷ false ∷ [])  (false ∷ true ∷ [])  _ _ _ = refl
    small (true ∷ false ∷ [])  (true ∷ false ∷ [])  _ _ _ = refl
    small (true ∷ false ∷ [])  (true ∷ true ∷ [])   _ _ (() , _)
    small (true ∷ true ∷ [])   (false ∷ false ∷ []) _ _ (() , _)
    small (true ∷ true ∷ [])   (false ∷ true ∷ [])  _ _ (() , _)
    small (true ∷ true ∷ [])   (true ∷ false ∷ [])  _ _ (() , _)
    small (true ∷ true ∷ [])   (true ∷ true ∷ [])   _ _ _ = refl
    small []               (_ ∷ _)          () _ _
    small (_ ∷ [])         []               () _ _
    small (_ ∷ [])         (_ ∷ _ ∷ _)      () _ _
    small (_ ∷ _ ∷ [])     []               () _ _
    small (_ ∷ _ ∷ [])     (_ ∷ [])         () _ _
    small (_ ∷ _ ∷ [])     (_ ∷ _ ∷ _ ∷ _)  () _ _
    small (_ ∷ _ ∷ _ ∷ _)  _                _ (s≤s (s≤s ())) _

  xs ys : List Bool
  xs = false ∷ false ∷ true ∷ []
  ys = false ∷ true ∷ true ∷ []

  equal-pools : CommutativeMonoid._≈_ M (poolᵗ t xs) (poolᵗ t ys)
  equal-pools = refl , refl

  unlinked : ¬ Base.LinkedAt M t 2 3
  unlinked linked = 1≢2 (invariant M t ℕ+ ones small (linked xs ys refl refl equal-pools))
    where
    1≢2 : ¬ pool ones xs ≡ pool ones ys
    1≢2 ()

  insufficient : Insufficient M t 2 3
  insufficient = unlinked⇒insufficient M t unlinked

------------------------------------------------------------------------
-- Positive instances

max-linked : ∀ n → Base.LinkedAt ⊔-0-commutativeMonoid (λ x → x) 2 n
max-linked = selective-linked ⊔-0-commutativeMonoid (λ x → x) ⊔-sel

sum-linked : ∀ n → Base.LinkedAt ℕ+ (λ x → x) 2 n
sum-linked = submonoid-linked ℕ+ (λ x → x) ((0 , refl) , λ x y → x + y , refl)

times-linked : ∀ n → Base.LinkedAt *-1-commutativeMonoid (λ x → x) 2 n
times-linked = submonoid-linked *-1-commutativeMonoid (λ x → x) ((1 , refl) , λ x y → x * y , refl)

max-sum-linked : ∀ n → Base.LinkedAt (Direct.commutativeMonoid ⊔-0-commutativeMonoid ℕ+)
                                     (λ p → proj₁ p , proj₂ p) 2 n
max-sum-linked n = product-linked ⊔-0-commutativeMonoid ℕ+ (λ x → x) (λ x → x)
  (s≤s (s≤s z≤n)) (max-linked n) (sum-linked n)
