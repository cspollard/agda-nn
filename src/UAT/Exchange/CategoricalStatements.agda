{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sufficiency as a factorisation through the pool, the statements
-- (UAT.md, "B20").  Pure algebra over setoids and commutative monoids.
--
-- X is a setoid of data.  F X is the lists under permutation up to the
-- equality of X, with ++ (FX below, from the standard library).
--
--   Free            (a) for t : X → M the pool is a monoid homomorphism
--                   F X → M that extends t, and the only one
--                   (UAT.Exchange.Free)
--   Factorisation N (b) P at size N factorises through the image of the
--                   pool; FactorsIff: if and only if equal pools of N
--                   data give equal P; the factor is unique
--                   (UAT.Exchange.Factor)
--   Syntactic       (c) xs ≈ₛ ys if they have the same size and
--                   P (xs ++ zs) = P (ys ++ zs) for all zs: the largest
--                   congruence inside "same size, same P"; t is
--                   sufficient at every size if and only if equal size
--                   and pool give ≈ₛ; F X/≈ₛ is a commutative monoid
--                   and x ↦ [ x ] is terminal among sufficient embedders
--                   (UAT.Exchange.Syntactic)
--   Generated       (d) Linked d is the least equivalence, closed under
--                   ++ and permutation, that contains the pairs of equal
--                   size ≤ d with equal pools; and linked-theorem as a
--                   statement about factorisations
--                   (UAT.Exchange.Generated)
------------------------------------------------------------------------

module UAT.Exchange.CategoricalStatements where

open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Construct.DirectProduct as Direct
open import Algebra.Morphism.Structures using (module MonoidMorphisms)
open import Algebra.Structures using (IsCommutativeMonoid)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; length)
import Data.List.Relation.Binary.Permutation.Propositional as Propositional
import Data.List.Relation.Binary.Permutation.Setoid as Permutation
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PermutationProperties
open import Data.Nat.Base using (ℕ; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Level using (Level; _⊔_; suc)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
import Relation.Binary.PropositionalEquality.Properties as ≡ₚ
import Relation.Binary.PropositionalEquality.Core as ≡
open import Relation.Binary.Structures using (IsEquivalence)

import UAT.Exchange.Base as Base

private
  variable
    c ℓ c₁ ℓ₁ c₂ ℓ₂ c₃ ℓ₃ r : Level

------------------------------------------------------------------------
-- Data sets

-- The free commutative monoid on X: lists up to order.
FX : Setoid c ℓ → CommutativeMonoid c (c ⊔ ℓ)
FX X = PermutationProperties.++-commutativeMonoid X

------------------------------------------------------------------------
-- (a)  F X is free

module _ (X : Setoid c₁ ℓ₁) (M : CommutativeMonoid c₂ ℓ₂) (t : Func X (CommutativeMonoid.setoid M)) where

  private
    module M = CommutativeMonoid M
    open MonoidMorphisms (CommutativeMonoid.rawMonoid (FX X)) M.rawMonoid

  poolₜ : List (Setoid.Carrier X) → M.Carrier
  poolₜ = Base.pool M (t ⟨$⟩_)

  -- h is a homomorphism F X → M that extends t.
  Extends : (List (Setoid.Carrier X) → M.Carrier) → Set (c₁ ⊔ ℓ₁ ⊔ ℓ₂)
  Extends h = IsMonoidHomomorphism h × (∀ x → h [ x ] M.≈ t ⟨$⟩ x)

  Free : Set (c₁ ⊔ ℓ₁ ⊔ c₂ ⊔ ℓ₂)
  Free = Extends poolₜ × (∀ h → Extends h → ∀ xs → h xs M.≈ poolₜ xs)

------------------------------------------------------------------------
-- (b)  Factorisation through the image of the pool

module _ (X : Setoid c₁ ℓ₁) (M : CommutativeMonoid c₂ ℓ₂) (t : Func X (CommutativeMonoid.setoid M))
         (Y : Setoid c₃ ℓ₃) (P : List (Setoid.Carrier X) → Setoid.Carrier Y) where

  private
    module M = CommutativeMonoid M
    module Y = Setoid Y
    pooled = poolₜ X M t

  -- The data sets of size n, equal when their pools are.
  Image : ℕ → Setoid c₁ ℓ₂
  Image n = record
    { Carrier = Σ[ xs ∈ List (Setoid.Carrier X) ] length xs ≡ n
    ; _≈_     = λ a b → pooled (proj₁ a) M.≈ pooled (proj₁ b)
    ; isEquivalence = record { refl = M.refl ; sym = M.sym ; trans = M.trans }
    }

  record Factorisation (n : ℕ) : Set (c₁ ⊔ ℓ₂ ⊔ c₃ ⊔ ℓ₃) where
    field
      factor  : Func (Image n) Y
      factors : ∀ xs (p : length xs ≡ n) → factor ⟨$⟩ (xs , p) Y.≈ P xs

  -- Equal pools of n data give equal P.
  Determined : ℕ → Set (c₁ ⊔ ℓ₂ ⊔ ℓ₃)
  Determined = Base.SufficientAt M (t ⟨$⟩_) (λ xs ys → P xs Y.≈ P ys)

  FactorsIff : Set (c₁ ⊔ ℓ₂ ⊔ c₃ ⊔ ℓ₃)
  FactorsIff = ∀ n → (Determined n → Factorisation n) × (Factorisation n → Determined n)

  FactorUnique : Set (c₁ ⊔ ℓ₂ ⊔ c₃ ⊔ ℓ₃)
  FactorUnique = ∀ n (f g : Factorisation n) i →
    Factorisation.factor f ⟨$⟩ i Y.≈ Factorisation.factor g ⟨$⟩ i

------------------------------------------------------------------------
-- (c)  The syntactic congruence.  P is a function of data sets: it
-- ignores order.

module _ (X : Setoid c₁ ℓ₁) (Y : Setoid c₃ ℓ₃) (P : Func (CommutativeMonoid.setoid (FX X)) Y) where

  private
    module Y = Setoid Y
    open Permutation X using (_↭_)
    Data = List (Setoid.Carrier X)

  SameP : Rel Data ℓ₃
  SameP xs ys = P ⟨$⟩ xs Y.≈ P ⟨$⟩ ys

  SameSizeP : Rel Data ℓ₃
  SameSizeP xs ys = length xs ≡ length ys × SameP xs ys

  _≈ₛ_ : Rel Data (c₁ ⊔ ℓ₃)
  xs ≈ₛ ys = length xs ≡ length ys × (∀ zs → SameP (xs ++ zs) (ys ++ zs))

  SyntacticCongruence : Set (c₁ ⊔ ℓ₁ ⊔ ℓ₃)
  SyntacticCongruence = IsEquivalence _≈ₛ_ ×
    (∀ {xs ys us vs} → xs ≈ₛ ys → us ≈ₛ vs → (xs ++ us) ≈ₛ (ys ++ vs)) ×
    (∀ {xs ys} → xs ↭ ys → xs ≈ₛ ys) ×
    (∀ {xs ys} → xs ≈ₛ ys → SameSizeP xs ys)

  -- Every relation inside "same size, same P" that allows adding data.
  Largest : ∀ r → Set (c₁ ⊔ ℓ₃ ⊔ suc r)
  Largest r = (R : Rel Data r) → (∀ {xs ys} → R xs ys → SameSizeP xs ys) →
    (∀ {xs ys} zs → R xs ys → R (xs ++ zs) (ys ++ zs)) → ∀ {xs ys} → R xs ys → xs ≈ₛ ys

  -- F X/≈ₛ.
  Quotient : Set (c₁ ⊔ ℓ₃)
  Quotient = IsCommutativeMonoid _≈ₛ_ _++_ []

  quotient : Quotient → CommutativeMonoid c₁ (c₁ ⊔ ℓ₃)
  quotient q = record { isCommutativeMonoid = q }

  -- x ↦ [ x ] into F X/≈ₛ determines P at every size.
  UnitSufficient : Quotient → Set (c₁ ⊔ ℓ₃)
  UnitSufficient q = ∀ n → Base.SufficientAt (quotient q) [_] SameP n

  module _ (M : CommutativeMonoid c₂ ℓ₂) (t : Func X (CommutativeMonoid.setoid M)) where

    private
      module M = CommutativeMonoid M

    Sufficient : Set (c₁ ⊔ ℓ₂ ⊔ ℓ₃)
    Sufficient = ∀ n → Base.SufficientAt M (t ⟨$⟩_) SameP n

    PoolsGive : Set (c₁ ⊔ ℓ₂ ⊔ ℓ₃)
    PoolsGive = ∀ xs ys → length xs ≡ length ys → poolₜ X M t xs M.≈ poolₜ X M t ys → xs ≈ₛ ys

    SufficientIff : Set (c₁ ⊔ ℓ₂ ⊔ ℓ₃)
    SufficientIff = (Sufficient → PoolsGive) × (PoolsGive → Sufficient)

------------------------------------------------------------------------
-- The image of the pool as a commutative monoid: data sets, equal when
-- their pools are, under ++.

module _ (X : Setoid c₁ ℓ₁) (N : CommutativeMonoid c₂ ℓ₂) (s : Func X (CommutativeMonoid.setoid N)) where

  private
    module N = CommutativeMonoid N

  SamePool : Rel (List (Setoid.Carrier X)) ℓ₂
  SamePool xs ys = poolₜ X N s xs N.≈ poolₜ X N s ys

  ImageMonoid : Set (c₁ ⊔ ℓ₂)
  ImageMonoid = IsCommutativeMonoid SamePool _++_ []

  image : ImageMonoid → CommutativeMonoid c₁ ℓ₂
  image i = record { isCommutativeMonoid = i }

------------------------------------------------------------------------
-- x ↦ [ x ] is terminal among the sufficient embedders.  An embedder t
-- is taken with the size, (1 , t) into ℕ × M.

module _ (X : Setoid c₁ ℓ₁) (M : CommutativeMonoid c₂ ℓ₂) (t : Func X (CommutativeMonoid.setoid M)) where

  Sizes×M : CommutativeMonoid c₂ ℓ₂
  Sizes×M = Direct.commutativeMonoid ℕP.+-0-commutativeMonoid M

  sized : Func X (CommutativeMonoid.setoid Sizes×M)
  sized = record
    { to   = λ x → 1 , t ⟨$⟩ x
    ; cong = λ e → ≡.refl , Func.cong t e
    }

  module _ (Y : Setoid c₃ ℓ₃) (P : Func (CommutativeMonoid.setoid (FX X)) Y)
           (q : Quotient X Y P) (i : ImageMonoid X Sizes×M sized) where

    -- h is a homomorphism from the image to F X/≈ₛ that commutes with
    -- the embedders.
    Commutes : (List (Setoid.Carrier X) → List (Setoid.Carrier X)) → Set (c₁ ⊔ ℓ₂ ⊔ ℓ₃)
    Commutes h =
      MonoidMorphisms.IsMonoidHomomorphism (CommutativeMonoid.rawMonoid (image X Sizes×M sized i))
        (CommutativeMonoid.rawMonoid (quotient X Y P q)) h ×
      (∀ x → _≈ₛ_ X Y P (h [ x ]) [ x ])

    -- Exactly one such homomorphism, if t is sufficient.
    Terminal : Set (c₁ ⊔ ℓ₂ ⊔ ℓ₃)
    Terminal = Sufficient X Y P M t →
      Σ[ h ∈ (List (Setoid.Carrier X) → List (Setoid.Carrier X)) ]
        (Commutes h × (∀ h′ → Commutes h′ → ∀ xs → _≈ₛ_ X Y P (h′ xs) (h xs)))

    -- And only if: with such a homomorphism, t is sufficient.
    TerminalOnly : Set (c₁ ⊔ ℓ₂ ⊔ ℓ₃)
    TerminalOnly = ∀ h → Commutes h → Sufficient X Y P M t

------------------------------------------------------------------------
-- (d)  Exchanges are the congruence generated in degree ≤ d

module _ (M : CommutativeMonoid c₂ ℓ₂) {X : Set c₁} (t : X → CommutativeMonoid.Carrier M) where

  open Base M using (pool; Linked; LinkedAt; Congruent; SufficientAt; SufficientUpTo)
  private
    module M = CommutativeMonoid M
    open Propositional using (_↭_)

  -- An equivalence that ignores order, is closed under ++ and contains
  -- the pairs of equal size ≤ d with equal pools.
  record Closed (d : ℕ) (R : Rel (List X) r) : Set (c₁ ⊔ ℓ₂ ⊔ r) where
    field
      isEquivalence : IsEquivalence R
      permutation   : ∀ {xs ys} → xs ↭ ys → R xs ys
      joined        : ∀ {as bs cs ds} → R as bs → R cs ds → R (as ++ cs) (bs ++ ds)
      pairs         : ∀ as bs → length as ≡ length bs → length as ≤ d → pool t as M.≈ pool t bs → R as bs

  GeneratedBy : ∀ d r → Set (c₁ ⊔ ℓ₂ ⊔ suc r)
  GeneratedBy d r = Closed d (Linked t d) ×
    ((R : Rel (List X) r) → Closed d R → ∀ {xs ys} → Linked t d xs ys → R xs ys)

  -- The data as a setoid, for (b).
  discrete : Func (≡ₚ.setoid X) M.setoid
  discrete = record { to = t ; cong = λ e → M.reflexive (≡.cong t e) }

  -- If the pairs generate "same size and pool" at size n (LinkedAt d n),
  -- a P that respects adding data and factorises at sizes ≤ d
  -- factorises at n.
  FactorisationTheorem : (Y : Setoid c₃ ℓ₃) (P : List X → Setoid.Carrier Y) → Set (c₁ ⊔ ℓ₂ ⊔ c₃ ⊔ ℓ₃)
  FactorisationTheorem Y P = ∀ d →
    (∀ {xs ys} → xs ↭ ys → Setoid._≈_ Y (P xs) (P ys)) →
    Congruent (λ xs ys → Setoid._≈_ Y (P xs) (P ys)) d →
    (∀ m → m ≤ d → Factorisation (≡ₚ.setoid X) M discrete Y P m) →
    ∀ n → LinkedAt t d n → Factorisation (≡ₚ.setoid X) M discrete Y P n
