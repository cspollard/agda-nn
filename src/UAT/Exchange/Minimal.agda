{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- What a relation ~ between data sets, with no property at all, says
-- about the pool of an embedder t : X → M, through a statistic
-- s : X → N that is minimal for ~.
--
--   SamePoolOf s      equal pools of s
--   MinimalAt K       at size K, ~ gives equal pools of s
--   PoolsDetermine n  at size n, equal pools of t give equal pools of s
--
--   OneSizeMinimal    N cancellative, s minimal and t sufficient for ~
--                     at one size K ≥ d, and pools of t stably linked by
--                     exchanges of at most d data: the pool of t
--                     determines that of s at every such size
--   SmallSizesMinimal for any N (a maximum, say): minimal and sufficient
--                     at all sizes up to d, and linked at size n
--   FromStatistic     if s is sufficient for ~ at size n too, so is t
--
-- The statements are types, each followed below by its proof.
--
-- Route: ~ is in general neither congruent nor cancellative (marginal
-- likelihoods and profiles are not products over the data), so the linked
-- theorems do not apply to it.  "Equal pools of s" is a posterior
-- relation, congruent, and cancellative if N is, and it has s as a
-- minimal statistic.  Minimality and sufficiency at the training sizes
-- say that t is sufficient for it there, and the linked theorems
-- (UAT.Exchange.Theorem) carry that to the other sizes.
------------------------------------------------------------------------

module UAT.Exchange.Minimal where

open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.Definitions using (LeftCancellative)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
open import Data.Nat.Properties using (≤-trans)
open import Data.Product.Base using (proj₁; proj₂)
open import Level using (Level; _⊔_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

import UAT.Exchange.Base as Base
open import UAT.Exchange.Chains using (pool-↭)
open import UAT.Exchange.Statements using (MinimalSufficient)
open import UAT.Exchange.Theorem using (minimal-congruent; linked-theorem; stably-linked-theorem; smaller-sizes)

private
  variable
    c ℓ c′ ℓ′ x r : Level

module _ (M : CommutativeMonoid c ℓ) {X : Set x} (t : X → CommutativeMonoid.Carrier M)
         (N : CommutativeMonoid c′ ℓ′) (s : X → CommutativeMonoid.Carrier N) where
  private
    module N = CommutativeMonoid N
  open Base M using (LinkedAt; StablyLinkedAt; SufficientAt; SufficientUpTo)

  ----------------------------------------------------------------------
  -- Statements

  SamePoolOf : Rel (List X) ℓ′
  SamePoolOf xs ys = Base.pool N s xs N.≈ Base.pool N s ys

  PoolsDetermine : ℕ → Set (x ⊔ ℓ ⊔ ℓ′)
  PoolsDetermine n = SufficientAt t SamePoolOf n

  module _ (_~_ : Rel (List X) r) where

    MinimalAt : ℕ → Set (x ⊔ ℓ′ ⊔ r)
    MinimalAt K = ∀ xs ys → length xs ≡ K → length ys ≡ K → xs ~ ys → SamePoolOf xs ys

    OneSizeMinimal : Set (x ⊔ c′ ⊔ ℓ ⊔ ℓ′ ⊔ r)
    OneSizeMinimal = LeftCancellative N._≈_ N._∙_ → ∀ {d K} → d ≤ K → MinimalAt K → SufficientAt t _~_ K →
      ∀ n → StablyLinkedAt t d n → PoolsDetermine n

    SmallSizesMinimal : Set (x ⊔ ℓ ⊔ ℓ′ ⊔ r)
    SmallSizesMinimal = ∀ {d} → (∀ k → k ≤ d → MinimalAt k) → SufficientUpTo t _~_ d →
      ∀ n → LinkedAt t d n → PoolsDetermine n

    FromStatistic : Set (x ⊔ ℓ ⊔ ℓ′ ⊔ r)
    FromStatistic = ∀ n → Base.SufficientAt N s _~_ n → PoolsDetermine n → SufficientAt t _~_ n

  ----------------------------------------------------------------------
  -- Proofs

  private
    same-posterior : Base.IsPosterior M SamePoolOf
    same-posterior = record
      { isEquiv = record { refl = N.refl ; sym = N.sym ; trans = N.trans }
      ; reorder = pool-↭ N s
      }

    same-minimal : MinimalSufficient M t N s SamePoolOf
    same-minimal = record { sufficient = λ _ _ _ p → p ; minimal = λ _ _ _ p → p }

    mc = minimal-congruent M t N s SamePoolOf same-minimal

  module _ (_~_ : Rel (List X) r) where

    one-size-minimal : OneSizeMinimal _~_
    one-size-minimal cancelN {d} {K} d≤K minimal suff n linked =
      stably-linked-theorem M t SamePoolOf same-posterior (proj₁ mc d) cancel upto n linked
      where
      cancel = proj₂ mc cancelN

      at-K : SufficientAt t SamePoolOf K
      at-K xs ys lx ly e = minimal xs ys lx ly (suff xs ys lx ly e)

      -- smaller sizes, padding with a datum of one of the sets
      upto : SufficientUpTo t SamePoolOf d
      upto zero    _  []       []       _  _  _ = N.refl
      upto zero    _  (_ ∷ _)  _        ()
      upto zero    _  []       (_ ∷ _)  _  ()
      upto (suc m) _  []       _        ()
      upto (suc m) le (z ∷ xs) ys       lx ly e =
        smaller-sizes M t SamePoolOf z cancel (≤-trans le d≤K) at-K (z ∷ xs) ys lx ly e

    small-sizes-minimal : SmallSizesMinimal _~_
    small-sizes-minimal {d} minimal suff n linked =
      linked-theorem M t SamePoolOf same-posterior (proj₁ mc d) upto n linked
      where
      upto : SufficientUpTo t SamePoolOf d
      upto k le xs ys lx ly e = minimal k le xs ys lx ly (suff k le xs ys lx ly e)

    from-statistic : FromStatistic _~_
    from-statistic n sufficient determine xs ys lx ly e = sufficient xs ys lx ly (determine xs ys lx ly e)
