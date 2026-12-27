{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- PAIRS with a nuisance and no minimal statistic (UAT.md, "B20f").
--
-- ~ is "same posterior of θ", with the nuisance integrated or profiled
-- out.  Unlike a likelihood it need not respect adding data: two sets
-- can agree now and differ once the same data are added to both.
--
--   Always xs ys     same size, and ~ after adding any data to both
--   Settled K        at size K, ~ gives Always: what agrees now agrees for
--                    good
--
-- The statements are types; the theorem of each name is below, for an
-- equivalence ~ that ignores order (IsPosterior).
--
--   SmallSizes       settled and sufficient at all sizes up to d, and
--                    linked at n: equal pools of n data give Always
--   OneSize          the same from one size K ≥ d, if Always is
--                    cancellative and pools are stably linked
--   Now              Always gives ~, so t is sufficient for ~ at n
--   FromMinimal      a statistic that is sufficient for ~ at every size and
--                    minimal at size K makes K settled: the hypotheses of
--                    UAT.Exchange.Minimal give those here
--   CancelMinimal    and Always cancellative, if it is minimal at every
--                    size and its monoid is cancellative
--
-- Route: Always is the syntactic congruence of ~ (UAT.Exchange.Syntactic
-- has it for a function P).  It respects adding data by definition, so the
-- linked theorems apply to it.
------------------------------------------------------------------------

module UAT.Exchange.Settled where

open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.Definitions using (LeftCancellative)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (++-assoc; ++-identityʳ; length-++)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++⁺ʳ; ↭-length)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (≤-trans)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Level using (Level; _⊔_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Binary.Structures using (IsEquivalence)

import UAT.Exchange.Base as Base
open import UAT.Exchange.Chains using (pool-++)
open import UAT.Exchange.Minimal using (MinimalAt)
open import UAT.Exchange.Theorem using (linked-theorem; stably-linked-theorem; smaller-sizes)

private
  variable
    c ℓ c′ ℓ′ x r : Level

------------------------------------------------------------------------
-- Statements

module _ {X : Set x} (_~_ : Rel (List X) r) where

  Always : Rel (List X) (x ⊔ r)
  Always xs ys = length xs ≡ length ys × (∀ zs → (xs ++ zs) ~ (ys ++ zs))

  Settled : ℕ → Set (x ⊔ r)
  Settled K = ∀ xs ys → length xs ≡ K → length ys ≡ K → xs ~ ys → Always xs ys

  module _ (M : CommutativeMonoid c ℓ) (t : X → CommutativeMonoid.Carrier M) where
    open Base M using (LinkedAt; StablyLinkedAt; SufficientAt; SufficientUpTo; Cancellative)

    SmallSizes : Set (x ⊔ ℓ ⊔ r)
    SmallSizes = ∀ {d} → (∀ k → k ≤ d → Settled k) → SufficientUpTo t _~_ d →
      ∀ n → LinkedAt t d n → SufficientAt t Always n

    OneSize : Set (x ⊔ ℓ ⊔ r)
    OneSize = Cancellative Always → ∀ {d K} → d ≤ K → Settled K → SufficientAt t _~_ K →
      ∀ n → StablyLinkedAt t d n → SufficientAt t Always n

    Now : Set (x ⊔ ℓ ⊔ r)
    Now = ∀ n → SufficientAt t Always n → SufficientAt t _~_ n

    -- t may be any embedder here: MinimalAt does not mention its pool.
    module _ (N : CommutativeMonoid c′ ℓ′) (s : X → CommutativeMonoid.Carrier N) where

      private
        SufficientN : Set _
        SufficientN = ∀ n → Base.SufficientAt N s _~_ n

      FromMinimal : Set _
      FromMinimal = SufficientN → ∀ K → MinimalAt M t N s _~_ K → Settled K

      CancelMinimal : Set _
      CancelMinimal = LeftCancellative (CommutativeMonoid._≈_ N) (CommutativeMonoid._∙_ N) →
        SufficientN → (∀ K → MinimalAt M t N s _~_ K) → Cancellative Always

------------------------------------------------------------------------
-- Proofs

module _ {X : Set x} (_~_ : Rel (List X) r) where

  always-now : ∀ xs ys → Always _~_ xs ys → xs ~ ys
  always-now xs ys (_ , same) = ≡.subst₂ _~_ (++-identityʳ xs) (++-identityʳ ys) (same [])

  private
    add : ∀ {xs ys : List X} (zs : List X) → length xs ≡ length ys → length (xs ++ zs) ≡ length (ys ++ zs)
    add {xs} {ys} zs len = ≡.trans (length-++ xs) (≡.trans (≡.cong (_+ length zs) len) (≡.sym (length-++ ys)))

  always-add : ∀ xs ys zs → Always _~_ xs ys → Always _~_ (xs ++ zs) (ys ++ zs)
  always-add xs ys zs (len , same) = add {xs} {ys} zs len , λ ws →
    ≡.subst₂ _~_ (≡.sym (++-assoc xs zs ws)) (≡.sym (++-assoc ys zs ws)) (same (zs ++ ws))

  module _ (M : CommutativeMonoid c ℓ) (t : X → CommutativeMonoid.Carrier M) where
    open Base M using (IsPosterior; Congruent; SufficientAt; SufficientUpTo)

    now : Now _~_ M t
    now n suff xs ys lx ly e = always-now xs ys (suff xs ys lx ly e)

    module _ (post : IsPosterior _~_) where

      private
        module E = IsEquivalence (IsPosterior.isEquiv post)

      always-posterior : IsPosterior (Always _~_)
      always-posterior = record
        { isEquiv = record
          { refl  = ≡.refl , λ _ → E.refl
          ; sym   = λ (l , f) → ≡.sym l , λ zs → E.sym (f zs)
          ; trans = λ (l , f) (l′ , f′) → ≡.trans l l′ , λ zs → E.trans (f zs) (f′ zs)
          }
        ; reorder = λ p → ↭-length p , λ zs → IsPosterior.reorder post (++⁺ʳ zs p)
        }

      private
        congruent : ∀ d → Congruent (Always _~_) d
        congruent _ as bs zs _ _ = always-add as bs zs

      small-sizes : SmallSizes _~_ M t
      small-sizes {d} settled suff n linked =
        linked-theorem M t (Always _~_) always-posterior (congruent d) upto n linked
        where
        upto : SufficientUpTo t (Always _~_) d
        upto k le xs ys lx ly e = settled k le xs ys lx ly (suff k le xs ys lx ly e)

      one-size : OneSize _~_ M t
      one-size cancel {d} {K} d≤K settled suff n linked =
        stably-linked-theorem M t (Always _~_) always-posterior (congruent d) cancel upto n linked
        where
        at-K : SufficientAt t (Always _~_) K
        at-K xs ys lx ly e = settled xs ys lx ly (suff xs ys lx ly e)

        -- smaller sizes, padding with a datum of one of the sets
        upto : SufficientUpTo t (Always _~_) d
        upto zero    _  []       []       _  _  _ = ≡.refl , λ _ → E.refl
        upto zero    _  (_ ∷ _)  _        ()
        upto zero    _  []       (_ ∷ _)  _  ()
        upto (suc m) _  []       _        ()
        upto (suc m) le (z ∷ xs) ys       lx ly e =
          smaller-sizes M t (Always _~_) z cancel (≤-trans le d≤K) at-K (z ∷ xs) ys lx ly e

    module _ (N : CommutativeMonoid c′ ℓ′) (s : X → CommutativeMonoid.Carrier N) where

      private
        module N = CommutativeMonoid N

        -- equal size and pool of s give Always, if s is sufficient
        gives : (∀ n → Base.SufficientAt N s _~_ n) → ∀ xs ys → length xs ≡ length ys →
          Base.pool N s xs N.≈ Base.pool N s ys → Always _~_ xs ys
        gives suff xs ys len e = len , λ zs →
          suff (length (xs ++ zs)) (xs ++ zs) (ys ++ zs) ≡.refl (≡.sym (add {xs} {ys} zs len))
            (N.trans (pool-++ N s xs zs) (N.trans (N.∙-congʳ e) (N.sym (pool-++ N s ys zs))))

      from-minimal : FromMinimal _~_ M t N s
      from-minimal suff K minimal xs ys lx ly same =
        gives suff xs ys (≡.trans lx (≡.sym ly)) (minimal xs ys lx ly same)

      cancel-minimal : CancelMinimal _~_ M t N s
      cancel-minimal cancel suff minimal xs ys zs len always = gives suff xs ys len
        (cancel (Base.pool N s zs) (Base.pool N s xs) (Base.pool N s ys)
          (N.trans (swap xs) (N.trans equal (N.sym (swap ys)))))
        where
        swap : ∀ us → (Base.pool N s zs N.∙ Base.pool N s us) N.≈ Base.pool N s (us ++ zs)
        swap us = N.trans (N.comm _ _) (N.sym (pool-++ N s us zs))

        equal : Base.pool N s (xs ++ zs) N.≈ Base.pool N s (ys ++ zs)
        equal = minimal (length (xs ++ zs)) (xs ++ zs) (ys ++ zs) ≡.refl
          (≡.sym (add {xs} {ys} zs len)) (always-now (xs ++ zs) (ys ++ zs) always)
