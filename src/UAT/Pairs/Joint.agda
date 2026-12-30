{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A mean over truths and data together: ω is drawn first, then z from a finite
-- law that depends on ω.  G has a mean if (weight of z) · G (ω , z) has, for
-- each z.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.Joint
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Level using (Level)

open IsOrderedHeytingField F

open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (module Means)
open import UAT.Pairs.SmoothHead F L using (law-mono)
open import UAT.Pairs.Floor F L using ()
  renaming (mean-cong to law-cong; mean-const to law-const; mean-+ to law-+; mean-*ˡ to law-*)

private
  variable
    w : Level

module _ {Ω : Set w} (Π : Expectation Ω) {K : ℕ} (law : Ω → Law K) where

  open Expectation Π
  open Means Π

  Weighted : Set _
  Weighted = ∀ z → Ok (λ ω → Law.weight (law ω) z)

  joint : Weighted → Expectation (Ω × Fin K)
  joint okw = record
    { Ok         = λ G → ∀ z → Ok (λ ω → Law.weight (law ω) z * G (ω , z))
    ; mean       = λ G → mean (λ ω → Law.mean (law ω) (λ z → G (ω , z)))
    ; ok-cong    = λ e okf z → ok-cong (λ ω → *-cong refl (e (ω , z))) (okf z)
    ; ok-const   = λ c z → ok-cong (λ ω → *-comm c _) (ok-* c (okw z))
    ; ok-+       = λ okf okg z → ok-cong (λ ω → sym (distribˡ _ _ _)) (ok-+ (okf z) (okg z))
    ; ok-*       = λ c okf z → ok-cong (λ ω → swap c _ _) (ok-* c (okf z))
    ; mean-const = λ c → trans (sym (mean-cong (ok-const c) (λ ω → sym (law-const (law ω) c)))) (mean-const c)
    ; mean-+     = λ okf okg → trans (sym (mean-cong (ok-+ (whole okf) (whole okg)) (λ ω → sym (law-+ (law ω) _ _)))) (mean-+ (whole okf) (whole okg))
    ; mean-*     = λ c okf → trans (sym (mean-cong (ok-* c (whole okf)) (λ ω → sym (law-* (law ω) c _)))) (mean-* c (whole okf))
    ; mean-mono  = λ okf okg le → mean-mono (whole okf) (whole okg) (λ ω → law-mono (law ω) (λ z → le (ω , z)))
    }
    where
    whole : ∀ {G : Ω → Fin K → A} → (∀ z → Ok (λ ω → Law.weight (law ω) z * G ω z)) → Ok (λ ω → Law.mean (law ω) (G ω))
    whole = ok-total K
    swap : ∀ c x y → (c * (x * y)) ≈ (x * (c * y))
    swap c x y = trans (sym (*-assoc c x y)) (trans (*-cong (*-comm c x) refl) (*-assoc x c y))
