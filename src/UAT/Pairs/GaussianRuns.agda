{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The linear-Gaussian model over runs: the proofs of ModelErrors and
-- Retrained of UAT.Pairs.GaussianStatements.
--
--   model-errors  Reuse with the positive M² (π + N) cancelled
--   retrained     ReuseFair with M (π + N) cancelled, for the fair head,
--                 then the mean over runs
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.GaussianRuns
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Level using (Level)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; 0<fromℕ-suc)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤-≤; 0≤+0<; 0<*0<)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.ScalingStatements F L using (Expectation; Errors)
open import UAT.Pairs.GaussianForms F L using (cancel-≤)
open import UAT.Pairs.GaussianStatements F L
open import UAT.Pairs.GaussianSizes F L using (reuse; reuse-fair; module Sized)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  sq : A → A
  sq x = x * x

  variable
    w w₂ w₃ w₄ : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

private
  split-off : ∀ x y → x ≈ (y + (x - y))
  split-off = solve 2 (λ x y → x := y :+ (x :+ (:- y))) refl

  -- k y ≤ k′ z and k c ≈ k′, with k > 0
  price : ∀ {k k′ c y z} → 0# < k → (k * c) ≈ k′ → (k * y) ≤ (k′ * z) → y ≤ (c * z)
  price 0<k kc h = cancel-≤ 0<k (≤-respʳ-≈ (trans (*-cong (sym kc) refl) (*-assoc _ _ _)) h)

module _ {X : Set w} {𝒯 : Set w₂} (truth : Expectation 𝒯) (datum : 𝒯 → Expectation X) (k : ℕ)
         (P I : _) (π : A) {Ω : Set w₃} (E : Expectation Ω) {ℋ : Set w₄}
         (err : Ω → ℋ → Error truth datum k) where

  open Expectation E

  model-errors : ModelErrors truth datum k P I π E err
  model-errors inf U M′ more S S′ invM invN c price-c headM headN floorM floorN bestM bestN
               okM okN okdM okdN = record
    { floor = floorN
    ; reused = reused
    ; split = λ r → split-off _ _
    ; best = λ r → proj₁ (bestN r) (headM r)
    ; moved = moved
    ; nonneg = λ r → Sized.loss≥0 truth datum k P I π inf (err r (headN r)) (U r (headN r)) N S′ invN
    ; okLoss = okN
    ; okEmb = okM
    ; okM = okdM
    ; okN = okdN
    ; okRest = ok-const 0# , ok-cong (λ _ → sym (zeroˡ 0#)) (ok-const 0#)
    }
    where
    open Informed inf
    M N : ℕ
    M = suc M′
    N = M +ℕ more
    reused : Ω → A
    reused r = loss truth datum k N S′ (err r (headM r))
    0<K : 0# < (sq (fromℕ M) * (π + fromℕ N))
    0<K = 0<*0< (0<*0< (0<fromℕ-suc M′) (0<fromℕ-suc M′)) (0≤+0< 0≤π (0<fromℕ-suc (M′ +ℕ more)))
    moved : ∀ r → reused r ≤ ((c * (floorM r + (loss truth datum k M S (err r (headM r)) - floorM r))) + 0#)
    moved r = ≤-respʳ-≈ (trans (*-cong refl (split-off _ _)) (sym (+-identityʳ _)))
      (price 0<K price-c
        (reuse truth datum k P I π inf M more S S′ invM invN (err r (headM r)) (U r (headM r))))

  retrained : Retrained truth datum k P I π E err
  retrained inf U M′ more S S′ invM invN c price-c fair headN floorN isFair bestN okF okL okd =
    ≤-respʳ-≈ (trans (mean-+ okcF okd) (+-cong (mean-* c okF) refl))
      (mean-mono okL (ok-+ okcF okd) pointwise)
    where
    open Informed inf
    M N : ℕ
    M = suc M′
    N = M +ℕ more
    okcF : Ok (λ r → c * loss truth datum k M S (err r (fair r)))
    okcF = ok-* c okF
    0<K : 0# < (fromℕ M * (π + fromℕ N))
    0<K = 0<*0< (0<fromℕ-suc M′) (0≤+0< 0≤π (0<fromℕ-suc (M′ +ℕ more)))
    pointwise : ∀ r → loss truth datum k N S′ (err r (headN r)) ≤
      ((c * loss truth datum k M S (err r (fair r))) +
       (loss truth datum k N S′ (err r (headN r)) - floorN r))
    pointwise r = ≤-respˡ-≈ (sym (split-off _ (floorN r))) (+-mono-≤-≤
      (≤-trans (proj₁ (bestN r) (fair r)) (price 0<K price-c (reuse-fair truth datum k P I π inf M more
        S S′ invM invN (err r (fair r)) (U r (fair r)) (isFair r))))
      ≤-refl)
