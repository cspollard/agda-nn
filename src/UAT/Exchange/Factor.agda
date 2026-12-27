{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- (b) Equal pools of n data give equal P if and only if P at size n
-- factorises through the image of the pool, in exactly one way
-- (UAT.Exchange.CategoricalStatements, FactorsIff and FactorUnique).
-- The image is the data sets of size n, equal when their pools are, so
-- no choice of a data set for a point of M is made.
------------------------------------------------------------------------

module UAT.Exchange.Factor where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)

open import UAT.Exchange.CategoricalStatements

module _ {c₁ ℓ₁ c₂ ℓ₂ c₃ ℓ₃} (X : Setoid c₁ ℓ₁) (M : CommutativeMonoid c₂ ℓ₂)
         (t : Func X (CommutativeMonoid.setoid M)) (Y : Setoid c₃ ℓ₃)
         (P : _ → Setoid.Carrier Y) where

  private
    module Y = Setoid Y

  factors-iff : FactorsIff X M t Y P
  factors-iff n = to , from
    where
    to : Determined X M t Y P n → Factorisation X M t Y P n
    to determined = record
      { factor  = record
        { to   = λ a → P (proj₁ a)
        ; cong = λ {a} {b} e → determined (proj₁ a) (proj₁ b) (proj₂ a) (proj₂ b) e
        }
      ; factors = λ _ _ → Y.refl
      }

    from : Factorisation X M t Y P n → Determined X M t Y P n
    from f xs ys lx ly e =
      Y.trans (Y.sym (factors xs lx)) (Y.trans (Func.cong factor e) (factors ys ly))
      where open Factorisation f

  factor-unique : FactorUnique X M t Y P
  factor-unique n f g (xs , p) =
    Y.trans (Factorisation.factors f xs p) (Y.sym (Factorisation.factors g xs p))
