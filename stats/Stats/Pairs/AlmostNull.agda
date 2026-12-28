{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem from a continuous head that is right off a P-null
-- set, for data of full support.  Each proof has the type of the same
-- name in Stats.Pairs.AlmostStatements:
--
--   null-dense          the data sets off a null set are dense
--   almost-sufficient, almost-head, almost-pairs   the conclusions of
--                       Stats.Pairs.Almost from a head right off a null
--                       set, under every δ_θ₀ + δ_θ₁
--   almost-one-prior-sufficient, almost-one-prior-head,
--   almost-one-prior-pairs   and under one prior
--
-- Route for null-dense.  Take U as FullSupport gives it at xs; bad
-- vanishes somewhere U is positive (Stats.Pairs.OffNull).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AlmostNull (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)

open Bounded (Lebesgue.A (lemOf lem₁)) using (signedRing)
open SgLinAlg signedRing using (Vec)
open SignedTest lem₁ using (SgT; FinT; FinTs)

open import Stats.Pairs.Almost lem₁
open import Stats.Pairs.AlmostStatements lem₁
open import Stats.Pairs.OffNull lem₁ using (off-null)

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
         {e} {D : Set e} {m : ℕ} (tstar : D → Vec k) (tω : D → Vec m) (M : ℕ)
         (q : Vec m → SgT Θ) (finq : ∀ z → FinT (q z))
         (𝒳 : QBS S) (sets : Setoid.Carrier (QBS.Carrier 𝒳) → (Fin M → D)) where

  null-dense : NullDense {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  null-dense P bad null full xs n = sets x , (x , proj₁ (proj₂ found) , refl) , near x (proj₂ (proj₂ found))
    where
    support = full xs n
    U = proj₁ support
    near = proj₂ (proj₂ support)

    found = off-null {𝒳} P bad U null (proj₁ (proj₂ support))
    x = proj₁ found

  private
    good : ∀ bad μ → HeadRightOff {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets bad μ →
      HeadRightOn {Θ} η A-stat finη finA tstar tω M q finq
        (GoodOff {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets bad) μ
    good bad μ right xs (x , off , refl) = right x off

  almost-sufficient : AlmostSufficient {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  almost-sufficient P bad null full continuous right =
    dense-sufficient {Θ} η A-stat finη finA tstar tω M q finq _ continuous
      (null-dense P bad null full) (λ θ₀ θ₁ → good bad _ (right θ₀ θ₁))

  almost-head : AlmostHead {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  almost-head P bad null full continuous right =
    dense-head {Θ} η A-stat finη finA tstar tω M q finq _ continuous
      (null-dense P bad null full) (λ θ₀ θ₁ → good bad _ (right θ₀ θ₁))

  almost-pairs : AlmostPairs {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  almost-pairs P bad null full continuous right =
    dense-pairs {Θ} η A-stat finη finA tstar tω M q finq _ continuous
      (null-dense P bad null full) (λ θ₀ θ₁ → good bad _ (right θ₀ θ₁))

  almost-one-prior-sufficient : AlmostOnePriorSufficient {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  almost-one-prior-sufficient P bad null full μ continuous proper right =
    one-prior-sufficient {Θ} η A-stat finη finA tstar tω M q finq _ μ continuous
      (null-dense P bad null full) proper (good bad μ right)

  almost-one-prior-head : AlmostOnePriorHead {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  almost-one-prior-head P bad null full μ continuous proper right =
    one-prior-head {Θ} η A-stat finη finA tstar tω M q finq _ μ continuous
      (null-dense P bad null full) proper (good bad μ right)

  almost-one-prior-pairs : AlmostOnePriorPairs {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
  almost-one-prior-pairs P bad null full μ continuous proper right =
    one-prior-pairs {Θ} η A-stat finη finA tstar tω M q finq _ μ continuous
      (null-dense P bad null full) proper (good bad μ right)
