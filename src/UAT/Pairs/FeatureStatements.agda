{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The quality of PAIRS for any head and θ in any space (UAT.md, B31c, "Next, any
-- dimension and any head"): the statement and the parts it is made of.  All are
-- proved in UAT.Pairs.Feature.
--
-- P is the law of (θ , data) at one size, with the nuisance integrated out.  A head
-- gives another law with the same data; Q is that of a head at M, H and R at N.
-- All are expectations, so no density is needed, and θ and the data may be anything.
--
--   Within      KL (P ‖ Q) ≤ k, said by the Gibbs variational inequality:
--               E_P f − k ≤ log E_Q (exp f) for every f
--   Excess      e is what the trained head loses above every head of a class
--   T , U       m features of θ: T at N, U at M.  centre is their posterior mean,
--               est their mean under the head at M.  Rescaling from M to N is part of U
--   SubGauss    given the data, the features U have tails under the head at M no wider
--               than those of a normal law of variance λ in every direction
--   mismatch    from the ideal estimate at N to the average over blocks of the ideal
--               ones at M: the model's alone
--   gap         from the average over blocks of the head's estimates to the estimate s
--               that is used at N, a function of one pool
--   regret      a head R with estimate s is at most S + ½ dist² from P.  For normal
--               heads of one covariance (T scaled to make it 1) this is RegretNormal
--
--   Quality     loss N ≤ S + ½ (√mismatch + √(2λ (F + e_φ)) + √gap)² + e_N,
--               F what some embedder with k outputs attains at M.  p, q, r bound the
--               roots.  (F + e_φ is the loss of the BEST head on the embedder at M; the
--               error of the head trained at M does not enter.)
--
-- The parts: Transport (M: the loss bounds the error of the features), AverageSquare
-- and Averages (M to N), Triangle, RegretNormal and Loosen (N).
--
-- NOT claimed: that mismatch, gap or S is small, or λ near N/M.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.FeatureStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SmoothStatements F L using (Exp)

private
  variable
    w v : Level

sq : A → A
sq x = x * x

½ : A
½ = 1/[1+ 1 ]

------------------------------------------------------------------------
-- Losses

module _ (exp : Op₁ A) {Ω : Set w} where

  Within : Expectation Ω → Expectation Ω → A → Set (a ⊔ˡ w ⊔ˡ ℓ₃)
  Within P Q k = ∀ f → Expectation.Ok P f → Expectation.Ok Q (λ x → exp (f x)) →
    exp (Expectation.mean P f - k) ≤ Expectation.mean Q (λ x → exp (f x))

  Excess : Expectation Ω → (Expectation Ω → Set v) → Expectation Ω → A → Set _
  Excess P Heads H e = ∀ U → Heads U → ∀ k → Within P U k → Within P H (k + e)

  Loosen : Set _
  Loosen = Exp exp → ∀ P Q k k′ → k ≤ k′ → Within P Q k → Within P Q k′

------------------------------------------------------------------------
-- Functions with a finite mean square

module _ {Ω : Set w} (P : Expectation Ω) where

  open Expectation P

  Square : (Ω → A) → Set (a ⊔ˡ w)
  Square f = Ok f × Ok (λ x → sq (f x))

  -- true of every measure; a condition on what Ok means
  Products : Set (a ⊔ˡ w)
  Products = ∀ f g → Square f → Square g → Ok (λ x → f x * g x)

------------------------------------------------------------------------
-- One size.  Θ is where θ lives, X the data sets, m the number of features

module _ {Θ X : Set w} (P : Expectation (Θ × X)) {m : ℕ} where

  open Expectation P

  Estimate : Set (a ⊔ˡ w)
  Estimate = Fin m → X → A

  SquareE : Estimate → Set (a ⊔ˡ w)
  SquareE f = ∀ i → Square P (λ (θ , x) → f i x)

  dist² : Estimate → Estimate → A
  dist² f g = mean (λ (θ , x) → total m (λ i → sq (g i x - f i x)))

  -- the posterior means of the features
  record Centre (T : Fin m → Θ → A) (c : Estimate) : Set (a ⊔ˡ w ⊔ˡ ℓ) where
    field
      square-T   : ∀ i → Square P (λ (θ , x) → T i θ)
      square-c   : SquareE c
      orthogonal : ∀ i (g : X → A) → Square P (λ (θ , x) → g x) →
        mean (λ (θ , x) → g x * (T i θ - c i x)) ≈ 0#

  Triangle : Set _
  Triangle = Products P → ∀ e f g h → SquareE e → SquareE f → SquareE g → SquareE h →
    ∀ p q r → 0# ≤ p → 0# ≤ q → 0# ≤ r →
    dist² e f ≤ sq p → dist² f g ≤ sq q → dist² g h ≤ sq r → dist² e h ≤ sq ((p + q) + r)

  module _ (exp : Op₁ A) where

    -- a · (U − est) − ½ λ |a|²
    probe : (Fin m → Θ → A) → Estimate → A → Estimate → Θ × X → A
    probe U est λ′ d (θ , x) = total m (λ i → d i x * (U i θ - est i x)) - ((½ * λ′) * total m (λ i → sq (d i x)))

    record SubGauss (Q : Expectation (Θ × X)) (U : Fin m → Θ → A) (est : Estimate) (λ′ : A) : Set (a ⊔ˡ w ⊔ˡ ℓ₃) where
      private
        module Q = Expectation Q
      field
        ok    : ∀ d → SquareE d → Q.Ok (λ z → exp (probe U est λ′ d z))
        light : ∀ d → SquareE d → Q.mean (λ z → exp (probe U est λ′ d z)) ≤ 1#

    Transport : Set _
    Transport = Exp exp → Products P → ∀ Q U c est λ′ → 0# < λ′ → Centre U c → SquareE est → SubGauss Q U est λ′ →
      ∀ k → Within exp P Q k → dist² c est ≤ (λ′ * (k + k))

    -- R has the density exp (tilt) by R₀: for a normal head R₀ of covariance 1 with mean
    -- c, R is the one with mean s
    tilt : (Fin m → Θ → A) → Estimate → Estimate → Θ × X → A
    tilt T c s (θ , x) = total m (λ i → (s i x - c i x) * (T i θ - c i x)) - (½ * total m (λ i → sq (s i x - c i x)))

    record Tilted (T : Fin m → Θ → A) (c s : Estimate) (R₀ R : Expectation (Θ × X)) : Set (a ⊔ˡ w ⊔ˡ ℓ) where
      private
        module R = Expectation R
        module R₀ = Expectation R₀
      field
        ok   : ∀ (f : Θ × X → A) → R.Ok (λ z → exp (f z)) → R₀.Ok (λ z → exp (f z + tilt T c s z))
        same : ∀ (f : Θ × X → A) → R.Ok (λ z → exp (f z)) → R.mean (λ z → exp (f z)) ≈ R₀.mean (λ z → exp (f z + tilt T c s z))

    Regret : Estimate → Estimate → Expectation (Θ × X) → A → Set _
    Regret c s R S = Within exp P R (S + (½ * dist² c s))

    RegretNormal : Set _
    RegretNormal = Exp exp → Products P → ∀ T c s R₀ R S → Centre T c → SquareE s → Tilted T c s R₀ R →
      Within exp P R₀ S → Regret c s R S

------------------------------------------------------------------------
-- From M to N: a data set of size N is B blocks

module _ {Θ X Y : Set w} (P₁ : Expectation (Θ × X)) (Pᴮ : Expectation (Θ × Y)) {B : ℕ} (block : Fin B → Y → X) where

  private
    module P₁ = Expectation P₁
    module Pᴮ = Expectation Pᴮ

  -- θ and any one block have the law of size M
  Copies : Set _
  Copies = ∀ b f → P₁.Ok f → Pᴮ.Ok (λ (θ , y) → f (θ , block b y)) ×
    (Pᴮ.mean (λ (θ , y) → f (θ , block b y)) ≈ P₁.mean f)

  module _ {m : ℕ} (t : A) where

    average : (Fin m → X → A) → Fin m → Y → A
    average f i y = t * total B (λ b → f i (block b y))

    AverageSquare Averages : Set _
    AverageSquare = Copies → Products Pᴮ → ∀ f → SquareE P₁ f → SquareE Pᴮ (average f)
    Averages = Copies → Products P₁ → Products Pᴮ → (t * fromℕ B) ≈ 1# → ∀ f g → SquareE P₁ f → SquareE P₁ g →
      dist² Pᴮ (average f) (average g) ≤ dist² P₁ f g

    ------------------------------------------------------------------
    -- The goal

    -- the features, the ideal estimates, those of the head Q at M, and the head R that is
    -- exhibited at N
    record Setting (exp : Op₁ A) (Q : Expectation (Θ × X)) (R : Expectation (Θ × Y)) (S λ′ : A) : Set (a ⊔ˡ w ⊔ˡ ℓ ⊔ˡ ℓ₃) where
      field
        T U            : Fin m → Θ → A
        cᴮ s           : Fin m → Y → A
        c₁ est         : Fin m → X → A
        centre₁        : Centre P₁ U c₁
        centreᴮ        : Centre Pᴮ T cᴮ
        square-est     : SquareE P₁ est
        square-s       : SquareE Pᴮ s
        0<λ            : 0# < λ′
        tails          : SubGauss P₁ exp Q U est λ′
        regret         : Regret Pᴮ exp cᴮ s R S

      mismatch gap : A
      mismatch = dist² Pᴮ cᴮ (average c₁)
      gap      = dist² Pᴮ (average est) s

    -- Embedded: the heads at M on any embedder with k outputs.  Pooled: the heads at N on
    -- the one that was trained
    Quality : (exp : Op₁ A) (Embedded : Expectation (Θ × X) → Set v) (Pooled : Expectation (Θ × Y) → Set v) → Set _
    Quality exp Embedded Pooled = Exp exp → Copies → Products P₁ → Products Pᴮ → (t * fromℕ B) ≈ 1# →
      ∀ Q₀ floor → Embedded Q₀ → Within exp P₁ Q₀ floor →
      ∀ Q eφ → Excess exp P₁ Embedded Q eφ →
      ∀ H eN → Excess exp Pᴮ Pooled H eN →
      ∀ R S λ′ → Pooled R → (X : Setting exp Q R S λ′) →
      ∀ p q r → 0# ≤ p → 0# ≤ q → 0# ≤ r →
      Setting.mismatch X ≤ sq p → (λ′ * ((floor + eφ) + (floor + eφ))) ≤ sq q → Setting.gap X ≤ sq r →
      Within exp Pᴮ H ((S + (½ * sq ((p + q) + r))) + eN)
