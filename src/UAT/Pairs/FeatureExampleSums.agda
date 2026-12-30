{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- What UAT.Pairs.FeatureExample needs of its laws, for any sum and any
-- weights.  Stated over variables, so that nothing here is computed.
--
--   orthogonal  Σ_θ w (θ − c) = 0 at every point gives a centre
--   copies      weights of pairs with these marginals: each half has the law
--   mixture     a mean is at most 1 if it is under the law of θ at every x
--   tail-two    UAT.Pairs.FeatureTools.tails for a law of θ
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.FeatureExampleSums
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)

open IsOrderedHeytingField F hiding (zero; refl)
open IsOrderedHeytingField F using () renaming (refl to ≈refl)
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import UAT.Pairs.ScalingSizes F L using (*-monoˡ)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.FeatureStatements F L using (sq; ½)
open import UAT.Pairs.FeatureTools F L using (tails)
open import UAT.Pairs.FeatureExampleStatements F L using (Sign; ±)
open import UAT.Pairs.FeatureFractions F
open import UAT.Pairs.FeatureExampleModel F L

open Sum using (SV; SV-val; S-cong; S-zero)

private
  sum-cong : ∀ {X : Set} (s : Sum X) (f g : X → A) → (∀ x → f x ≈ g x) → Sum.S s f ≈ Sum.S s g
  sum-cong s f g = Sum.S-cong s {f} {g}


-- the posterior mean of θ, whatever the function of the data
module _ {X : Set} (s : Sum X) (commutes : Commutes s) (w : Sign × X → V) (c : X → V)
         (p : Positive (two ×ˢ s) w) (o : Total (two ×ˢ s) w)
         (zeros : ∀ x → Eqv (Σ₂ (λ θ → w (θ , x) *V (±V θ -V c x))) 0V) where

  orthogonal : (g : X → A) →
    Expectation.mean (law (two ×ˢ s) w p o) (λ z → g (proj₂ z) * (± (proj₁ z) - val (c (proj₂ z)))) ≈ 0#
  orthogonal g = trans (law-mean (two ×ˢ s) w p o _)
    (trans (two-commutes s (λ θ x → val (w (θ , x)) * (g x * (± θ - val (c x)))))
      (trans (sum-cong s (λ x → Sum.S two (λ θ → val (w (θ , x)) * (g x * (± θ - val (c x))))) (λ _ → 0#) zero-at) (S-zero s)))
    where
    zero-at : ∀ x → Sum.S two (λ θ → val (w (θ , x)) * (g x * (± θ - val (c x)))) ≈ 0#
    zero-at x = trans (Sum.S-cong two {λ θ → val (w (θ , x)) * (g x * (± θ - val (c x)))} {λ θ → g x * (val (w (θ , x)) * (± θ - val (c x)))}
        (λ θ → trans (sym (*-assoc _ _ _)) (trans (*-cong (*-comm _ _) ≈refl) (*-assoc _ _ _))))
      (trans (Sum.S-* two (g x) (λ θ → val (w (θ , x)) * (± θ - val (c x))))
        (trans (*-cong ≈refl (eq (zeros x))) (zeroʳ _)))

------------------------------------------------------------------------
-- Two data

module _ {X : Set} (s : Sum X) (commutes : Commutes s) (w₁ : Sign × X → V) (wᴮ : Sign × (X × X) → V)
         (p : Positive (two ×ˢ s) w₁) (o : Total (two ×ˢ s) w₁)
         (pᴮ : Positive (two ×ˢ (s ×ˢ s)) wᴮ) (oᴮ : Total (two ×ˢ (s ×ˢ s)) wᴮ)
         (marginˡ : ∀ θ x → Eqv (SV s (λ y → wᴮ (θ , (x , y)))) (w₁ (θ , x)))
         (marginʳ : ∀ θ y → Eqv (SV s (λ x → wᴮ (θ , (x , y)))) (w₁ (θ , y))) where

  private
    -- summed over the other datum, the weights of two are those of one
    marginal : (u : X → V) (z : Sign × X) → Eqv (SV s u) (w₁ z) → (c : A) →
      Sum.S s (λ y → val (u y) * c) ≈ (val (w₁ z) * c)
    marginal u z same c = trans (sum-cong s (λ y → val (u y) * c) (λ y → c * val (u y)) (λ y → *-comm _ _))
      (trans (Sum.S-* s c (λ y → val (u y)))
        (trans (*-comm _ _) (*-cong (trans (sym (SV-val s u)) (eq same)) ≈refl)))

    P₁ = law (two ×ˢ s) w₁ p o
    Pᴮ = law (two ×ˢ (s ×ˢ s)) wᴮ pᴮ oᴮ

  firsts : (f : Sign × X → A) → Expectation.mean Pᴮ (λ z → f (proj₁ z , proj₁ (proj₂ z))) ≈ Expectation.mean P₁ f
  firsts f = trans (law-mean (two ×ˢ (s ×ˢ s)) wᴮ pᴮ oᴮ _) (trans
    (sum-cong two (λ θ → Sum.S s (λ x → Sum.S s (λ y → val (wᴮ (θ , (x , y))) * f (θ , x))))
      (λ θ → Sum.S s (λ x → val (w₁ (θ , x)) * f (θ , x))) (λ θ →
        sum-cong s (λ x → Sum.S s (λ y → val (wᴮ (θ , (x , y))) * f (θ , x))) (λ x → val (w₁ (θ , x)) * f (θ , x)) (λ x →
          marginal (λ y → wᴮ (θ , (x , y))) (θ , x) (marginˡ θ x) (f (θ , x)))))
    (sym (law-mean (two ×ˢ s) w₁ p o f)))

  seconds : (f : Sign × X → A) → Expectation.mean Pᴮ (λ z → f (proj₁ z , proj₂ (proj₂ z))) ≈ Expectation.mean P₁ f
  seconds f = trans (law-mean (two ×ˢ (s ×ˢ s)) wᴮ pᴮ oᴮ _) (trans
    (sum-cong two (λ θ → Sum.S s (λ x → Sum.S s (λ y → val (wᴮ (θ , (x , y))) * f (θ , y))))
      (λ θ → Sum.S s (λ y → val (w₁ (θ , y)) * f (θ , y))) (λ θ →
        trans (commutes s (λ x y → val (wᴮ (θ , (x , y))) * f (θ , y)))
          (sum-cong s (λ y → Sum.S s (λ x → val (wᴮ (θ , (x , y))) * f (θ , y))) (λ y → val (w₁ (θ , y)) * f (θ , y)) (λ y →
            marginal (λ x → wᴮ (θ , (x , y))) (θ , y) (marginʳ θ y) (f (θ , y))))))
    (sym (law-mean (two ×ˢ s) w₁ p o f)))

------------------------------------------------------------------------
-- Datum by datum

module _ {X : Set} (s : Sum X) (commutes : Commutes s) (w : Sign × X → V)
         (p : Positive (two ×ˢ s) w) (o : Total (two ×ˢ s) w)
         (mass : X → V) (cond : X → Sign → V)
         (splits : ∀ θ x → Eqv (w (θ , x)) (mass x *V cond x θ))
         (masses : ∀ x → Le 0V (mass x))
         (one : Eqv (SV s mass) 1V) where

  mixture : (h : X → Sign → A) → (∀ x → Sum.S two (λ θ → val (cond x θ) * h x θ) ≤ 1#) →
    Expectation.mean (law (two ×ˢ s) w p o) (λ z → h (proj₂ z) (proj₁ z)) ≤ 1#
  mixture h small = ≤-respˡ-≈ (sym (trans (law-mean (two ×ˢ s) w p o _)
      (two-commutes s (λ θ x → val (w (θ , x)) * h x θ))))
    (≤-respʳ-≈ all (Sum.S-mono s {λ x → Sum.S two (λ θ → val (w (θ , x)) * h x θ)} {λ x → val (mass x)} at-point))
    where
    all : Sum.S s (λ x → val (mass x)) ≈ 1#
    all = trans (sym (SV-val s mass)) (eq one)

    at-point : ∀ x → Sum.S two (λ θ → val (w (θ , x)) * h x θ) ≤ val (mass x)
    at-point x = ≤-respˡ-≈ (sym factor) (≤-respʳ-≈ (*-identityʳ _) (*-monoˡ (le (masses x)) (small x)))
      where
      factor : Sum.S two (λ θ → val (w (θ , x)) * h x θ) ≈ (val (mass x) * Sum.S two (λ θ → val (cond x θ) * h x θ))
      factor = trans (sum-cong two (λ θ → val (w (θ , x)) * h x θ) (λ θ → val (mass x) * (val (cond x θ) * h x θ))
          (λ θ → trans (*-cong (eq (splits θ x)) ≈refl) (*-assoc _ _ _)))
        (Sum.S-* two (val (mass x)) (λ θ → val (cond x θ) * h x θ))

module _ (cond z : Sign → V) (c : V) (positive : Positive two cond) (one : Total two cond)
         (0≤c : Le 0V c)
         (upper : ∀ θ → Le (z θ) c)
         (lower : ∀ θ → Le (negV c) (z θ))
         (centred : Eqv (SV two (λ θ → cond θ *V z θ)) 0V) where

  tail-two : ∀ exp → Exp exp → ∀ D →
    Sum.S two (λ θ → val (cond θ) * exp ((D * val (z θ)) - ((½ * (fromℕ 4 * sq (val c))) * sq D))) ≤ 1#
  tail-two exp ex D = ≤-respˡ-≈ (law-mean two cond positive one _)
    (tails exp ex (law two cond positive one) (law-ok two cond positive one) (λ θ → val (z θ)) (val c) (le 0≤c)
      (λ θ → le (upper θ))
      (λ θ → le (lower θ))
      (trans (mean-V two cond positive one _ z (λ _ → ≈refl)) (eq centred))
      D)
