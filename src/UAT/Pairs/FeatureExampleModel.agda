{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The finite laws of UAT.Pairs.FeatureExampleStatements and their means
--
--   Sum     a finite sum over X, with the same sum of elements with fractions
--           (UAT.Pairs.FeatureFractions) and a test on every point of X
--   decide  one test by evaluation gives the comparison at every point
--   law     weights ≥ 0 with sum 1, both decided, are an expectation; abstract,
--           so that it is used through law-ok and law-mean only
--   ⊢ …     the weights of the model, with their fractions
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.FeatureExampleModel
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Bool.Base using (Bool; T)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Level using (Lift; lift) renaming (_⊔_ to _⊔ˡ_; suc to sucˡ; zero to lzero)

open IsOrderedHeytingField F hiding (zero)

open import UAT.Pairs.ScalingSizes F L using (*-monoˡ)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.FeatureStatements F L using (½)
open import UAT.Pairs.FeatureExampleStatements F L using (Sign; Datum; Data; ±; push; signs; _/1+_; value)
open import UAT.Pairs.FeatureFractions F

------------------------------------------------------------------------
-- Finite sums

record Sum (X : Set) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  no-eta-equality
  field
    S      : (X → A) → A
    S-cong : ∀ {f g} → (∀ x → f x ≈ g x) → S f ≈ S g
    S-+    : ∀ f g → S (λ x → f x + g x) ≈ (S f + S g)
    S-*    : ∀ c f → S (λ x → c * f x) ≈ (c * S f)
    S-mono : ∀ {f g} → (∀ x → f x ≤ g x) → S f ≤ S g
    SV     : (X → V) → V
    SV-val : ∀ f → val (SV f) ≈ S (λ x → val (f x))
    every  : (X → Bool) → Bool
    each′  : ∀ {f} → T (every f) → ∀ x → T (f x)

  S-zero : S (λ _ → 0#) ≈ 0#
  S-zero = trans (S-cong (λ _ → sym (zeroˡ 0#))) (trans (S-* 0# (λ _ → 0#)) (zeroˡ _))

open Sum

-- every sum commutes with every other
Commutes : ∀ {X} → Sum X → Set (sucˡ lzero ⊔ˡ a ⊔ˡ ℓ ⊔ˡ ℓ₃)
Commutes {X} s = ∀ {Y : Set} (t : Sum Y) (h : X → Y → A) →
  S s (λ x → S t (h x)) ≈ S t (λ y → S s (λ x → h x y))

two : Sum (Fin 2)
two = record
  { S = signs
  ; S-cong = λ e → +-cong (e zero) (+-cong (e (suc zero)) refl)
  ; S-+ = λ f g → trans (+-cong refl (trans (+-cong refl (sym (+-identityʳ 0#))) (swap₄ _ _ _ _))) (swap₄ _ _ _ _)
  ; S-* = λ c f → sym (trans (distribˡ c _ _) (+-cong refl (trans (distribˡ c _ _) (+-cong refl (zeroʳ c)))))
  ; S-mono = λ h → +-mono-≤-≤ (h zero) (+-mono-≤-≤ (h (suc zero)) ≤-refl)
  ; SV = Σ₂
  ; SV-val = λ _ → refl
  ; every = all₂
  ; each′ = at
  }
  where
  open import Data.Real.Abstract.Field.Properties F using (+-mono-≤-≤)
  swap₄ : ∀ x y z w → ((x + y) + (z + w)) ≈ ((x + z) + (y + w))
  swap₄ x y z w = trans (+-assoc x y _) (trans (+-cong refl (trans (sym (+-assoc y z w))
    (trans (+-cong (+-comm y z) refl) (+-assoc z y w)))) (sym (+-assoc x z _)))

two-commutes : Commutes two
two-commutes t h = sym (trans (S-+ t _ _) (+-cong refl (trans (S-+ t _ _) (+-cong refl (S-zero t)))))

_×ˢ_ : ∀ {X Y} → Sum X → Sum Y → Sum (X × Y)
-- by copatterns: then two mentions of a product are compared by s and t, not
-- field by field (which does not end in minutes at this depth)
S      (s ×ˢ t) f = S s (λ x → S t (λ y → f (x , y)))
S-cong (s ×ˢ t) e = S-cong s (λ x → S-cong t (λ y → e (x , y)))
S-+    (s ×ˢ t) f g = trans (S-cong s (λ x → S-+ t _ _)) (S-+ s _ _)
S-*    (s ×ˢ t) c f = trans (S-cong s (λ x → S-* t c _)) (S-* s c _)
S-mono (s ×ˢ t) h = S-mono s (λ x → S-mono t (λ y → h (x , y)))
SV     (s ×ˢ t) f = SV s (λ x → SV t (λ y → f (x , y)))
SV-val (s ×ˢ t) f = trans (SV-val s _) (S-cong s (λ x → SV-val t _))
every  (s ×ˢ t) f = every s (λ x → every t (λ y → f (x , y)))
each′  (s ×ˢ t) {f} p z = each′ t {λ y → f (proj₁ z , y)} (each′ s {λ x → every t (λ y → f (x , y))} p (proj₁ z)) (proj₂ z)

infixr 4 _×ˢ_

×-commutes : ∀ {X Y} (s : Sum X) (t : Sum Y) → Commutes s → Commutes t → Commutes (s ×ˢ t)
×-commutes s t cs ct u h = trans (S-cong s (λ x → ct u (λ y → h (x , y)))) (cs u _)

data-sum : Sum Datum
data-sum = two ×ˢ two

data-commutes : Commutes data-sum
data-commutes = ×-commutes two two two-commutes two-commutes

-- a comparison at every point, decided by evaluating the test once at each
decide-≤ : ∀ {X} (s : Sum X) (u v : X → V) → T (every s (λ x → frac (u x) ≤?ᶠ frac (v x))) → ∀ x → Le (u x) (v x)
decide-≤ s u v t x = le! (each′ s t x)

decide-≈ : ∀ {X} (s : Sum X) (u v : X → V) → T (every s (λ x → frac (u x) ≟ᶠ frac (v x))) → ∀ x → Eqv (u x) (v x)
decide-≈ s u v t x = eq! (each′ s t x)

------------------------------------------------------------------------
-- A law from its weights

Positive Total : ∀ {X} → Sum X → (X → V) → Set
Positive s w = ∀ x → Le 0V (w x)
Total    s w = Eqv (SV s w) 1V

abstract
  law : ∀ {X} (s : Sum X) (w : X → V) → Positive s w → Total s w → Expectation X
  law {X} s w positive one = record
    { Ok = λ _ → Lift a ⊤
    ; mean = λ f → S s (λ x → val (w x) * f x)
    ; ok-cong = λ _ _ → lift tt
    ; ok-const = λ _ → lift tt
    ; ok-+ = λ _ _ → lift tt
    ; ok-* = λ _ _ → lift tt
    ; mean-const = λ c → trans (S-cong s (λ x → *-comm _ c)) (trans (S-* s c _) (trans (*-cong refl sum-one) (*-identityʳ c)))
    ; mean-+ = λ _ _ → trans (S-cong s (λ x → distribˡ _ _ _)) (S-+ s _ _)
    ; mean-* = λ c _ → trans (S-cong s (λ x → trans (sym (*-assoc _ _ _)) (trans (*-cong (*-comm _ c) refl) (*-assoc _ _ _))))
        (S-* s c _)
    ; mean-mono = λ _ _ h → S-mono s (λ x → *-monoˡ (weight x) (h x))
    }
    where
    weight : ∀ x → 0# ≤ val (w x)
    weight x = le (positive x)
    sum-one : S s (λ x → val (w x)) ≈ 1#
    sum-one = trans (sym (SV-val s w)) (eq one)

  law-ok : ∀ {X} (s : Sum X) w p o (f : X → A) → Expectation.Ok (law s w p o) f
  law-ok _ _ _ _ _ = lift tt

  law-mean : ∀ {X} (s : Sum X) w p o (f : X → A) → Expectation.mean (law s w p o) f ≈ S s (λ x → val (w x) * f x)
  law-mean _ _ _ _ _ = refl

-- the mean of a function with fractions has one too
mean-V : ∀ {X} (s : Sum X) w p o (f : X → A) (fV : X → V) → (∀ x → f x ≈ val (fV x)) →
  Expectation.mean (law s w p o) f ≈ val (SV s (λ x → w x *V fV x))
mean-V s w p o f fV e = trans (law-mean s w p o f) (trans (S-cong s (λ x → *-cong refl (e x))) (sym (SV-val s _)))

------------------------------------------------------------------------
-- The weights of the model

private
  ±F : Sign → Frac
  ±F zero    = frac 1V
  ±F (suc _) = frac (negV 1V)

  ±ok : ∀ θ → ± θ ≈ ⟦ ±F θ ⟧
  ±ok zero    = same 1V
  ±ok (suc _) = same (negV 1V)

  pushF : Sign → Fin 2 → Frac
  pushF zero    zero    = 7 / 3 - 0
  pushF (suc _) zero    = 7 / 1 - 0
  pushF zero    (suc _) = frac 0V
  pushF (suc _) (suc _) = frac 0V

±V : Sign → V
±V θ = mkV (± θ) (±F θ) (±ok θ)

⊢n/ : ℕ → ℕ → V
⊢n/ n d = ratioV (n /1+ d) n d (value n d)

private
  push-ok : ∀ ψ r → push ψ r ≈ ⟦ pushF ψ r ⟧
  push-ok zero    zero    = same (⊢n/ 3 7)
  push-ok (suc _) zero    = same (⊢n/ 1 7)
  push-ok zero    (suc _) = same 0V
  push-ok (suc _) (suc _) = same 0V

⊢push : Sign → Fin 2 → V
⊢push ψ r = mkV (push ψ r) (pushF ψ r) (push-ok ψ r)

⊢given : Sign → Sign → Datum → V
⊢given θ ψ (s , r) = ½V *V (½V +V ((±V θ *V ±V s) *V ⊢push ψ r))

⊢truth₁ : Sign × Datum → V
⊢truth₁ (θ , x) = Σ₂ (λ ψ → (½V *V ½V) *V ⊢given θ ψ x)

⊢truthᴮ : Sign × Data → V
⊢truthᴮ (θ , (x , y)) = Σ₂ (λ ψ → (½V *V ½V) *V (⊢given θ ψ x *V ⊢given θ ψ y))

⊢head₁ : V → Sign × Datum → V
⊢head₁ c (θ , x) = Σ₂ (λ θ′ → ⊢truth₁ (θ′ , x)) *V (½V +V (c *V (±V θ *V ±V (proj₁ x))))

⊢headᴮ : V → Sign × Data → V
⊢headᴮ c (θ , y) = Σ₂ (λ θ′ → ⊢truthᴮ (θ′ , y)) *V (½V +V (c *V (±V θ *V (±V (proj₁ (proj₁ y)) +V ±V (proj₁ (proj₂ y))))))
