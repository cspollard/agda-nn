{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An example for UAT.Pairs.RunsStatements: the hypotheses hold together.  Two equally
-- likely runs, with natural numbers for all the terms:
--
--     run    loss best eN eφ  S  floor Λ  w w′  mis gap  p  q  g   G
--       1      4    3   1   0   1    1    2  1  1    1    1   1  2  1   4
--       2      7    5   2   3   2    1    2  1  1    0    5   1  4  3  16
--
-- from-terms gives Runs, and runs-mean and runs-variance the bounds for the mean and the
-- variance.  What it does not show: that the bounds are sharp; they are far from it.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.RunsExample
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base as ℕ using (ℕ; z≤n; s≤s)
open import Data.Nat.Properties using (_≤?_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (True; toWitness)

open IsOrderedHeytingField F hiding (zero) renaming (refl to ≈-refl)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; fromℕ-+; fromℕ-mono-≤)
open import Data.Real.Abstract.Field.Modulus F using (fromℕ-*)
open import Data.Real.Abstract.Complete F using (0<1/[1+]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤-≤)

open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (finite-law)
open import UAT.Pairs.FeatureStatements F L using (sq; ½; Square; Products)
open import UAT.Pairs.RunsStatements F L
open import UAT.Pairs.Runs F L using (from-terms; runs-mean; runs-variance)

------------------------------------------------------------------------
-- The law of the runs

private
  0≤½ : 0# ≤ ½
  0≤½ = <⇒≤ (0<1/[1+] 1)

  two-halves : (½ + ½) ≈ 1#
  two-halves = trans (+-cong (sym (*-identityˡ ½)) (sym (*-identityˡ ½))) (trans (sym (distribʳ ½ 1# 1#))
    (trans (*-cong (+-cong ≈-refl (sym (+-identityʳ 1#))) ≈-refl) (1/[1+]-inverse 1)))

  halves : ∀ x → (½ * (x + x)) ≈ x
  halves x = trans (distribˡ ½ x x) (trans (sym (distribʳ x ½ ½))
    (trans (*-cong two-halves ≈-refl) (*-identityˡ x)))

  coin : Law 2
  coin = record
    { weight = λ _ → ½
    ; positive = λ _ → 0≤½
    ; one = trans (+-cong ≈-refl (+-identityʳ ½)) two-halves
    }

E : Expectation (Fin 2)
E = proj₁ (finite-law 2 coin)

private
  ok : ∀ f → Expectation.Ok E f
  ok = proj₁ (proj₂ (finite-law 2 coin))

  square : ∀ f → Square E f
  square f = ok f , ok (λ r → sq (f r))

products : Products E
products f g _ _ = ok (λ r → f r * g r)

------------------------------------------------------------------------
-- The numbers

private
  n : ℕ → A
  n = fromℕ

  by : ℕ → ℕ → Fin 2 → A
  by x y zero    = n x
  by x y (suc _) = n y

loss best eN eφ S mis gap q g G : Fin 2 → A
loss = by 4 7
best = by 3 5
eN   = by 1 2
eφ   = by 0 3
S    = by 1 2
mis  = by 1 0
gap  = by 1 5
q    = by 2 4
g    = by 1 3
G    = by 4 16

floor Λ w p : A
floor = n 1
Λ     = n 2
w     = n 1
p     = n 1

private
  -- sums, products and order of natural numbers, decided in ℕ
  add : ∀ x y → (n x + n y) ≈ n (x ℕ.+ y)
  add x y = sym (fromℕ-+ x y)

  mul : ∀ x y → (n x * n y) ≈ n (x ℕ.* y)
  mul x y = sym (fromℕ-* x y)

  le : ∀ x y {_ : True (x ≤? y)} → n x ≤ n y
  le x y {t} = fromℕ-mono-≤ (toWitness t)

  one : n 1 ≈ 1#
  one = +-identityʳ 1#

  square-n : ∀ x y → sq (n x + n y) ≈ n ((x ℕ.+ y) ℕ.* (x ℕ.+ y))
  square-n x y = trans (*-cong (add x y) (add x y)) (mul (x ℕ.+ y) (x ℕ.+ y))

  -- loss ≤ (S + ½ ((p + q) + g)²) + eN, with half of the square given
  upper-run : ∀ l s x y h e {z} → z ≈ (n h + n h) → {_ : True (l ≤? (s ℕ.+ h) ℕ.+ e)} →
    sq ((n 1 + n x) + n y) ≈ z → n l ≤ ((n s + (½ * sq ((n 1 + n x) + n y))) + n e)
  upper-run l s x y h e z≈ {t} sq≈ = ≤-respʳ-≈ (sym value) (fromℕ-mono-≤ (toWitness t))
    where
    value : ((n s + (½ * sq ((n 1 + n x) + n y))) + n e) ≈ n ((s ℕ.+ h) ℕ.+ e)
    value = trans (+-cong (+-cong ≈-refl (trans (*-cong ≈-refl (trans sq≈ z≈)) (halves (n h)))) ≈-refl)
      (trans (+-cong (add s h) ≈-refl) (add (s ℕ.+ h) e))

  value-sq : ∀ x y → sq ((n 1 + n x) + n y) ≈ n ((1 ℕ.+ x ℕ.+ y) ℕ.* (1 ℕ.+ x ℕ.+ y))
  value-sq x y = trans (*-cong inner inner) (mul (1 ℕ.+ x ℕ.+ y) (1 ℕ.+ x ℕ.+ y))
    where
    inner : ((n 1 + n x) + n y) ≈ n (1 ℕ.+ x ℕ.+ y)
    inner = trans (+-cong (add 1 x) ≈-refl) (add (1 ℕ.+ x) y)

  upper : ∀ r → loss r ≤ ((S r + (½ * sq ((p + q r) + g r))) + eN r)
  upper zero    = upper-run 4 1 2 1 8 1 (sym (add 8 8)) (value-sq 2 1)
  upper (suc _) = upper-run 7 2 4 3 32 2 (sym (add 32 32)) (value-sq 4 3)

terms : Terms E loss best eN eφ S G floor Λ w w mis gap p q g
terms = record
  { split = split
  ; 0≤p = 0≤fromℕ 1
  ; 0≤q = λ { zero → 0≤fromℕ 2 ; (suc _) → 0≤fromℕ 4 }
  ; 0≤g = λ { zero → 0≤fromℕ 1 ; (suc _) → 0≤fromℕ 3 }
  ; mismatch = λ
      { zero → ≤-respʳ-≈ (sym (mul 1 1)) (le 1 1)
      ; (suc _) → ≤-respʳ-≈ (sym (mul 1 1)) (le 0 1) }
  ; root = λ { zero → root-run 2 0 ≡.refl ; (suc _) → root-run 4 3 ≡.refl }
  ; gap≤ = λ
      { zero → ≤-respʳ-≈ (sym (mul 1 1)) (le 1 1)
      ; (suc _) → ≤-respʳ-≈ (sym (mul 3 3)) (le 5 9) }
  ; is-G = λ { zero → sym (square-n 1 1) ; (suc _) → sym (square-n 1 3) }
  ; 0≤w = 0≤fromℕ 1
  ; 0≤w′ = 0≤fromℕ 1
  ; weights = trans (*-cong one one) (*-identityˡ 1#)
  ; square-loss = square loss
  ; square-eN = square eN
  ; square-eφ = square eφ
  ; square-S = square S
  ; square-G = square G
  }
  where
  split : ∀ r → loss r ≈ (best r + eN r)
  split zero    = sym (add 3 1)
  split (suc _) = sym (add 5 2)

  -- q² = Λ (x + x) for x = floor + eφ
  root-run : ∀ x y → (x ℕ.* x) ≡ (2 ℕ.* ((1 ℕ.+ y) ℕ.+ (1 ℕ.+ y))) →
    sq (n x) ≈ (Λ * ((floor + n y) + (floor + n y)))
  root-run x y e = trans (mul x x) (trans (reflexive (≡.cong n e)) (sym
    (trans (*-cong ≈-refl (trans (+-cong (add 1 y) (add 1 y)) (add (1 ℕ.+ y) (1 ℕ.+ y)))) (mul 2 ((1 ℕ.+ y) ℕ.+ (1 ℕ.+ y))))))

runs : Runs E loss best eN eφ S G floor Λ w w
runs = from-terms E loss best eN eφ S G floor Λ w w mis gap p q g terms
  (λ { zero → 0≤fromℕ 3 ; (suc _) → 0≤fromℕ 5 }) upper

mean-bounds : MeanBounds E loss best eN eφ S G floor Λ w w
mean-bounds = runs-mean E loss best eN eφ S G floor Λ w w products runs

var-bounds : VarBounds E loss best eN eφ S G floor Λ w w
var-bounds = runs-variance E loss best eN eφ S G floor Λ w w products runs
