{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An example for UAT.Pairs.RivalsStatements, with numbers on both sides of the crossing.
--
-- Costs: floors f₁ = 1 for PAIRS and f₂ = 0 for the rival, errors x = 2, y = 1, z = 4, so
-- z² − (x + y)² = 7.  At the budget 3 PAIRS is better (4 < 16/3); at the budget 10 the
-- rival is (16/10 < 19/10).  The budget 3 split as 2 : 1 = x : y gives x²/2 + y² = 9/3.
--
-- Runs: two equally likely runs, star = 2,
--
--     run    loss best eN    loss₂ eE     winner
--       1      4    3   1      8    6     PAIRS
--       2      5    2   3      4    2     the rival
--
-- end-to-end in both runs; on average PAIRS is better, by mean-order with the budget 3
-- (2 + 3 < 2 + 4); and the chance that it loses a run, mean χ, is bounded by chance with
-- δ = 1.  What it does not show: that the numbers come from trained networks.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.RivalsExample
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Nat.Properties using (_≤?_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (True; toWitness)
open import Relation.Nullary.Negation.Core using (¬_)

open IsOrderedHeytingField F hiding (zero) renaming (refl to ≈-refl)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; 0<fromℕ-suc; fromℕ-+;
  fromℕ-mono-≤)
open import Data.Real.Abstract.Field.Modulus F using (fromℕ-*)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ;
  x+y-y≈x; *-mono-<-pos)

open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (finite-law)
open import UAT.Pairs.FeatureStatements F L using (sq; ½; Square; Products)
open import UAT.Pairs.RivalsStatements F L
open import UAT.Pairs.Rivals F L using (end-to-end; best-split; crossing; mean-order; chance)

------------------------------------------------------------------------
-- Natural numbers: sums, products and order, decided in ℕ

private
  n : ℕ → A
  n = fromℕ

  add : ∀ x y → (n x + n y) ≈ n (x ℕ.+ y)
  add x y = sym (fromℕ-+ x y)

  mul : ∀ x y → (n x * n y) ≈ n (x ℕ.* y)
  mul x y = sym (fromℕ-* x y)

  le : ∀ x y {_ : True (x ≤? y)} → n x ≤ n y
  le x y {t} = fromℕ-mono-≤ (toWitness t)

  one : n 1 ≈ 1#
  one = +-identityʳ 1#

  lt : ∀ x y {_ : True (ℕ.suc x ≤? y)} → n x < n y
  lt x y {t} = <-≤-trans (<-respˡ-≈ (+-identityˡ (n x)) (+-mono-< (n x) 0<1))
    (fromℕ-mono-≤ (toWitness t))

  -- z − y ≈ x when x + y = z
  minus : ∀ x y → (n (x ℕ.+ y) - n y) ≈ n x
  minus x y = trans (+-cong (sym (add x y)) ≈-refl) (x+y-y≈x (n x) (n y))

  square : ∀ x → sq (n x) ≈ n (x ℕ.* x)
  square x = mul x x

------------------------------------------------------------------------
-- Costs

private
  f₁ f₂ x y z i₃ i₁₀ : A
  f₁ = n 1
  f₂ = 0#
  x = n 2
  y = n 1
  z = n 4
  i₃ = 1/[1+ 2 ]
  i₁₀ = 1/[1+ 9 ]

  inverse : ∀ k → Inverse (n (ℕ.suc k)) 1/[1+ k ]
  inverse k = 0<fromℕ-suc k , 1/[1+]-inverse k

  inverse-sum : Inverse (n 2 + n 1) i₃
  inverse-sum = <-respʳ-≈ (sym (add 2 1)) (0<fromℕ-suc 2) ,
    trans (*-cong (add 2 1) ≈-refl) (1/[1+]-inverse 2)

  floors : (f₁ - f₂) ≈ n 1
  floors = trans (+-cong (sym (+-identityʳ (n 1))) ≈-refl) (x+y-y≈x (n 1) 0#)

  -- z² − (x + y)² = 7
  seven : (sq z - sq (x + y)) ≈ n 7
  seven = trans (+-cong (square 4) (-‿cong (trans (*-cong (add 2 1) (add 2 1)) (square 3))))
    (minus 7 9)

  times-budget : ∀ c → ((f₁ - f₂) * n c) ≈ n c
  times-budget c = trans (*-cong floors ≈-refl) (trans (*-cong one ≈-refl) (*-identityˡ (n c)))

-- budget 3: PAIRS is better
pairs-at-three : (f₁ + (sq (x + y) * i₃)) < (f₂ + (sq z * i₃))
pairs-at-three = proj₂ (crossing f₁ f₂ x y z (n 3) i₃ (inverse 2))
  (<-respˡ-≈ (sym (times-budget 3)) (<-respʳ-≈ (sym seven) (lt 3 7)))

-- budget 10: the rival is strictly better
rival-at-ten : (f₂ + (sq z * i₁₀)) < (f₁ + (sq (x + y) * i₁₀))
rival-at-ten = <-respˡ-≈ (sym left) (<-respʳ-≈ (sym right) (*-mono-<-pos (0<1/[1+] 9) (lt 16 19)))
  where
  left : (f₂ + (sq z * i₁₀)) ≈ (n 16 * i₁₀)
  left = trans (+-identityˡ _) (*-cong (square 4) ≈-refl)
  right : (f₁ + (sq (x + y) * i₁₀)) ≈ (n 19 * i₁₀)
  right = trans (+-cong (trans one (sym (1/[1+]-inverse 9)))
      (*-cong (trans (*-cong (add 2 1) (add 2 1)) (square 3)) ≈-refl))
    (trans (sym (distribʳ i₁₀ (n 10) (n 9))) (*-cong (add 10 9) ≈-refl))

not-pairs-at-ten : ¬ ((f₁ + (sq (x + y) * i₁₀)) < (f₂ + (sq z * i₁₀)))
not-pairs-at-ten h = asym (lt 7 10) (<-respˡ-≈ (times-budget 10) (<-respʳ-≈ seven
  (proj₁ (crossing f₁ f₂ x y z (n 10) i₁₀ (inverse 9)) h)))

-- the budget 3, split as 2 : 1
split-three : ((sq x * 1/[1+ 1 ]) + (sq y * 1/[1+ 0 ])) ≈ (sq (x + y) * i₃)
split-three = best-split x y (n 2) (n 1) 1/[1+ 1 ] 1/[1+ 0 ] i₃ (inverse 1) (inverse 0)
  inverse-sum (*-comm (n 2) (n 1))

------------------------------------------------------------------------
-- The law of the runs

private
  0≤½ : 0# ≤ ½
  0≤½ = <⇒≤ (0<1/[1+] 1)

  two-halves : (½ + ½) ≈ 1#
  two-halves = trans (+-cong (sym (*-identityˡ ½)) (sym (*-identityˡ ½))) (trans (sym (distribʳ ½ 1# 1#))
    (trans (*-cong (+-cong ≈-refl (sym (+-identityʳ 1#))) ≈-refl) (1/[1+]-inverse 1)))

  halves : ∀ u → (½ * (u + u)) ≈ u
  halves u = trans (distribˡ ½ u u) (trans (sym (distribʳ u ½ ½))
    (trans (*-cong two-halves ≈-refl) (*-identityˡ u)))

  coin : Law 2
  coin = record
    { weight = λ _ → ½
    ; positive = λ _ → 0≤½
    ; one = trans (+-cong ≈-refl (+-identityʳ ½)) two-halves
    }

E : Expectation (Fin 2)
E = proj₁ (finite-law 2 coin)

open Expectation E using (mean; mean-const; mean-mono)

private
  ok : ∀ f → Expectation.Ok E f
  ok = proj₁ (proj₂ (finite-law 2 coin))

  squares : ∀ f → Square E f
  squares f = ok f , ok (λ r → sq (f r))

  products : Products E
  products f g _ _ = ok (λ r → f r * g r)

  by : ℕ → ℕ → Fin 2 → A
  by u v zero    = n u
  by u v (suc _) = n v

  average : ∀ u v m {_ : True (u ℕ.+ v ≤? m ℕ.+ m)} {_ : True (m ℕ.+ m ≤? u ℕ.+ v)} →
    mean (by u v) ≈ n m
  average u v m {s} {t} = trans (+-cong ≈-refl (+-identityʳ _)) (trans (sym (distribˡ ½ (n u) (n v)))
    (trans (*-cong ≈-refl total) (halves (n m))))
    where
    total : (n u + n v) ≈ (n m + n m)
    total = trans (add u v) (trans (≤-antisym (fromℕ-mono-≤ (toWitness s)) (fromℕ-mono-≤ (toWitness t)))
      (sym (add m m)))

------------------------------------------------------------------------
-- The runs

loss best eN loss₂ eE χ : Fin 2 → A
loss  = by 4 5
best  = by 3 2
eN    = by 1 3
loss₂ = by 8 4
eE    = by 6 2
χ     = by 0 1

star : A
star = n 2

private
  split : ∀ r → loss r ≈ (best r + eN r)
  split zero    = sym (add 3 1)
  split (suc _) = sym (add 2 3)

  split₂ : ∀ r → loss₂ r ≈ (star + eE r)
  split₂ zero    = sym (add 2 6)
  split₂ (suc _) = sym (add 2 2)

  star≤ : ∀ r → star ≤ best r
  star≤ zero    = le 2 3
  star≤ (suc _) = le 2 2

per-run : ∀ r → Exactly (loss r < loss₂ r) (((best r - star) + eN r) < eE r)
per-run r = end-to-end (loss r) (best r) (eN r) (loss₂ r) star (eE r) (split r) (split₂ r)

-- PAIRS wins run 1: (3 − 2) + 1 < 6
pairs-wins : loss zero < loss₂ zero
pairs-wins = proj₂ (per-run zero)
  (<-respˡ-≈ (sym (trans (+-cong (minus 1 2) ≈-refl) (add 1 1))) (lt 2 6))

-- and loses run 2, where (2 − 2) + 3 < 2 is false
rival-wins : loss₂ (suc zero) < loss (suc zero)
rival-wins = lt 4 5

not-pairs : ¬ (((best (suc zero) - star) + eN (suc zero)) < eE (suc zero))
not-pairs h = asym rival-wins (proj₂ (per-run (suc zero)) h)

private
  loss≤ : mean loss ≤ n 5
  loss≤ = ≤-respʳ-≈ (mean-const (n 5))
    (mean-mono {loss} {λ _ → n 5} (ok loss) (ok (λ _ → n 5)) (λ { zero → le 4 5 ; (suc _) → le 5 5 }))

  within : mean loss ≤ (mean eN + n 3)
  within = ≤-respʳ-≈ (sym (trans (+-cong (average 1 3 2) ≈-refl) (add 2 3))) loss≤

-- on average PAIRS is better: E eN + 3 = 5 < 6 = star + E eE
on-average : mean loss < mean loss₂
on-average = proj₁ (mean-order E loss best eN loss₂ star eE (n 3) (ok loss) (ok eN) (ok eE)
    split split₂ star≤ within)
  (<-respˡ-≈ (sym (trans (+-cong (average 1 3 2) ≈-refl) (add 2 3)))
    (<-respʳ-≈ (sym (trans (+-cong ≈-refl (average 6 2 4)) (add 2 4))) (lt 5 6)))

private
  δ≤ : n 1 ≤ (mean loss₂ - mean loss)
  δ≤ = ≤-respˡ-≈ (x+y-y≈x (n 1) (mean loss)) (+-mono-≤ (- mean loss)
    (≤-respʳ-≈ (sym (average 8 4 6)) (≤-trans (+-mono-≤ˡ (n 1) loss≤)
      (≤-respˡ-≈ (sym (add 1 5)) (le 6 6)))))

  cases : ∀ r → (χ r ≤ 0#) ⊎ ((χ r ≤ 1#) × (loss₂ r ≤ loss r))
  cases zero    = inj₁ (le 0 0)
  cases (suc _) = inj₂ (≤-respʳ-≈ one (le 1 1) , le 4 5)

-- χ indicates the run that PAIRS does not win
lost-chance : (sq (n 1) * mean χ) ≤ Expectation.var E (λ r → loss₂ r - loss r)
lost-chance = chance E products loss loss₂ (squares loss) (squares loss₂) (n 1) (0≤fromℕ 1) δ≤
  χ (ok χ) cases
