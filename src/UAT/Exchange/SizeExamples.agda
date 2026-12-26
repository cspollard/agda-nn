{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- No training size is enough for all embedders.  Each proof has the
-- type of the same name in UAT.Exchange.SizeStatements.
--
--   determined         if t x = low x + s x · D, with low x ≤ B and
--                      N · B < D, the sum of t determines the sum of s
--                      on sets of size at most N
--   no-universal-size  for every N, three kinds of data with t = 0, 1,
--                      N + 1 determine s at size ≤ N and not at N + 1
--   no-size            one embedder, t i = i!, for which no N ≥ 1 is
--                      enough
------------------------------------------------------------------------

module UAT.Exchange.SizeExamples where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length; replicate)
open import Data.List.Properties using (length-replicate)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s; _!; ≤′-refl; ≤′-step; _≤′_)
open import Data.Nat.Divisibility using (_∣_; divides; m≤n⇒m!∣n!)
open import Data.Nat.Properties
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

import UAT.Exchange.Base as Base
import UAT.Exchange.SizeStatements as S

private
  sum : {X : Set} → (X → ℕ) → List X → ℕ
  sum = Base.pool +-0-commutativeMonoid

  sum-replicate : {X : Set} (f : X → ℕ) (n : ℕ) (a : X) → sum f (replicate n a) ≡ n * f a
  sum-replicate f zero    a = refl
  sum-replicate f (suc n) a = cong (f a +_) (sum-replicate f n a)

  -- quotient by D, when the remainders are below D
  quotient-unique : ∀ D a a′ b b′ → a < D → a′ < D → a + b * D ≡ a′ + b′ * D → b ≡ b′
  quotient-unique D a a′ zero    zero     h h′ e = refl
  quotient-unique D a a′ zero    (suc b′) h h′ e = ⊥-elim (<⇒≱ h
    (≤-trans (≤-trans (m≤m+n D (b′ * D)) (m≤n+m (D + b′ * D) a′))
             (≤-reflexive (trans (sym e) (+-identityʳ a)))))
  quotient-unique D a a′ (suc b) zero     h h′ e = ⊥-elim (<⇒≱ h′
    (≤-trans (≤-trans (m≤m+n D (b * D)) (m≤n+m (D + b * D) a))
             (≤-reflexive (trans e (+-identityʳ a′)))))
  quotient-unique D a a′ (suc b) (suc b′) h h′ e =
    cong suc (quotient-unique D a a′ b b′ h h′ (+-cancelˡ-≡ D _ _
      (trans (sym (shift a (b * D))) (trans e (shift a′ (b′ * D))))))
    where
    shift : ∀ x y → x + (D + y) ≡ D + (x + y)
    shift x y = trans (sym (+-assoc x D y)) (trans (cong (_+ y) (+-comm x D)) (+-assoc D x y))

  module _ {X : Set} (t s low : X → ℕ) (B D : ℕ) (split : ∀ x → t x ≡ low x + s x * D)
           (bound : ∀ x → low x ≤ B) where

    sum-split : ∀ xs → sum t xs ≡ sum low xs + sum s xs * D
    sum-split []       = refl
    sum-split (x ∷ xs) = trans (cong₂ _+_ (split x) (sum-split xs))
      (trans (rearrange (low x) (s x * D) (sum low xs) (sum s xs * D))
             (cong ((low x + sum low xs) +_) (sym (*-distribʳ-+ D (s x) (sum s xs)))))
      where
      rearrange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
      rearrange a b c d =
        trans (+-assoc a b (c + d))
          (trans (cong (a +_) (trans (sym (+-assoc b c d))
                   (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
                 (sym (+-assoc a c (b + d))))

    sum-low : ∀ xs → sum low xs ≤ length xs * B
    sum-low []       = z≤n
    sum-low (x ∷ xs) = +-mono-≤ (bound x) (sum-low xs)

    determined : ∀ {N} → N * B < D → ∀ (xs ys : List X) → length xs ≡ length ys → length xs ≤ N →
                 sum t xs ≡ sum t ys → sum s xs ≡ sum s ys
    determined {N} small xs ys len le e =
      quotient-unique D (sum low xs) (sum low ys) (sum s xs) (sum s ys)
        (below xs le) (below ys (subst (_≤ N) len le))
        (trans (sym (sum-split xs)) (trans e (sum-split ys)))
      where
      below : ∀ zs → length zs ≤ N → sum low zs < D
      below zs l = ≤-<-trans (≤-trans (sum-low zs) (*-monoˡ-≤ B l)) small

------------------------------------------------------------------------
-- Three kinds of data

no-universal-size : S.NoUniversalSize
no-universal-size N = t , s ,
    determined t s low 1 (suc N) split bound (s≤s (≤-reflexive (*-identityʳ N)))
  , replicate (suc N) one , two ∷ replicate N nil
  , length-replicate (suc N) , cong suc (length-replicate N)
  , trans left (sym right)
  , λ e → 0≢1+n (trans (sym s-left) (trans e s-right))
  where
  t s low : Fin 3 → ℕ
  t zero             = 0
  t (suc zero)       = 1
  t (suc (suc zero)) = suc N
  s zero             = 0
  s (suc zero)       = 0
  s (suc (suc zero)) = 1
  low zero             = 0
  low (suc zero)       = 1
  low (suc (suc zero)) = 0

  nil one two : Fin 3
  nil = zero
  one = suc zero
  two = suc (suc zero)

  split : ∀ x → t x ≡ low x + s x * suc N
  split zero             = refl
  split (suc zero)       = refl
  split (suc (suc zero)) = sym (+-identityʳ (suc N))

  bound : ∀ x → low x ≤ 1
  bound zero             = z≤n
  bound (suc zero)       = s≤s z≤n
  bound (suc (suc zero)) = z≤n

  left : sum t (replicate (suc N) one) ≡ suc N
  left = trans (sum-replicate t (suc N) one) (*-identityʳ (suc N))

  right : sum t (two ∷ replicate N nil) ≡ suc N
  right = trans (cong (suc N +_) (trans (sum-replicate t N nil) (*-zeroʳ N))) (+-identityʳ (suc N))

  s-left : sum s (replicate (suc N) one) ≡ 0
  s-left = trans (sum-replicate s (suc N) one) (*-zeroʳ (suc N))

  s-right : sum s (two ∷ replicate N nil) ≡ 1
  s-right = cong suc (trans (sum-replicate s N nil) (*-zeroʳ N))

------------------------------------------------------------------------
-- Infinitely many kinds of data

private
  1≤! : ∀ n → 1 ≤ n !
  1≤! zero    = s≤s z≤n
  1≤! (suc n) = *-mono-≤ {1} {suc n} (s≤s z≤n) (1≤! n)

  !-mono : ∀ {m n} → m ≤′ n → m ! ≤ n !
  !-mono ≤′-refl            = ≤-refl
  !-mono (≤′-step {n} m≤n) = ≤-trans (!-mono m≤n) (m≤m+n (n !) (n * n !))

no-size : S.NoSize
no-size = t , fails
  where
  t : ℕ → ℕ
  t zero    = 0
  t (suc i) = suc i !

  fails : ∀ N → 1 ≤ N → Σ[ s ∈ (ℕ → ℕ) ] S.FailsAfter t s N
  fails (suc M) _ = s ,
      determined t s low (N !) D split bound (m<n+m (N * N !) (1≤! N))
    , replicate (suc N) N , suc N ∷ replicate N 0
    , length-replicate (suc N) , cong suc (length-replicate N)
    , trans left (sym right)
    , λ e → s-top (sym (trans (sym s-left) (trans e s-right)))
    where
    N = suc M
    D = suc N !

    quot : ∀ i → D ∣ suc i ! → Σ[ q ∈ ℕ ] Σ[ r ∈ ℕ ] (suc i ! ≡ r + q * D) × r ≤ N !
    quot i (divides q e) = q , 0 , e , z≤n

    parts : (i : ℕ) → Dec (suc i ≤ N) → Σ[ q ∈ ℕ ] Σ[ r ∈ ℕ ] (suc i ! ≡ r + q * D) × r ≤ N !
    parts i (yes le) = 0 , suc i ! , sym (+-identityʳ (suc i !)) , !-mono (≤⇒≤′ le)
    parts i (no gt) = quot i (m≤n⇒m!∣n! (≰⇒> gt))

    split-at : (x : ℕ) → Σ[ q ∈ ℕ ] Σ[ r ∈ ℕ ] (t x ≡ r + q * D) × r ≤ N !
    split-at zero    = 0 , 0 , refl , z≤n
    split-at (suc i) = parts i (suc i ≤? N)

    s low : ℕ → ℕ
    s x   = proj₁ (split-at x)
    low x = proj₁ (proj₂ (split-at x))

    split : ∀ x → t x ≡ low x + s x * D
    split x = proj₁ (proj₂ (proj₂ (split-at x)))

    bound : ∀ x → low x ≤ N !
    bound x = proj₂ (proj₂ (proj₂ (split-at x)))

    parts-small : ∀ i (d : Dec (suc i ≤ N)) → suc i ≤ N → proj₁ (parts i d) ≡ 0
    parts-small i (yes _) _  = refl
    parts-small i (no gt) le = ⊥-elim (gt le)

    -- in the large case the remainder is 0, so the quotient is not
    quot-large : ∀ i (d : D ∣ suc i !) → ¬ proj₁ (quot i d) ≡ 0
    quot-large i (divides q e) q≡0 = <⇒≢ (1≤! (suc i)) (sym (trans e (cong (_* D) q≡0)))

    parts-large : ∀ i (d : Dec (suc i ≤ N)) → ¬ suc i ≤ N → ¬ proj₁ (parts i d) ≡ 0
    parts-large i (yes le) gt = ⊥-elim (gt le)
    parts-large i (no g)   _  = quot-large i (m≤n⇒m!∣n! (≰⇒> g))

    s-top : ¬ s (suc N) ≡ 0
    s-top = parts-large N (suc N ≤? N) 1+n≰n

    left : sum t (replicate (suc N) N) ≡ D
    left = sum-replicate t (suc N) N

    right : sum t (suc N ∷ replicate N 0) ≡ D
    right = trans (cong (D +_) (trans (sum-replicate t N 0) (*-zeroʳ N))) (+-identityʳ D)

    s-left : sum s (replicate (suc N) N) ≡ 0
    s-left = trans (sum-replicate s (suc N) N)
      (trans (cong (suc N *_) (parts-small M (N ≤? N) ≤-refl)) (*-zeroʳ (suc N)))

    s-right : sum s (suc N ∷ replicate N 0) ≡ s (suc N)
    s-right = trans (cong (s (suc N) +_) (trans (sum-replicate s N 0) (*-zeroʳ N))) (+-identityʳ (s (suc N)))
