{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An embedder that is right for θ on sets of size at most 2 and wrong at
-- size 3 (UAT.md, B22): the proofs of the statements in
-- UAT.Pairs.HiddenFailStatements.
--
--   small      sizes 0, 1 and 2
--   large      not size 3
--   possible   every rate lies strictly between 0 and 1
--   fills      every scalar is an embedding
--
-- Route.  The marginal likelihood is exp (⟨θ⟩ Σ y) times Coin θ, the
-- two-term mixture of coin products.  For N ≤ 2, Coin does not depend on
-- θ: a polynomial identity in s, so 5 s = 1 is not used.  For N = 3 the
-- third moments differ by 6 s³ > 0, and  (p + d) (q + d) = p q  is
-- impossible for positive p, q and d.
--
-- In the ring identities o stands for 1#: a solver constant 1 is not 1#
-- by definition, and with a variable both sides are homogeneous.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module UAT.Pairs.HiddenFail
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; s≤s) renaming (_≤_ to _≤ℕ_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F hiding (zero)
open IsNaturalExp E using (exp-cong; exp-0; exp-+)
open import Data.Real.Abstract.Exp.Properties (IsNaturalExp.isExp E) using (exp-pos)
open import Data.Real.Abstract.Field.Properties F
  using (0<+0<; 0<*0<; 0<*⇒0<ʳ; +-mono-<ˡ; x<y⇔0<y-x)
open import UAT.Pairs.HiddenFailStatements F L E

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  two three four : A
  two   = 1# + 1#
  three = 1# + two
  four  = 1# + three

  ----------------------------------------------------------------------
  -- Factoring out the exponential

  shift-0 : ∀ θ s → shift s θ 0# ≈ 0#
  shift-0 false s = refl
  shift-0 true  s = refl

  shift-+ : ∀ θ s y z → shift s θ (y + z) ≈ (shift s θ y + shift s θ z)
  shift-+ false s y z = sym (+-identityˡ 0#)
  shift-+ true  s y z = refl

  shift-cong : ∀ θ s {y z} → y ≈ z → shift s θ y ≈ shift s θ z
  shift-cong false s e = refl
  shift-cong true  s e = e

  total : ∀ s {N} → (Fin N → Datum) → A
  total s xs = sum s (λ i → embed (xs i))

  coins : ∀ s θ ψ {N} → (Fin N → Datum) → A
  coins s θ ψ xs = product s (λ i → coin s (rate s θ ψ) (proj₂ (xs i)))

  Coin : ∀ s → Bool → ∀ {N} → (Fin N → Datum) → A
  Coin s θ xs = (weight s θ false * coins s θ false xs) +
                (weight s θ true * coins s θ true xs)

  likelihoods : ∀ s θ ψ N (xs : Fin N → Datum) →
    product s (λ i → likelihood s θ ψ (xs i)) ≈
      (exp (shift s θ (total s xs)) * coins s θ ψ xs)
  likelihoods s θ ψ zero xs =
    sym (trans (*-identityʳ _) (trans (exp-cong (shift-0 θ s)) exp-0))
  likelihoods s θ ψ (suc N) xs =
    trans (*-congˡ (likelihoods s θ ψ N (λ i → xs (suc i))))
      (trans (solve 4 (λ e c e′ p → (e :* c) :* (e′ :* p) := (e :* e′) :* (c :* p))
                refl _ _ _ _)
        (*-congʳ (trans (sym (exp-+ _ _)) (exp-cong (sym (shift-+ θ s _ _))))))

  factor : ∀ s θ {N} (xs : Fin N → Datum) →
    Marginal s θ xs ≈ (exp (shift s θ (total s xs)) * Coin s θ xs)
  factor s θ {N} xs =
    trans (+-cong (*-congˡ (likelihoods s θ false N xs))
                  (*-congˡ (likelihoods s θ true N xs)))
      (solve 5 (λ e w p w′ p′ → w :* (e :* p) :+ w′ :* (e :* p′) :=
                                e :* (w :* p :+ w′ :* p′)) refl _ _ _ _ _)

  ----------------------------------------------------------------------
  -- The mixtures of coin products, with o for 1#

  -- the coin of one datum, as a polynomial
  κ : ∀ {n} → Bool → Polynomial n → Polynomial n → Polynomial n
  κ true  o r = r
  κ false o r = o :- r

  2P 3P 4P : ∀ {n} → Polynomial n → Polynomial n
  2P o = o :+ o
  3P o = o :+ 2P o
  4P o = o :+ 3P o

  mix₀ mix₁ : ∀ {n} → (o s : Polynomial n) →
    (Polynomial n → Polynomial n) → Polynomial n
  mix₀ o s f = o :* f (o :* s) :+ 3P o :* f (3P o :* s)
  mix₁ o s f = 3P o :* f (2P o :* s) :+ o :* f (4P o :* s)

  -- rate false false is s, the identities have 1# * s
  Coin′ : A → ∀ {N} → (Fin N → Bool) → A
  Coin′ s b =
    (1# * product s (λ i → coin s (1# * s) (b i))) +
    (three * product s (λ i → coin s (three * s) (b i)))

  coins-cong : ∀ s {r r′} → r ≈ r′ → ∀ {N} (b : Fin N → Bool) →
    product s (λ i → coin s r (b i)) ≈ product s (λ i → coin s r′ (b i))
  coins-cong s e {zero}  b = refl
  coins-cong s e {suc N} b = *-cong (one (b zero)) (coins-cong s e (λ i → b (suc i)))
    where
    one : ∀ c → coin s _ c ≈ coin s _ c
    one true  = e
    one false = +-congˡ (-‿cong e)

  to-Coin′ : ∀ s {N} (xs : Fin N → Datum) →
    Coin s false xs ≈ Coin′ s (λ i → proj₂ (xs i))
  to-Coin′ s xs =
    +-congʳ (*-congˡ (coins-cong s (sym (*-identityˡ s)) (λ i → proj₂ (xs i))))

  same₀ : ∀ o s →
    ((o * o) + ((o + (o + o)) * o)) ≈ (((o + (o + o)) * o) + (o * o))
  same₀ = solve 2 (λ o s → o :* o :+ 3P o :* o := 3P o :* o :+ o :* o) refl

  same : ∀ s N → N ≤ℕ 2 → (xs : Fin N → Datum) →
    Coin s false xs ≈ Coin s true xs
  same s zero          _ xs = same₀ 1# s
  same s (suc zero)    _ xs = trans (to-Coin′ s xs) (one (proj₂ (xs zero)))
    where
    lhs rhs : Bool → Polynomial 2 → Polynomial 2 → Polynomial 2
    lhs b o s = mix₀ o s (λ r → κ b o r :* o)
    rhs b o s = mix₁ o s (λ r → κ b o r :* o)

    one : ∀ b → Coin′ s {1} (λ _ → b) ≈
      ((three * (coin s (two * s) b * 1#)) + (1# * (coin s (four * s) b * 1#)))
    one true  = solve 2 (λ o s → lhs true o s := rhs true o s) refl 1# s
    one false = solve 2 (λ o s → lhs false o s := rhs false o s) refl 1# s
  same s (suc (suc zero)) _ xs =
    trans (to-Coin′ s xs) (pair (proj₂ (xs zero)) (proj₂ (xs (suc zero))))
    where
    lhs rhs : Bool → Bool → Polynomial 2 → Polynomial 2 → Polynomial 2
    lhs b c o s = mix₀ o s (λ r → κ b o r :* (κ c o r :* o))
    rhs b c o s = mix₁ o s (λ r → κ b o r :* (κ c o r :* o))

    both : Bool → Bool → A → A
    both b c r = coin s r b * (coin s r c * 1#)

    pair : ∀ b c →
      ((1# * both b c (1# * s)) + (three * both b c (three * s))) ≈
      ((three * both b c (two * s)) + (1# * both b c (four * s)))
    pair true  true  = solve 2 (λ o s → lhs true true o s := rhs true true o s) refl 1# s
    pair true  false = solve 2 (λ o s → lhs true false o s := rhs true false o s) refl 1# s
    pair false true  = solve 2 (λ o s → lhs false true o s := rhs false true o s) refl 1# s
    pair false false = solve 2 (λ o s → lhs false false o s := rhs false false o s) refl 1# s
  same s (suc (suc (suc N))) (s≤s (s≤s ())) xs

  ----------------------------------------------------------------------
  -- Positivity

  0<two : 0# < two
  0<two = 0<+0< 0<1 0<1

  0<three : 0# < three
  0<three = 0<+0< 0<1 0<two

  0<four : 0# < four
  0<four = 0<+0< 0<1 0<three

  0<s : ∀ s → Fifth s → 0# < s
  0<s s fifth =
    0<*⇒0<ʳ (<-respʳ-≈ (sym fifth) 0<1) (<⇒≤ (0<+0< 0<1 0<four))

  0<rate : ∀ s → 0# < s → ∀ θ ψ → 0# < rate s θ ψ
  0<rate s p false false = p
  0<rate s p false true  = 0<*0< 0<three p
  0<rate s p true  false = 0<*0< 0<two p
  0<rate s p true  true  = 0<*0< 0<four p

  -- r + r′ = 5 s = 1 and 0 < r′ give r < 1
  <1 : ∀ {s r r′} → Fifth s → (r + r′) ≈ ((1# + four) * s) → 0# < r′ → r < 1#
  <1 fifth e p =
    <-respˡ-≈ (+-identityʳ _) (<-respʳ-≈ (trans e fifth) (+-mono-<ˡ _ p))

  complement : A → Bool → Bool → A
  complement s false false = four * s
  complement s false true  = two * s
  complement s true  false = three * s
  complement s true  true  = 1# * s

  0<complement : ∀ s → 0# < s → ∀ θ ψ → 0# < complement s θ ψ
  0<complement s p false false = 0<*0< 0<four p
  0<complement s p false true  = 0<*0< 0<two p
  0<complement s p true  false = 0<*0< 0<three p
  0<complement s p true  true  = 0<*0< 0<1 p

  five : ∀ {n} → Polynomial n → Polynomial n
  five o = o :+ 4P o

  complement-sum : ∀ s θ ψ →
    (rate s θ ψ + complement s θ ψ) ≈ ((1# + four) * s)
  complement-sum s false false =
    trans (+-congʳ (sym (*-identityˡ s)))
      (solve 2 (λ o s → o :* s :+ 4P o :* s := five o :* s) refl 1# s)
  complement-sum s false true =
    solve 2 (λ o s → 3P o :* s :+ 2P o :* s := five o :* s) refl 1# s
  complement-sum s true false =
    solve 2 (λ o s → 2P o :* s :+ 3P o :* s := five o :* s) refl 1# s
  complement-sum s true true =
    solve 2 (λ o s → 4P o :* s :+ o :* s := five o :* s) refl 1# s

possible : ∀ s → Fifth s → Possible s
possible s fifth θ ψ =
  0<rate s p θ ψ ,
  <1 fifth (complement-sum s θ ψ) (0<complement s p θ ψ)
  where
  p : 0# < s
  p = 0<s s fifth

small : ∀ s → Small s
small s _ N N≤2 xs ys sums =
  trans (*-cong (factor s true xs) (factor s false ys))
    (trans
      (trans (*-cong (*-congˡ (sym (same s N N≤2 xs))) (*-congˡ refl))
        (trans
          (solve 4 (λ e c e₀ c′ → (e :* c) :* (e₀ :* c′) := (e₀ :* c) :* (e :* c′))
             refl _ _ _ _)
          (*-cong (*-congˡ refl)
                  (*-cong (exp-cong sums) (same s N N≤2 ys)))))
      (sym (*-cong (factor s false xs) (factor s true ys))))

private
  ----------------------------------------------------------------------
  -- Size 3

  0<coins : ∀ s → Possible s → ∀ θ ψ {N} (xs : Fin N → Datum) →
    0# < coins s θ ψ xs
  0<coins s poss θ ψ {zero}  xs = 0<1
  0<coins s poss θ ψ {suc N} xs =
    0<*0< (one (proj₂ (xs zero))) (0<coins s poss θ ψ (λ i → xs (suc i)))
    where
    one : ∀ b → 0# < coin s (rate s θ ψ) b
    one true  = proj₁ (poss θ ψ)
    one false = Equivalence.to x<y⇔0<y-x (proj₂ (poss θ ψ))

  0<weight : ∀ s θ ψ → 0# < weight s θ ψ
  0<weight s false false = 0<1
  0<weight s false true  = 0<three
  0<weight s true  false = 0<three
  0<weight s true  true  = 0<1

  0<Coin : ∀ s → Possible s → ∀ θ {N} (xs : Fin N → Datum) → 0# < Coin s θ xs
  0<Coin s poss θ xs =
    0<+0< (0<*0< (0<weight s θ false) (0<coins s poss θ false xs))
          (0<*0< (0<weight s θ true) (0<coins s poss θ true xs))

  all : Bool → Fin 3 → Datum
  all b _ = 0# , b

  -- the difference of the third moments, 6 s³
  gap : A → A
  gap s = (1# + (1# + (1# + (1# + (1# + 1#))))) *
          ((1# * s) * ((1# * s) * ((1# * s) * 1#)))

  0<gap : ∀ s → 0# < s → 0# < gap s
  0<gap s p = 0<*0< (0<+0< 0<1 (0<+0< 0<1 0<four)) (0<*0< q (0<*0< q (0<*0< q 0<1)))
    where
    q : 0# < (1# * s)
    q = 0<*0< 0<1 p

  Δ : ∀ {n} → Polynomial n → Polynomial n → Polynomial n
  Δ o s = (o :+ (o :+ (o :+ (o :+ (o :+ o))))) :*
          ((o :* s) :* ((o :* s) :* ((o :* s) :* o)))

  cube₀ cube₁ : ∀ {n} → Bool → Polynomial n → Polynomial n → Polynomial n
  cube₀ b o s = mix₀ o s (λ r → κ b o r :* (κ b o r :* (κ b o r :* o)))
  cube₁ b o s = mix₁ o s (λ r → κ b o r :* (κ b o r :* (κ b o r :* o)))

  gap-true : ∀ s →
    Coin s true (all true) ≈ (Coin s false (all true) + gap s)
  gap-true s =
    trans (solve 2 (λ o s → cube₁ true o s := cube₀ true o s :+ Δ o s) refl 1# s)
      (+-congʳ (sym (to-Coin′ s (all true))))

  -- The cubes of 1 − r are too slow for the solver with s inside, so
  -- expand them over any two-point law (w , r), (w′ , r′) and compare
  -- the moments.
  mom : ∀ {n} (w r w′ r′ : Polynomial n) (f : Polynomial n → Polynomial n) →
    Polynomial n
  mom w r w′ r′ f = w :* f r :+ w′ :* f r′

  fff : A → A → A → A → A → A
  fff o w r w′ r′ =
    (w * ((o - r) * ((o - r) * ((o - r) * o)))) +
    (w′ * ((o - r′) * ((o - r′) * ((o - r′) * o))))

  m0 : A → A → A
  m0 w w′ = w + w′

  m1 m2 m3 : A → A → A → A → A
  m1 w r w′ r′ = (w * r) + (w′ * r′)
  m2 w r w′ r′ = (w * (r * r)) + (w′ * (r′ * r′))
  m3 w r w′ r′ = (w * (r * (r * r))) + (w′ * (r′ * (r′ * r′)))

  -- the terms of even and of odd degree
  even : A → A → A → A
  even o M0 M2 = ((o * (o * (o * (o * M0)))) + ((o + (o + o)) * (o * M2)))

  odd : A → A → A → A
  odd o M1 M3 = (((o + (o + o)) * (o * (o * M1))) + (o * M3))

  expand-fff : ∀ o w r w′ r′ →
    fff o w r w′ r′ ≈
      (even o (m0 w w′) (m2 w r w′ r′) - odd o (m1 w r w′ r′) (m3 w r w′ r′))
  expand-fff = solve 5 (λ o w r w′ r′ →
    mom w r w′ r′ (λ x → (o :- x) :* ((o :- x) :* ((o :- x) :* o))) :=
    ((o :* (o :* (o :* (o :* (w :+ w′))))) :+
       (3P o :* (o :* mom w r w′ r′ (λ x → x :* x)))) :-
    ((3P o :* (o :* (o :* mom w r w′ r′ (λ x → x)))) :+
       (o :* mom w r w′ r′ (λ x → x :* (x :* x))))) refl

  cancel : ∀ e e′ b b′ c c′ d →
    e ≈ e′ → b ≈ b′ → c′ ≈ (c + d) →
    (e - (b + c)) ≈ ((e′ - (b′ + c′)) + d)
  cancel e e′ b b′ c c′ d ee bb cc =
    trans (solve 4 (λ e b c d → e :- (b :+ c) := (e :- (b :+ (c :+ d))) :+ d)
             refl e b c d)
      (+-congʳ (+-cong ee (-‿cong (+-cong bb (sym cc)))))

  gap-false : ∀ s →
    Coin s false (all false) ≈ (Coin s true (all false) + gap s)
  gap-false s =
    trans (to-Coin′ s (all false))
      (trans (expand-fff o o x T (T * s))
        (trans
          (cancel _ _ _ _ _ _ (gap s)
            (+-cong (*-congˡ (*-congˡ (*-congˡ (*-congˡ M0)))) (*-congˡ (*-congˡ M2)))
            (*-congˡ (*-congˡ (*-congˡ M1)))
            M3)
          (+-congʳ (sym (expand-fff o T (W * s) o (V * s))))))
    where
    o x T W V : A
    o = 1#
    x = 1# * s
    T = o + (o + o)
    W = o + o
    V = o + (o + (o + o))

    M0 : m0 o T ≈ m0 T o
    M0 = +-comm o T

    M1 : m1 o x T (T * s) ≈ m1 T (W * s) o (V * s)
    M1 = solve 2 (λ o s →
      mom o (o :* s) (3P o) (3P o :* s) (λ x → x) :=
      mom (3P o) (2P o :* s) o (4P o :* s) (λ x → x)) refl 1# s

    M2 : m2 o x T (T * s) ≈ m2 T (W * s) o (V * s)
    M2 = solve 2 (λ o s →
      mom o (o :* s) (3P o) (3P o :* s) (λ x → x :* x) :=
      mom (3P o) (2P o :* s) o (4P o :* s) (λ x → x :* x)) refl 1# s

    M3 : (o * m3 T (W * s) o (V * s)) ≈ ((o * m3 o x T (T * s)) + gap s)
    M3 = solve 2 (λ o s →
      o :* mom (3P o) (2P o :* s) o (4P o :* s) (λ x → x :* (x :* x)) :=
      o :* mom o (o :* s) (3P o) (3P o :* s) (λ x → x :* (x :* x))
        :+ Δ o s) refl 1# s

  -- (p + d) (q + d) = p q + d (p + q + d) > p q
  no-gap : ∀ {p q d} → 0# < p → 0# < q → 0# < d →
    ((p + d) * (q + d)) ≈ (p * q) → ⊥
  no-gap {p} {q} {d} 0<p 0<q 0<d e =
    irrefl refl
      (<-respˡ-≈ (+-identityʳ (p * q))
        (<-respʳ-≈ (trans expand e)
          (+-mono-<ˡ (p * q) (0<*0< 0<d (0<+0< (0<+0< 0<p 0<q) 0<d)))))
    where
    expand : ((p * q) + (d * ((p + q) + d))) ≈ ((p + d) * (q + d))
    expand = solve 3 (λ p q d → p :* q :+ d :* ((p :+ q) :+ d) :=
                                (p :+ d) :* (q :+ d)) refl p q d

large : ∀ s → Large s
large s fifth sufficient =
  no-gap (0<Coin s poss false (all true)) (0<Coin s poss true (all false))
    (0<gap s (0<s s fifth))
    (trans (*-cong (sym (gap-true s)) (sym (gap-false s))) coin-ratio)
  where
  poss : Possible s
  poss = possible s fifth

  -- both sums of y are 0, so the exponentials are 1
  Marginal≈Coin : ∀ θ b → Marginal s θ (all b) ≈ Coin s θ (all b)
  Marginal≈Coin θ b =
    trans (factor s θ (all b))
      (trans (*-congʳ (trans (exp-cong (trans (shift-cong θ s zeros) (shift-0 θ s)))
                             exp-0))
        (*-identityˡ _))
    where
    zeros : total s (all b) ≈ 0#
    zeros = trans (+-identityˡ _) (trans (+-identityˡ _) (+-identityˡ _))

  coin-ratio :
    (Coin s true (all true) * Coin s false (all false)) ≈
    (Coin s false (all true) * Coin s true (all false))
  coin-ratio =
    trans (sym (*-cong (Marginal≈Coin true true) (Marginal≈Coin false false)))
      (trans (sufficient (all true) (all false) refl)
        (*-cong (Marginal≈Coin false true) (Marginal≈Coin true false)))

fills : ∀ s → Fills s
fills s z = (z , true) , refl
