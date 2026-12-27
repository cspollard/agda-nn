{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Stability beyond the box (UAT.Pairs.StableStatements): data joined to
-- the box by chains of small steps, and the defect at every size.
--
--   joined-stable    JoinedStable: ((2d − 1) + J x (4d − 1)) δ at x,
--                    J x the number of steps of its chain
--   uniform-stable   UniformStable: the same with a bound J on J x, so
--                    f is NearlyAffine
--   pairs-stable     PairsStable: so Defect N (N · 2E) for every N
--
-- Route.  As in UAT.Pairs.Connected: if the embeddings of x, x′ differ
-- by at most the widths of the box, two of its points c₁, c₂ have the
-- same difference, so x and a datum at c₂ have the pool of x′ and a
-- datum at c₁.  So the error changes by at most δ + 2 (2d − 1) δ along
-- a step.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.StableChain
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; suc) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-+; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-lower; ∣∣≤-upper; ∣∣≤-resp-≈; ∣+∣≤; ∣-x∣≈∣x∣; ≤⇒0≤-; 0≤-⇒≤)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Pairs.Connected F L using (Near; JoinedToBox)
open import UAT.Pairs.StableStatements F L
open import UAT.Pairs.StableDefect F L using (affine-defect)
open import UAT.Pairs.StableBox F L using (box-stable; r-pairs; 0≤η)

-- The constant gains 4d − 1 = 2 (2d − 1) + 1 with each step.  Here,
-- before the field's solver, whose names would clash.
private
  module Count where
    open +-*-Solver

    count-suc : ∀ d′ n → (2 ℕ.* d′ ℕ.+ 1) ℕ.+ suc n ℕ.* (4 ℕ.* d′ ℕ.+ 3)
      ≡ suc ((2 ℕ.* d′ ℕ.+ 1) ℕ.+ (2 ℕ.* d′ ℕ.+ 1)) ℕ.+ ((2 ℕ.* d′ ℕ.+ 1) ℕ.+ n ℕ.* (4 ℕ.* d′ ℕ.+ 3))
    count-suc = solve 2
      (λ d n → (con 2 :* d :+ con 1) :+ (con 1 :+ n) :* (con 4 :* d :+ con 3)
         := (con 1 :+ ((con 2 :* d :+ con 1) :+ (con 2 :* d :+ con 1)))
             :+ ((con 2 :* d :+ con 1) :+ n :* (con 4 :* d :+ con 3)))
      ≡.refl

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  ½ : A
  ½ = 1/[1+ 1 ]

  2½ : (½ + ½) ≈ 1#
  2½ = trans (solve 1 (λ t → t :+ t := (con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* t) refl ½)
             (1/[1+]-inverse 1)

  halve : ∀ t → ((t + t) * ½) ≈ t
  halve t = trans (solve 2 (λ t h → (t :+ t) :* h := t :* (h :+ h)) refl t ½)
                  (trans (*-cong refl 2½) (*-identityʳ t))

  -- A point at most half a width from the midpoint of [ l , u ].
  centred : ∀ {l u e} → e ≤ (u - l) → (- e) ≤ (u - l) → ((l + u) + e) * ½ ∈[ l , u ]
  centred {l} {u} {e} e≤ -e≤ = mk∈
    (≤-respˡ-≈ (halve l) (*-mono-≤-nonneg (0≤1/[1+] 1) (0≤-⇒≤
      (≤-respʳ-≈ (solve 3 (λ l u e → (u :- l) :- (:- e) := ((l :+ u) :+ e) :- (l :+ l)) refl l u e) (≤⇒0≤- -e≤)))))
    (≤-respʳ-≈ (halve u) (*-mono-≤-nonneg (0≤1/[1+] 1) (0≤-⇒≤
      (≤-respʳ-≈ (solve 3 (λ l u e → (u :- l) :- e := (u :+ u) :- ((l :+ u) :+ e)) refl l u e) (≤⇒0≤- e≤)))))

  -- Two points symmetric about the midpoint, at the distance y − x.
  balance : ∀ x y s → (x + ((s + (y - x)) * ½)) ≈ (y + ((s + (x - y)) * ½))
  balance x y s =
    trans (solve 4 (λ x y s h → x :+ (s :+ (y :- x)) :* h := (x :+ (s :+ (x :- y)) :* h) :+ ((y :- x) :+ (y :- x)) :* h)
                 refl x y s ½)
    (trans (+-cong refl (halve (y - x)))
           (solve 4 (λ x y s h → (x :+ (s :+ (x :- y)) :* h) :+ (y :- x) := y :+ (s :+ (x :- y)) :* h)
                  refl x y s ½))

module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Point) (f : D → A)
         (l u : Point) (l<u : ∀ i → i <ℕ suc d′ → l i < u i) (fill : Filled d′ tω f l u)
         (arch : IsArchimedean) (η : A) (defect : Defect (suc d′) tω f 2 η)
         (B : A) (bounded : ∀ x → InBox d′ tω f l u x → ∣ f x ∣ ≤ B) where

  open Filled fill

  private
    d : ℕ
    d = suc d′

    r : D → A
    r = residual d tω f (intercept d′ tω f l u l<u fill) (slope d′ tω f l u l<u fill)

    E : A
    E = boxBound d′ tω f l u l<u fill η

    bound : ℕ → A
    bound n = chainBound d′ tω f l u l<u fill n η

    inside : ∀ x → InBox d′ tω f l u x → ∣ r x ∣ ≤ E
    inside = box-stable d′ tω f l u l<u fill arch η defect B bounded

    pairs : PairDefect d tω r η
    pairs = r-pairs d′ tω f l u l<u fill arch η defect B bounded

    nonneg : 0# ≤ η
    nonneg = 0≤η d′ tω f l u l<u fill arch η defect B bounded

  -- Along a step the error grows by at most δ + 2E.
  private
    small-step : ∀ x x′ → Near d tω (λ i → u i - l i) x x′ → ∀ t → ∣ r x′ ∣ ≤ t →
                 ∣ r x ∣ ≤ ((η + (E + E)) + t)
    small-step x x′ near t x′≤ =
      ∣∣≤-resp-≈ (sym split)
        (≤-respʳ-≈ (solve 3 (λ h e t → (h :+ t) :+ (e :+ e) := (h :+ (e :+ e)) :+ t) refl η E t)
          (∣+∣≤ (∣+∣≤ (pairs x p₂ x′ p₁ equal) x′≤)
                (∣+∣≤ (inside p₁ (hits c₁ c₁∈)) (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ _)) (inside p₂ (hits c₂ c₂∈))))))
      where
      -- c₂ − c₁ = tω x′ − tω x.
      c₁ c₂ : Point
      c₁ i = ((l i + u i) + (tω x i - tω x′ i)) * ½
      c₂ i = ((l i + u i) + (tω x′ i - tω x i)) * ½

      flip : ∀ s t → (- (s - t)) ≈ (t - s)
      flip = solve 2 (λ s t → :- (s :- t) := t :- s) refl

      c₁∈ : _∈ᴮ[_,_] {d} c₁ l u
      c₁∈ i i<d = centred (∣∣≤-lower (near i i<d)) (∣∣≤-upper (near i i<d))

      c₂∈ : _∈ᴮ[_,_] {d} c₂ l u
      c₂∈ i i<d = centred (≤-respˡ-≈ (flip (tω x i) (tω x′ i)) (∣∣≤-upper (near i i<d)))
                          (≤-respˡ-≈ (sym (flip (tω x′ i) (tω x i))) (∣∣≤-lower (near i i<d)))

      hits : ∀ y → _∈ᴮ[_,_] {d} y l u → InBox d′ tω f l u (section y)
      hits y y∈ i i<d = mk∈ (≤-respʳ-≈ (sym (attains y y∈ i i<d)) (_∈[_,_].lo (y∈ i i<d)))
                            (≤-respˡ-≈ (sym (attains y y∈ i i<d)) (_∈[_,_].hi (y∈ i i<d)))

      p₁ p₂ : D
      p₁ = section c₁
      p₂ = section c₂

      equal : EqualPairs d tω x p₂ x′ p₁
      equal i i<d = trans (+-cong refl (attains c₂ c₂∈ i i<d))
                    (trans (balance (tω x i) (tω x′ i) (l i + u i))
                           (+-cong refl (sym (attains c₁ c₁∈ i i<d))))

      split : r x ≈ ((((r x + r p₂) - (r x′ + r p₁)) + r x′) + (r p₁ + (- r p₂)))
      split = solve 4 (λ s t p q → s := (((s :+ q) :- (t :+ p)) :+ t) :+ (p :+ (:- q))) refl
                    (r x) (r x′) (r p₁) (r p₂)

    bound-zero : E ≈ bound 0
    bound-zero = *-cong (reflexive≈ (≡.cong fromℕ (≡.sym (ℕP.+-identityʳ (2 ℕ.* d′ ℕ.+ 1))))) refl
      where
      reflexive≈ : ∀ {s t} → s ≡ t → s ≈ t
      reflexive≈ ≡.refl = refl

    bound-suc : ∀ n → ((η + (E + E)) + bound n) ≈ bound (suc n)
    bound-suc n = sym (trans (*-cong expand refl)
      (solve 3 (λ m c h → ((con (+ 1) :+ (m :+ m)) :+ c) :* h := (h :+ (m :* h :+ m :* h)) :+ c :* h) refl
             (fromℕ m) (fromℕ (chainCount d′ tω f l u l<u fill n)) η))
      where
      m : ℕ
      m = 2 ℕ.* d′ ℕ.+ 1

      reflexive≈ : ∀ {s t} → s ≡ t → s ≈ t
      reflexive≈ ≡.refl = refl

      expand : fromℕ (chainCount d′ tω f l u l<u fill (suc n))
               ≈ ((1# + (fromℕ m + fromℕ m)) + fromℕ (chainCount d′ tω f l u l<u fill n))
      expand = trans (reflexive≈ (≡.cong fromℕ (Count.count-suc d′ n)))
               (trans (fromℕ-+ (suc (m ℕ.+ m)) (chainCount d′ tω f l u l<u fill n))
                      (+-cong (+-cong refl (fromℕ-+ m m)) refl))

    along : ∀ {x x′} (chain : Star (Near d tω (λ i → u i - l i)) x x′) → InBox d′ tω f l u x′ →
            ∣ r x ∣ ≤ bound (steps chain)
    along {x} ε x′∈ = ≤-respʳ-≈ bound-zero (inside x x′∈)
    along {x} (_◅_ {j = y} near chain) x′∈ =
      ≤-respʳ-≈ (bound-suc (steps chain)) (small-step x y near _ (along chain x′∈))

  joined : (j : JoinedToBox d tω l u) → ∀ x → ∣ r x ∣ ≤ bound (steps (proj₂ (proj₂ (j x))))
  joined j x = along (proj₂ (proj₂ (j x))) (proj₁ (proj₂ (j x)))

  uniform : (j : JoinedToBox d tω l u) → ∀ J → (∀ x → steps (proj₂ (proj₂ (j x))) ≤ℕ J) →
            ∀ x → ∣ r x ∣ ≤ bound J
  uniform j J short x = ≤-trans (joined j x)
    (*-mono-≤-nonneg nonneg (fromℕ-mono-≤ (ℕP.+-monoʳ-≤ (2 ℕ.* d′ ℕ.+ 1) (ℕP.*-monoˡ-≤ (4 ℕ.* d′ ℕ.+ 3) (short x)))))

module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Point) (f : D → A)
         (l u : Point) (l<u : ∀ i → i <ℕ suc d′ → l i < u i) (fill : Filled d′ tω f l u) where

  joined-stable : JoinedStable d′ tω f l u l<u fill
  joined-stable arch η defect B bounded j x = joined d′ tω f l u l<u fill arch η defect B bounded j x

  uniform-stable : UniformStable d′ tω f l u l<u fill
  uniform-stable arch η defect B bounded j J short x =
    uniform d′ tω f l u l<u fill arch η defect B bounded j J short x

  pairs-stable : PairsStable d′ tω f l u l<u fill
  pairs-stable arch η defect B bounded j J short =
    affine-defect (suc d′) tω f (chainBound d′ tω f l u l<u fill J η)
      ( intercept d′ tω f l u l<u fill , slope d′ tω f l u l<u fill
      , uniform-stable arch η defect B bounded j J short )
