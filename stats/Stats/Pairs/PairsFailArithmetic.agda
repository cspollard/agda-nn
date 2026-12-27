{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The arithmetic of Stats.Pairs.PairsFail, over an abstract field with
-- an exponential: at the signed values the ring solver would compare
-- cuts.
------------------------------------------------------------------------

module Stats.Pairs.PairsFailArithmetic where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Core using (Op₁; Op₂)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_; module Equivalence)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary.Negation.Core using (¬_)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField; module IsOrderedHeytingField)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; module IsNaturalExp)

------------------------------------------------------------------------
-- The arithmetic, over an abstract field and exponential

module Arithmetic
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  {exp : Op₁ A} (N : IsNaturalExp F exp) where

  open IsOrderedHeytingField F
  open IsNaturalExp N
  open import Data.Real.Abstract.Field.Properties F using (0<+0<; _⁻¹[_]; ⁻¹-inverse)
  open import Data.Real.Abstract.Exp.Properties isExp using (exp-injective)

  private
    CR : CommutativeRing a ℓ
    CR = record { isCommutativeRing = isCommutativeRing }

  open import Data.Real.Abstract.Solver.Ring CR

  two five : A
  two = 1# + 1#
  five = (two + two) + 1#

  0<two : 0# < two
  0<two = 0<+0< 0<1 0<1

  0<five : 0# < five
  0<five = 0<+0< (0<+0< 0<two 0<two) 0<1

  -- equal x + y and eˣ + eʸ give equal x² + y²
  pairs : ∀ x y x′ y′ → (x + y) ≈ (x′ + y′) → (exp x + exp y) ≈ (exp x′ + exp y′) →
    ((x * x) + (y * y)) ≈ ((x′ * x′) + (y′ * y′))
  pairs x y x′ y′ sum exps = proj₁ (#-tight _ _) λ apart → proj₂ (#-tight _ _) (straight apart) apart
    where
    u v u′ v′ : A
    u = exp x
    v = exp y
    u′ = exp x′
    v′ = exp y′

    prod : (u * v) ≈ (u′ * v′)
    prod = trans (sym (exp-+ x y)) (trans (exp-cong sum) (exp-+ x′ y′))

    zero-product : ((u - u′) * (u - v′)) ≈ 0#
    zero-product = trans
      (solve 3 (λ u p q → (u :- p) :* (u :- q) := u :* u :- u :* (p :+ q) :+ p :* q) refl u u′ v′)
      (trans (+-cong (+-cong refl (-‿cong (*-cong refl (sym exps)))) (sym prod))
        (solve 2 (λ u v → u :* u :- u :* (u :+ v) :+ u :* v := con (ℤ.+ 0)) refl u v))

    -- x ≈ x′ settles it
    finish : x ≈ x′ → ((x * x) + (y * y)) ≈ ((x′ * x′) + (y′ * y′))
    finish e = +-cong (*-cong e e) (*-cong e′ e′)
      where
      back : ∀ s t → t ≈ ((s + t) - s)
      back = solve 2 (λ s t → t := (s :+ t) :- s) refl
      e′ : y ≈ y′
      e′ = trans (back x y) (trans (+-cong sum (-‿cong e)) (sym (back x′ y′)))

    -- if u # u′, the pair is swapped
    swapped : u # u′ → ((x * x) + (y * y)) ≈ ((x′ * x′) + (y′ * y′))
    swapped u#u′ = trans (+-cong (*-cong e e) (*-cong e′ e′)) (+-comm _ _)
      where
      d#0 : (u - u′) # 0#
      d#0 = Equivalence.to #⇔-#0 u#u′
      i : A
      i = (u - u′) ⁻¹[ d#0 ]
      d : (u - v′) ≈ 0#
      d = trans (sym (*-identityˡ _))
        (trans (*-cong (sym (trans (*-comm i (u - u′)) (⁻¹-inverse d#0))) refl)
          (trans (*-assoc i (u - u′) (u - v′)) (trans (*-cong refl zero-product) (zeroʳ i))))
      u≈v′ : u ≈ v′
      u≈v′ = trans (solve 2 (λ u q → u := (u :- q) :+ q) refl u v′) (trans (+-cong d refl) (+-identityˡ v′))
      e : x ≈ y′
      e = exp-injective u≈v′
      back : ∀ s t → t ≈ ((s + t) - s)
      back = solve 2 (λ s t → t := (s :+ t) :- s) refl
      e′ : y ≈ x′
      e′ = trans (back x y) (trans (+-cong (trans sum (+-comm x′ y′)) (-‿cong e)) (sym (back y′ x′)))

    straight : ((x * x) + (y * y)) # ((x′ * x′) + (y′ * y′)) →
      ((x * x) + (y * y)) ≈ ((x′ * x′) + (y′ * y′))
    straight apart = finish (exp-injective (proj₁ (#-tight u u′) (λ u#u′ → proj₂ (#-tight _ _) (swapped u#u′) apart)))

  -- two embeddings of one x-coordinate differ
  one-value : ∀ {s t l h} → s ≈ t → exp s ≈ l → exp t ≈ h → l < h → ⊥
  one-value e el eh l<h = irrefl (trans (sym el) (trans (exp-cong e) eh)) l<h

  -- the two data sets of size 3, a = log 2 and b = log 5
  module Data {a b : A} (ea : exp a ≈ two) (eb : exp b ≈ five) where

    c d : A
    c = (a + a) + a
    d = a + b

    0<a : 0# < a
    0<a = exp-reflects-< (<-respˡ-≈ (sym exp-0) (<-respʳ-≈ (sym ea)
      (<-respˡ-≈ (+-identityʳ 1#) (<-respʳ-≈ refl (+-mono-<ˡ 0<1)))))
      where
      +-mono-<ˡ : 0# < 1# → (1# + 0#) < (1# + 1#)
      +-mono-<ˡ h = <-respˡ-≈ (+-comm 0# 1#) (+-mono-< 1# h)

    ec : exp c ≈ ((two * two) * two)
    ec = trans (exp-+ (a + a) a) (*-cong (trans (exp-+ a a) (*-cong ea ea)) ea)

    ed : exp d ≈ (two * five)
    ed = trans (exp-+ a b) (*-cong ea eb)

    -- 5 < 8
    b<c : b < c
    b<c = exp-reflects-< (<-respˡ-≈ (sym eb) (<-respʳ-≈ (sym ec) five<eight))
      where
      three : A
      three = two + 1#
      0<three : 0# < three
      0<three = 0<+0< 0<two 0<1
      eight : (three + five) ≈ ((two * two) * two)
      eight = solve 0 (((con (ℤ.+ 1) :+ con (ℤ.+ 1)) :+ con (ℤ.+ 1)) :+
                        (((con (ℤ.+ 1) :+ con (ℤ.+ 1)) :+ (con (ℤ.+ 1) :+ con (ℤ.+ 1))) :+ con (ℤ.+ 1))
                      := ((con (ℤ.+ 1) :+ con (ℤ.+ 1)) :* (con (ℤ.+ 1) :+ con (ℤ.+ 1)))
                           :* (con (ℤ.+ 1) :+ con (ℤ.+ 1))) refl
      five<eight : five < ((two * two) * two)
      five<eight = <-respʳ-≈ eight (<-respˡ-≈ (+-identityˡ five) (+-mono-< five 0<three))

    sum-x : ∀ r → (0# + (b + (c + r))) ≈ (a + (a + (d + r)))
    sum-x = solve 3 (λ a b r → con (ℤ.+ 0) :+ (b :+ (((a :+ a) :+ a) :+ r)) := a :+ (a :+ ((a :+ b) :+ r)))
              refl a b

    sum-exp : ∀ r → (exp 0# + (exp b + (exp c + r))) ≈ (exp a + (exp a + (exp d + r)))
    sum-exp r = trans (+-cong exp-0 (+-cong eb (+-cong ec refl)))
      (trans (one+ r) (sym (+-cong ea (+-cong ea (+-cong ed refl)))))
      where
      one+ : ∀ r → (1# + (five + (((two * two) * two) + r))) ≈ (two + (two + ((two * five) + r)))
      one+ = solve 1 (λ r →
        let o = con (ℤ.+ 1)
            t = o :+ o
            f = (t :+ t) :+ o
        in o :+ (f :+ (((t :* t) :* t) :+ r)) := t :+ (t :+ ((t :* f) :+ r))) refl

    gap : A
    gap = (a + a) * (c - b)

    0<gap : 0# < gap
    0<gap = *-pos (0<+0< 0<a 0<a) (Equivalence.to y<x⇔0<x-y b<c)

    sum-sq : ∀ r → ((0# * 0#) + ((b * b) + ((c * c) + r))) ≈ (((a * a) + ((a * a) + ((d * d) + r))) + gap)
    sum-sq = solve 3 (λ a b r →
      let c = (a :+ a) :+ a
          d = a :+ b
      in (con (ℤ.+ 0) :* con (ℤ.+ 0)) :+ ((b :* b) :+ ((c :* c) :+ r))
           := ((a :* a) :+ ((a :* a) :+ ((d :* d) :+ r))) :+ (a :+ a) :* (c :- b)) refl a b

  -- the contrast of two parameters with different second coordinates
  contrast : ∀ e₀ e₁ s s′ t t′ g → s ≈ s′ → 0# < g → t ≈ (t′ + g) →
    ((e₀ * s) + ((e₁ * t) + 0#)) ≈ ((e₀ * s′) + ((e₁ * t′) + 0#)) → e₁ ≈ 0#
  contrast e₀ e₁ s s′ t t′ g es 0<g et eq =
    trans (sym (*-identityʳ e₁))
      (trans (*-cong refl (sym (⁻¹-inverse g#0)))
        (trans (sym (*-assoc e₁ g i)) (trans (*-cong product refl) (zeroˡ i))))
    where
    g#0 : g # 0#
    g#0 = Equivalence.from #⇔<⊎> (inj₂ 0<g)
    i : A
    i = g ⁻¹[ g#0 ]
    split : ∀ x y z w → ((x + ((y * (z + w)) + 0#)) - (x + ((y * z) + 0#))) ≈ (y * w)
    split = solve 4 (λ x y z w → (x :+ (y :* (z :+ w) :+ con (ℤ.+ 0))) :- (x :+ (y :* z :+ con (ℤ.+ 0)))
                                 := y :* w) refl
    product : (e₁ * g) ≈ 0#
    product = trans (sym (split (e₀ * s′) e₁ t′ g))
      (trans (+-cong (trans (+-cong (*-cong refl (sym es)) (+-cong (*-cong refl (sym et)) refl)) eq) refl)
        (-‿inverseʳ _))

  negated : ∀ s t → ((- s) + (- (- t))) ≈ 0# → s ≈ t
  negated s t e = trans (solve 2 (λ s t → s := t :- ((:- s) :+ (:- (:- t)))) refl s t)
    (trans (+-cong refl (-‿cong e)) (solve 1 (λ t → t :- con (ℤ.+ 0) := t) refl t))

  one≠two : 1# ≈ two → ⊥
  one≠two e = irrefl e (<-respˡ-≈ (+-identityˡ 1#) (+-mono-< 1# 0<1))

