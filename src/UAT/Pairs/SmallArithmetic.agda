{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The arithmetic of Stats.Pairs.Small and Stats.Pairs.SmallExample*,
-- over variables, so that no signed number is ever unfolded.
--
--   regroup            the error of a log-ratio as a difference of two
--                      differences of log-weights
--   module Identities  the other ring identities of the example
--   module Example a   for a ≥ 0 (the log of a normaliser): w = 2a + 3,
--                      c = e^{−w}, e = e^{−(w+10)}, κ = e e³; then
--                      64 κ < c, and the bounds on a posterior with the
--                      log-weights 0 and (p − a) + (q − a), p q ∈ [0, 1]
--     module Pair      and, for a head whose log-weights are those plus
--                      (e , 0): the posterior masses are ≥ c, the log-odds
--                      ≤ 1, the divergence ≤ e, and c e² ≤ 16 of it
--
-- w, c, e, low = c e² and κ are abstract.  A conversion that had to unfold
-- them at signed values would exhaust the heap; for the same reason users
-- should write them by these names and not by their definitions.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; module IsNaturalExp)

module UAT.Pairs.SmallArithmetic
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; x≤∣x∣)
open IsNaturalExp E using (exp-cong; exp-+; exp-0; 1+≤exp; exp-mono-<; isExp)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-mono-≤; exp-reflects-≤)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤-≤; *-mono-≤-nonneg; -‿anti-≤; 0<⇒-<0)
open import UAT.Pairs.SmallStatements F L E using (four; sixteen; sixtyfour; mean; Normalises; posterior;
  logodds; ExpSquare)
open import UAT.Pairs.SmallSquare F L E using (sum-cong; normalises-exp; posteriors; shifted; ratio-square)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_; con)

abstract
  regroup : ∀ aᵢ aⱼ p q r t hᵢ hⱼ →
    ((((p + q) - r) - t) - (hᵢ - hⱼ)) ≈ (((aᵢ + (p + q)) - (aⱼ + (r + t))) - ((aᵢ + hᵢ) - (aⱼ + hⱼ)))
  regroup = solve 8 (λ aᵢ aⱼ p q r t hᵢ hⱼ →
      ((((p :+ q) :+ (:- r)) :+ (:- t)) :+ (:- (hᵢ :+ (:- hⱼ))))
      := (((aᵢ :+ (p :+ q)) :+ (:- (aⱼ :+ (r :+ t)))) :+ (:- ((aᵢ :+ hᵢ) :+ (:- (aⱼ :+ hⱼ))))))
    refl

module Identities where
  abstract
    zero-stat : ∀ t → ((0# * t) + (- 0#)) ≈ 0#
    zero-stat = solve 1 (λ t → con (+ 0) :* t :+ :- con (+ 0) := con (+ 0)) refl

    one-stat : ∀ t y → ((1# * t) + (- y)) ≈ (t + (- y))
    one-stat t y = +-cong (*-identityˡ t) refl

    head-pair : ∀ n p q b → ((n * (p + q)) + (- (b + b))) ≈ (((n * p) + (- b)) + ((n * q) + (- b)))
    head-pair = solve 4 (λ n p q b → n :* (p :+ q) :+ :- (b :+ b) := (n :* p :+ :- b) :+ (n :* q :+ :- b)) refl

    assoc : ∀ o p b → (o + (p + b)) ≈ ((o + p) + b)
    assoc o p b = sym (+-assoc o p b)

    bumps : ∀ p q r t b b₀ →
      ((((p + q) - r) - t) - (((p + q) + b) - ((r + t) + b₀))) ≈ (b₀ - b)
    bumps = solve 6 (λ p q r t b b₀ →
        (((p :+ q) :+ :- r) :+ :- t) :+ :- (((p :+ q) :+ b) :+ :- ((r :+ t) :+ b₀)) := b₀ :+ :- b) refl

    zeros : (0# + (0# + 0#)) ≈ 0#
    zeros = solve 0 (con (+ 0) :+ (con (+ 0) :+ con (+ 0)) := con (+ 0)) refl

    minus-zero : ∀ x → (x - 0#) ≈ x
    minus-zero = solve 1 (λ r → r :+ :- con (+ 0) := r) refl

module Example (x : A) (0≤x : 0# ≤ x) where

  one two three six nine : A
  one   = 1#
  two   = 1# + 1#
  three = 1# + two
  six   = three + three
  nine  = six + three

  -- abstract: at signed values these must never be unfolded
  abstract
    w c e low κ : A
    w = (x + x) + three
    c = exp (- w)
    e = exp (- (w + (nine + one)))
    low = c * (e * e)
    κ = e * exp three

    κ-is : κ ≈ (e * exp three)
    κ-is = refl

    private
      c-below : ∀ {y} → exp (- ((x + x) + three)) ≤ y → c ≤ y
      c-below h = h

    private
      -0≈0 : (- 0#) ≈ 0#
      -0≈0 = solve 0 (:- con (+ 0) := con (+ 0)) refl

      0≤+ : ∀ {p q} → 0# ≤ p → 0# ≤ q → 0# ≤ (p + q)
      0≤+ hp hq = ≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤-≤ hp hq)

      0≤one : 0# ≤ 1#
      0≤one = <⇒≤ 0<1

      0≤two : 0# ≤ two
      0≤two = 0≤+ 0≤one 0≤one

      0≤three : 0# ≤ three
      0≤three = 0≤+ 0≤one 0≤two

      0≤four : 0# ≤ four
      0≤four = 0≤+ 0≤two 0≤two

      0≤w : 0# ≤ w
      0≤w = 0≤+ (0≤+ 0≤x 0≤x) 0≤three

      mono : ∀ {p p′ q q′} → 0# ≤ p′ → 0# ≤ q → p ≤ p′ → q ≤ q′ → (p * q) ≤ (p′ * q′)
      mono {p} {p′} {q} {q′} 0≤p′ 0≤q p≤ q≤ = ≤-trans (*-mono-≤-nonneg 0≤q p≤)
        (≤-respˡ-≈ (*-comm q p′) (≤-respʳ-≈ (*-comm q′ p′) (*-mono-≤-nonneg 0≤p′ q≤)))

    abstract
      0≤e : 0# ≤ e
      0≤e = <⇒≤ (exp-pos _)

      0≤c : 0# ≤ c
      0≤c = <⇒≤ (exp-pos _)

      0≤κ : 0# ≤ κ
      0≤κ = ≤-respˡ-≈ (zeroˡ (exp three)) (*-mono-≤-nonneg (<⇒≤ (exp-pos three)) 0≤e)

      e≤1 : e ≤ 1#
      e≤1 = ≤-respʳ-≈ exp-0 (exp-mono-≤ (≤-respʳ-≈ -0≈0
        (-‿anti-≤ (0≤+ 0≤w (0≤+ (0≤+ (0≤+ 0≤three 0≤three) 0≤three) 0≤one)))))

      0<low : 0# < low
      0<low = *-pos (exp-pos _) (*-pos (exp-pos _) (exp-pos _))

      0≤low : 0# ≤ low
      0≤low = <⇒≤ 0<low

      0≤sixteen : 0# ≤ sixteen
      0≤sixteen = ≤-respˡ-≈ (zeroˡ four) (*-mono-≤-nonneg 0≤four 0≤four)

      loss-small : (sixtyfour * κ) < (c * ((1# * 1#) * 1#))
      loss-small = <-respʳ-≈ (sym (trans (*-cong refl (trans (*-cong (*-identityˡ 1#) refl) (*-identityˡ 1#)))
                               (*-identityʳ c)))
        (≤-<-trans bound strict)
        where
        four≤ : four ≤ exp two
        four≤ = ≤-respˡ-≈ (solve 0 ((con (+ 1) :+ con (+ 1)) :* (con (+ 1) :+ con (+ 1))
                           := (con (+ 1) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1))) refl)
          (≤-respʳ-≈ (sym (exp-+ 1# 1#)) (mono (<⇒≤ (exp-pos one)) 0≤two (1+≤exp 1#) (1+≤exp 1#)))

        sixty≤ : sixtyfour ≤ exp six
        sixty≤ = ≤-respʳ-≈ (trans (*-cong refl (sym (exp-+ two two)))
                    (trans (sym (exp-+ two (two + two))) (exp-cong
                      (solve 0 ((con (+ 1) :+ con (+ 1)) :+ ((con (+ 1) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1)))
                                := (con (+ 1) :+ (con (+ 1) :+ con (+ 1))) :+ (con (+ 1) :+ (con (+ 1) :+ con (+ 1))))
                         refl))))
          (mono (<⇒≤ (exp-pos two)) 0≤sixteen four≤
            (mono (<⇒≤ (exp-pos two)) 0≤four four≤ four≤))

        bound : (sixtyfour * κ) ≤ (exp six * κ)
        bound = *-mono-≤-nonneg 0≤κ sixty≤

        -- e⁶ · e^{−(w+10)} · e³ = e^{−w−1} < e^{−w}
        value : (exp six * κ) ≈ exp ((- w) + (- one))
        value = trans (*-cong refl (*-comm e (exp three)))
          (trans (sym (*-assoc (exp six) (exp three) e))
            (trans (*-cong (sym (exp-+ six three)) refl)
              (trans (sym (exp-+ nine (- (w + (nine + one))))) (exp-cong
                (solve 3 (λ n v o → n :+ :- (v :+ (n :+ o)) := :- v :+ :- o) refl nine w one)))))

        strict : (exp six * κ) < c
        strict = <-respˡ-≈ (sym value) (exp-mono-< (<-respˡ-≈ (+-comm (- one) (- w))
          (<-respʳ-≈ (+-identityˡ (- w)) (+-mono-< (- w) (0<⇒-<0 0<1)))))

    -- the two log-ratios of θ = false and θ = true on the box
    abstract
      ratio-upper : ∀ r → r ≤ 1# → (r + (- x)) ≤ (1# + x)
      ratio-upper r r≤ = +-mono-≤-≤ r≤ (≤-trans (≤-respʳ-≈ -0≈0 (-‿anti-≤ 0≤x)) 0≤x)

      ratio-lower : ∀ r → 0# ≤ r → (- (r + (- x))) ≤ (1# + x)
      ratio-lower r 0≤r = ≤-respˡ-≈ (sym (solve 2 (λ r x → :- (r :+ :- x) := :- r :+ x) refl r x))
        (+-mono-≤ x (≤-trans (≤-respʳ-≈ -0≈0 (-‿anti-≤ 0≤r)) 0≤one))

      0≤bound : 0# ≤ (1# + x)
      0≤bound = 0≤+ 0≤one 0≤x


    -- the posterior with the log-weights 0 and (p − a) + (q − a)
    module Bounds (p q u : A) (p0 : 0# ≤ p) (p1 : p ≤ 1#) (q0 : 0# ≤ q) (q1 : q ≤ 1#) where

      aT aF : A
      aT = 0#
      aF = (p + (- x)) + (q + (- x))

      private
        below : ∀ {r} → r ≤ 1# → (r + (- x)) ≤ 1#
        below r≤ = ≤-respʳ-≈ (trans (+-cong refl -0≈0) (+-identityʳ 1#)) (+-mono-≤-≤ r≤ (-‿anti-≤ 0≤x))

        aF≤ : aF ≤ two
        aF≤ = +-mono-≤-≤ (below p1) (below q1)

        ≤aF : (- (x + x)) ≤ aF
        ≤aF = ≤-respˡ-≈ (solve 1 (λ y → (con (+ 0) :+ :- y) :+ (con (+ 0) :+ :- y) := :- (y :+ y)) refl x)
          (+-mono-≤-≤ (+-mono-≤ (- x) p0) (+-mono-≤ (- x) q0))

        sum≤′ : (exp aT + exp aF) ≤ exp three
        sum≤′ = ≤-trans (+-mono-≤-≤ (≤-respˡ-≈ (sym exp-0) (≤-respˡ-≈ exp-0 (exp-mono-≤ 0≤two))) (exp-mono-≤ aF≤))
          (≤-respˡ-≈ (solve 1 (λ y → (con (+ 1) :+ con (+ 1)) :* y := y :+ y) refl (exp two))
            (≤-respʳ-≈ (sym (exp-+ one two)) (*-mono-≤-nonneg (<⇒≤ (exp-pos two)) (1+≤exp one))))

      abstract
        sum≤ : (exp aT + exp aF) ≤ exp three
        sum≤ = sum≤′

        1≤sum : 1# ≤ (exp aT + exp aF)
        1≤sum = ≤-respˡ-≈ (+-identityʳ 1#) (+-mono-≤-≤ (≤-respʳ-≈ (sym exp-0) ≤-refl) (<⇒≤ (exp-pos aF)))

        module _ (is : (exp aT + exp aF) ≈ exp u) where

          private
            u≤ : u ≤ three
            u≤ = exp-reflects-≤ (≤-respˡ-≈ is sum≤′)

            lower : ∀ r → (- (x + x)) ≤ r → c ≤ exp (r + (- u))
            lower r r≥ = c-below (exp-mono-≤ (≤-respˡ-≈ (solve 2 (λ y t → :- y :+ :- t := :- (y :+ t)) refl (x + x) three)
              (+-mono-≤-≤ r≥ (-‿anti-≤ u≤))))

          mass-true : c ≤ exp (aT + (- u))
          mass-true = lower aT (≤-respʳ-≈ -0≈0 (-‿anti-≤ (0≤+ 0≤x 0≤x)))

          mass-false : c ≤ exp (aF + (- u))
          mass-false = lower aF ≤aF

    -- at one pair of data: av the true log-weights, bw the head's
    module Pair (expsq : ExpSquare) (p q : A) (p0 : 0# ≤ p) (p1 : p ≤ 1#) (q0 : 0# ≤ q) (q1 : q ≤ 1#)
                (av bw δ : Fin 2 → A)
                (av₀ : av zero ≈ 0#) (av₁ : av (suc zero) ≈ ((p + (- x)) + (q + (- x))))
                (bw≈ : ∀ i → bw i ≈ (av i + δ i)) (δ₀ : δ zero ≈ e) (δ₁ : δ (suc zero) ≈ 0#)
                (u v : A) (nu : Normalises av u) (nv : Normalises bw v) where

      private
        m l : Fin 2 → A
        m = posterior av u
        l = logodds av u bw v

        g : A
        g = v + (- u)

        l≈ : ∀ i → l i ≈ (g - δ i)
        l≈ i = trans (+-cong refl (-‿cong (+-cong (bw≈ i) refl)))
          (solve 4 (λ t u v d → (t :+ :- u) :+ :- ((t :+ d) :+ :- v) := (v :+ :- u) :+ :- d) refl (av i) u v (δ i))

        tilted = posteriors av bw u v nu nv

        δ≥0 : ∀ i → 0# ≤ δ i
        δ≥0 zero       = ≤-respʳ-≈ (sym δ₀) 0≤e
        δ≥0 (suc zero) = ≤-respʳ-≈ (sym δ₁) ≤-refl

        δ≤e : ∀ i → δ i ≤ e
        δ≤e zero       = ≤-respˡ-≈ (sym δ₀) ≤-refl
        δ≤e (suc zero) = ≤-respˡ-≈ (sym δ₁) 0≤e

        bounded : (∀ i → ∣ g - δ i ∣ ≤ e) × (mean m (λ i → g - δ i) ≤ e)
        bounded = shifted m δ g e
          (proj₁ tilted , proj₁ (proj₂ tilted) ,
           trans (sum-cong {f = λ i → m i * exp (- (g - δ i))} {g = λ i → m i * exp (- l i)}
                    (λ i → *-cong refl (exp-cong (-‿cong (sym (l≈ i)))))) (proj₂ (proj₂ tilted)))
          δ≥0 δ≤e

        l≤e : ∀ i → l i ≤ e
        l≤e i = ≤-respˡ-≈ (sym (l≈ i)) (≤-trans (x≤∣x∣ (g - δ i)) (proj₁ bounded i))

        module B = Bounds p q u p0 p1 q0 q1

        sum≈ : (exp B.aT + exp B.aF) ≈ exp u
        sum≈ = trans (+-cong (exp-cong (sym av₀)) (trans (exp-cong (sym av₁)) (sym (+-identityʳ _))))
          (normalises-exp av u nu)

      abstract
        mass : ∀ i → c ≤ posterior av u i
        mass zero       = ≤-respʳ-≈ (exp-cong (+-cong (sym av₀) refl)) (B.mass-true sum≈)
        mass (suc zero) = ≤-respʳ-≈ (exp-cong (+-cong (sym av₁) refl)) (B.mass-false sum≈)

        odds : ∀ i → logodds av u bw v i ≤ 1#
        odds i = ≤-trans (l≤e i) e≤1

        divergence≤ : mean (posterior av u) (logodds av u bw v) ≤ e
        divergence≤ = ≤-respˡ-≈ (sum-cong {f = λ i → m i * (g - δ i)} {g = λ i → m i * l i}
                                  (λ i → *-cong refl (sym (l≈ i)))) (proj₂ bounded)

        positive : low ≤ (sixteen * mean (posterior av u) (logodds av u bw v))
        positive = ≤-respˡ-≈ (*-cong refl square)
          (ratio-square expsq m l tilted odds c 0≤c mass zero (suc zero))
          where
          diff : (l zero - l (suc zero)) ≈ (- e)
          diff = trans (+-cong (l≈ zero) (-‿cong (l≈ (suc zero))))
            (trans (solve 3 (λ g d d′ → (g :+ :- d) :+ :- (g :+ :- d′) := d′ :+ :- d) refl g (δ zero) (δ (suc zero)))
              (trans (+-cong δ₁ (-‿cong δ₀)) (+-identityˡ (- e))))

          square : ((l zero - l (suc zero)) * (l zero - l (suc zero))) ≈ (e * e)
          square = trans (*-cong diff diff) (solve 1 (λ y → (:- y) :* (:- y) := y :* y) refl e)

        top : exp u ≤ exp three
        top = ≤-respˡ-≈ sum≈ B.sum≤

        bottom : 1# ≤ exp u
        bottom = ≤-respʳ-≈ sum≈ B.1≤sum
