{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The algebra of Stats.Pairs.ConverseStatements.  The marginal likelihood at
-- θ and the sum S of the data is
--
--   G φ c c′ S = e^{φ S + c} + e^{2φ S + c′}
--
-- with φ = 2θ and constants c, c′ that depend on θ and the size.
--
--   doubled    if 0 < x₀ and 2 x₀ ≤ x₁, the same holds of 2x₀ and 2x₁
--   ι-G, ι-scaled   a finite cut that is a sum of two exponential weights,
--              or a multiple of one, as a signed value
--   same-sum   if 0 < φ₀ and 2 φ₀ ≤ φ₁, the ratio G φ₁ … S / G φ₀ … S
--              determines S
--   no-fit     a Xⁿ + b X²ⁿ = qⁿ (c Yⁿ + d Y²ⁿ) for n = 0, 1, 2, 3 is
--              impossible if c, d, q > 0 and 1 < Y < X
--   exponent₁, exponent₂, split-data   ring identities for the exponents
--   quotient   the ratio of two values with a common factor
--   no-ratio   so that ratio is not of the form e^{w + w′ + K} for data
--              with the values 0, u, 2u, where w, w′ are numbers given by
--              the two data and K is a constant
--
-- Route: same-sum: for S < S′, cross-multiply and compare the four products
-- in pairs.  no-fit: apply (E − X)(E − X²), E the shift of n, at n = 0, 1;
-- what is left forces qY = X and qY² = X².  All over an abstract ordered
-- field with an abstract exponential, then at qbs's signed values.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.ConverseAlg (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Core using (Op₁; Op₂)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

private
  module Algebra′
    {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
    {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
    (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_) where

    open IsOrderedHeytingField F
    open import Data.Real.Abstract.Field.Properties F

    private
      CR : CommutativeRing a ℓ
      CR = record { isCommutativeRing = isCommutativeRing }

    open import Data.Real.Abstract.Solver.Ring CR
    open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid CR)

    ----------------------------------------------------------------------
    -- order

    private
      above : ∀ x {d} → 0# < d → x < (x + d)
      above x h = <-respˡ-≈ (+-identityˡ x) (<-respʳ-≈ (+-comm _ x) (+-mono-< x h))

      above≤ : ∀ x {d} → 0# ≤ d → x ≤ (x + d)
      above≤ x h = ≤-respˡ-≈ (+-identityˡ x) (≤-respʳ-≈ (+-comm _ x) (+-mono-≤ x h))

      gap≥ : ∀ {x y} → x ≤ y → 0# ≤ (y + (- x))
      gap≥ {x} h = ≤-respˡ-≈ (-‿inverseʳ x) (+-mono-≤ (- x) h)

      gap> : ∀ {x y} → x < y → 0# < (y + (- x))
      gap> h = Equivalence.to x<y⇔0<y-x h

      #-of< : ∀ {x y} → x < y → x # y
      #-of< h = Equivalence.from #⇔<⊎> (inj₁ h)

      positive-#0 : ∀ {x} → 0# < x → x # 0#
      positive-#0 h = 0<⇒#0 h

      cancel : ∀ {x y} → x # 0# → (x * y) ≈ 0# → y ≈ 0#
      cancel {x} {y} x#0 h = begin
        y                  ≈⟨ *-identityˡ y ⟨
        1# * y             ≈⟨ *-cong (⁻¹-inverseˡ x#0) refl ⟨
        (ix * x) * y       ≈⟨ *-assoc ix x y ⟩
        ix * (x * y)       ≈⟨ *-cong refl h ⟩
        ix * 0#            ≈⟨ zeroʳ ix ⟩
        0#                 ∎
        where ix = x ⁻¹[ x#0 ]

      cancelˡ : ∀ {x y z} → 0# < x → (x * y) ≈ (x * z) → y ≈ z
      cancelˡ {x} {y} {z} 0<x h = begin
        y                  ≈⟨ solve 2 (λ y z → y := (y :+ (:- z)) :+ z) refl y z ⟩
        (y + (- z)) + z    ≈⟨ +-cong (cancel (positive-#0 0<x) zero′) refl ⟩
        0# + z             ≈⟨ +-identityˡ z ⟩
        z                  ∎
        where
        zero′ : (x * (y + (- z))) ≈ 0#
        zero′ = begin
          x * (y + (- z))            ≈⟨ solve 3 (λ x y z → x :* (y :+ (:- z)) := x :* y :+ (:- (x :* z))) refl x y z ⟩
          (x * y) + (- (x * z))      ≈⟨ +-cong h refl ⟩
          (x * z) + (- (x * z))      ≈⟨ -‿inverseʳ (x * z) ⟩
          0#                         ∎

    doubled : ∀ x₀ x₁ → 0# < x₀ → (x₀ + x₀) ≤ x₁ →
      (0# < (x₀ + x₀)) × (((x₀ + x₀) + (x₀ + x₀)) ≤ (x₁ + x₁))
    doubled x₀ x₁ h k = 0<+0< h h , +-mono-≤-≤ k k

    ----------------------------------------------------------------------
    -- exponents

    -- of the likelihood, at ψ = 1 and ψ = 2
    exponent₁ : ∀ S x n t e z → t ≈ 1# → e ≈ ((x * t) + (x * t)) → z ≈ ((x * t) * (x * t)) →
      (((S * e) + 0#) + (- (n * z))) ≈ (((x + x) * S) + (- (n * (x * x))))
    exponent₁ S x n t e z h k l = trans
      (+-cong (+-cong (*-cong refl (trans k (+-cong (*-cong refl h) (*-cong refl h)))) refl)
        (-‿cong (*-cong refl (trans l (*-cong (*-cong refl h) (*-cong refl h))))))
      (solve 3 (λ s x n → ((s :* (x :* con (+ 1) :+ x :* con (+ 1))) :+ con (+ 0))
                           :+ (:- (n :* ((x :* con (+ 1)) :* (x :* con (+ 1)))))
                         := (x :+ x) :* s :+ (:- (n :* (x :* x)))) refl S x n)

    exponent₂ : ∀ S x n t e z → t ≈ (1# + 1#) → e ≈ ((x * t) + (x * t)) → z ≈ ((x * t) * (x * t)) →
      (((S * e) + 0#) + (- (n * z))) ≈ ((((x + x) + (x + x)) * S) + (- (n * ((x + x) * (x + x)))))
    exponent₂ S x n t e z h k l = trans
      (+-cong (+-cong (*-cong refl (trans k (+-cong (*-cong refl h) (*-cong refl h)))) refl)
        (-‿cong (*-cong refl (trans l (*-cong (*-cong refl h) (*-cong refl h))))))
      (solve 3 (λ s x n → ((s :* (x :* (con (+ 1) :+ con (+ 1)) :+ x :* (con (+ 1) :+ con (+ 1)))) :+ con (+ 0))
                           :+ (:- (n :* ((x :* (con (+ 1) :+ con (+ 1))) :* (x :* (con (+ 1) :+ con (+ 1))))))
                         := ((x :+ x) :+ (x :+ x)) :* s :+ (:- (n :* ((x :+ x) :* (x :+ x))))) refl S x n)

    -- the exponents of a family at θ₁ and θ₀, for the data (x , y , rest)
    split-data : ∀ x₁ y₁ r₁ a₁ x₀ y₀ r₀ a₀ →
      (((x₁ + (y₁ + r₁)) + (- a₁)) + (- ((x₀ + (y₀ + r₀)) + (- a₀)))) ≈
      (((x₁ + (- x₀)) + (y₁ + (- y₀))) + ((r₁ + (- r₀)) + (a₀ + (- a₁))))
    split-data = solve 8 (λ x₁ y₁ r₁ a₁ x₀ y₀ r₀ a₀ →
      ((x₁ :+ (y₁ :+ r₁)) :+ (:- a₁)) :+ (:- ((x₀ :+ (y₀ :+ r₀)) :+ (:- a₀)))
      := ((x₁ :+ (:- x₀)) :+ (y₁ :+ (:- y₀))) :+ ((r₁ :+ (:- r₀)) :+ (a₀ :+ (:- a₁)))) refl

    ----------------------------------------------------------------------
    -- the fit

    no-fit : ∀ a b c d q X Y → 0# < c → 0# < d → 0# < q → 1# < Y → Y < X →
      (a + b) ≈ (c + d) →
      ((a * X) + (b * (X * X))) ≈ ((c * (q * Y)) + (d * (q * (Y * Y)))) →
      ((a * (X * X)) + (b * ((X * X) * (X * X)))) ≈
        ((c * ((q * Y) * (q * Y))) + (d * ((q * (Y * Y)) * (q * (Y * Y))))) →
      ((a * ((X * X) * X)) + (b * (((X * X) * (X * X)) * (X * X)))) ≈
        ((c * (((q * Y) * (q * Y)) * (q * Y))) + (d * (((q * (Y * Y)) * (q * (Y * Y))) * (q * (Y * Y))))) →
      ⊥
    no-fit a b c d q X Y 0<c 0<d 0<q 1<Y Y<X e₀ e₁ e₂ e₃ =
      irrefl (sym X≈Y) Y<X
      where
      P Q Z u v : A
      P = q * Y
      Q = q * (Y * Y)
      Z = X * X
      u = c * ((P + (- X)) * (P + (- Z)))
      v = d * ((Q + (- X)) * (Q + (- Z)))

      -- (E − X)(E − Z), applied to the two sides
      apart : ∀ m₀ m₁ m₂ n₀ n₁ n₂ → m₀ ≈ n₀ → m₁ ≈ n₁ → m₂ ≈ n₂ →
        ((m₂ + (- ((X + Z) * m₁))) + ((X * Z) * m₀)) ≈ ((n₂ + (- ((X + Z) * n₁))) + ((X * Z) * n₀))
      apart _ _ _ _ _ _ p r s = +-cong (+-cong s (-‿cong (*-cong refl r))) (*-cong refl p)

      u+v : (u + v) ≈ 0#
      u+v = begin
        u + v
          ≈⟨ solve 5 (λ c d p r x →
               c :* ((p :+ (:- x)) :* (p :+ (:- (x :* x)))) :+ d :* ((r :+ (:- x)) :* (r :+ (:- (x :* x))))
               := ((c :* (p :* p) :+ d :* (r :* r)) :+ (:- ((x :+ x :* x) :* (c :* p :+ d :* r))))
                  :+ (x :* (x :* x)) :* (c :+ d)) refl c d P Q X ⟩
        (((c * (P * P)) + (d * (Q * Q))) + (- ((X + Z) * ((c * P) + (d * Q))))) + ((X * Z) * (c + d))
          ≈⟨ apart _ _ _ _ _ _ e₀ e₁ e₂ ⟨
        (((a * Z) + (b * (Z * Z))) + (- ((X + Z) * ((a * X) + (b * Z))))) + ((X * Z) * (a + b))
          ≈⟨ solve 3 (λ a b x →
               (((a :* (x :* x)) :+ (b :* ((x :* x) :* (x :* x)))) :+ (:- ((x :+ x :* x) :* (a :* x :+ b :* (x :* x)))))
               :+ (x :* (x :* x)) :* (a :+ b) := con (+ 0)) refl a b X ⟩
        0# ∎

      Pu+Qv : ((P * u) + (Q * v)) ≈ 0#
      Pu+Qv = begin
        (P * u) + (Q * v)
          ≈⟨ solve 5 (λ c d p r x →
               p :* (c :* ((p :+ (:- x)) :* (p :+ (:- (x :* x)))))
               :+ r :* (d :* ((r :+ (:- x)) :* (r :+ (:- (x :* x)))))
               := ((c :* ((p :* p) :* p) :+ d :* ((r :* r) :* r))
                   :+ (:- ((x :+ x :* x) :* (c :* (p :* p) :+ d :* (r :* r)))))
                  :+ (x :* (x :* x)) :* (c :* p :+ d :* r)) refl c d P Q X ⟩
        (((c * ((P * P) * P)) + (d * ((Q * Q) * Q))) + (- ((X + Z) * ((c * (P * P)) + (d * (Q * Q))))))
          + ((X * Z) * ((c * P) + (d * Q)))
          ≈⟨ apart _ _ _ _ _ _ e₁ e₂ e₃ ⟨
        (((a * (Z * X)) + (b * ((Z * Z) * Z))) + (- ((X + Z) * ((a * Z) + (b * (Z * Z))))))
          + ((X * Z) * ((a * X) + (b * Z)))
          ≈⟨ solve 3 (λ a b x →
               (((a :* ((x :* x) :* x)) :+ (b :* (((x :* x) :* (x :* x)) :* (x :* x))))
                 :+ (:- ((x :+ x :* x) :* (a :* (x :* x) :+ b :* ((x :* x) :* (x :* x))))))
               :+ (x :* (x :* x)) :* (a :* x :+ b :* (x :* x)) := con (+ 0)) refl a b X ⟩
        0# ∎

      0<Y : 0# < Y
      0<Y = <-trans 0<1 1<Y

      0<P : 0# < P
      0<P = *-pos 0<q 0<Y

      P<Q : P < Q
      P<Q = <-respˡ-≈ (*-identityˡ P) (<-respʳ-≈
        (solve 2 (λ q y → y :* (q :* y) := q :* (y :* y)) refl q Y) (*-mono-<-pos 0<P 1<Y))

      u≈0 : u ≈ 0#
      u≈0 = cancel (#-of< (<-respʳ-≈ (-‿inverseʳ Q) (+-mono-< (- Q) P<Q))) (begin
        (P + (- Q)) * u
          ≈⟨ solve 4 (λ p r u v → (p :+ (:- r)) :* u := (p :* u :+ r :* v) :+ (:- (r :* (u :+ v)))) refl P Q u v ⟩
        ((P * u) + (Q * v)) + (- (Q * (u + v)))   ≈⟨ +-cong Pu+Qv (-‿cong (*-cong refl u+v)) ⟩
        0# + (- (Q * 0#))
          ≈⟨ solve 1 (λ r → con (+ 0) :+ (:- (r :* con (+ 0))) := con (+ 0)) refl Q ⟩
        0# ∎)

      v≈0 : v ≈ 0#
      v≈0 = begin
        v             ≈⟨ +-identityˡ v ⟨
        0# + v        ≈⟨ +-cong u≈0 refl ⟨
        u + v         ≈⟨ u+v ⟩
        0#            ∎

      rootsP : ((P + (- X)) * (P + (- Z))) ≈ 0#
      rootsP = cancel (positive-#0 0<c) u≈0

      rootsQ : ((Q + (- X)) * (Q + (- Z))) ≈ 0#
      rootsQ = cancel (positive-#0 0<d) v≈0

      1<X : 1# < X
      1<X = <-trans 1<Y Y<X

      0<X : 0# < X
      0<X = <-trans 0<1 1<X

      X<Z : X < Z
      X<Z = <-respˡ-≈ (*-identityˡ X) (*-mono-<-pos 0<X 1<X)

      -- P is X: if not, it is Z, and then Q is above both roots
      P#X⇒⊥ : P # X → ⊥
      P#X⇒⊥ P#X = irrefl (sym rootsQ) (*-pos (gap> (<-trans X<Z Z<Q)) (gap> Z<Q))
        where
        P≈Z : P ≈ Z
        P≈Z = begin
          P                  ≈⟨ solve 2 (λ p z → p := (p :+ (:- z)) :+ z) refl P Z ⟩
          (P + (- Z)) + Z    ≈⟨ +-cong (cancel (Equivalence.to #⇔-#0 P#X) rootsP) refl ⟩
          0# + Z             ≈⟨ +-identityˡ Z ⟩
          Z                  ∎
        Z<Q : Z < Q
        Z<Q = <-respˡ-≈ P≈Z P<Q

      P≈X : P ≈ X
      P≈X = ≤-antisym (λ h → P#X⇒⊥ (Equivalence.from #⇔<⊎> (inj₂ h))) (λ h → P#X⇒⊥ (#-of< h))

      Q≈Z : Q ≈ Z
      Q≈Z = begin
        Q                  ≈⟨ solve 2 (λ p z → p := (p :+ (:- z)) :+ z) refl Q Z ⟩
        (Q + (- Z)) + Z    ≈⟨ +-cong (cancel (positive-#0 (gap> (<-respˡ-≈ P≈X P<Q))) rootsQ) refl ⟩
        0# + Z             ≈⟨ +-identityˡ Z ⟩
        Z                  ∎

      X≈Y : X ≈ Y
      X≈Y = cancelˡ 0<X (begin
        X * X                ≈⟨ Q≈Z ⟨
        q * (Y * Y)          ≈⟨ solve 2 (λ q y → q :* (y :* y) := (q :* y) :* y) refl q Y ⟩
        P * Y                ≈⟨ *-cong P≈X refl ⟩
        X * Y                ∎)

    ----------------------------------------------------------------------
    -- with an exponential

    module Exp (E : A → A) (E-cong : ∀ {x y} → x ≈ y → E x ≈ E y) (E-+ : ∀ x y → E (x + y) ≈ (E x * E y))
      (E-0 : E 0# ≈ 1#) (E-pos : ∀ x → 0# < E x) (E-strict : ∀ {x y} → x < y → E x < E y)
      (E-mono : ∀ {x y} → x ≤ y → E x ≤ E y) where

      G : A → A → A → A → A
      G φ c c′ S = E ((φ * S) + c) + E (((φ + φ) * S) + c′)

      G-cong : ∀ φ c c′ {S S′} → S ≈ S′ → G φ c c′ S ≈ G φ c c′ S′
      G-cong φ c c′ h = +-cong (E-cong (+-cong (*-cong refl h) refl)) (E-cong (+-cong (*-cong refl h) refl))

      G-pos : ∀ φ c c′ S → 0# < G φ c c′ S
      G-pos φ c c′ S = 0<+0< (E-pos _) (E-pos _)

      private
        -- e^{aS + c} e^{bS′ + c′} against the same with S and S′ exchanged
        module Term (a b c c′ S S′ : A) where
          s t s′ t′ d : A
          s = (a * S) + c
          t = (b * S′) + c′
          s′ = (a * S′) + c
          t′ = (b * S) + c′
          d = (a + (- b)) * (S′ + (- S))

          split : (s′ + t′) ≈ ((s + t) + d)
          split = solve 6 (λ a b c c′ s r →
            (a :* r :+ c) :+ (b :* s :+ c′)
            := ((a :* s :+ c) :+ (b :* r :+ c′)) :+ (a :+ (:- b)) :* (r :+ (:- s))) refl a b c c′ S S′

          private
            lift : E ((s + t) + d) ≈ (E s′ * E t′)
            lift = trans (E-cong (sym split)) (E-+ s′ t′)

          weak : b ≤ a → S ≤ S′ → (E s * E t) ≤ (E s′ * E t′)
          weak h k = ≤-respˡ-≈ (E-+ s t) (≤-respʳ-≈ lift (E-mono (above≤ (s + t)
            (≤-respˡ-≈ (zeroˡ _) (*-mono-≤-nonneg (gap≥ k) (gap≥ h))))))

          strict : b < a → S < S′ → (E s * E t) < (E s′ * E t′)
          strict h k = <-respˡ-≈ (E-+ s t) (<-respʳ-≈ lift (E-strict (above (s + t) (*-pos (gap> h) (gap> k)))))

        distrib₂ : ∀ p p′ r r′ → ((p + p′) * (r + r′)) ≈ (((p * r) + (p * r′)) + ((p′ * r) + (p′ * r′)))
        distrib₂ = solve 4 (λ p p′ r r′ → (p :+ p′) :* (r :+ r′) := (p :* r :+ p :* r′) :+ (p′ :* r :+ p′ :* r′)) refl

      cross< : ∀ φ₀ φ₁ → 0# < φ₀ → (φ₀ + φ₀) ≤ φ₁ → ∀ c₀ c₀′ c₁ c₁′ S S′ → S < S′ →
        (G φ₁ c₁ c₁′ S * G φ₀ c₀ c₀′ S′) < (G φ₁ c₁ c₁′ S′ * G φ₀ c₀ c₀′ S)
      cross< φ₀ φ₁ 0<φ₀ h c₀ c₀′ c₁ c₁′ S S′ S<S′ =
        <-respˡ-≈ (sym (distrib₂ _ _ _ _)) (<-respʳ-≈ (sym (distrib₂ _ _ _ _))
          (+-mono-≤-<
            (+-mono-≤-≤ (Term.weak φ₁ φ₀ c₁ c₀ S S′ φ₀≤φ₁ S≤S′)
                        (Term.weak φ₁ (φ₀ + φ₀) c₁ c₀′ S S′ h S≤S′))
            (+-mono-<-≤ (Term.strict (φ₁ + φ₁) φ₀ c₁′ c₀ S S′ φ₀<2φ₁ S<S′)
                        (Term.weak (φ₁ + φ₁) (φ₀ + φ₀) c₁′ c₀′ S S′ (<⇒≤ 2φ₀<2φ₁) S≤S′))))
        where
        S≤S′ = <⇒≤ S<S′

        φ₀<2φ₀ : φ₀ < (φ₀ + φ₀)
        φ₀<2φ₀ = above φ₀ 0<φ₀

        φ₀≤φ₁ : φ₀ ≤ φ₁
        φ₀≤φ₁ = ≤-trans (<⇒≤ φ₀<2φ₀) h

        0<φ₁ : 0# < φ₁
        0<φ₁ = <-≤-trans (0<+0< 0<φ₀ 0<φ₀) h

        φ₀<2φ₁ : φ₀ < (φ₁ + φ₁)
        φ₀<2φ₁ = <-≤-trans φ₀<2φ₀ (≤-trans h (<⇒≤ (above φ₁ 0<φ₁)))

        2φ₀<2φ₁ : (φ₀ + φ₀) < (φ₁ + φ₁)
        2φ₀<2φ₁ = ≤-<-trans h (above φ₁ 0<φ₁)

      same-sum : ∀ φ₀ φ₁ → 0# < φ₀ → (φ₀ + φ₀) ≤ φ₁ → ∀ c₀ c₀′ c₁ c₁′ S S′ →
        (G φ₀ c₀ c₀′ S * G φ₁ c₁ c₁′ S′) ≈ (G φ₁ c₁ c₁′ S * G φ₀ c₀ c₀′ S′) → S ≈ S′
      same-sum φ₀ φ₁ 0<φ₀ h c₀ c₀′ c₁ c₁′ S S′ eq = ≤-antisym
        (λ S′<S → irrefl (trans (*-comm _ _) eq) (cross< φ₀ φ₁ 0<φ₀ h c₀ c₀′ c₁ c₁′ S′ S S′<S))
        (λ S<S′ → irrefl (sym (trans (*-comm _ _) eq)) (cross< φ₀ φ₁ 0<φ₀ h c₀ c₀′ c₁ c₁′ S S′ S<S′))

      private
        -- G at S, with φ S = p
        G-at : ∀ φ c c′ {S p} → (φ * S) ≈ p → G φ c c′ S ≈ ((E c * E p) + (E c′ * (E p * E p)))
        G-at φ c c′ {S} {p} h = +-cong
          (trans (E-cong (trans (+-cong h refl) (+-comm p c))) (E-+ c p))
          (trans (E-cong (trans (+-cong (trans (distribʳ S φ φ) (+-cong h h)) refl) (+-comm _ c′)))
            (trans (E-+ c′ (p + p)) (*-cong refl (E-+ p p))))

      -- two values with a common factor
      quotient : ∀ g₀ g₁ H p q r → g₀ ≈ (H * E p) → g₁ ≈ (H * E q) → (q + (- p)) ≈ r → g₁ ≈ (g₀ * E r)
      quotient g₀ g₁ H p q r h₀ h₁ k = begin
        g₁                        ≈⟨ h₁ ⟩
        H * E q                   ≈⟨ *-cong refl (E-cong (solve 2 (λ p q → q := p :+ (q :+ (:- p))) refl p q)) ⟩
        H * E (p + (q + (- p)))   ≈⟨ *-cong refl (E-+ _ _) ⟩
        H * (E p * E (q + (- p))) ≈⟨ *-assoc H (E p) _ ⟨
        (H * E p) * E (q + (- p)) ≈⟨ *-cong h₀ refl ⟨
        g₀ * E (q + (- p))        ≈⟨ *-cong refl (E-cong k) ⟩
        g₀ * E r                  ∎

      -- the ratio G φ₁ / G φ₀ at S is e^r
      Ratio : (φ₀ φ₁ c₀ c₀′ c₁ c₁′ S r : A) → Set ℓ
      Ratio φ₀ φ₁ c₀ c₀′ c₁ c₁′ S r = G φ₁ c₁ c₁′ S ≈ (G φ₀ c₀ c₀′ S * E r)

      no-ratio : ∀ φ₀ φ₁ → 0# < φ₀ → (φ₀ + φ₀) ≤ φ₁ → ∀ c₀ c₀′ c₁ c₁′ u → 0# < u → ∀ w₀ w₁ w₂ K →
        let R = Ratio φ₀ φ₁ c₀ c₀′ c₁ c₁′ in
        R 0# ((w₀ + w₀) + K) → R u ((w₁ + w₀) + K) → R (u + u) ((w₁ + w₁) + K) →
        R (u + u) ((w₂ + w₀) + K) → R ((u + u) + u) ((w₂ + w₁) + K) → ⊥
      no-ratio φ₀ φ₁ 0<φ₀ h c₀ c₀′ c₁ c₁′ u 0<u w₀ w₁ w₂ K h₀ h₁ h₂ h₂′ h₃ =
        no-fit (E c₁) (E c₁′) (r₀ * E c₀) (r₀ * E c₀′) q X Y
          (*-pos (E-pos _) (E-pos _)) (*-pos (E-pos _) (E-pos _)) (E-pos _) 1<Y Y<X eq₀ eq₁ eq₂ eq₃
        where
        r₀ q X Y : A
        r₀ = E ((w₀ + w₀) + K)
        q = E (w₁ + (- w₀))
        X = E (φ₁ * u)
        Y = E (φ₀ * u)

        1<Y : 1# < Y
        1<Y = <-respˡ-≈ E-0 (E-strict (*-pos 0<φ₀ 0<u))

        Y<X : Y < X
        Y<X = E-strict (*-mono-<-pos 0<u (<-≤-trans (above φ₀ 0<φ₀) h))

        -- the ratios at 0, u, 2u, 3u
        r₁ : E ((w₁ + w₀) + K) ≈ (r₀ * q)
        r₁ = trans (E-cong (solve 3 (λ w₀ w₁ k → (w₁ :+ w₀) :+ k := ((w₀ :+ w₀) :+ k) :+ (w₁ :+ (:- w₀))) refl w₀ w₁ K))
          (E-+ _ _)

        r₂ : E ((w₁ + w₁) + K) ≈ ((r₀ * q) * q)
        r₂ = trans (E-cong (solve 3 (λ w₀ w₁ k → (w₁ :+ w₁) :+ k := ((w₁ :+ w₀) :+ k) :+ (w₁ :+ (:- w₀))) refl w₀ w₁ K))
          (trans (E-+ _ _) (*-cong r₁ refl))

        two : E ((w₂ + w₀) + K) ≈ E ((w₁ + w₁) + K)
        two = cancelˡ (G-pos φ₀ c₀ c₀′ (u + u)) (trans (sym h₂′) h₂)

        r₃ : E ((w₂ + w₁) + K) ≈ (((r₀ * q) * q) * q)
        r₃ = cancelˡ (E-pos ((w₀ + w₀) + K)) (begin
          r₀ * E ((w₂ + w₁) + K)                  ≈⟨ E-+ _ _ ⟨
          E (((w₀ + w₀) + K) + ((w₂ + w₁) + K))
            ≈⟨ E-cong (solve 4 (λ w₀ w₁ w₂ k → ((w₀ :+ w₀) :+ k) :+ ((w₂ :+ w₁) :+ k)
                 := ((w₂ :+ w₀) :+ k) :+ ((w₁ :+ w₀) :+ k)) refl w₀ w₁ w₂ K) ⟩
          E (((w₂ + w₀) + K) + ((w₁ + w₀) + K))    ≈⟨ E-+ _ _ ⟩
          E ((w₂ + w₀) + K) * E ((w₁ + w₀) + K)    ≈⟨ *-cong (trans two r₂) r₁ ⟩
          ((r₀ * q) * q) * (r₀ * q)
            ≈⟨ solve 2 (λ r q → ((r :* q) :* q) :* (r :* q) := r :* (((r :* q) :* q) :* q)) refl r₀ q ⟩
          r₀ * (((r₀ * q) * q) * q)                ∎)

        -- the equation at S = n u, from φ S = p and e^p
        at : ∀ {S r p₀ p₁ x y s} → Ratio φ₀ φ₁ c₀ c₀′ c₁ c₁′ S r →
          (φ₀ * S) ≈ p₀ → (φ₁ * S) ≈ p₁ → E p₀ ≈ y → E p₁ ≈ x → E r ≈ s →
          ((E c₁ * x) + (E c₁′ * (x * x))) ≈ (((E c₀ * y) + (E c₀′ * (y * y))) * s)
        at eq a₀ a₁ b₀ b₁ b =
          trans (+-cong (*-cong refl (sym b₁)) (*-cong refl (*-cong (sym b₁) (sym b₁))))
            (trans (sym (G-at φ₁ c₁ c₁′ a₁)) (trans eq (*-cong
              (trans (G-at φ₀ c₀ c₀′ a₀) (+-cong (*-cong refl b₀) (*-cong refl (*-cong b₀ b₀)))) b)))

        twice : ∀ φ → (φ * (u + u)) ≈ ((φ * u) + (φ * u))
        twice φ = distribˡ φ u u

        thrice : ∀ φ → (φ * ((u + u) + u)) ≈ (((φ * u) + (φ * u)) + (φ * u))
        thrice φ = trans (distribˡ φ (u + u) u) (+-cong (twice φ) refl)

        E2 : ∀ p → E (p + p) ≈ (E p * E p)
        E2 p = E-+ p p

        E3 : ∀ p → E ((p + p) + p) ≈ ((E p * E p) * E p)
        E3 p = trans (E-+ (p + p) p) (*-cong (E2 p) refl)

        eq₀ : (E c₁ + E c₁′) ≈ ((r₀ * E c₀) + (r₀ * E c₀′))
        eq₀ = begin
          E c₁ + E c₁′
            ≈⟨ solve 2 (λ a b → a :+ b := a :* con (+ 1) :+ b :* (con (+ 1) :* con (+ 1))) refl (E c₁) (E c₁′) ⟩
          (E c₁ * 1#) + (E c₁′ * (1# * 1#))
            ≈⟨ at h₀ (zeroʳ φ₀) (zeroʳ φ₁) E-0 E-0 refl ⟩
          ((E c₀ * 1#) + (E c₀′ * (1# * 1#))) * r₀
            ≈⟨ solve 3 (λ a b r → (a :* con (+ 1) :+ b :* (con (+ 1) :* con (+ 1))) :* r := r :* a :+ r :* b)
                 refl (E c₀) (E c₀′) r₀ ⟩
          (r₀ * E c₀) + (r₀ * E c₀′) ∎

        eq₁ : ((E c₁ * X) + (E c₁′ * (X * X))) ≈ (((r₀ * E c₀) * (q * Y)) + ((r₀ * E c₀′) * (q * (Y * Y))))
        eq₁ = trans (at h₁ refl refl refl refl r₁)
          (solve 5 (λ a b r q y → (a :* y :+ b :* (y :* y)) :* (r :* q)
             := (r :* a) :* (q :* y) :+ (r :* b) :* (q :* (y :* y))) refl (E c₀) (E c₀′) r₀ q Y)

        eq₂ : ((E c₁ * (X * X)) + (E c₁′ * ((X * X) * (X * X)))) ≈
          (((r₀ * E c₀) * ((q * Y) * (q * Y))) + ((r₀ * E c₀′) * ((q * (Y * Y)) * (q * (Y * Y)))))
        eq₂ = trans (at h₂ (twice φ₀) (twice φ₁) (E2 _) (E2 _) r₂)
          (solve 5 (λ a b r q y → (a :* (y :* y) :+ b :* ((y :* y) :* (y :* y))) :* ((r :* q) :* q)
             := (r :* a) :* ((q :* y) :* (q :* y)) :+ (r :* b) :* ((q :* (y :* y)) :* (q :* (y :* y))))
             refl (E c₀) (E c₀′) r₀ q Y)

        eq₃ : ((E c₁ * ((X * X) * X)) + (E c₁′ * (((X * X) * (X * X)) * (X * X)))) ≈
          (((r₀ * E c₀) * (((q * Y) * (q * Y)) * (q * Y))) +
           ((r₀ * E c₀′) * (((q * (Y * Y)) * (q * (Y * Y))) * (q * (Y * Y)))))
        eq₃ = begin
          (E c₁ * ((X * X) * X)) + (E c₁′ * (((X * X) * (X * X)) * (X * X)))
            ≈⟨ solve 3 (λ a b x → a :* ((x :* x) :* x) :+ b :* (((x :* x) :* (x :* x)) :* (x :* x))
                 := a :* ((x :* x) :* x) :+ b :* (((x :* x) :* x) :* ((x :* x) :* x))) refl (E c₁) (E c₁′) X ⟩
          (E c₁ * ((X * X) * X)) + (E c₁′ * (((X * X) * X) * ((X * X) * X)))
            ≈⟨ at h₃ (thrice φ₀) (thrice φ₁) (E3 _) (E3 _) r₃ ⟩
          ((E c₀ * ((Y * Y) * Y)) + (E c₀′ * (((Y * Y) * Y) * ((Y * Y) * Y)))) * (((r₀ * q) * q) * q)
            ≈⟨ solve 5 (λ a b r q y →
                 (a :* ((y :* y) :* y) :+ b :* (((y :* y) :* y) :* ((y :* y) :* y))) :* (((r :* q) :* q) :* q)
                 := (r :* a) :* (((q :* y) :* (q :* y)) :* (q :* y))
                    :+ (r :* b) :* (((q :* (y :* y)) :* (q :* (y :* y))) :* (q :* (y :* y))))
                 refl (E c₀) (E c₀′) r₀ q Y ⟩
          ((r₀ * E c₀) * (((q * Y) * (q * Y)) * (q * Y))) +
            ((r₀ * E c₀′) * (((q * (Y * Y)) * (q * (Y * Y))) * (q * (Y * Y)))) ∎

------------------------------------------------------------------------
-- At the signed values

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open import Stats.Pairs.GaussWeight lem₁ using (e; e-mono; e-strict)

private
  A = Lebesgue.A (lemOf lem₁)

open OmegaSemiring A using (_≈_; _*_; _+_)
open Bounded A using (Bnd; Sg; finite; ι; ι-*; ι-+; _≃_; _+S_; _*S_; -S_; 0S; 1S; ≃-trans)
open SubSemiring finite using (Is-1; Is-+; Is-*)
open ExpWeight lem₁ using (expW; expW-cong; expW-+; expW-0; expW-pos; expW-fin)
open SignedField lem₁ using (ι-cong; ι-pos)
open SignedOrderTotal lem₁ using (_<S_; _≤S_; ≤S-stable; ≤S⇒≯S)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)

private
  module Al = Algebra′ F

  e-cong : ∀ {x y} → x ≃ y → e x ≃ e y
  e-cong {x} {y} h = ι-cong (expW-fin x) (expW-fin y) (expW-cong {x} {y} h)

  e-+ : ∀ x y → e (x +S y) ≃ (e x *S e y)
  e-+ x y = ≃-trans (ι-cong (expW-fin (x +S y)) (Is-* (expW-fin x) (expW-fin y)) (expW-+ x y))
    (ι-* (expW-fin x) (expW-fin y))

  e-0 : e 0S ≃ 1S
  e-0 = ι-cong (expW-fin 0S) Is-1 expW-0

  e-pos : ∀ x → 0S <S e x
  e-pos x = ι-pos (expW-fin x) (expW-pos x)

  module Ex = Al.Exp e e-cong e-+ e-0 e-pos (λ {x} {y} → e-strict {x} {y})
    (λ {x} {y} h → ≤S⇒≯S (e-mono {x} {y} (≤S-stable h)))

open Ex public using (G; G-cong; Ratio; quotient; same-sum; no-ratio)

exponent₁ : ∀ S x n t η z → t ≃ 1S → η ≃ ((x *S t) +S (x *S t)) → z ≃ ((x *S t) *S (x *S t)) →
  (((S *S η) +S 0S) +S (-S (n *S z))) ≃ (((x +S x) *S S) +S (-S (n *S (x *S x))))
exponent₁ = Al.exponent₁

exponent₂ : ∀ S x n t η z → t ≃ (1S +S 1S) → η ≃ ((x *S t) +S (x *S t)) → z ≃ ((x *S t) *S (x *S t)) →
  (((S *S η) +S 0S) +S (-S (n *S z))) ≃ ((((x +S x) +S (x +S x)) *S S) +S (-S (n *S ((x +S x) *S (x +S x)))))
exponent₂ = Al.exponent₂

split-data : ∀ x₁ y₁ r₁ a₁ x₀ y₀ r₀ a₀ →
  (((x₁ +S (y₁ +S r₁)) +S (-S a₁)) +S (-S ((x₀ +S (y₀ +S r₀)) +S (-S a₀)))) ≃
  (((x₁ +S (-S x₀)) +S (y₁ +S (-S y₀))) +S ((r₁ +S (-S r₀)) +S (a₀ +S (-S a₁))))
split-data = Al.split-data

-- a finite sum of two exponential weights, as G.  (Over variables: written
-- out for a model, the check unfolds the cuts.)
ι-G : ∀ m (bm : Bnd m) φ c c′ S → m ≈ expW ((φ *S S) +S c) + expW (((φ +S φ) *S S) +S c′) → ι bm ≃ G φ c c′ S
ι-G m bm φ c c′ S h = ≃-trans (ι-cong bm (Is-+ (expW-fin u) (expW-fin v)) h) (ι-+ (expW-fin u) (expW-fin v))
  where
  u v : Sg
  u = (φ *S S) +S c
  v = ((φ +S φ) *S S) +S c′

-- and a multiple of one
ι-scaled : ∀ m (bm : Bnd m) h (bh : Bnd h) s → m ≈ h * expW s → ι bm ≃ (ι bh *S e s)
ι-scaled m bm h bh s k = ≃-trans (ι-cong bm (Is-* bh (expW-fin s)) k) (ι-* bh (expW-fin s))

-- (2 φ₀ ≤ φ₁ is that of the ordered field: not φ₁ < 2 φ₀)
doubled : ∀ x₀ x₁ → 0S <S x₀ → (x₀ +S x₀) ≤S x₁ →
  (0S <S (x₀ +S x₀)) × (((x₁ +S x₁) <S ((x₀ +S x₀) +S (x₀ +S x₀))) → ⊥)
doubled x₀ x₁ h k = Al.doubled x₀ x₁ h (≤S⇒≯S k)
