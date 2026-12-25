{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Derivative.Theorems
-- (UPSTREAM.md).  Same parameters as the target module.
--
--   derivative-cong  a function with a derivative on [ l , u ] takes ≈ values
--                    at points of [ l , u ] that are ≈
--   nonzero-slope    in an Archimedean field, if f has the derivative f′ on
--                    [ l , u ] and f x # f y there, then f′ s # 0 at some
--                    s ∈ [ l , u ]
--
-- The mean-value inequality gives only that f′ is not everywhere 0.  To
-- find s, cut the segment from x to y into K + 1 equal steps of length w.
-- The increments add up to f y − f x and differ from f′ (x j) · w by at
-- most ε w; with ε ∣ y − x ∣ < ∣ f y − f x ∣ the sum of the ∣ f′ (x j) ∣ · w is
-- positive, and by cotransitivity so is one of its terms.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Derivative.Slope
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; suc) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; small-modulus)
open import Data.Real.Abstract.Continuity.Box F L using (Point)
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative; _∈[_,_])
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣-cong; ∣∣≤-resp-≈; ∣+∣≤; ∣x*y∣≈∣x∣*∣y∣; ≈0⇒∣∣≤; 0≤∣x∣; 0≤⇒∣x∣≈x; ∣∣≤-lower; ∣∣≤-upper; #0⇒0<∣x∣; 0<∣x∣⇒#0; -0≈0)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; bound-ℕ)
open import Data.Real.Abstract.Field.Properties F
  using (x#y⇔y-x#0; x≤x+y; 0≤∧#0⇒0<; 0<*⇒#0ˡ; +-reflects-<; -‿anti-≤)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-+; Σ-telescope; Σ-∣∣≤; Σ-mono<; Σ-const; 0<Σ⇒0<)
open import Upstream.Continuity.Box F L using (gridᴮ; gridᴮ-start; gridᴮ-end; gridᴮ-∈; gridᴮ-fine)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

derivative-cong : ∀ {l u f f′} → IsDerivative l u f f′ → ∀ {x y} → x ∈[ l , u ] → y ∈[ l , u ] → x ≈ y → f x ≈ f y
derivative-cong {f = f} {f′} D {x} {y} x∈ y∈ x≈y =
  sym (trans (solve 3 (λ a b c → a := (((a :- b) :- c) :+ c) :+ b) refl (f y) (f x) (f′ x * (y - x)))
      (trans (+-cong (+-cong (≤-antisym (∣∣≤-lower zero-bound)
                               (≤-respʳ-≈ (solve 1 (λ t → :- (:- t) := t) refl _) (≤-respˡ-≈ -0≈0 (-‿anti-≤ (∣∣≤-upper zero-bound)))))
                             (trans (*-cong refl y-x≈0) (zeroʳ (f′ x)))) refl)
             (solve 1 (λ b → (con (+ 0) :+ con (+ 0)) :+ b := b) refl (f x))))
  where
  open IsDerivative D
  y-x≈0 : (y - x) ≈ 0#
  y-x≈0 = trans (+-cong (sym x≈y) refl) (-‿inverseʳ x)

  zero-bound : ∣ (f y - f x) - (f′ x * (y - x)) ∣ ≤ 0#
  zero-bound = ≤-respʳ-≈ (trans (*-cong refl (trans (∣∣-cong y-x≈0) (0≤⇒∣x∣≈x ≤-refl))) (zeroʳ _))
    (est 0 x y x∈ y∈ (≈0⇒∣∣≤ (trans (+-cong x≈y refl) (-‿inverseʳ y)) (0≤1/[1+] (ω 0))))

nonzero-slope : IsArchimedean → ∀ {l u f f′} → IsDerivative l u f f′ → ∀ {x y} → x ∈[ l , u ] → y ∈[ l , u ] →
                f x # f y → Σ[ s ∈ A ] (s ∈[ l , u ] × (f′ s # 0#))
nonzero-slope arch {l} {u} {f} {f′} D {x} {y} x∈ y∈ apart = found (0<Σ⇒0< slope (suc K) positive)
  where
  open IsDerivative D

  T : A
  T = f y - f x

  rise : Σ[ m ∈ ℕ ] (1/[1+ m ] + 1/[1+ m ]) < ∣ T ∣
  rise = small-modulus arch (#0⇒0<∣x∣ (Equivalence.to x#y⇔y-x#0 apart))

  m B n K : ℕ
  m = proj₁ rise
  B = proj₁ (bound-ℕ arch ∣ y - x ∣)
  n = m ⊗ B

  fine = gridᴮ-fine arch 1 (λ _ → l) (λ _ → u) (ω n)

  K = proj₁ fine

  X Y : Point
  X _ = x
  Y _ = y

  point : ℕ → A
  point j = gridᴮ K X Y j 0

  point∈ : ∀ {j} → j ℕ.≤ suc K → point j ∈[ l , u ]
  point∈ j≤ = gridᴮ-∈ {d = 1} {λ _ → l} {λ _ → u} K j≤ (λ _ _ → x∈) (λ _ _ → y∈) 0 (ℕP.n<1+n 0)

  w ε : A
  w = ∣ y - x ∣ * 1/[1+ K ]
  ε = 1/[1+ n ]

  slope : ℕ → A
  slope j = ∣ f′ (point j) ∣ * w

  width : ∀ j → ∣ point (suc j) - point j ∣ ≈ w
  width j = trans (∣∣-cong (solve 4 (λ x y j h → (x :+ ((con (+ 1) :+ j) :* h) :* (y :- x)) :- (x :+ (j :* h) :* (y :- x))
                                               := (y :- x) :* h) refl x y (fromℕ j) 1/[1+ K ]))
            (trans (∣x*y∣≈∣x∣*∣y∣ (y - x) 1/[1+ K ]) (*-cong refl (0≤⇒∣x∣≈x (0≤1/[1+] K))))

  increment : ∀ j → j <ℕ suc K → ∣ f (point (suc j)) - f (point j) ∣ ≤ ((ε * w) + slope j)
  increment j j< = ∣∣≤-resp-≈ (solve 2 (λ a b → (a :- b) :+ b := a) refl _ _)
    (∣+∣≤ (≤-respʳ-≈ (*-cong refl (width j))
            (est n (point j) (point (suc j)) (point∈ (ℕP.<⇒≤ j<)) (point∈ j<)
              (proj₂ fine X Y (λ _ _ → x∈) (λ _ _ → y∈) j 0 (ℕP.n<1+n 0))))
          (≤-reflexive (trans (∣x*y∣≈∣x∣*∣y∣ (f′ (point j)) _) (*-cong refl (width j)))))

  total : ∣ T ∣ ≤ ((ε * ∣ y - x ∣) + (Σ[< suc K ] slope))
  total = ≤-respˡ-≈
    (∣∣-cong (trans (Σ-telescope (λ j → f (point j)) (suc K))
      (+-cong (derivative-cong D (point∈ ℕP.≤-refl) y∈ (gridᴮ-end K X Y 0))
              (-‿cong (derivative-cong D (point∈ ℕ.z≤n) x∈ (gridᴮ-start K X Y 0))))))
    (≤-trans (Σ-∣∣≤ (λ j → f (point (suc j)) - f (point j)) (suc K))
    (≤-trans (Σ-mono< (suc K) increment)
    (≤-reflexive (trans (Σ-+ (λ _ → ε * w) slope (suc K))
      (+-cong (trans (Σ-const (suc K) (ε * w))
              (trans (solve 4 (λ k e v h → k :* (e :* (v :* h)) := (k :* h) :* (e :* v)) refl
                              (fromℕ (suc K)) ε ∣ y - x ∣ 1/[1+ K ])
                     (trans (*-cong (1/[1+]-inverse K) refl) (*-identityˡ _))))
              refl)))))

  error : (ε * ∣ y - x ∣) < ∣ T ∣
  error = ≤-<-trans
    (≤-respˡ-≈ (*-comm ∣ y - x ∣ ε) (≤-trans (*1/[1+]-⊗≤ B m (proj₂ (bound-ℕ arch ∣ y - x ∣))) (x≤x+y (0≤1/[1+] m))))
    (proj₂ rise)

  positive : 0# < (Σ[< suc K ] slope)
  positive = +-reflects-< (ε * ∣ y - x ∣)
    (<-respˡ-≈ (sym (+-identityˡ _)) (<-respʳ-≈ (+-comm (ε * ∣ y - x ∣) _) (<-≤-trans error total)))

  found : Σ[ j ∈ ℕ ] (j <ℕ suc K × 0# < slope j) → Σ[ s ∈ A ] (s ∈[ l , u ] × (f′ s # 0#))
  found (j , j< , 0<) = point j , point∈ (ℕP.<⇒≤ j<) , 0<∣x∣⇒#0 (0≤∧#0⇒0< (0≤∣x∣ _) (0<*⇒#0ˡ 0<))
