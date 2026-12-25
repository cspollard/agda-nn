{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The image of a function contains a box round φ x₀ if its strict
-- derivative at x₀ (UAT.Pairs.Strict) has a right inverse.  This is Graves'
-- theorem, by the simplified Newton iteration; constructive, over an
-- Archimedean Cauchy-complete ordered field.  The iteration also gives the
-- section that UAT.Pairs.Embedder.CoversBox asks for.
--
--   RightInverse p d J R   J · R is the identity on the first d coordinates
--   BoxNear p d φ x₀ r     a box Πⱼ<d [ l j , u j ] with l j < u j, and
--                      section : Aᵈ → Aᵖ with φ (section y) ≈ y for y in the
--                      box.  All its values are within r of x₀, also off
--                      the box, so that they are legitimate inputs
--   approx⇒box         the box, if φ is approximated within r of x₀ by J
--                      with an error c·∣ x − y ∣, and ‖R‖ · c ≤ 1/2
--   strict⇒box         the same from a strict derivative, for every r
--
-- Route.  For ∣ y − φ x₀ ∣ ≤ η let xₙ₊₁ = xₙ + R (y − φ xₙ).  As J R = 1, the
-- new residual y − φ xₙ₊₁ is the error of the approximation between xₙ
-- and xₙ₊₁, so at most c·‖R‖·∣ y − φ xₙ ∣, and residuals halve.  The steps
-- are at most ‖R‖ η 2⁻ⁿ; the sequence stays within 2 ‖R‖ η ≤ r of x₀ and
-- converges, and φ is continuous there.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Newton
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (y≤x⊔y; x⊓y≤y)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-+)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; IsCauchyComplete; mkWithin)
open import Data.Real.Abstract.Derivative.Base F L using (module _∈[_,_])
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-resp-≈; ∣+∣≤; ∣-∣-tri; ∣x-y∣≈∣y-x∣; ∣-x∣≈∣x∣; ≈0⇒∣∣≤; 0≤*0≤; *-mono-≤ˡ; ∣∣≤-lower; ∣∣≤-upper;
         ∣∣≤-intro)
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; 0≤1/[1+]; 1/[1+]-anti; bound-ℕ)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-<ˡ; -‿anti-<; -‿anti-≤; *-mono-≤-nonneg; 0≤+0≤; x-y≤x)
open import Data.Real.Abstract.Inverse.Approx F L using (idx; half; half-idx; half+half; 1/[1+0]≈1)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb; x≤y⇒x⊓y≈x; y≤x⇒x⊔y≈x)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ-cong<; δ; Σ-δ)

open import UAT.Base F L using (Point; Close; _∈ᴮ[_,_])
open import UAT.Pairs.Strict F L
  using (Matrix; ApproxLinear; approx-lipschitz; StrictDerivative; product; product-apply)
open import Upstream.Complete F using (Within-all⇒≈)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import Upstream.Series.Base F L using (Σ-weighted≤; rows-bounded; choose<)
open import Upstream.Series.Geometric F L using (halves; halves≤; geometric-limit)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Statements

RightInverse : (p d : ℕ) → Matrix → Matrix → Set ℓ
RightInverse p d J R = ∀ j k → j <ℕ d → k <ℕ d → product p J R j k ≈ δ j k

record BoxNear (p d : ℕ) (φ : Point → Point) (x₀ : Point) (r : A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    l u     : Point
    l<u     : ∀ j → j <ℕ d → l j < u j
    section : Point → Point
    near    : ∀ y → Close p r x₀ (section y)
    attains : ∀ y → _∈ᴮ[_,_] {d} y l u → ∀ j → j <ℕ d → φ (section y) j ≈ y j

private
  -- The precision of 2⁻⁰.
  halves-0 : halves 0 ≈ 1#
  halves-0 = 1/[1+0]≈1

  double : ∀ C n → ((C + C) * halves (suc n)) ≈ (C * halves n)
  double C n = trans (*-cong refl (sym (half-idx n)))
    (trans (solve 3 (λ C h x → (C :+ C) :* (h :* x) := C :* ((h :+ h) :* x)) refl C half (halves n))
           (*-cong refl (trans (*-cong half+half refl) (*-identityˡ _))))

------------------------------------------------------------------------
-- The iteration for one y

module Iteration
  {p d : ℕ} {φ : Point → Point} {J R : Matrix} {x₀ : Point} {r c : A} (K : ℕ)
  (approx : ApproxLinear p d φ J x₀ r c) (inverse : RightInverse p d J R)
  (R≤ : ∀ i → i <ℕ p → (Σ[< d ] (λ k → ∣ R i k ∣)) ≤ fromℕ K) (Kc≤ : (fromℕ K * c) ≤ half)
  {η : A} (0≤η : 0# ≤ η) (room : ((fromℕ K * η) + (fromℕ K * η)) ≤ r)
  (y : Point) (y-near : Close d η y (φ x₀)) where

  residual : Point → Point
  residual x k = y k - φ x k

  step : Point → Point
  step x i = Σ[< d ] (λ k → R i k * residual x k)

  iterate : ℕ → Point
  iterate zero    = x₀
  iterate (suc n) = λ i → iterate n i + step (iterate n) i

  -- A bound for the first step.
  C : A
  C = fromℕ K * η

  0≤C : 0# ≤ C
  0≤C = 0≤*0≤ (0≤fromℕ K) 0≤η

  0≤2C : 0# ≤ (C + C)
  0≤2C = 0≤+0≤ 0≤C 0≤C

  0≤halves : ∀ n → 0# ≤ halves n
  0≤halves n = 0≤1/[1+] (idx n)

  -- J (step x) is the residual of x, as J R = 1.
  J-step : ∀ x j → j <ℕ d → (Σ[< p ] (λ i → J j i * step x i)) ≈ residual x j
  J-step x j j<d = trans (product-apply p d J R (residual x) j)
    (trans (Σ-cong< d (λ k k<d → *-cong (inverse j k j<d k<d) refl)) (Σ-δ d j (residual x) j<d))

  record State (n : ℕ) : Set ℓ₃ where
    field
      travelled : Close p ((C + C) - ((C + C) * halves n)) x₀ (iterate n)
      left      : ∀ j → j <ℕ d → ∣ residual (iterate n) j ∣ ≤ (η * halves n)

  step≤ : ∀ n → State n → ∀ i → i <ℕ p → ∣ step (iterate n) i ∣ ≤ (C * halves n)
  step≤ n st i i<p = ≤-respʳ-≈ (sym (*-assoc (fromℕ K) η (halves n)))
    (Σ-weighted≤ d (R≤ i i<p) (0≤*0≤ 0≤η (0≤halves n)) (State.left st))

  within : ∀ n → State n → Close p r x₀ (iterate n)
  within n st i i<p = ≤-trans (State.travelled st i i<p)
    (≤-trans (x-y≤x (0≤*0≤ 0≤2C (0≤halves n))) room)

  travel : ∀ n → State n → Close p ((C + C) - ((C + C) * halves (suc n))) x₀ (iterate (suc n))
  travel n st i i<p = ≤-respʳ-≈
    (trans (+-cong (+-cong refl (-‿cong (trans (distribʳ (halves n) C C) (+-cong (sym (double C n)) (sym (double C n))))))
                   (sym (double C n)))
           (solve 2 (λ a b → (a :- (b :+ b)) :+ b := a :- b) refl (C + C) ((C + C) * halves (suc n))))
    (∣∣≤-resp-≈ (solve 3 (λ a b s → (a :- b) :+ (:- s) := a :- (b :+ s)) refl (x₀ i) (iterate n i) (step (iterate n) i))
      (∣+∣≤ (State.travelled st i i<p) (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ _)) (step≤ n st i i<p))))

  state : ∀ n → State n
  state zero = record
    { travelled = λ i _ → ≈0⇒∣∣≤ (-‿inverseʳ (x₀ i)) (≤-reflexive (sym
        (trans (+-cong refl (-‿cong (trans (*-cong refl halves-0) (*-identityʳ (C + C))))) (-‿inverseʳ (C + C)))))
    ; left      = λ j j<d → ≤-respʳ-≈ (sym (trans (*-cong refl halves-0) (*-identityʳ η))) (y-near j j<d)
    }
  state (suc n) = record { travelled = next ; left = left }
    where
    st : State n
    st = state n

    x x′ : Point
    x  = iterate n
    x′ = iterate (suc n)

    next : Close p ((C + C) - ((C + C) * halves (suc n))) x₀ x′
    next = travel n st

    next∈ : Close p r x₀ x′
    next∈ i i<p = ≤-trans (next i i<p) (≤-trans (x-y≤x (0≤*0≤ 0≤2C (0≤halves (suc n)))) room)

    moved : ∀ i → (x′ i - x i) ≈ step x i
    moved i = solve 2 (λ x s → (x :+ s) :- x := s) refl (x i) (step x i)

    error : ∀ j → j <ℕ d → ∣ (φ x′ j - φ x j) - (Σ[< p ] (λ i → J j i * (x′ i - x i))) ∣ ≤ (c * (C * halves n))
    error = approx x′ x (C * halves n) next∈ (within n st) (0≤*0≤ 0≤C (0≤halves n))
      (λ i i<p → ∣∣≤-resp-≈ (sym (moved i)) (step≤ n st i i<p))

    halved : (c * (C * halves n)) ≤ (η * halves (suc n))
    halved = ≤-respˡ-≈ (solve 4 (λ k c e h → (k :* c) :* (e :* h) := c :* ((k :* e) :* h)) refl (fromℕ K) c η (halves n))
      (≤-respʳ-≈ (trans (solve 3 (λ e h x → h :* (e :* x) := e :* (h :* x)) refl η half (halves n)) (*-cong refl (half-idx n)))
        (*-mono-≤-nonneg (0≤*0≤ 0≤η (0≤halves n)) Kc≤))

    left : ∀ j → j <ℕ d → ∣ residual x′ j ∣ ≤ (η * halves (suc n))
    left j j<d = ≤-trans
      (≤-respˡ-≈ (∣-x∣≈∣x∣ (residual x′ j)) (∣∣≤-resp-≈
        (trans (+-cong refl (-‿cong (trans (Σ-cong p (λ i → *-cong refl (moved i))) (J-step x j j<d))))
               (solve 3 (λ y a b → (b :- a) :- (y :- a) := :- (y :- b)) refl (y j) (φ x j) (φ x′ j)))
        (error j j<d)))
      halved

  increment : ∀ i → i <ℕ p → ∀ n → ∣ iterate (suc n) i - iterate n i ∣ ≤ (C * halves n)
  increment i i<p n = ∣∣≤-resp-≈ (sym (solve 2 (λ x s → (x :+ s) :- x := s) refl (iterate n i) (step (iterate n) i)))
    (step≤ n (state n) i i<p)

  module Limit (arch : IsArchimedean) (CC : IsCauchyComplete) where

    limits : Σ[ z ∈ Point ] (∀ i → i <ℕ p → ∀ n → ∣ iterate n i - z i ∣ ≤ ((C + C) * halves n))
    limits = choose< p (λ i i<p → geometric-limit arch CC (λ n → iterate n i) 0≤C (increment i i<p))

    solution : Point
    solution = proj₁ limits

    solution-near : Close p r x₀ solution
    solution-near i i<p = ≤-trans (proj₂ limits i i<p 0)
      (≤-respˡ-≈ (sym (trans (*-cong refl halves-0) (*-identityʳ (C + C)))) room)

    solution-solves : ∀ j → j <ℕ d → φ solution j ≈ y j
    solution-solves j j<d = Within-all⇒≈ arch (λ m → mkWithin (∣∣≤-lower (close m))
      (≤-respˡ-≈ (solve 2 (λ a b → :- (a :- b) := b :- a) refl (φ solution j) (y j)) (∣∣≤-upper (close m))))
      where
      KJ : ℕ
      KJ = proj₁ (rows-bounded arch d p J)

      E : A
      E = ((fromℕ KJ + c) * (C + C)) + η

      B : ℕ
      B = proj₁ (bound-ℕ arch E)

      at : ∀ n → ∣ φ solution j - y j ∣ ≤ (E * halves n)
      at n = ≤-respʳ-≈ (solve 4 (λ k d e h → k :* (d :* h) :+ e :* h := (k :* d :+ e) :* h) refl
                          (fromℕ KJ + c) (C + C) η (halves n))
        (∣-∣-tri
          (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (φ (iterate n) j) (φ solution j))
            (approx-lipschitz {J = J} approx (proj₂ (rows-bounded arch d p J)) (iterate n) solution ((C + C) * halves n)
              (within n (state n)) solution-near (0≤*0≤ 0≤2C (0≤halves n)) (λ i i<p → proj₂ limits i i<p n) j j<d))
          (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (y j) (φ (iterate n) j)) (State.left (state n) j j<d)))

      close : ∀ m → ∣ φ solution j - y j ∣ ≤ 1/[1+ m ]
      close m = ≤-trans (at (m ⊗ B))
        (≤-trans (*-mono-≤-nonneg (0≤halves (m ⊗ B)) (proj₂ (bound-ℕ arch E)))
          (≤-trans (*-mono-≤ˡ (0≤fromℕ B) (halves≤ (m ⊗ B))) (*1/[1+]-⊗≤ B m ≤-refl)))

------------------------------------------------------------------------
-- The box

module _ (arch : IsArchimedean) (CC : IsCauchyComplete) {p d : ℕ} {φ : Point → Point} {J R : Matrix} {x₀ : Point} where

  approx⇒box : ∀ K {c} ρ → ApproxLinear p d φ J x₀ 1/[1+ ρ ] c → RightInverse p d J R →
    (∀ i → i <ℕ p → (Σ[< d ] (λ k → ∣ R i k ∣)) ≤ fromℕ K) → (fromℕ K * c) ≤ half → BoxNear p d φ x₀ 1/[1+ ρ ]
  approx⇒box K {c} ρ approx inverse R≤ Kc≤ = record
    { l      = l
    ; u      = u
    ; l<u    = λ j _ → <-trans (<-respʳ-≈ (+-identityʳ (φ x₀ j)) (+-mono-<ˡ (φ x₀ j) (<-respʳ-≈ -0≈0 (-‿anti-< 0<η))))
                               (<-respˡ-≈ (+-identityʳ (φ x₀ j)) (+-mono-<ˡ (φ x₀ j) 0<η))
    ; section = λ y → L′.solution y
    ; near    = λ y → L′.solution-near y
    ; attains = λ y y∈ j j<d → trans (L′.solution-solves y j j<d) (clamp-fixes y∈ j j<d)
    }
    where
    η : A
    η = 1/[1+ ρ ⊗ (K ℕ.+ K) ]

    0<η : 0# < η
    0<η = 0<1/[1+] (ρ ⊗ (K ℕ.+ K))

    -0≈0 : (- 0#) ≈ 0#
    -0≈0 = solve 0 (:- con (+ 0) := con (+ 0)) refl

    l u : Point
    l j = φ x₀ j - η
    u j = φ x₀ j + η

    room : ((fromℕ K * η) + (fromℕ K * η)) ≤ 1/[1+ ρ ]
    room = ≤-respˡ-≈ (trans (*-cong (fromℕ-+ K K) refl) (distribʳ η (fromℕ K) (fromℕ K)))
                     (*1/[1+]-⊗≤ (K ℕ.+ K) ρ ≤-refl)

    -- The equation is solved for the point of the box nearest to y.
    clamp : Point → Point
    clamp y j = (y j ⊔ l j) ⊓ u j

    l≤u : ∀ j → l j ≤ u j
    l≤u j = <⇒≤ (+-mono-<ˡ (φ x₀ j) (<-trans (<-respʳ-≈ -0≈0 (-‿anti-< 0<η)) 0<η))

    clamp-near : ∀ y → Close d η (clamp y) (φ x₀)
    clamp-near y j _ = ∣∣≤-intro
      (≤-respʳ-≈ (solve 2 (λ f e → (f :+ e) :- f := e) refl (φ x₀ j) η) (+-mono-≤ (- φ x₀ j) (x⊓y≤y (y j ⊔ l j) (u j))))
      (≤-respʳ-≈ (solve 2 (λ f e → f :- (f :- e) := e) refl (φ x₀ j) η)
        (≤-respˡ-≈ (solve 2 (λ f v → f :- v := :- (v :- f)) refl (φ x₀ j) (clamp y j))
          (+-mono-≤ˡ (φ x₀ j) (-‿anti-≤ (⊓-glb (y≤x⊔y (y j) (l j)) (l≤u j))))))

    clamp-fixes : ∀ {y} → _∈ᴮ[_,_] {d} y l u → ∀ j → j <ℕ d → clamp y j ≈ y j
    clamp-fixes y∈ j j<d = trans (IsPseudoOrderedLattice.⊓-cong L (y≤x⇒x⊔y≈x (_∈[_,_].lo (y∈ j j<d))) refl)
                                 (x≤y⇒x⊓y≈x (_∈[_,_].hi (y∈ j j<d)))

    module L′ (y : Point) = Iteration.Limit {J = J} {R = R} K approx inverse R≤ Kc≤ (<⇒≤ 0<η) room (clamp y) (clamp-near y) arch CC

  strict⇒box : StrictDerivative p d φ J x₀ → RightInverse p d J R → ∀ ρ → BoxNear p d φ x₀ 1/[1+ ρ ]
  strict⇒box D inverse ρ = record
    { l = l ; u = u ; l<u = l<u ; section = section ; attains = attains
    ; near = λ y i i<p → ≤-trans (near y i i<p) (1/[1+]-anti (ℕP.m≤m+n ρ (ω (1 ⊗ K)))) }
    where
    open StrictDerivative D

    K : ℕ
    K = proj₁ (rows-bounded arch p d R)

    box = approx⇒box K (ρ ℕ.+ ω (1 ⊗ K))
      (λ x y t x∈ y∈ → est (1 ⊗ K) x y t (closer x∈) (closer y∈))
      inverse (proj₂ (rows-bounded arch p d R)) (*1/[1+]-⊗≤ K 1 ≤-refl)
      where
      closer : ∀ {x} → Close p 1/[1+ ρ ℕ.+ ω (1 ⊗ K) ] x₀ x → Close p 1/[1+ ω (1 ⊗ K) ] x₀ x
      closer x∈ i i<p = ≤-trans (x∈ i i<p) (1/[1+]-anti (ℕP.m≤n+m (ω (1 ⊗ K)) ρ))
    open BoxNear box
