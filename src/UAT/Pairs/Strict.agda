{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Strict derivatives: φ : Aᵖ → Aᵈ is approximated near x₀ by a linear map,
-- with an error that is a small multiple of the distance of the two
-- arguments.  This is what UAT.Pairs.Newton solves equations with.
--
--   ApproxLinear p d φ J x₀ r c
--                      ∣ (φ x − φ y) j − (J (x − y)) j ∣ ≤ c · t for j < d,
--                      whenever ∣ x − y ∣ ≤ t and x, y are within r of x₀
--                      (all distances are ℓ∞, over the coordinates < p)
--   StrictDerivative p d φ J x₀   for every n a radius 1/[1+ ω n ] with this
--                      for c = 1/[1+ n ]
--   StrictAt σ s t     the same for σ : A → A with slope s at t
--
--   approx-lipschitz   ∣ φ x − φ y ∣ ≤ (‖J‖ + c) · t near x₀
--   strict-affine      an affine map, with its weights
--   strict-coordinates σ in every coordinate, with the diagonal matrix
--                      of the slopes
--   strict-∘           composition, with the product of the matrices
--   strict-resp        a matrix with the same entries serves as well
--   derivative⇒strict  a uniform derivative (agda-reals' IsDerivative) on
--                      an interval is strict at the points inside.  That
--                      σ′ is continuous is a theorem there
--                      (derivative⇒uc′), not a hypothesis
--   ball-inside        a small ball round t lies in an interval round t
--   StrictAt-resp      StrictAt respects ≈ of the slope and the point
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Strict
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; suc) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative; _∈[_,_]; mk∈)
open import Data.Real.Abstract.Derivative.Theorems F L using (derivative⇒uc′)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-resp-≈; ∣+∣≤; ∣-∣-tri; ∣x-y∣≈∣y-x∣; ∣-x∣≈∣x∣; ≈0⇒∣∣≤; ∣*∣≤; 0≤*0≤;
         *-mono-≤ˡ; ∣∣≤-lower; ∣∣≤-upper; 0≤-⇒≤; ≤⇒0≤-)
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; 0≤1/[1+]; 1/[1+]≤1; 1/[1+]-anti; 1/[1+]-half; small-ℕ; shrink-ˡ; shrink-ʳ)
open import Data.Real.Abstract.Field.Properties F
  using (x<y⇔0<y-x; +-mono-≤ˡ; *-mono-≤-nonneg)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ--; Σ-*ˡ; Σ-*ʳ; Σ-swap; δ; Σ-δ)

open import UAT.Base F L using (Point; Close)
open import UAT.Net.Deep F L using (Affine; aff)
open import Upstream.Continuity.Box F L using (common-ℕ)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import Upstream.Series.Base F L using (Σ-weighted≤; rows-bounded)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Statements

-- M j i is the entry in row j and column i, as for the weights of an
-- affine map (UAT.Net.Deep.Affine).
Matrix : Set a
Matrix = ℕ → ℕ → A

ApproxLinear : (p d : ℕ) → (Point → Point) → Matrix → Point → (r c : A) → Set (a ⊔ˡ ℓ₃)
ApproxLinear p d φ J x₀ r c = ∀ x y t → Close p r x₀ x → Close p r x₀ y → 0# ≤ t → Close p t x y →
  ∀ j → j <ℕ d → ∣ (φ x j - φ y j) - (Σ[< p ] (λ i → J j i * (x i - y i))) ∣ ≤ (c * t)

record StrictDerivative (p d : ℕ) (φ : Point → Point) (J : Matrix) (x₀ : Point) : Set (a ⊔ˡ ℓ₃) where
  field
    ω   : ℕ → ℕ
    est : ∀ n → ApproxLinear p d φ J x₀ 1/[1+ ω n ] 1/[1+ n ]

record StrictAt (σ : A → A) (s t : A) : Set (a ⊔ˡ ℓ₃) where
  field
    ω   : ℕ → ℕ
    est : ∀ n x y → ∣ t - x ∣ ≤ 1/[1+ ω n ] → ∣ t - y ∣ ≤ 1/[1+ ω n ] →
          ∣ (σ x - σ y) - (s * (x - y)) ∣ ≤ (1/[1+ n ] * ∣ x - y ∣)

------------------------------------------------------------------------
-- Near x₀ a function with a linear approximation is Lipschitz

private
  split : ∀ u v → ((u - v) + v) ≈ u
  split = solve 2 (λ u v → (u :- v) :+ v := u) refl

approx-lipschitz : ∀ {p d φ J x₀ r c K} → ApproxLinear p d φ J x₀ r c →
  (∀ j → j <ℕ d → (Σ[< p ] (λ i → ∣ J j i ∣)) ≤ K) →
  ∀ x y t → Close p r x₀ x → Close p r x₀ y → 0# ≤ t → Close p t x y → Close d ((K + c) * t) (φ x) (φ y)
approx-lipschitz {p} {c = c} {K} approx J≤ x y t x∈ y∈ 0≤t close j j<d =
  ∣∣≤-resp-≈ (split _ _)
    (≤-respʳ-≈ (solve 3 (λ K c t → c :* t :+ K :* t := (K :+ c) :* t) refl K c t)
      (∣+∣≤ (approx x y t x∈ y∈ 0≤t close j j<d) (Σ-weighted≤ p (J≤ j j<d) 0≤t close)))

------------------------------------------------------------------------
-- Affine maps

strict-affine : ∀ {m n} (B : Affine m n) x₀ → StrictDerivative m n (aff B) (Affine.W B) x₀
strict-affine {m} B x₀ = record
  { ω   = λ _ → 0
  ; est = λ n x y t _ _ 0≤t _ j _ → ≈0⇒∣∣≤ (exact x y j) (0≤*0≤ (0≤1/[1+] n) 0≤t)
  }
  where
  open Affine B

  exact : ∀ x y j → ((aff B x j - aff B y j) - (Σ[< m ] (λ i → W j i * (x i - y i)))) ≈ 0#
  exact x y j =
    trans (+-cong refl (-‿cong
            (trans (Σ-cong m (λ i → solve 3 (λ w x y → w :* (x :- y) := w :* x :- w :* y) refl (W j i) (x i) (y i)))
                   (Σ-- (λ i → W j i * x i) (λ i → W j i * y i) m))))
          (solve 3 (λ X Y b → ((X :+ b) :- (Y :+ b)) :- (X :- Y) := con (+ 0)) refl
                 (Σ[< m ] (λ i → W j i * x i)) (Σ[< m ] (λ i → W j i * y i)) (b j))

------------------------------------------------------------------------
-- Another matrix with the same entries

strict-resp : ∀ {p d φ J J′ x₀} → (∀ j i → j <ℕ d → J j i ≈ J′ j i) →
              StrictDerivative p d φ J x₀ → StrictDerivative p d φ J′ x₀
strict-resp {p} J≈ D = record
  { ω   = ω
  ; est = λ n x y t x∈ y∈ 0≤t close j j<d →
      ∣∣≤-resp-≈ (+-cong refl (-‿cong (Σ-cong p (λ i → *-cong (J≈ j i j<d) refl)))) (est n x y t x∈ y∈ 0≤t close j j<d)
  }
  where open StrictDerivative D

------------------------------------------------------------------------
-- An activation in every coordinate

diagonal : Point → Matrix
diagonal s j i = s j * δ j i

diagonal-row : ∀ {d} s j (v : Point) → j <ℕ d → (Σ[< d ] (λ i → diagonal s j i * v i)) ≈ (s j * v j)
diagonal-row {d} s j v j<d = trans (Σ-cong d (λ i → *-assoc (s j) (δ j i) (v i)))
  (trans (Σ-*ˡ (s j) (λ i → δ j i * v i) d) (*-cong refl (Σ-δ d j v j<d)))

strict-coordinates : ∀ {d σ s z} → (∀ j → j <ℕ d → StrictAt σ (s j) (z j)) →
                     StrictDerivative d d (λ x j → σ (x j)) (diagonal s) z
strict-coordinates {d} {σ} {s} {z} S = record { ω = λ n → proj₁ (at n) ; est = est }
  where
  Good : ℕ → ℕ → ℕ → Set _
  Good n j m = ∀ x y → ∣ z j - x ∣ ≤ 1/[1+ m ] → ∣ z j - y ∣ ≤ 1/[1+ m ] →
               ∣ (σ x - σ y) - (s j * (x - y)) ∣ ≤ (1/[1+ n ] * ∣ x - y ∣)

  at : ∀ n → Σ[ m ∈ ℕ ] (∀ j → j <ℕ d → Good n j m)
  at n = common-ℕ d
    (λ j m≤m′ good x y x∈ y∈ → good x y (≤-trans x∈ (1/[1+]-anti m≤m′)) (≤-trans y∈ (1/[1+]-anti m≤m′)))
    (λ j j<d → StrictAt.ω (S j j<d) n , StrictAt.est (S j j<d) n)

  est : ∀ n → ApproxLinear d d (λ x j → σ (x j)) (diagonal s) z 1/[1+ proj₁ (at n) ] 1/[1+ n ]
  est n x y t x∈ y∈ 0≤t close j j<d =
    ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (diagonal-row s j (λ i → x i - y i) j<d))))
      (≤-trans (proj₂ (at n) j j<d (x j) (y j) (x∈ j j<d) (y∈ j j<d)) (*-mono-≤ˡ (0≤1/[1+] n) (close j j<d)))

------------------------------------------------------------------------
-- Composition

-- The product of two matrices, over the k units between them.
product : ℕ → Matrix → Matrix → Matrix
product k J′ J j i = Σ[< k ] (λ l → J′ j l * J l i)

product-apply : ∀ k p J′ J (v : Point) j →
  (Σ[< k ] (λ l → J′ j l * (Σ[< p ] (λ i → J l i * v i)))) ≈ (Σ[< p ] (λ i → product k J′ J j i * v i))
product-apply k p J′ J v j =
  trans (Σ-cong k (λ l → sym (Σ-*ˡ (J′ j l) (λ i → J l i * v i) p)))
  (trans (Σ-swap (λ l i → J′ j l * (J l i * v i)) k p)
         (Σ-cong p (λ i → trans (Σ-cong k (λ l → sym (*-assoc (J′ j l) (J l i) (v i))))
                                (Σ-*ʳ (v i) (λ l → J′ j l * J l i) k))))

strict-∘ : IsArchimedean → ∀ {p k d φ ψ J J′ x₀} →
  StrictDerivative p k φ J x₀ → StrictDerivative k d ψ J′ (φ x₀) →
  StrictDerivative p d (λ x → ψ (φ x)) (product k J′ J) x₀
strict-∘ arch {p} {k} {d} {φ} {ψ} {J} {J′} {x₀} D E = record { ω = radius ; est = est }
  where
  open StrictDerivative D renaming (ω to ωD; est to estD)
  open StrictDerivative E renaming (ω to ωE; est to estE)

  K K′ Λ : ℕ
  K  = proj₁ (rows-bounded arch k p J)
  K′ = proj₁ (rows-bounded arch d k J′)
  Λ  = suc K

  -- The precisions asked of ψ and of φ.
  n₁ n₂ radius : ℕ → ℕ
  n₁ n = (n ⊗ 1) ⊗ Λ
  n₂ n = (n ⊗ 1) ⊗ K′
  radius n = (ωD 0 ℕ.+ ωD (n₂ n)) ℕ.+ (ωE (n₁ n) ⊗ Λ)

  Λ-bound : (fromℕ K + 1/[1+ 0 ]) ≤ fromℕ Λ
  Λ-bound = ≤-respʳ-≈ (+-comm (fromℕ K) 1#) (+-mono-≤ˡ (fromℕ K) (1/[1+]≤1 0))

  module _ (n : ℕ) {x y t} (x∈ : Close p 1/[1+ radius n ] x₀ x) (y∈ : Close p 1/[1+ radius n ] x₀ y)
           (0≤t : 0# ≤ t) (close : Close p t x y) where

    small : ∀ {z} → Close p 1/[1+ radius n ] x₀ z → Close p 1/[1+ ωD 0 ] x₀ z
    small z∈ i i<p = shrink-ˡ (ωD 0) _ (shrink-ˡ (ωD 0 ℕ.+ ωD (n₂ n)) _ (z∈ i i<p))

    small₂ : ∀ {z} → Close p 1/[1+ radius n ] x₀ z → Close p 1/[1+ ωD (n₂ n) ] x₀ z
    small₂ z∈ i i<p = shrink-ʳ (ωD 0) _ (shrink-ˡ (ωD 0 ℕ.+ ωD (n₂ n)) _ (z∈ i i<p))

    lipschitz : ∀ {z w s} → Close p 1/[1+ ωD 0 ] x₀ z → Close p 1/[1+ ωD 0 ] x₀ w → 0# ≤ s → Close p s z w →
                Close k (fromℕ Λ * s) (φ z) (φ w)
    lipschitz z∈ w∈ 0≤s c l l<k = ≤-trans
      (approx-lipschitz {J = J} (estD 0) (proj₂ (rows-bounded arch k p J)) _ _ _ z∈ w∈ 0≤s c l l<k)
      (*-mono-≤-nonneg 0≤s Λ-bound)

    x₀∈ : Close p 1/[1+ ωD 0 ] x₀ x₀
    x₀∈ i _ = ≈0⇒∣∣≤ (-‿inverseʳ (x₀ i)) (0≤1/[1+] (ωD 0))

    -- φ sends the ball round x₀ into the ball where ψ is approximated.
    into : ∀ {z} → Close p 1/[1+ radius n ] x₀ z → Close k 1/[1+ ωE (n₁ n) ] (φ x₀) (φ z)
    into z∈ l l<k = ≤-trans
      (lipschitz x₀∈ (small z∈) (0≤1/[1+] (ωE (n₁ n) ⊗ Λ)) (λ i i<p → shrink-ʳ (ωD 0 ℕ.+ ωD (n₂ n)) _ (z∈ i i<p)) l l<k)
      (*1/[1+]-⊗≤ Λ (ωE (n₁ n)) ≤-refl)

    outer : ∀ j → j <ℕ d →
      ∣ (ψ (φ x) j - ψ (φ y) j) - (Σ[< k ] (λ l → J′ j l * (φ x l - φ y l))) ∣ ≤ (1/[1+ n ⊗ 1 ] * t)
    outer j j<d = ≤-trans
      (estE (n₁ n) (φ x) (φ y) (fromℕ Λ * t) (into x∈) (into y∈) (0≤*0≤ (0≤fromℕ Λ) 0≤t)
            (lipschitz (small x∈) (small y∈) 0≤t close) j j<d)
      (≤-respˡ-≈ (solve 3 (λ L e t → (L :* e) :* t := e :* (L :* t)) refl (fromℕ Λ) 1/[1+ n₁ n ] t)
        (*-mono-≤-nonneg 0≤t (*1/[1+]-⊗≤ Λ (n ⊗ 1) ≤-refl)))

    inner : ∀ j → j <ℕ d →
      ∣ Σ[< k ] (λ l → J′ j l * ((φ x l - φ y l) - (Σ[< p ] (λ i → J l i * (x i - y i))))) ∣ ≤ (1/[1+ n ⊗ 1 ] * t)
    inner j j<d = ≤-trans
      (Σ-weighted≤ k (proj₂ (rows-bounded arch d k J′) j j<d) (0≤*0≤ (0≤1/[1+] (n₂ n)) 0≤t)
        (λ l l<k → estD (n₂ n) x y t (small₂ x∈) (small₂ y∈) 0≤t close l l<k))
      (≤-respˡ-≈ (*-assoc (fromℕ K′) 1/[1+ n₂ n ] t)
        (*-mono-≤-nonneg 0≤t (*1/[1+]-⊗≤ K′ (n ⊗ 1) ≤-refl)))

    regroup : ∀ j →
      (((ψ (φ x) j - ψ (φ y) j) - (Σ[< k ] (λ l → J′ j l * (φ x l - φ y l))))
        + (Σ[< k ] (λ l → J′ j l * ((φ x l - φ y l) - (Σ[< p ] (λ i → J l i * (x i - y i)))))))
      ≈ ((ψ (φ x) j - ψ (φ y) j) - (Σ[< p ] (λ i → product k J′ J j i * (x i - y i))))
    regroup j =
      trans (+-cong refl
        (trans (Σ-cong k (λ l → solve 3 (λ w a b → w :* (a :- b) := w :* a :- w :* b) refl (J′ j l) (φ x l - φ y l) _))
        (trans (Σ-- (λ l → J′ j l * (φ x l - φ y l)) (λ l → J′ j l * (Σ[< p ] (λ i → J l i * (x i - y i)))) k)
               (+-cong refl (-‿cong (product-apply k p J′ J (λ i → x i - y i) j))))))
      (solve 3 (λ a b c → (a :- b) :+ (b :- c) := a :- c) refl (ψ (φ x) j - ψ (φ y) j)
             (Σ[< k ] (λ l → J′ j l * (φ x l - φ y l))) (Σ[< p ] (λ i → product k J′ J j i * (x i - y i))))

  est : ∀ n → ApproxLinear p d (λ x → ψ (φ x)) (product k J′ J) x₀ 1/[1+ radius n ] 1/[1+ n ]
  est n x y t x∈ y∈ 0≤t close j j<d =
    ∣∣≤-resp-≈ (regroup n x∈ y∈ 0≤t close j)
      (≤-respʳ-≈ (trans (sym (distribʳ t 1/[1+ n ⊗ 1 ] 1/[1+ n ⊗ 1 ])) (*-cong (1/[1+]-half n) refl))
        (∣+∣≤ (outer n x∈ y∈ 0≤t close j j<d) (inner n x∈ y∈ 0≤t close j j<d)))

------------------------------------------------------------------------
-- One variable

StrictAt-resp : ∀ {σ s s′ t t′} → s ≈ s′ → t ≈ t′ → StrictAt σ s t → StrictAt σ s′ t′
StrictAt-resp s≈ t≈ S = record
  { ω   = ω
  ; est = λ n x y x∈ y∈ → ∣∣≤-resp-≈ (+-cong refl (-‿cong (*-cong s≈ refl)))
      (est n x y (move x∈) (move y∈))
  }
  where
  open StrictAt S
  move : ∀ {x c} → ∣ _ - x ∣ ≤ c → ∣ _ - x ∣ ≤ c
  move = ∣∣≤-resp-≈ (+-cong (sym t≈) refl)

-- A ball round t is inside [ l , u ] if its radius is at most the distances
-- to the ends.
ball-inside : ∀ {l u t x c} → c ≤ (t - l) → c ≤ (u - t) → ∣ t - x ∣ ≤ c → x ∈[ l , u ]
ball-inside {l} {u} {t} {x} c≤ˡ c≤ʳ h = mk∈
  (0≤-⇒≤ (≤-respʳ-≈ (solve 3 (λ t x l → (t :- l) :- (t :- x) := x :- l) refl t x l)
    (≤⇒0≤- (≤-trans (∣∣≤-lower h) c≤ˡ))))
  (0≤-⇒≤ (≤-respʳ-≈ (solve 3 (λ t x u → (u :- t) :- (:- (t :- x)) := u :- x) refl t x u)
    (≤⇒0≤- (≤-trans (∣∣≤-upper h) c≤ʳ))))

derivative⇒strict : IsArchimedean → ∀ {l u σ σ′ t} → IsDerivative l u σ σ′ → l < t → t < u → StrictAt σ (σ′ t) t
derivative⇒strict arch {l} {u} {σ} {σ′} {t} D l<t t<u = record { ω = radius ; est = est }
  where
  open IsDerivative D renaming (ω to ωD; est to estD)
  open IsUniformlyContinuous (derivative⇒uc′ arch (<-trans l<t t<u) D) renaming (ω to ωC; est to estC)

  gˡ = small-ℕ arch (Equivalence.to x<y⇔0<y-x l<t)
  gʳ = small-ℕ arch (Equivalence.to x<y⇔0<y-x t<u)

  gapˡ gapʳ : ℕ
  gapˡ = proj₁ gˡ
  gapʳ = proj₁ gʳ

  radius : ℕ → ℕ
  radius n = (gapˡ ℕ.+ gapʳ) ℕ.+ (ωC (n ⊗ 1) ℕ.+ (ωD (n ⊗ 1) ⊗ 1))

  t∈ : t ∈[ l , u ]
  t∈ = mk∈ (<⇒≤ l<t) (<⇒≤ t<u)

  module _ (n : ℕ) where
    inside : ∀ {x} → ∣ t - x ∣ ≤ 1/[1+ radius n ] → x ∈[ l , u ]
    inside h = ball-inside
      (≤-trans (1/[1+]-anti (ℕP.m≤m+n gapˡ gapʳ)) (proj₂ gˡ)) (≤-trans (1/[1+]-anti (ℕP.m≤n+m gapʳ gapˡ)) (proj₂ gʳ))
      (shrink-ˡ (gapˡ ℕ.+ gapʳ) _ h)

    near : ∀ {x} → ∣ t - x ∣ ≤ 1/[1+ radius n ] → ∣ t - x ∣ ≤ 1/[1+ ωC (n ⊗ 1) ]
    near h = shrink-ˡ (ωC (n ⊗ 1)) _ (shrink-ʳ (gapˡ ℕ.+ gapʳ) _ h)

    near₂ : ∀ {x} → ∣ t - x ∣ ≤ 1/[1+ radius n ] → ∣ t - x ∣ ≤ 1/[1+ ωD (n ⊗ 1) ⊗ 1 ]
    near₂ h = shrink-ʳ (ωC (n ⊗ 1)) _ (shrink-ʳ (gapˡ ℕ.+ gapʳ) _ h)

  est : ∀ n x y → ∣ t - x ∣ ≤ 1/[1+ radius n ] → ∣ t - y ∣ ≤ 1/[1+ radius n ] →
        ∣ (σ x - σ y) - (σ′ t * (x - y)) ∣ ≤ (1/[1+ n ] * ∣ x - y ∣)
  est n x y x∈ y∈ =
    ∣∣≤-resp-≈ (solve 6 (λ a b p q x y → ((a :- b) :- q :* (x :- y)) :+ (:- (p :- q)) :* (x :- y) := (a :- b) :- p :* (x :- y))
                 refl (σ x) (σ y) (σ′ t) (σ′ y) x y)
      (≤-respʳ-≈ (trans (sym (distribʳ ∣ x - y ∣ 1/[1+ n ⊗ 1 ] 1/[1+ n ⊗ 1 ])) (*-cong (1/[1+]-half n) refl))
        (∣+∣≤ (estD (n ⊗ 1) y x (inside n y∈) (inside n x∈)
                 (≤-respʳ-≈ (1/[1+]-half (ωD (n ⊗ 1)))
                   (∣-∣-tri (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ t y) (near₂ n y∈)) (near₂ n x∈))))
              (∣*∣≤ (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ _)) (estC (n ⊗ 1) t y t∈ (inside n y∈) (near n y∈))) ≤-refl)))
