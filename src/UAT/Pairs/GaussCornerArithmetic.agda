{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The arithmetic of the Gaussian with an unknown precision
-- (Stats.Pairs.GaussTheorem*), over an abstract ordered Heyting field.
--
--   corner-bound    with 0 ≤ t and ∣θ∣ ≤ H, the exponent at a corner
--                   (a ± R , q ± R) is at most R (1 + 2H) t − m b
--   square-near     y near enough to x has y and y² near x and x²
--   log-bound       from 1 + (l − L) ≤ t E and E (1 + 2m) ≤ 1:
--                   t/4 + m l/2 ≤ t/2 + m L/2
--   exp-bound       the same with t = 1 + p, E = e^{-L} and G = e^{L} ≥
--                   1 + 2m
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.GaussCornerArithmetic
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ℕ_)
open import Data.Nat.Properties using (m≤m*n; m≤n+m; ≤-trans)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open IsOrderedHeytingField F renaming (≤-trans to ≤ᶠ-trans)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; fromℕ-+)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper; ≤⇒0≤-; 0≤-⇒≤)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 1/[1+]-⊗; 1/[1+]-anti; 1/[1+]≤1; 0≤1/[1+])
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; +-mono-≤)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  scale : ∀ {c x y} → 0# ≤ c → x ≤ y → (c * x) ≤ (c * y)
  scale {c} 0≤c x≤y = ≤-respˡ-≈ (*-comm _ c) (≤-respʳ-≈ (*-comm _ c) (*-mono-≤-nonneg 0≤c x≤y))

  add : ∀ {w x y z} → w ≤ x → y ≤ z → (w + y) ≤ (x + z)
  add {w} {x} {y} {z} p q = ≤ᶠ-trans (+-mono-≤ y p)
    (≤-respˡ-≈ (+-comm y x) (≤-respʳ-≈ (+-comm z x) (+-mono-≤ x q)))

  0≤+ : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x + y)
  0≤+ p q = ≤-respˡ-≈ (+-identityˡ 0#) (add p q)

  0≤1 : 0# ≤ 1#
  0≤1 = <⇒≤ 0<1

  plus : ∀ {x y z} → (z + (- y)) ≈ x → 0# ≤ x → y ≤ z
  plus e p = 0≤-⇒≤ (≤-respʳ-≈ (sym e) p)

  diff : ∀ {x y} → x ≤ y → 0# ≤ (y + (- x))
  diff = ≤⇒0≤-

  nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x * y)
  nonneg {x} {y} p q = ≤-respˡ-≈ (zeroʳ x) (scale p q)

  grow : ∀ {x y} → 0# ≤ y → x ≤ (x + y)
  grow {x} {y} p = plus (solve 2 (λ x y → (x :+ y) :+ (:- x) := y) refl x y) p

------------------------------------------------------------------------
-- the corner

abstract
  corner-bound : ∀ a q θ t b m s₀ s₁ R H → 0# ≤ t → 0# ≤ R → θ ≤ H → (- θ) ≤ H →
    (s₀ ≈ R) ⊎ (s₀ ≈ (- R)) → (s₁ ≈ R) ⊎ (s₁ ≈ (- R)) →
    0# ≤ ((((m * θ) * θ) + (- ((a + a) * θ))) + q) →
    ((((a + s₀) * ((θ * t) + (θ * t))) + (((q + s₁) * (- t)) + 0#)) + (- (m * (((θ * θ) * t) + b))))
      ≤ (((R * (1# + (H + H))) * t) + (- (m * b)))
  corner-bound a q θ t b m s₀ s₁ R H 0≤t 0≤R θ≤H -θ≤H side₀ side₁ quad≥0 =
    ≤-respˡ-≈ (sym split) (≤-respʳ-≈ (+-cong (+-identityˡ _) refl) (add (add neg-quad times-t) ≤-refl))
    where
    Q P : A
    Q = (((m * θ) * θ) + (- ((a + a) * θ))) + q
    P = ((s₀ * θ) + (s₀ * θ)) + (- s₁)

    bound₀ : (s₀ * θ) ≤ (R * H)
    bound₀ = go side₀
      where
      go : (s₀ ≈ R) ⊎ (s₀ ≈ (- R)) → (s₀ * θ) ≤ (R * H)
      go (inj₁ e) = ≤-respˡ-≈ (sym (*-cong e refl)) (scale 0≤R θ≤H)
      go (inj₂ e) = ≤-respˡ-≈ (sym (trans (*-cong e refl) (solve 2 (λ r t → (:- r) :* t := r :* (:- t)) refl R θ)))
        (scale 0≤R -θ≤H)

    bound₁ : (- s₁) ≤ R
    bound₁ = go side₁
      where
      go : (s₁ ≈ R) ⊎ (s₁ ≈ (- R)) → (- s₁) ≤ R
      go (inj₁ e) = ≤-respˡ-≈ (sym (-‿cong e)) (plus (solve 1 (λ r → r :+ (:- (:- r)) := r :+ r) refl R) (0≤+ 0≤R 0≤R))
      go (inj₂ e) = ≤-respˡ-≈ (sym (trans (-‿cong e) (solve 1 (λ r → :- (:- r) := r) refl R))) ≤-refl

    P≤ : P ≤ (R * (1# + (H + H)))
    P≤ = ≤-respʳ-≈ (solve 2 (λ r h → (r :* h :+ r :* h) :+ r := r :* (con (+ 1) :+ (h :+ h))) refl R H)
      (add (add bound₀ bound₀) bound₁)

    split : ((((a + s₀) * ((θ * t) + (θ * t))) + (((q + s₁) * (- t)) + 0#)) + (- (m * (((θ * θ) * t) + b))))
      ≈ (((- (Q * t)) + (P * t)) + (- (m * b)))
    split = solve 9 (λ a q θ t b m s0 s1 z →
      (((a :+ s0) :* (θ :* t :+ θ :* t)) :+ ((q :+ s1) :* (:- t) :+ con (+ 0))) :+ (:- (m :* ((θ :* θ) :* t :+ b)))
      := ((:- (((((m :* θ) :* θ) :+ (:- ((a :+ a) :* θ))) :+ q) :* t)) :+ (((s0 :* θ :+ s0 :* θ) :+ (:- s1)) :* t))
         :+ (:- (m :* b))) refl a q θ t b m s₀ s₁ 0#

    neg-quad : (- (Q * t)) ≤ 0#
    neg-quad = plus (solve 1 (λ x → con (+ 0) :+ (:- (:- x)) := x) refl (Q * t)) (nonneg quad≥0 0≤t)

    times-t : (P * t) ≤ ((R * (1# + (H + H))) * t)
    times-t = ≤-respˡ-≈ (*-comm t P) (≤-respʳ-≈ (*-comm t _) (scale 0≤t P≤))

------------------------------------------------------------------------
-- the squares

private
  product : ∀ {u v d B} → u ≤ d → (- u) ≤ d → v ≤ B → (- v) ≤ B → (u * v) ≤ (d * B)
  product {u} {v} {d} {B} u≤ -u≤ v≤ -v≤ = plus (sym half) (nonneg (0≤1/[1+] 1) sum≥0)
    where
    sum≥0 : 0# ≤ (((d + (- u)) * (B + v)) + ((d + (- (- u))) * (B + (- v))))
    sum≥0 = 0≤+ (nonneg (diff u≤) (≤-respʳ-≈ (solve 2 (λ b v → b :+ (:- (:- v)) := b :+ v) refl B v) (diff -v≤)))
                (nonneg (diff -u≤) (diff v≤))

    two : A
    two = fromℕ 2

    identity : (two * ((d * B) + (- (u * v))))
      ≈ (((d + (- u)) * (B + v)) + ((d + (- (- u))) * (B + (- v))))
    identity = solve 4 (λ u v d b → (con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* (d :* b :+ (:- (u :* v)))
      := (d :+ (:- u)) :* (b :+ v) :+ (d :+ (:- (:- u))) :* (b :+ (:- v))) refl u v d B

    half : (1/[1+ 1 ] * (((d + (- u)) * (B + v)) + ((d + (- (- u))) * (B + (- v)))))
      ≈ ((d * B) + (- (u * v)))
    half = trans (*-cong refl (sym identity)) (trans (sym (*-assoc _ _ _))
      (trans (*-cong (trans (*-comm _ _) (1/[1+]-inverse 1)) refl) (*-identityˡ _)))

abstract
  square-near : ∀ x H → ∣ x ∣ ≤ fromℕ H → ∀ n → Σ[ δ ∈ ℕ ] (∀ y → ∣ y + (- x) ∣ ≤ 1/[1+ δ ] →
    (∣ y + (- x) ∣ ≤ 1/[1+ n ]) × (∣ (y * y) + (- (x * x)) ∣ ≤ 1/[1+ n ]))
  square-near x H x≤ n = δ , near
    where
    K δ : ℕ
    K = H +ℕ H
    δ = n ⊗ K

    d B : A
    d = 1/[1+ δ ]
    B = fromℕ (suc K)

    n≤δ : n Data.Nat.Base.≤ δ
    n≤δ = ≤-trans (m≤m*n n (suc K)) (m≤n+m _ K)

    B≈ : B ≈ (1# + (fromℕ H + fromℕ H))
    B≈ = +-cong refl (fromℕ-+ H H)

    dB : (d * B) ≈ 1/[1+ n ]
    dB = trans (*-comm d B) (1/[1+]-⊗ n K)

    near : ∀ y → ∣ y + (- x) ∣ ≤ d → (∣ y + (- x) ∣ ≤ 1/[1+ n ]) × (∣ (y * y) + (- (x * x)) ∣ ≤ 1/[1+ n ])
    near y y≤ = ≤ᶠ-trans y≤ (1/[1+]-anti n≤δ) , ∣∣≤-intro upper lower
      where
      u v : A
      u = y + (- x)
      v = y + x

      u≤ : u ≤ d
      u≤ = ∣∣≤-lower y≤

      -u≤ : (- u) ≤ d
      -u≤ = ∣∣≤-upper y≤

      v≤ : v ≤ B
      v≤ = ≤-respʳ-≈ (sym B≈) (≤-respˡ-≈ (solve 2 (λ y x → (y :+ (:- x)) :+ (x :+ x) := y :+ x) refl y x)
        (add (≤ᶠ-trans u≤ (1/[1+]≤1 δ)) (add (∣∣≤-lower x≤) (∣∣≤-lower x≤))))

      -v≤ : (- v) ≤ B
      -v≤ = ≤-respʳ-≈ (sym B≈) (≤-respˡ-≈ (solve 2 (λ y x → (:- (y :+ (:- x))) :+ ((:- x) :+ (:- x)) := :- (y :+ x)) refl y x)
        (add (≤ᶠ-trans -u≤ (1/[1+]≤1 δ)) (add (∣∣≤-upper x≤) (∣∣≤-upper x≤))))

      squares : (u * v) ≈ ((y * y) + (- (x * x)))
      squares = solve 2 (λ y x → (y :+ (:- x)) :* (y :+ x) := y :* y :+ (:- (x :* x))) refl y x

      upper : ((y * y) + (- (x * x))) ≤ 1/[1+ n ]
      upper = ≤-respˡ-≈ squares (≤-respʳ-≈ dB (product u≤ -u≤ v≤ -v≤))

      lower : (- ((y * y) + (- (x * x)))) ≤ 1/[1+ n ]
      lower = ≤-respˡ-≈ (trans (solve 2 (λ u v → (:- u) :* v := :- (u :* v)) refl u v) (-‿cong squares))
        (≤-respʳ-≈ dB (product -u≤ (≤-respˡ-≈ (sym (solve 1 (λ u → :- (:- u) := u) refl u)) u≤) v≤ -v≤))

------------------------------------------------------------------------
-- the logarithm of a precision

abstract
  log-bound : ∀ m E t l Λ h → 0# ≤ m → 0# ≤ t → 0# ≤ E → 0# ≤ h → (h + h) ≈ 1# →
    (E * (1# + (m + m))) ≤ 1# → (1# + (l + (- Λ))) ≤ (t * E) →
    (((h * h) * t) + (- (m * (- (h * l))))) ≤ ((h * t) + ((h * m) * Λ))
  log-bound m E t l Λ h 0≤m 0≤t 0≤E 0≤h hh E≤ l≤ = ≤-respˡ-≈ (sym lhs) (≤-respʳ-≈ rhs
    (add ≤-refl (≤ᶠ-trans (scale (nonneg 0≤h 0≤m) l≤′) (≤-respˡ-≈ (sym expand) (add small ≤-refl)))))
    where
    l≤′ : l ≤ ((t * E) + Λ)
    l≤′ = ≤ᶠ-trans (grow 0≤1)
      (≤-respˡ-≈ (solve 2 (λ l n → (con (+ 1) :+ (l :+ (:- n))) :+ n := l :+ con (+ 1)) refl l Λ) (add l≤ ≤-refl))

    E2m : (E * (m + m)) ≤ 1#
    E2m = ≤ᶠ-trans (≤-respʳ-≈ (solve 2 (λ e m → e :* (m :+ m) :+ e := e :* (con (+ 1) :+ (m :+ m))) refl E m)
      (grow 0≤E)) E≤

    mE : (m * E) ≤ h
    mE = ≤-respˡ-≈ (trans (solve 3 (λ h e m → h :* (e :* (m :+ m)) := (h :+ h) :* (m :* e)) refl h E m)
        (trans (*-cong hh refl) (*-identityˡ _)))
      (≤-respʳ-≈ (*-identityʳ h) (scale 0≤h E2m))

    small : (((h * m) * (t * E))) ≤ ((h * t) * h)
    small = ≤-respˡ-≈ (solve 4 (λ h t m e → (h :* t) :* (m :* e) := (h :* m) :* (t :* e)) refl h t m E)
      (scale (nonneg 0≤h 0≤t) mE)

    expand : ((h * m) * ((t * E) + Λ)) ≈ (((h * m) * (t * E)) + ((h * m) * Λ))
    expand = distribˡ _ _ _

    lhs : (((h * h) * t) + (- (m * (- (h * l))))) ≈ (((h * h) * t) + ((h * m) * l))
    lhs = +-cong refl (solve 3 (λ m h l → :- (m :* (:- (h :* l))) := (h :* m) :* l) refl m h l)

    rhs : (((h * h) * t) + (((h * t) * h) + ((h * m) * Λ))) ≈ ((h * t) + ((h * m) * Λ))
    rhs = trans (solve 4 (λ h t m n → (h :* h) :* t :+ ((h :* t) :* h :+ (h :* m) :* n)
        := (h :+ h) :* (h :* t) :+ (h :* m) :* n) refl h t m Λ)
      (+-cong (trans (*-cong hh refl) (*-identityˡ _)) refl)

------------------------------------------------------------------------
-- the exponent of the integrand, with t = 1 + p and G = e^{Λ}, E = e^{-Λ}

abstract
  exp-bound : ∀ m E G t l Λ h p → 0# ≤ m → 0# ≤ t → 0# ≤ E → 0# ≤ h → (h + h) ≈ 1# →
    (m + m) ≈ Λ → (1# + Λ) ≤ G → (G * E) ≈ 1# → (1# + (l + (- Λ))) ≤ (t * E) → t ≈ (1# + p) →
    (((h * h) * t) + (- (m * ((- h) * l)))) ≤ ((h + ((h * m) * Λ)) + (h * p))
  exp-bound m E G t l Λ h p 0≤m 0≤t 0≤E 0≤h hh mm≈ Λ≤ GE l≤ t≈ =
    ≤-respˡ-≈ (+-cong refl (-‿cong (*-cong refl (solve 2 (λ h l → :- (h :* l) := (:- h) :* l) refl h l))))
      (≤-respʳ-≈ rearranged (log-bound m E t l Λ h 0≤m 0≤t 0≤E 0≤h hh E≤ l≤))
    where
    E≤ : (E * (1# + (m + m))) ≤ 1#
    E≤ = ≤-respˡ-≈ (*-comm _ E) (≤-respʳ-≈ GE (*-mono-≤-nonneg 0≤E (≤-respˡ-≈ (+-cong refl (sym mm≈)) Λ≤)))

    rearranged : ((h * t) + ((h * m) * Λ)) ≈ ((h + ((h * m) * Λ)) + (h * p))
    rearranged = trans (+-cong (*-cong refl t≈) refl)
      (solve 3 (λ h p k → h :* (con (+ 1) :+ p) :+ k := (h :+ k) :+ h :* p) refl h p ((h * m) * Λ))
