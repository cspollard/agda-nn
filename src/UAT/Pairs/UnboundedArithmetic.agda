{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The arithmetic of the unbounded nuisance
-- (Stats.Pairs.UnboundedContinuous), over an abstract ordered Heyting
-- field, so that qbs's signed values need not be unfolded.  With
-- b = 1/(2n+2), u = e^b and v = e^{-(2n+2)}:
--
--   halves        b + b ≤ 1/(n+1)
--   sum-square    u + v ≤ u u          shrinks   1 + u v ≤ u
--   twice-small   v + v ≤ 1
--   scales        for any x there are Y and r in [0 , 1] with r Y ≤ b
--                 and x + r Y ≤ Y
--   near-exponent, far-exponent   the two cases of e^{E + r d}
--   reached       a point within r R of T is T + r h with ∣h∣ ≤ R
--   above, below  ∣h∣ ≤ R: (T + h) c is at most its value at a corner
--
-- u enters only through 1 + b ≤ u, and v through v (1 + (2n+2)) ≤ 1.
-- scales and reached are abstract: unfolding the witnesses at qbs's signed
-- values exhausts the heap.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.UnboundedArithmetic
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-+; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper; ≤⇒0≤-; 0≤-⇒≤)
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; 0≤1/[1+]; 1/[1+]-⊗; 1/[1+]-anti; small-ℕ; 1/[1+]≤1)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; +-mono-≤; *-mono-<-pos)
import Data.Nat.Properties

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  -- c ≥ 0 and x ≤ y
  scale : ∀ {c x y} → 0# ≤ c → x ≤ y → (c * x) ≤ (c * y)
  scale {c} 0≤c x≤y = ≤-respˡ-≈ (*-comm _ c) (≤-respʳ-≈ (*-comm _ c) (*-mono-≤-nonneg 0≤c x≤y))

  add : ∀ {w x y z} → w ≤ x → y ≤ z → (w + y) ≤ (x + z)
  add {w} {x} {y} {z} p q = ≤-trans (+-mono-≤ y p)
    (≤-respˡ-≈ (+-comm y x) (≤-respʳ-≈ (+-comm z x) (+-mono-≤ x q)))

  0≤+ : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x + y)
  0≤+ p q = ≤-respˡ-≈ (+-identityˡ 0#) (add p q)

  0≤1 : 0# ≤ 1#
  0≤1 = <⇒≤ 0<1

  plus : ∀ {x y z} → (z - y) ≈ x → 0# ≤ x → y ≤ z
  plus e p = 0≤-⇒≤ (≤-respʳ-≈ (sym e) p)

  diff : ∀ {x y} → x ≤ y → 0# ≤ (y - x)
  diff = ≤⇒0≤-

  nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x * y)
  nonneg {x} {y} p q = ≤-respˡ-≈ (zeroʳ x) (scale p q)

  grow : ∀ {x y} → 0# ≤ y → x ≤ (x + y)
  grow {x} {y} p = plus (solve 2 (λ x y → (x :+ y) :- x := y) refl x y) p

------------------------------------------------------------------------
-- The constants

module _ (n : ℕ) where

  b : A
  b = 1/[1+ n ⊗ 1 ]

  steps : A
  steps = fromℕ (suc (n ⊗ 1))

  0≤b : 0# ≤ b
  0≤b = 0≤1/[1+] (n ⊗ 1)

  b≤1 : b ≤ 1#
  b≤1 = 1/[1+]≤1 (n ⊗ 1)

  halves : (b + b) ≤ 1/[1+ n ]
  halves = ≤-respˡ-≈ (trans (sym (1/[1+]-⊗ n 1)) double) ≤-refl
    where
    double : (fromℕ 2 * b) ≈ (b + b)
    double = trans (distribʳ b 1# (fromℕ 1)) (+-cong (*-identityˡ b)
      (trans (*-cong (+-identityʳ 1#) refl) (*-identityˡ b)))

  module _ {u v : A} (1+b≤u : (1# + b) ≤ u) (0≤v : 0# ≤ v) (small : (v * (1# + steps)) ≤ 1#) where

    private
      v1+b : (v * (1# + b)) ≤ b
      v1+b = ≤-respˡ-≈ undo (≤-respʳ-≈ (*-identityʳ b) (scale 0≤b small′))
        where
        small′ : ((v * (1# + b)) * steps) ≤ 1#
        small′ = ≤-respˡ-≈ (sym (trans
          (solve 3 (λ v b s → (v :* (con (+ 1) :+ b)) :* s := v :* (s :+ s :* b)) refl v b steps)
          (*-cong refl (trans (+-cong refl (1/[1+]-inverse (n ⊗ 1))) (+-comm steps 1#))))) small

        undo : (b * ((v * (1# + b)) * steps)) ≈ (v * (1# + b))
        undo = trans (solve 3 (λ b w s → b :* (w :* s) := w :* (s :* b)) refl b (v * (1# + b)) steps)
          (trans (*-cong refl (1/[1+]-inverse (n ⊗ 1))) (*-identityʳ (v * (1# + b))))

      v≤b : v ≤ b
      v≤b = ≤-trans (plus (solve 2 (λ v b → v :* (con (+ 1) :+ b) :- v := v :* b) refl v b) (nonneg 0≤v 0≤b)) v1+b

      v≤1 : v ≤ 1#
      v≤1 = ≤-trans v≤b b≤1

      1≤u : 1# ≤ u
      1≤u = ≤-trans (grow 0≤b) 1+b≤u

      0≤u : 0# ≤ u
      0≤u = ≤-trans 0≤1 1≤u

    sum-square : (u + v) ≤ (u * u)
    sum-square = ≤-trans (add ≤-refl (≤-trans v≤b (≤-respˡ-≈ (*-identityˡ b) (*-mono-≤-nonneg 0≤b 1≤u))))
      (≤-respˡ-≈ (solve 2 (λ u b → u :* (con (+ 1) :+ b) := u :+ u :* b) refl u b) (scale 0≤u 1+b≤u))

    shrinks : (1# + (u * v)) ≤ u
    shrinks = plus (solve 2 (λ u v → u :- (con (+ 1) :+ u :* v) := u :* (con (+ 1) :- v) :- con (+ 1)) refl u v)
      (diff (≤-trans first (*-mono-≤-nonneg (diff v≤1) 1+b≤u)))
      where
      first : 1# ≤ ((1# + b) * (1# - v))
      first = plus (solve 2 (λ v b → (con (+ 1) :+ b) :* (con (+ 1) :- v) :- con (+ 1) := b :- v :* (con (+ 1) :+ b)) refl v b)
        (diff v1+b)

    twice-small : (v + v) ≤ 1#
    twice-small = ≤-respʳ-≈ (trans (solve 1 (λ h → h :+ h := (con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* h) refl 1/[1+ 1 ])
        (1/[1+]-inverse 1))
      (add v≤½ v≤½)
      where
      v≤½ : v ≤ 1/[1+ 1 ]
      v≤½ = ≤-trans v≤b (1/[1+]-anti {1} {n ⊗ 1} (s≤s z≤n))

------------------------------------------------------------------------
-- The two scales

module _ (arch : IsArchimedean) (n : ℕ) where

  abstract
    scales : ∀ x → Σ[ Y ∈ A ] Σ[ m ∈ ℕ ] (((1/[1+ m ] * Y) ≤ b n) × ((x + (1/[1+ m ] * Y)) ≤ Y))
    scales x = fromℕ K + fromℕ K , m , small , ≤-respʳ-≈ refl (add x≤K (≤-trans small (≤-trans (b≤1 n) 1≤K)))
      where
      k K m : ℕ
      k = proj₁ (IsArchimedean.archimedean arch x)
      K = suc k
      m = (n ⊗ 1) ⊗ (K +ℕ K)

      x≤K : x ≤ fromℕ K
      x≤K = ≤-trans (<⇒≤ (proj₂ (IsArchimedean.archimedean arch x))) (fromℕ-mono-≤ (Data.Nat.Properties.n≤1+n k))

      1≤K : 1# ≤ fromℕ K
      1≤K = grow (0≤fromℕ k)

      small : (1/[1+ m ] * (fromℕ K + fromℕ K)) ≤ b n
      small = ≤-trans (scale (0≤1/[1+] m) (≤-respˡ-≈ (fromℕ-+ K K) (fromℕ-mono-≤ (Data.Nat.Properties.n≤1+n (K +ℕ K)))))
        (≤-respˡ-≈ (trans (sym (1/[1+]-⊗ (n ⊗ 1) (K +ℕ K))) (*-comm _ _)) ≤-refl)

------------------------------------------------------------------------
-- The exponent at T + r h is E + r d

near-exponent : ∀ {E r d Y β} → 0# ≤ r → d ≤ Y → (r * Y) ≤ β → (E + (r * d)) ≤ (β + E)
near-exponent {E} 0≤r d≤Y rY = ≤-respʳ-≈ (+-comm E _) (add ≤-refl (≤-trans (scale 0≤r d≤Y) rY))

far-exponent : ∀ {E r d Y x} → r ≤ 1# → Y ≤ d → (x + (r * Y)) ≤ Y → (E + (r * d)) ≤ ((- x) + (E + d))
far-exponent {E} {r} {d} {Y} {x} r≤1 Y≤d le = plus
  (solve 5 (λ E r d Y x → ((:- x) :+ (E :+ d)) :- (E :+ r :* d)
     := ((con (+ 1) :- r) :* d :- (con (+ 1) :- r) :* Y) :+ (Y :- (x :+ r :* Y))) refl E r d Y x)
  (0≤+ (diff (scale (diff r≤1) Y≤d)) (diff le))

------------------------------------------------------------------------
-- The box

-- the third point, T - (1 - r) h, is in the box too
opposite : ∀ {r h R} → 0# ≤ r → r ≤ 1# → ∣ h ∣ ≤ R → ∣ (r + (- 1#)) * h ∣ ≤ R
opposite {r} {h} {R} 0≤r r≤1 h≤R = ∣∣≤-intro
  (≤-trans (≤-respˡ-≈ (solve 2 (λ r h → (con (+ 1) :- r) :* (:- h) := (r :+ (:- con (+ 1))) :* h) refl r h) (scale 0≤t upper))
    (shrink R 0≤R))
  (≤-trans (≤-respˡ-≈ (solve 2 (λ r h → (con (+ 1) :- r) :* h := :- ((r :+ (:- con (+ 1))) :* h)) refl r h) (scale 0≤t lower))
    (shrink R 0≤R))
  where
  0≤t : 0# ≤ (1# - r)
  0≤t = diff r≤1

  lower : h ≤ R
  lower = ∣∣≤-lower h≤R

  upper : (- h) ≤ R
  upper = ∣∣≤-upper h≤R

  0≤R : 0# ≤ R
  0≤R = 0≤-⇒≤-half
    where
    two : 0# ≤ (R + R)
    two = ≤-respˡ-≈ (-‿inverseʳ h) (add lower upper)

    0≤-⇒≤-half : 0# ≤ R
    0≤-⇒≤-half = ≤-respˡ-≈ (zeroʳ 1/[1+ 1 ]) (≤-respʳ-≈ halve (scale (0≤1/[1+] 1) two))
      where
      halve : (1/[1+ 1 ] * (R + R)) ≈ R
      halve = trans (solve 2 (λ h R → h :* (R :+ R) := ((con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* h) :* R) refl 1/[1+ 1 ] R)
        (trans (*-cong (1/[1+]-inverse 1) refl) (*-identityˡ R))

  shrink : ∀ R → 0# ≤ R → ((1# - r) * R) ≤ R
  shrink R 0≤R = plus (solve 2 (λ r R → R :- (con (+ 1) :- r) :* R := r :* R) refl r R) (nonneg 0≤r 0≤R)

abstract
  reached : IsArchimedean → ∀ R → 0# < R → ∀ m → Σ[ δ ∈ ℕ ] (∀ Δ → ∣ Δ ∣ ≤ 1/[1+ δ ] →
    Σ[ h ∈ A ] ((∣ h ∣ ≤ R) × ((1/[1+ m ] * h) ≈ Δ)))
  reached arch R 0<R m = proj₁ found , λ Δ near → M * Δ , bound Δ (≤-trans near (proj₂ found)) , unit Δ
    where
    M : A
    M = fromℕ (suc m)

    unit : ∀ t → (1/[1+ m ] * (M * t)) ≈ t
    unit t = trans (solve 3 (λ i M t → i :* (M :* t) := (M :* i) :* t) refl 1/[1+ m ] M t)
      (trans (*-cong (1/[1+]-inverse m) refl) (*-identityˡ t))

    found : Σ[ δ ∈ ℕ ] (1/[1+ δ ] ≤ (1/[1+ m ] * R))
    found = small-ℕ arch (<-respˡ-≈ (zeroˡ 1/[1+ m ]) (<-respʳ-≈ (*-comm R 1/[1+ m ])
      (*-mono-<-pos {0#} {R} {1/[1+ m ]} (0<1/[1+] m) 0<R)))

    bound : ∀ Δ → ∣ Δ ∣ ≤ (1/[1+ m ] * R) → ∣ M * Δ ∣ ≤ R
    bound Δ le = ∣∣≤-intro
      (≤-respʳ-≈ back (scale 0≤M (∣∣≤-lower le)))
      (≤-respˡ-≈ (solve 2 (λ M t → M :* (:- t) := :- (M :* t)) refl M Δ) (≤-respʳ-≈ back (scale 0≤M (∣∣≤-upper le))))
      where
      0≤M : 0# ≤ M
      0≤M = 0≤fromℕ (suc m)

      back : (M * (1/[1+ m ] * R)) ≈ R
      back = trans (sym (*-assoc M 1/[1+ m ] R)) (trans (*-cong (1/[1+]-inverse m) refl) (*-identityˡ R))

above : ∀ {c T h R} → 0# ≤ c → ∣ h ∣ ≤ R → ((T + h) * c) ≤ ((T + R) * c)
above 0≤c h≤R = *-mono-≤-nonneg 0≤c (add ≤-refl (∣∣≤-lower h≤R))

below : ∀ {c T h R} → c ≤ 0# → ∣ h ∣ ≤ R → ((T + h) * c) ≤ ((T + (- R)) * c)
below {c} {T} {h} {R} c≤0 h≤R = plus
  (solve 4 (λ c T h R → (T :+ (:- R)) :* c :- (T :+ h) :* c := (con (+ 0) :- c) :* (R :- (:- h))) refl c T h R)
  (nonneg (diff c≤0) (diff (∣∣≤-upper h≤R)))
