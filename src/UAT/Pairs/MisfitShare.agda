{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The share that one set of outputs φ misses, at one truth and at every
-- truth: the proofs of Share, Cells and EveryTruth of
-- UAT.Pairs.MisfitStatements.
--
--   share        the fits are the best linear functions of φ, so their
--                residual has energy at most that of the Close weight,
--                εε ∣z∣² = ρ (ι ∣z∣²) ≤ ρ (energy of the score)
--   add-square   a² ≤ p q and b² ≤ r u give (a + b)² ≤ (p + r)(q + u),
--                without roots
--   dot-cauchy   Cauchy–Schwarz for finite sums, by add-square
--   cells        the centres of the cells are a weight for φ
--   every-truth  FloorConstant, with its share from share
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.MisfitShare
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤;
  *-mono-≤-nonneg; square-nonneg; 0<+0≤)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.FloorStatements F L
open import UAT.Pairs.Floor F L
open import UAT.Pairs.FloorVariance F L using (floor-constant)
open import UAT.Pairs.MisfitStatements F L
import UAT.Pairs.GaussianStatements F L as G
open G using (dot)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- Order

private
  *-monoˡ : ∀ {x y c} → 0# ≤ c → x ≤ y → (c * x) ≤ (c * y)
  *-monoˡ {x} {y} {c} 0≤c h = ≤-respˡ-≈ (*-comm x c) (≤-respʳ-≈ (*-comm y c) (*-mono-≤-nonneg 0≤c h))

  ≤-by : ∀ {x y d} → 0# ≤ d → (x + d) ≈ y → x ≤ y
  ≤-by {x} h e = ≤-respˡ-≈ (+-identityʳ x) (≤-respʳ-≈ e (+-mono-≤ˡ x h))

  -- y − x
  0≤- : ∀ {x y} → x ≤ y → 0# ≤ (y - x)
  0≤- {x} h = ≤-respˡ-≈ (-‿inverseʳ x) (+-mono-≤ (- x) h)

  add-back : ∀ x y → (x + (y - x)) ≈ y
  add-back x y = trans (solve 2 (λ x y → x :+ (y :+ (:- x)) := y :+ (x :+ (:- x))) refl x y)
    (trans (+-cong refl (-‿inverseʳ x)) (+-identityʳ y))

  -- a root of an inequality between squares, the right one not negative
  root-≤ : ∀ {c m} → 0# ≤ m → (c * c) ≤ (m * m) → c ≤ m
  root-≤ {c} {m} 0≤m h m<c = h (Equivalence.from y<x⇔0<x-y
    (<-respʳ-≈ value (*-pos 0<d (0<+0≤ 0<c 0≤m))))
    where
    0<d : 0# < (c - m)
    0<d = Equivalence.to y<x⇔0<x-y m<c
    0<c : 0# < c
    0<c = <-respʳ-≈ (trans (+-comm _ _) (add-back m c)) (0<+0≤ 0<d 0≤m)
    value : ((c - m) * (c + m)) ≈ ((c * c) - (m * m))
    value = solve 2 (λ c m → (c :+ (:- m)) :* (c :+ m) := (c :* c) :+ (:- (m :* m))) refl c m

------------------------------------------------------------------------
-- Cauchy–Schwarz for finite sums

  add-square : ∀ {a b p q r u} → 0# ≤ p → 0# ≤ q → 0# ≤ r → 0# ≤ u →
    (a * a) ≤ (p * q) → (b * b) ≤ (r * u) → ((a + b) * (a + b)) ≤ ((p + r) * (q + u))
  add-square {a} {b} {p} {q} {r} {u} 0≤p 0≤q 0≤r 0≤u ha hb =
    ≤-respˡ-≈ (sym lhs) (≤-respʳ-≈ (sym rhs) (+-mono-≤-≤ (+-mono-≤-≤ ha hb) cross))
    where
    c m : A
    c = (a * b) + (a * b)
    m = (p * u) + (r * q)
    0≤m : 0# ≤ m
    0≤m = 0≤+ (0≤* 0≤p 0≤u) (0≤* 0≤r 0≤q)
    four : A → A
    four x = (x + x) + (x + x)
    prod : ((a * a) * (b * b)) ≤ ((p * q) * (r * u))
    prod = ≤-trans (*-monoˡ (square-nonneg a) hb)
      (≤-respˡ-≈ (*-comm _ _) (≤-respʳ-≈ (*-comm _ _) (*-monoˡ (0≤* 0≤r 0≤u) ha)))
    cc : (c * c) ≈ four ((a * a) * (b * b))
    cc = solve 2 (λ a b → (a :* b :+ a :* b) :* (a :* b :+ a :* b) :=
      (((a :* a) :* (b :* b) :+ (a :* a) :* (b :* b)) :+ ((a :* a) :* (b :* b) :+ (a :* a) :* (b :* b)))) refl a b
    mm : (four ((p * q) * (r * u)) + (((p * u) - (r * q)) * ((p * u) - (r * q)))) ≈ (m * m)
    mm = solve 4 (λ p q r u →
      ((((p :* q) :* (r :* u) :+ (p :* q) :* (r :* u)) :+ ((p :* q) :* (r :* u) :+ (p :* q) :* (r :* u)))
        :+ ((p :* u) :+ (:- (r :* q))) :* ((p :* u) :+ (:- (r :* q))))
      := ((p :* u) :+ (r :* q)) :* ((p :* u) :+ (r :* q))) refl p q r u
    cross : c ≤ m
    cross = root-≤ 0≤m (≤-respˡ-≈ (sym cc)
      (≤-trans (+-mono-≤-≤ (+-mono-≤-≤ prod prod) (+-mono-≤-≤ prod prod))
        (≤-by (square-nonneg ((p * u) - (r * q))) mm)))
    lhs : ((a + b) * (a + b)) ≈ (((a * a) + (b * b)) + c)
    lhs = solve 2 (λ a b → (a :+ b) :* (a :+ b) := (a :* a :+ b :* b) :+ (a :* b :+ a :* b)) refl a b
    rhs : ((p + r) * (q + u)) ≈ (((p * q) + (r * u)) + m)
    rhs = solve 4 (λ p q r u → (p :+ r) :* (q :+ u) := (p :* q :+ r :* u) :+ (p :* u :+ r :* q)) refl p q r u

  dot-nonneg : ∀ k (x : Fin k → A) → 0# ≤ dot k x x
  dot-nonneg k x = total-nonneg k (λ i → square-nonneg (x i))

  dot-cauchy : ∀ k (x d : Fin k → A) → (dot k x d * dot k x d) ≤ (dot k x x * dot k d d)
  dot-cauchy zero    x d = ≤-reflexive refl
  dot-cauchy (suc k) x d = add-square (square-nonneg (x zero)) (square-nonneg (d zero))
    (dot-nonneg k (x ∘ suc)) (dot-nonneg k (d ∘ suc))
    (≤-reflexive (solve 2 (λ x d → (x :* d) :* (x :* d) := (x :* x) :* (d :* d)) refl (x zero) (d zero)))
    (dot-cauchy k (x ∘ suc) (d ∘ suc))

  dot-minus : ∀ k (x s c : Fin k → A) → dot k x (λ i → s i - c i) ≈ (dot k x s - dot k x c)
  dot-minus zero    x s c = sym (-‿inverseʳ 0#)
  dot-minus (suc k) x s c = trans (+-cong refl (dot-minus k (x ∘ suc) (s ∘ suc) (c ∘ suc)))
    (solve 5 (λ x s c S C → x :* (s :+ (:- c)) :+ (S :+ (:- C)) := (x :* s :+ S) :+ (:- (x :* c :+ C))) refl
      (x zero) (s zero) (c zero) _ _)

------------------------------------------------------------------------
-- The statements

share : ∀ {R} (law : Law R) k n {l} (φ : Fin l → Fin R → A) → Share law k n φ
share law k n φ M εε ι ρ 0≤ρ ρι≈εε close informative x y =
  ≤-trans
    (best law φ {f = λ r → along law x T̂ r + along law y Û r} {g = λ r → along law x T r + along law y U r}
      {h = along law w φ} linear orth (w , λ _ → refl))
    (≤-trans (proj₂ (close x y))
      (≤-respˡ-≈ (trans (sym (*-assoc ρ ι _)) (*-cong ρι≈εε refl)) (*-monoˡ 0≤ρ (informative x y))))
  where
  open Model M
  w = proj₁ (close x y)
  linear : Linear law φ (λ r → along law x T̂ r + along law y Û r)
  linear = linear-+ law φ {f = along law x T̂} {g = along law y Û} (fit-linear law φ fitT x) (fit-linear law φ fitU y)
  orth : Orth law φ (λ r → (along law x T r + along law y U r) - (along law x T̂ r + along law y Û r))
  orth = orth-resp law φ
    {e = λ r → (along law x T r - along law x T̂ r) + (along law y U r - along law y Û r)}
    (λ r → solve 4 (λ a b c d → (a :+ b) :+ (:- (c :+ d)) := (a :+ (:- c)) :+ (b :+ (:- d))) refl
      (along law x T r) (along law y U r) (along law x T̂ r) (along law y Û r))
    (orth-+ law φ {e = λ r → along law x T r - along law x T̂ r}
      {e′ = λ r → along law y U r - along law y Û r}
      (residual-orth law φ fitT x) (residual-orth law φ fitU y))

cells : ∀ {R} (law : Law R) k n {l} (φ : Fin l → Fin R → A) → Cells law k n φ
cells {R} law k n {l} φ cell oneHot T U cT cU εε near x y =
  weight , ≤-by (mean-nonneg law (λ r → 0≤- (bound r)))
    (trans (sym (mean-+ law _ _)) (trans (mean-cong law (λ r → add-back _ _)) (mean-const law _)))
  where
  weight : Fin l → A
  weight c = dot k x (cT c) + dot n y (cU c)
  size : A
  size = dot k x x + dot n y y
  bound : ∀ r → let z = (along law x T r + along law y U r) - along law weight φ r in (z * z) ≤ (εε * size)
  bound r = ≤-respˡ-≈ (sym (*-cong diff diff))
    (≤-trans (add-square (dot-nonneg k x) (dot-nonneg k dT) (dot-nonneg n y) (dot-nonneg n dU)
        (dot-cauchy k x dT) (dot-cauchy n y dU))
      (≤-respʳ-≈ (*-comm size εε)
        (*-monoˡ (0≤+ (dot-nonneg k x) (dot-nonneg n y)) (near r))))
    where
    dT : Fin k → A
    dT i = T i r - cT (cell r) i
    dU : Fin n → A
    dU j = U j r - cU (cell r) j
    diff : ((along law x T r + along law y U r) - along law weight φ r) ≈ (dot k x dT + dot n y dU)
    diff = trans (+-cong refl (-‿cong (oneHot weight r)))
      (trans (solve 4 (λ a b c d → (a :+ b) :+ (:- (c :+ d)) := (a :+ (:- c)) :+ (b :+ (:- d))) refl
          (along law x T r) (along law y U r) (dot k x (cT (cell r))) (dot n y (cU (cell r))))
        (sym (+-cong (dot-minus k x (λ i → T i r) (cT (cell r))) (dot-minus n y (λ j → U j r) (cU (cell r))))))

every-truth : ∀ {w} {𝒯 : Set w} {R} (law : 𝒯 → Law R) k n {l} (φ : Fin l → Fin R → A) →
  EveryTruth law k n φ
every-truth law k n φ M εε ι ρ 0≤ρ ρ<1 ρι≈εε close informative t =
  floor-constant (law t) k n φ (M t) ρ 0≤ρ ρ<1
    (share (law t) k n φ (M t) εε ι ρ 0≤ρ ρι≈εε (close t) (informative t))
