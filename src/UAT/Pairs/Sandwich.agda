{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The mean KL divergence lies between two bounds: the proofs of
-- UAT.Pairs.SandwichStatements.
--
--   jensen     exp f ≤ U at each point gives exp (E f) ≤ E U: exp lies above
--              its tangent at E f, so exp (E f) (1 + f − E f) ≤ U; take means
--   upper      jensen for 2 h Z and for − 2 h X, multiplied
--   between    exp reflects the order
--   better     between, twice
--   efficient  0 ≤ E (r − s)² = E r² − E s², for r = a − Σ Kⱼ bⱼ
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Sandwich
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Level using (Level)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤;
  *-mono-≤-nonneg; square-nonneg; 0<⇒#0; _⁻¹[_]; ⁻¹-inverse)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.FloorStatements F L using (Gap)
open import UAT.Pairs.Floor F L using (total-cong; total-zero; total-*ˡ)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (module Means)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.SandwichStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  variable
    w : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

private
  halve : ∀ {x y} → (x + x) ≤ (y + y) → x ≤ y
  halve {x} {y} le y<x = le (<-trans (+-mono-< y y<x) (<-respˡ-≈ (+-comm y x) (<-respʳ-≈ refl (+-mono-< x y<x))))

  *-mono : ∀ {x x′ y y′} → 0# ≤ y → 0# ≤ x′ → x ≤ x′ → y ≤ y′ → (x * y) ≤ (x′ * y′)
  *-mono 0≤y 0≤x′ p q = ≤-trans (*-mono-≤-nonneg 0≤y p) (*-monoˡ 0≤x′ q)

  ½ : A
  ½ = 1/[1+ 1 ]

  half : ∀ x → ((x * ½) + (x * ½)) ≈ x
  half x = trans (sym (distribˡ x ½ ½)) (trans (*-cong refl two) (*-identityʳ x))
    where
    two : (½ + ½) ≈ 1#
    two = trans (+-cong (sym (*-identityˡ ½)) (sym (*-identityˡ ½))) (trans (sym (distribʳ ½ 1# 1#))
      (trans (*-cong (+-cong refl (sym (+-identityʳ 1#))) refl) (1/[1+]-inverse 1)))

------------------------------------------------------------------------
-- exp at any point (UAT.Pairs.Smooth has it for values ≥ 0 only)

module Exponential {exp : Op₁ A} (X : Exp exp) where

  open Exp X

  0≤exp : ∀ x → 0# ≤ exp x
  0≤exp x = ≤-respʳ-≈ (trans (sym (exp-+ _ _)) (exp-cong (half x))) (square-nonneg (exp (x * ½)))

  1≤exp0 : 1# ≤ exp 0#
  1≤exp0 = ≤-respˡ-≈ (+-identityʳ 1#) (above 0#)

  -- exp x · exp (y − x) = exp y
  shift : ∀ x y → (exp x * exp (y - x)) ≈ exp y
  shift x y = trans (sym (exp-+ x (y - x))) (exp-cong (solve 2 (λ x y → x :+ (y :+ (:- x)) := y) refl x y))

  tangent : ∀ x y → (exp x * (1# + (y - x))) ≤ exp y
  tangent x y = ≤-respʳ-≈ (shift x y) (*-monoˡ (0≤exp x) (above (y - x)))

  exp0 : exp 0# ≈ 1#
  exp0 = trans (sym (*-identityʳ e)) (trans (*-cong refl (sym (⁻¹-inverse e#0)))
    (trans (sym (*-assoc e e i)) (trans (*-cong (sym idem) refl) (⁻¹-inverse e#0))))
    where
    e : A
    e = exp 0#
    e#0 = 0<⇒#0 (<-≤-trans 0<1 1≤exp0)
    i : A
    i = e ⁻¹[ e#0 ]
    idem : e ≈ (e * e)
    idem = trans (exp-cong (sym (+-identityˡ 0#))) (exp-+ 0# 0#)

  inverse : ∀ x → (exp x * exp (- x)) ≈ 1#
  inverse x = trans (sym (exp-+ x (- x))) (trans (exp-cong (-‿inverseʳ x)) exp0)

  -- if y < x then 1 < 1 + (x − y) ≤ exp x · exp (− y) ≤ 1
  reflects : ∀ {x y} → exp x ≤ exp y → x ≤ y
  reflects {x} {y} le y<x = ≤-trans (above (x - y)) small
    (<-respˡ-≈ (+-identityʳ 1#) (<-respˡ-≈ (+-comm 0# 1#) (<-respʳ-≈ (+-comm (x - y) 1#)
      (+-mono-< 1# (Equivalence.to y<x⇔0<x-y y<x)))))
    where
    small : exp (x - y) ≤ 1#
    small = ≤-respˡ-≈ (sym (exp-+ x (- y))) (≤-respʳ-≈ (inverse y) (*-mono-≤-nonneg (0≤exp (- y)) le))

------------------------------------------------------------------------
-- The bounds

module _ (exp : Op₁ A) {Ω : Set w} (E : Expectation Ω) where

  open Expectation E
  open Means E using (mean-cong; ok-neg; mean-neg)
  private
    open module Fields (P : Posterior exp E) = Posterior P

  jensen : Exp exp → ∀ {f U} → Ok f → Ok U → (∀ ω → exp (f ω) ≤ U ω) → exp (mean f) ≤ mean U
  jensen X {f} {U} okf okU le = ≤-respˡ-≈ value (mean-mono (ok-+ (ok-* p okf) (ok-const q)) okU
    (λ ω → ≤-respˡ-≈ (line (f ω)) (≤-trans (tangent (mean f) (f ω)) (le ω))))
    where
    open Exponential X
    p q : A
    p = exp (mean f)
    q = p * (1# - mean f)
    line : ∀ x → (p * (1# + (x - mean f))) ≈ ((p * x) + q)
    line x = solve 4 (λ p o x m → p :* (o :+ (x :+ (:- m))) := (p :* x) :+ (p :* (o :+ (:- m)))) refl p 1# x (mean f)
    value : mean (λ ω → (p * f ω) + q) ≈ p
    value = trans (mean-+ (ok-* p okf) (ok-const q)) (trans (+-cong (mean-* p okf) (mean-const q))
      (trans (solve 3 (λ p o m → (p :* m) :+ (p :* (o :+ (:- m))) := p :* o) refl p 1# (mean f)) (*-identityʳ p)))

  module Bounds (X : Exp exp) where

    open Exp X
    open Exponential X public

    wide : ∀ P → exp (mean (h P) + mean (h P)) ≤ mean (spread P)
    wide P = ≤-respˡ-≈ (exp-cong (mean-+ (ok-h P) (ok-h P)))
      (jensen X (ok-+ (ok-h P) (ok-h P)) (ok-spread P) (widest P))

    sharp : ∀ P → exp (- (mean (h P) + mean (h P))) ≤ mean (info P)
    sharp P = ≤-respˡ-≈ (exp-cong (trans (mean-neg ok2) (-‿cong (mean-+ (ok-h P) (ok-h P)))))
      (jensen X (ok-neg ok2) (ok-info P) (sharpest P))
      where
      ok2 = ok-+ (ok-h P) (ok-h P)

    -- 2 E h Q − 2 E h P, for any two posteriors
    apart : ∀ P Q {x} → x ≈ ((- (mean (h P) + mean (h P))) + (mean (h Q) + mean (h Q))) →
      exp x ≤ (mean (info P) * mean (spread Q))
    apart P Q e = ≤-respˡ-≈ (sym (trans (exp-cong e) (exp-+ _ _)))
      (*-mono (0≤exp _) (≤-trans (0≤exp _) (sharp P)) (sharp P) (wide Q))

  upper : Upper exp E
  upper X P Q = Bounds.apart X P Q
    (solve 2 (λ p q → (q :+ (:- p)) :+ (q :+ (:- p)) := (:- (p :+ p)) :+ (q :+ q)) refl (mean (h P)) (mean (h Q)))

  lower : Lower exp E
  lower X P Q = Bounds.apart X Q P
    (solve 2 (λ p q → :- ((q :+ (:- p)) :+ (q :+ (:- p))) := (:- (q :+ q)) :+ (p :+ p)) refl (mean (h P)) (mean (h Q)))

  excess-nonneg : ExcessNonneg exp E
  excess-nonneg X S P ex = halve (≤-respˡ-≈ (sym (+-identityˡ 0#))
    (reflects (≤-respʳ-≈ (sym ex) (apart P P (sym (-‿inverseˡ _))))))
    where open Bounds X

  between : Between exp E
  between X P Q g S Ŝ gap exP exQ = halve below , halve (reflects (≤-respʳ-≈ top (upper X P Q)))
    where
    open Exp X
    open Bounds X
    v u i j D : A
    v = mean (spread P)
    u = mean (spread Q)
    i = mean (info P)
    j = mean (info Q)
    D = loss exp E P Q
    top : (i * u) ≈ exp ((g + S) + (g + S))
    top = trans (*-cong refl (sym gap)) (trans (solve 3 (λ i e v → i :* (e :* v) := e :* (i :* v)) refl i (exp (g + g)) v)
      (trans (*-cong refl (sym exP)) (trans (sym (exp-+ _ _))
        (exp-cong (solve 2 (λ g s → (g :+ g) :+ (s :+ s) := (g :+ s) :+ (g :+ s)) refl g S)))))
    bottom : (j * v) ≈ exp ((Ŝ + Ŝ) + (- (g + g)))
    bottom = sym (trans (exp-+ _ _) (trans (*-cong (trans exQ (*-cong refl (sym gap))) refl)
      (trans (solve 4 (λ j e v f → (j :* (e :* v)) :* f := (j :* v) :* (e :* f)) refl j (exp (g + g)) v (exp (- (g + g))))
        (trans (*-cong refl (inverse (g + g))) (*-identityʳ _)))))
    negated : (- (D + D)) ≤ ((Ŝ + Ŝ) + (- (g + g)))
    negated = reflects (≤-respʳ-≈ bottom (lower X P Q))
    below : ((g - Ŝ) + (g - Ŝ)) ≤ (D + D)
    below = ≤-respˡ-≈ (solve 3 (λ g s d → (:- (d :+ d)) :+ ((d :+ d) :+ ((g :+ (:- s)) :+ (g :+ (:- s)))) :=
        (g :+ (:- s)) :+ (g :+ (:- s))) refl g Ŝ D)
      (≤-respʳ-≈ (solve 3 (λ g s d → ((s :+ s) :+ (:- (g :+ g))) :+ ((d :+ d) :+ ((g :+ (:- s)) :+ (g :+ (:- s)))) :=
        d :+ d) refl g Ŝ D) (+-mono-≤ _ negated))

  better : Better exp E
  better X P Q₁ Q₂ g₁ g₂ S S₁ S₂ gap₁ gap₂ ex ex₁ ex₂ e₁ e₂ lt =
    ≤-<-trans (+-mono-≤ e₁ (proj₂ (between X P Q₁ g₁ S S₁ gap₁ ex ex₁)))
      (<-≤-trans lt (+-mono-≤ e₂ (proj₁ (between X P Q₂ g₂ S S₂ gap₂ ex ex₂))))

------------------------------------------------------------------------
-- The marginal score

module _ {Ω : Set w} (E : Expectation Ω) (n : ℕ) (s a′ : Ω → A) (b : Fin n → Ω → A) where

  open Expectation E
  open Means E

  efficient : Efficient E n s a′ b
  efficient K okss oksa oksb okrr esa esb = ≤-respˡ-≈ (+-identityˡ _) (≤-respʳ-≈ close
      (+-mono-≤ (mean (λ ω → s ω * s ω)) nonneg))
    where
    r : Ω → A
    r ω = a′ ω - total n (λ j → K j * b j ω)
    m : A
    m = mean (λ ω → s ω * s ω)
    lin : Ω → A
    lin ω = total n (λ j → K j * (s ω * b j ω))
    ok-lin : Ok lin
    ok-lin = ok-total n (λ j → ok-* (K j) (oksb j))
    mean-lin : mean lin ≈ 0#
    mean-lin = trans (mean-total n (λ j → ok-* (K j) (oksb j)))
      (total-zero n (λ j → trans (mean-* (K j) (oksb j)) (trans (*-cong refl (esb j)) (zeroʳ (K j)))))
    sr : ∀ ω → (s ω * r ω) ≈ ((s ω * a′ ω) + (- lin ω))
    sr ω = trans (solve 3 (λ s a t → s :* (a :+ (:- t)) := (s :* a) :+ (:- (s :* t))) refl (s ω) (a′ ω) _)
      (+-cong refl (-‿cong (trans (sym (total-*ˡ n (s ω) _))
        (total-cong n (λ j → solve 3 (λ s k b → s :* (k :* b) := k :* (s :* b)) refl (s ω) (K j) (b j ω))))))
    ok-sr : Ok (λ ω → s ω * r ω)
    ok-sr = ok-cong (λ ω → sym (sr ω)) (ok-+ oksa (ok-neg ok-lin))
    mean-sr : mean (λ ω → s ω * r ω) ≈ m
    mean-sr = trans (mean-cong ok-sr sr) (trans (mean-+ oksa (ok-neg ok-lin))
      (trans (+-cong esa (trans (mean-neg ok-lin) (-‿cong mean-lin)))
        (trans (+-cong refl (trans (sym (+-identityˡ _)) (-‿inverseʳ 0#))) (+-identityʳ m))))
    square : ∀ ω → ((r ω + (- s ω)) * (r ω + (- s ω))) ≈
      ((r ω * r ω) + ((s ω * s ω) + (- ((s ω * r ω) + (s ω * r ω)))))
    square ω = solve 2 (λ r s → (r :+ (:- s)) :* (r :+ (:- s)) := (r :* r) :+ ((s :* s) :+ (:- ((s :* r) :+ (s :* r)))))
      refl (r ω) (s ω)
    ok2 = ok-+ ok-sr ok-sr
    ok-rest = ok-+ okss (ok-neg ok2)
    nonneg : 0# ≤ (mean (λ ω → r ω * r ω) + (m + (- (m + m))))
    nonneg = ≤-respʳ-≈ (trans (mean-+ okrr ok-rest) (+-cong refl (trans (mean-+ okss (ok-neg ok2))
        (+-cong refl (trans (mean-neg ok2) (-‿cong (trans (mean-+ ok-sr ok-sr) (+-cong mean-sr mean-sr))))))))
      (mean-nonneg (ok-+ okrr ok-rest) (λ ω → ≤-respʳ-≈ (square ω) (square-nonneg _)))
    close : ((mean (λ ω → r ω * r ω) + (m + (- (m + m)))) + m) ≈ mean (λ ω → r ω * r ω)
    close = solve 2 (λ x m → (x :+ (m :+ (:- (m :+ m)))) :+ m := x) refl _ m
