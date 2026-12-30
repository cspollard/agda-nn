{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- When is a rival better than PAIRS?  (UAT.md, B32 d, h, i and j; goal 3): the proofs of
-- UAT.Pairs.RivalsStatements.
--
--   exactly      two strict inequalities with the same difference hold together:
--                end-to-end and lines
--   crossing     the difference times the cost c > 0 is the other difference
--   mean-order   means are linear and monotone, and star ≤ best
--   chance       with d = l₂ − l₁ and m = E d, δ² χ ≤ (d − m)² in each run: where
--                l₂ ≤ l₁, d ≤ 0, so m − d ≥ m ≥ δ
--   apart        E d² − (E d)², with E l₁ l₂ = E l₁ E l₂
--   budget       with c₁ i₁ = c₂ i₂ = 1 and (c₁ + c₂) i = 1, the excess over (x + y)² i is
--   best-split   i i₁ i₂ (c₂ x − c₁ y)²
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Rivals
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (module Equivalence)
open import Level using (Level)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-reflects-≤;
  *-mono-≤-nonneg; square-nonneg; x<y⇔0<y-x; *-mono-<-pos; *-reflects-<-pos; 0<*⇒0<ʳ)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.Floor F L using (0≤+; 0≤*)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; ≤-addʳ)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (module Means)
open import UAT.Pairs.FeatureStatements F L using (sq; Square; Products)
open import UAT.Pairs.Feature F L using (square-−)
open import UAT.Pairs.RivalsStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  variable
    v : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- Strict inequalities

private
  positive : ∀ {x y} → x < y → 0# < (y - x)
  positive = Equivalence.to x<y⇔0<y-x

  less : ∀ {x y} → 0# < (y - x) → x < y
  less = Equivalence.from x<y⇔0<y-x

  exactly : ∀ {x y z w} → (y - x) ≈ (w - z) → Exactly (x < y) (z < w)
  exactly e = (λ h → less (<-respʳ-≈ e (positive h))) , (λ h → less (<-respʳ-≈ (sym e) (positive h)))

------------------------------------------------------------------------
-- One run

remains : Remains
remains l star eE le split = +-reflects-≤ star
  (≤-respˡ-≈ (sym (+-identityˡ star)) (≤-respʳ-≈ (trans split (+-comm star eE)) le))

end-to-end : EndToEnd
end-to-end l₁ best eN l₂ star eE split₁ split₂ =
  exactly (trans (+-cong split₂ (-‿cong split₁)) (eq best eN star eE))
  where
  eq : ∀ b n s e → ((s + e) - (b + n)) ≈ (e - ((b - s) + n))
  eq = solve 4 (λ b n s e → (s :+ e) :+ (:- (b :+ n)) := e :+ (:- ((b :+ (:- s)) :+ n))) refl

------------------------------------------------------------------------
-- Over runs

module _ {Ω : Set v} (E : Expectation Ω) where

  open Expectation E
  open Means E

  mean-order : MeanOrder E
  mean-order l₁ best eN l₂ star eE budget ok₁ okN okE split₁ split₂ star≤ within = better , worse
    where
    ok₂ : Ok l₂
    ok₂ = ok-cong (λ r → sym (split₂ r)) (ok-+ (ok-const star) okE)
    mean₂ : mean l₂ ≈ (star + mean eE)
    mean₂ = trans (mean-cong ok₂ split₂) (mean-sum (ok-const star) okE (mean-const star) refl)
    better : (mean eN + budget) < (star + mean eE) → mean l₁ < mean l₂
    better h = <-respʳ-≈ (sym mean₂) (≤-<-trans within h)
    low : (star + mean eN) ≤ mean l₁
    low = ≤-respˡ-≈ (mean-sum (ok-const star) okN (mean-const star) refl)
      (mean-mono (ok-+ (ok-const star) okN) ok₁ (λ r →
        ≤-respʳ-≈ (sym (split₁ r)) (+-mono-≤ (eN r) (star≤ r))))
    worse : mean eE ≤ mean eN → mean l₂ ≤ mean l₁
    worse h = ≤-respˡ-≈ (sym mean₂) (≤-trans (+-mono-≤ˡ star h) low)

  chance : Chance E
  chance prods l₁ l₂ sq₁ sq₂ δ 0≤δ δ≤ χ okχ cases =
    ≤-respˡ-≈ (mean-* (sq δ) okχ) (≤-respʳ-≈ (sym (var-centred okd okd²))
      (mean-mono (ok-* (sq δ) okχ) (ok-centred okd okd²) pointwise))
    where
    d : Ω → A
    d r = l₂ r - l₁ r
    square-d : Square E d
    square-d = square-− E prods sq₂ sq₁
    okd = proj₁ square-d
    okd² = proj₂ square-d
    mean-d : mean d ≈ (mean l₂ - mean l₁)
    mean-d = mean-sum (proj₁ sq₂) (ok-neg (proj₁ sq₁)) refl (mean-neg (proj₁ sq₁))
    δ≤m : δ ≤ mean d
    δ≤m = ≤-respʳ-≈ (sym mean-d) δ≤
    swap : ∀ x y → ((x + (- y)) * (x + (- y))) ≈ ((y + (- x)) * (y + (- x)))
    swap = solve 2 (λ x y → (x :+ (:- y)) :* (x :+ (:- y)) := (y :+ (:- x)) :* (y :+ (:- x))) refl
    pointwise : ∀ r → (sq δ * χ r) ≤ sq (d r - mean d)
    pointwise r = go (cases r)
      where
      go : _ → (sq δ * χ r) ≤ sq (d r - mean d)
      go (inj₁ χ≤0) = ≤-trans (≤-respʳ-≈ (zeroʳ (sq δ)) (*-monoˡ (square-nonneg δ) χ≤0))
        (square-nonneg (d r - mean d))
      go (inj₂ (χ≤1 , lost)) =
        ≤-trans (≤-respʳ-≈ (*-identityʳ (sq δ)) (*-monoˡ (square-nonneg δ) χ≤1))
          (≤-respʳ-≈ (swap (mean d) (d r))
            (≤-trans (*-monoˡ 0≤δ δ≤far) (*-mono-≤-nonneg (≤-trans 0≤δ δ≤far) δ≤far)))
        where
        d≤0 : d r ≤ 0#
        d≤0 = ≤-respʳ-≈ (-‿inverseʳ (l₁ r)) (+-mono-≤ (- l₁ r) lost)
        flip : (d r + (mean d - d r)) ≈ mean d
        flip = solve 2 (λ x m → x :+ (m :+ (:- x)) := m) refl (d r) (mean d)
        δ≤far : δ ≤ (mean d - d r)
        δ≤far = ≤-trans δ≤m (≤-respˡ-≈ flip
          (≤-respʳ-≈ (+-identityˡ _) (+-mono-≤ (mean d - d r) d≤0)))

  apart : Apart E
  apart prods l₁ l₂ sq₁ sq₂ independent =
    trans (+-cong mean-d² (-‿cong (*-cong mean-d mean-d))) (gather _ _ _ _)
    where
    p : Ω → A
    p r = l₁ r * l₂ r
    okp : Ok p
    okp = prods l₁ l₂ sq₁ sq₂
    ok-cross : Ok (λ r → - (p r + p r))
    ok-cross = ok-neg (ok-+ okp okp)
    square-d : Square E (λ r → l₂ r - l₁ r)
    square-d = square-− E prods sq₂ sq₁
    opened : ∀ x y → ((y + (- x)) * (y + (- x))) ≈ ((y * y) + ((x * x) + (- ((x * y) + (x * y)))))
    opened = solve 2 (λ x y → (y :+ (:- x)) :* (y :+ (:- x)) :=
      (y :* y) :+ ((x :* x) :+ (:- ((x :* y) :+ (x :* y))))) refl
    mean-d² : mean (λ r → sq (l₂ r - l₁ r)) ≈ (mean (λ r → sq (l₂ r)) + (mean (λ r → sq (l₁ r)) +
      (- ((mean l₁ * mean l₂) + (mean l₁ * mean l₂)))))
    mean-d² = trans (mean-cong (proj₂ square-d) (λ r → opened (l₁ r) (l₂ r)))
      (mean-sum (proj₂ sq₂) (ok-+ (proj₂ sq₁) ok-cross) refl
        (mean-sum (proj₂ sq₁) ok-cross refl
          (trans (mean-neg (ok-+ okp okp)) (-‿cong (mean-sum okp okp independent independent)))))
    mean-d : mean (λ r → l₂ r - l₁ r) ≈ (mean l₂ - mean l₁)
    mean-d = mean-sum (proj₁ sq₂) (ok-neg (proj₁ sq₁)) refl (mean-neg (proj₁ sq₁))
    gather : ∀ s₁ s₂ m₁ m₂ →
      ((s₂ + (s₁ + (- ((m₁ * m₂) + (m₁ * m₂))))) - ((m₂ - m₁) * (m₂ - m₁))) ≈
      ((s₁ - (m₁ * m₁)) + (s₂ - (m₂ * m₂)))
    gather = solve 4 (λ s₁ s₂ m₁ m₂ →
      (s₂ :+ (s₁ :+ (:- ((m₁ :* m₂) :+ (m₁ :* m₂))))) :+
        (:- ((m₂ :+ (:- m₁)) :* (m₂ :+ (:- m₁)))) :=
      (s₁ :+ (:- (m₁ :* m₁))) :+ (s₂ :+ (:- (m₂ :* m₂)))) refl

------------------------------------------------------------------------
-- Costs

private
  0≤inverse : ∀ {c i} → Inverse c i → 0# ≤ i
  0≤inverse (0<c , ci) = <⇒≤ (0<*⇒0<ʳ (<-respʳ-≈ (sym ci) 0<1) (<⇒≤ 0<c))

  -- the excess of two stages over the best split
  excess : A → A → A → A → A → A → A → A
  excess x y c₁ c₂ i₁ i₂ i = i * (sq ((c₂ * x) - (c₁ * y)) * (i₁ * i₂))

  two-stage : ∀ x y c₁ c₂ i₁ i₂ i → Inverse c₁ i₁ → Inverse c₂ i₂ → Inverse (c₁ + c₂) i →
    ((sq x * i₁) + (sq y * i₂)) ≈ ((sq (x + y) * i) + excess x y c₁ c₂ i₁ i₂ i)
  two-stage x y c₁ c₂ i₁ i₂ i (_ , e₁) (_ , e₂) (_ , e) =
    trans (sym (trans (*-cong e refl) (*-identityˡ S))) (trans (move (c₁ + c₂) i S)
      (trans (*-cong refl CS) (split i (sq (x + y)) G)))
    where
    S G X Y Z : A
    S = (sq x * i₁) + (sq y * i₂)
    G = sq ((c₂ * x) - (c₁ * y)) * (i₁ * i₂)
    X = c₂ * (sq x * i₁)
    Y = c₁ * (sq y * i₂)
    Z = (x * y) + (x * y)
    move : ∀ c i s → ((c * i) * s) ≈ (i * (c * s))
    move = solve 3 (λ c i s → (c :* i) :* s := i :* (c :* s)) refl
    split : ∀ i s g → (i * (s + g)) ≈ ((s * i) + (i * g))
    split = solve 3 (λ i s g → i :* (s :+ g) := (s :* i) :+ (i :* g)) refl
    product : ((c₁ + c₂) * S) ≈ ((((c₁ * i₁) * sq x) + ((c₂ * i₂) * sq y)) + (X + Y))
    product = solve 6 (λ x y c₁ c₂ i₁ i₂ →
      (c₁ :+ c₂) :* (((x :* x) :* i₁) :+ ((y :* y) :* i₂)) :=
      (((c₁ :* i₁) :* (x :* x)) :+ ((c₂ :* i₂) :* (y :* y))) :+
        ((c₂ :* ((x :* x) :* i₁)) :+ (c₁ :* ((y :* y) :* i₂)))) refl x y c₁ c₂ i₁ i₂
    squared : G ≈ ((((c₂ * i₂) * X) + ((c₁ * i₁) * Y)) - (((c₁ * i₁) * (c₂ * i₂)) * Z))
    squared = solve 6 (λ x y c₁ c₂ i₁ i₂ →
      let d = (c₂ :* x) :+ (:- (c₁ :* y)) in
      (d :* d) :* (i₁ :* i₂) :=
      (((c₂ :* i₂) :* (c₂ :* ((x :* x) :* i₁))) :+ ((c₁ :* i₁) :* (c₁ :* ((y :* y) :* i₂)))) :+
        (:- (((c₁ :* i₁) :* (c₂ :* i₂)) :* ((x :* y) :+ (x :* y))))) refl x y c₁ c₂ i₁ i₂
    one : ∀ u → (1# * u) ≈ u
    one = *-identityˡ
    G≈ : G ≈ ((X + Y) - Z)
    G≈ = trans squared (+-cong (+-cong (trans (*-cong e₂ refl) (one X)) (trans (*-cong e₁ refl) (one Y)))
      (-‿cong (trans (*-cong (trans (*-cong e₁ e₂) (one 1#)) refl) (one Z))))
    close : ∀ x y w → (((x * x) + (y * y)) + w) ≈ (((x + y) * (x + y)) + (w - ((x * y) + (x * y))))
    close = solve 3 (λ x y w → ((x :* x) :+ (y :* y)) :+ w :=
      ((x :+ y) :* (x :+ y)) :+ (w :+ (:- ((x :* y) :+ (x :* y))))) refl
    CS : ((c₁ + c₂) * S) ≈ (sq (x + y) + G)
    CS = trans product (trans (+-cong (+-cong (trans (*-cong e₁ refl) (one (sq x)))
      (trans (*-cong e₂ refl) (one (sq y)))) refl) (trans (close x y (X + Y)) (+-cong refl (sym G≈))))

budget : Budget
budget x y c₁ c₂ i₁ i₂ i inv₁ inv₂ inv =
  ≤-respʳ-≈ (sym (two-stage x y c₁ c₂ i₁ i₂ i inv₁ inv₂ inv))
    (≤-addʳ _ (0≤* (0≤inverse inv) (0≤* (square-nonneg _) (0≤* (0≤inverse inv₁) (0≤inverse inv₂)))))

best-split : BestSplit
best-split x y c₁ c₂ i₁ i₂ i inv₁ inv₂ inv balanced =
  trans (two-stage x y c₁ c₂ i₁ i₂ i inv₁ inv₂ inv) (trans (+-cong refl vanishes) (+-identityʳ _))
  where
  d0 : ((c₂ * x) - (c₁ * y)) ≈ 0#
  d0 = trans (+-cong (sym balanced) refl) (-‿inverseʳ (c₁ * y))
  vanishes : excess x y c₁ c₂ i₁ i₂ i ≈ 0#
  vanishes = trans (*-cong refl (trans (*-cong (trans (*-cong d0 d0) (zeroˡ 0#)) refl) (zeroˡ _))) (zeroʳ i)

crossing : Crossing
crossing f₁ f₂ x y z c i (0<c , ci) =
  (λ h → less (<-respʳ-≈ times
    (<-respˡ-≈ (zeroˡ c) (*-mono-<-pos 0<c (positive h))))) ,
  (λ h → less (*-reflects-<-pos 0<c
    (<-respˡ-≈ (sym (zeroˡ c)) (<-respʳ-≈ (sym times) (positive h)))))
  where
  s² z² : A
  s² = sq (x + y)
  z² = sq z
  eq : ∀ f g z s c i → (((g + (z * i)) - (f + (s * i))) * c) ≈ (((g - f) * c) + ((z - s) * (c * i)))
  eq = solve 6 (λ f g z s c i → ((g :+ (z :* i)) :+ (:- (f :+ (s :* i)))) :* c :=
    ((g :+ (:- f)) :* c) :+ ((z :+ (:- s)) :* (c :* i))) refl
  turn : ∀ f g w c → (((g - f) * c) + w) ≈ (w - ((f - g) * c))
  turn f g w c = solve 4 (λ f g w c → ((g :+ (:- f)) :* c) :+ w := w :+ (:- ((f :+ (:- g)) :* c))) refl f g w c
  times : (((f₂ + (z² * i)) - (f₁ + (s² * i))) * c) ≈ ((z² - s²) - ((f₁ - f₂) * c))
  times = trans (eq f₁ f₂ z² s² c i) (trans (+-cong refl (trans (*-cong refl ci) (*-identityʳ _)))
    (turn f₁ f₂ (z² - s²) c))

lines : Lines
lines u κ a b n = exactly (eq u κ a b n)
  where
  eq : ∀ u κ a b n → ((a + (n * b)) - (u + (n * κ))) ≈ ((n * (b - κ)) - (u - a))
  eq = solve 5 (λ u κ a b n → (a :+ (n :* b)) :+ (:- (u :+ (n :* κ))) :=
    (n :* (b :+ (:- κ))) :+ (:- (u :+ (:- a)))) refl
