{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A small training loss gives every size: the algebra.  Each proof has
-- the type of the same name in UAT.Pairs.SmallStatements:
--
--   gibbs          from 1 − t ≤ e^{−t}
--   second-moment  the pointwise ExpSquare, weighted by p and summed
--   ratio-square   (x − y)² ≤ 2 x² + 2 y², and c x² ≤ p x² ≤ Σ p l²
--   far            triangle inequality twice
--   shifted        e^{g} = Σ p e^{δ} lies in [1, e^{ε}]
--   unique         e^{u} = Σ e^{a}, and exp is injective
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; module IsNaturalExp)

module UAT.Pairs.SmallSquare
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (_×_; _,_)

open IsOrderedHeytingField F hiding (zero)
open IsNaturalExp E using (exp-cong; exp-+; 1+≤exp; isExp; exp-0)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; 0≤∣x∣; 0≤⇒∣x∣≈x; ∣x*y∣≈∣x∣*∣y∣; ∣∣-cong; ∣-x∣≈∣x∣;
  ∣x+y∣≤∣x∣+∣y∣; ∣∣≤-intro)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; +-reflects-≤;
  *-mono-≤-nonneg; square-nonneg; -‿anti-≤)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-mono-≤; exp-reflects-≤; exp-injective; exp-pos)

open import UAT.Pairs.SmallStatements F L E

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_; con)

------------------------------------------------------------------------
-- order and finite sums

private
  *-monoˡ : ∀ {x y c} → 0# ≤ c → x ≤ y → (c * x) ≤ (c * y)
  *-monoˡ {x} {y} {c} 0≤c h = ≤-respˡ-≈ (*-comm x c) (≤-respʳ-≈ (*-comm y c) (*-mono-≤-nonneg 0≤c h))

  0≤* : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x * y)
  0≤* {x} {y} hx hy = ≤-respˡ-≈ (zeroˡ y) (*-mono-≤-nonneg hy hx)

  0≤+ : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x + y)
  0≤+ hx hy = ≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤-≤ hx hy)

  0≤1 : 0# ≤ 1#
  0≤1 = <⇒≤ 0<1

  0≤four : 0# ≤ four
  0≤four = 0≤+ (0≤+ 0≤1 0≤1) (0≤+ 0≤1 0≤1)

sum-cong : ∀ {n} {f g : Fin n → A} → (∀ i → f i ≈ g i) → sumᶠ f ≈ sumᶠ g
sum-cong {zero}  h = refl
sum-cong {suc n} h = +-cong (h zero) (sum-cong (λ i → h (suc i)))

sum-mono : ∀ {n} {f g : Fin n → A} → (∀ i → f i ≤ g i) → sumᶠ f ≤ sumᶠ g
sum-mono {zero}  h = ≤-refl
sum-mono {suc n} h = +-mono-≤-≤ (h zero) (sum-mono (λ i → h (suc i)))

sum-+ : ∀ {n} (f g : Fin n → A) → sumᶠ (λ i → f i + g i) ≈ (sumᶠ f + sumᶠ g)
sum-+ {zero}  f g = sym (+-identityˡ 0#)
sum-+ {suc n} f g = trans (+-cong refl (sum-+ (λ i → f (suc i)) (λ i → g (suc i))))
  (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl _ _ _ _)

sum-* : ∀ {n} (k : A) (f : Fin n → A) → sumᶠ (λ i → k * f i) ≈ (k * sumᶠ f)
sum-* {zero}  k f = sym (zeroʳ k)
sum-* {suc n} k f = trans (+-cong refl (sum-* k (λ i → f (suc i)))) (sym (distribˡ k _ _))

sum-nonneg : ∀ {n} {f : Fin n → A} → (∀ i → 0# ≤ f i) → 0# ≤ sumᶠ f
sum-nonneg {zero}  h = ≤-refl
sum-nonneg {suc n} h = 0≤+ (h zero) (sum-nonneg (λ i → h (suc i)))

term≤sum : ∀ {n} {f : Fin n → A} → (∀ i → 0# ≤ f i) → ∀ i → f i ≤ sumᶠ f
term≤sum {suc n} {f} h zero = ≤-respˡ-≈ (+-identityʳ (f zero)) (+-mono-≤ˡ (f zero) (sum-nonneg (λ i → h (suc i))))
term≤sum {suc n} {f} h (suc i) = ≤-trans (term≤sum (λ j → h (suc j)) i)
  (≤-respˡ-≈ (+-identityˡ _) (+-mono-≤ _ (h zero)))

------------------------------------------------------------------------
-- the statements

gibbs : Gibbs
gibbs p l (p≥0 , mass , tilt) = +-reflects-≤ 1# (≤-respˡ-≈ (sym (+-identityˡ 1#)) main)
  where
  -- 1 ≤ l + e^{−l}
  pointwise : ∀ i → (p i * 1#) ≤ ((p i * l i) + (p i * exp (- l i)))
  pointwise i = ≤-respʳ-≈ (distribˡ (p i) (l i) (exp (- l i))) (*-monoˡ (p≥0 i)
    (≤-respˡ-≈ (solve 2 (λ o t → (o :+ (:- t)) :+ t := o) refl 1# (l i))
      (≤-respʳ-≈ (+-comm _ _) (+-mono-≤ (l i) (1+≤exp (- l i))))))

  main : 1# ≤ (mean p l + 1#)
  main = ≤-respˡ-≈ (trans (sum-cong (λ i → *-identityʳ (p i))) mass)
    (≤-respʳ-≈ (trans (sum-+ (λ i → p i * l i) (λ i → p i * exp (- l i))) (+-cong refl tilt))
      (sum-mono pointwise))

second-moment : SecondMoment
second-moment expsq p l (p≥0 , mass , tilt) l≤1 = +-reflects-≤ four bound
  where
  pointwise : ∀ i → (p i * ((l i * l i) + four)) ≤ (p i * (four * (exp (- l i) + l i)))
  pointwise i = *-monoˡ (p≥0 i) (expsq (l i) (l≤1 i))

  lhs : sumᶠ (λ i → p i * ((l i * l i) + four)) ≈ (second p l + four)
  lhs = trans (sum-cong (λ i → trans (distribˡ (p i) _ _) (+-cong refl (*-comm (p i) four))))
    (trans (sum-+ (λ i → p i * (l i * l i)) (λ i → four * p i))
      (+-cong refl (trans (sum-* four p) (trans (*-cong refl mass) (*-identityʳ four)))))

  rhs : sumᶠ (λ i → p i * (four * (exp (- l i) + l i))) ≈ ((four * mean p l) + four)
  rhs = trans (sum-cong (λ i → solve 4 (λ q f e t → q :* (f :* (e :+ t)) := f :* (q :* t :+ q :* e)) refl
                                  (p i) four (exp (- l i)) (l i)))
    (trans (sum-* four (λ i → (p i * l i) + (p i * exp (- l i))))
      (trans (*-cong refl (trans (sum-+ (λ i → p i * l i) (λ i → p i * exp (- l i))) (+-cong refl tilt)))
        (trans (distribˡ four _ _) (+-cong refl (*-identityʳ four)))))

  bound : (second p l + four) ≤ ((four * mean p l) + four)
  bound = ≤-respˡ-≈ lhs (≤-respʳ-≈ rhs (sum-mono pointwise))

private
  square-diff : ∀ x y → ((x - y) * (x - y)) ≤ (((x * x) + (x * x)) + ((y * y) + (y * y)))
  square-diff x y = ≤-respˡ-≈ (+-identityʳ _)
    (≤-respʳ-≈ (solve 2 (λ a b → (a :+ (:- b)) :* (a :+ (:- b)) :+ (a :+ b) :* (a :+ b)
                               := (a :* a :+ a :* a) :+ (b :* b :+ b :* b)) refl x y)
      (+-mono-≤ˡ ((x - y) * (x - y)) (square-nonneg (x + y))))

ratio-square : RatioSquare
ratio-square expsq p l tilted@(p≥0 , _) l≤1 c 0≤c c≤p i j =
  ≤-trans step (≤-trans (*-monoˡ 0≤four (second-moment expsq p l tilted l≤1)) (≤-reflexive (sym (*-assoc four four (mean p l)))))
  where
  S x y : A
  S = second p l
  x = l i
  y = l j

  -- c l² ≤ p l² ≤ Σ p l²
  at : ∀ k → (c * (l k * l k)) ≤ S
  at k = ≤-trans (*-mono-≤-nonneg (square-nonneg (l k)) (c≤p k))
    (term≤sum (λ m → 0≤* (p≥0 m) (square-nonneg (l m))) k)

  step : (c * ((x - y) * (x - y))) ≤ (four * S)
  step = ≤-trans (*-monoˡ 0≤c (square-diff x y))
    (≤-respˡ-≈ (solve 3 (λ k u v → (k :* u :+ k :* u) :+ (k :* v :+ k :* v) := k :* ((u :+ u) :+ (v :+ v)))
                   refl c (x * x) (y * y))
      (≤-respʳ-≈ (solve 1 (λ s → (s :+ s) :+ (s :+ s) := ((con (+ 1) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1))) :* s) refl S)
        (+-mono-≤-≤ (+-mono-≤-≤ (at i) (at i)) (+-mono-≤-≤ (at j) (at j)))))

far : Far
far f v η close far = ≤-respʳ-≈ four² (square-mono 0≤η η≤)
  where
  d : A
  d = ∣ f - v ∣

  0≤η : 0# ≤ η
  0≤η = ≤-trans (0≤+ (0≤∣x∣ (f - v)) (0≤∣x∣ (f - v))) close

  -- |v| ≤ |f| + d
  v≤ : ∣ v ∣ ≤ (∣ f ∣ + d)
  v≤ = ≤-respˡ-≈ (∣∣-cong (solve 2 (λ a b → a :+ (:- (a :+ (:- b))) := b) refl f v))
    (≤-trans (∣x+y∣≤∣x∣+∣y∣ f (- (f - v))) (≤-reflexive (+-cong refl (∣-x∣≈∣x∣ (f - v)))))

  two : A
  two = ∣ f ∣ + ∣ f ∣

  -- η < |f| + |f|
  η≤ : η ≤ two
  η≤ = +-reflects-≤ η upper
    where
    upper : (η + η) ≤ (two + η)
    upper = ≤-trans (+-mono-≤-≤ (<⇒≤ (<-≤-trans far v≤)) (<⇒≤ (<-≤-trans far v≤)))
      (≤-trans (≤-reflexive (solve 2 (λ a b → (a :+ b) :+ (a :+ b) := (a :+ a) :+ (b :+ b)) refl ∣ f ∣ d))
        (+-mono-≤ˡ two close))

  square-mono : ∀ {x y} → 0# ≤ x → x ≤ y → (x * x) ≤ (y * y)
  square-mono 0≤x h = ≤-trans (*-mono-≤-nonneg 0≤x h) (*-monoˡ (≤-trans 0≤x h) h)

  abs² : (∣ f ∣ * ∣ f ∣) ≈ (f * f)
  abs² = trans (sym (∣x*y∣≈∣x∣*∣y∣ f f)) (0≤⇒∣x∣≈x (square-nonneg f))

  four² : (two * two) ≈ (four * (f * f))
  four² = trans (solve 1 (λ a → (a :+ a) :* (a :+ a) := ((con (+ 1) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1))) :* (a :* a)) refl ∣ f ∣)
    (*-cong refl abs²)

shifted : Shifted
shifted p δ g ε (p≥0 , mass , tilt) 0≤δ δ≤ε = small , mean≤
  where
  S : A
  S = sumᶠ (λ i → p i * exp (δ i))

  l : Fin _ → A
  l i = g - δ i

  factor : ∀ i → (p i * exp (- l i)) ≈ (exp (- g) * (p i * exp (δ i)))
  factor i = trans (*-cong refl (trans (exp-cong (solve 2 (λ a b → :- (a :+ (:- b)) := (:- a) :+ b) refl g (δ i)))
                                  (exp-+ (- g) (δ i))))
    (solve 3 (λ q a b → q :* (a :* b) := a :* (q :* b)) refl (p i) (exp (- g)) (exp (δ i)))

  inverse : (exp g * exp (- g)) ≈ 1#
  inverse = trans (sym (exp-+ g (- g))) (trans (exp-cong (-‿inverseʳ g)) exp-0)

  S≈ : S ≈ exp g
  S≈ = trans (sym (*-identityˡ S)) (trans (*-cong (sym inverse) refl) (trans (*-assoc _ _ _)
    (trans (*-cong refl (trans (sym (sum-* (exp (- g)) (λ i → p i * exp (δ i)))) (trans (sum-cong (λ i → sym (factor i))) tilt)))
      (*-identityʳ (exp g)))))

  bounds : ∀ k → (sumᶠ (λ i → p i * k)) ≈ k
  bounds k = trans (sum-cong (λ i → *-comm (p i) k)) (trans (sum-* k p) (trans (*-cong refl mass) (*-identityʳ k)))

  0≤g : 0# ≤ g
  0≤g = exp-reflects-≤ (≤-respˡ-≈ (trans (bounds 1#) (sym exp-0)) (≤-respʳ-≈ S≈
    (sum-mono (λ i → *-monoˡ (p≥0 i) (≤-respˡ-≈ exp-0 (exp-mono-≤ (0≤δ i)))))))

  g≤ε : g ≤ ε
  g≤ε = exp-reflects-≤ (≤-respˡ-≈ S≈ (≤-respʳ-≈ (bounds (exp ε))
    (sum-mono (λ i → *-monoˡ (p≥0 i) (exp-mono-≤ (δ≤ε i))))))

  l≤ : ∀ i → l i ≤ ε
  l≤ i = ≤-trans (+-mono-≤ (- δ i) g≤ε) (≤-respʳ-≈ (+-identityʳ ε)
    (+-mono-≤ˡ ε (≤-respʳ-≈ -0≈0 (-‿anti-≤ (0≤δ i)))))
    where
    -0≈0 : (- 0#) ≈ 0#
    -0≈0 = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)

  small : ∀ i → ∣ l i ∣ ≤ ε
  small i = ∣∣≤-intro (l≤ i) (≤-respˡ-≈ (sym flip) (≤-trans (+-mono-≤ (- g) (δ≤ε i))
    (≤-respʳ-≈ (+-identityʳ ε) (+-mono-≤ˡ ε (≤-respʳ-≈ -0≈0 (-‿anti-≤ 0≤g))))))
    where
    -0≈0 : (- 0#) ≈ 0#
    -0≈0 = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)
    flip : (- l i) ≈ (δ i - g)
    flip = solve 2 (λ a b → :- (a :+ (:- b)) := b :+ (:- a)) refl g (δ i)

  mean≤ : mean p l ≤ ε
  mean≤ = ≤-respʳ-≈ (bounds ε) (sum-mono (λ i → *-monoˡ (p≥0 i) (l≤ i)))

------------------------------------------------------------------------
-- two posteriors

private
  split : ∀ x u → exp (x - u) ≈ (exp (- u) * exp x)
  split x u = trans (exp-cong (+-comm x (- u))) (exp-+ (- u) x)

  cancel-exp : ∀ u → (exp u * exp (- u)) ≈ 1#
  cancel-exp u = trans (sym (exp-+ u (- u))) (trans (exp-cong (-‿inverseʳ u)) exp-0)

  factored : ∀ {n} (a : Fin n → A) u → sumᶠ (λ i → exp (a i - u)) ≈ (exp (- u) * sumᶠ (λ i → exp (a i)))
  factored a u = trans (sum-cong (λ i → split (a i) u)) (sum-* (exp (- u)) (λ i → exp (a i)))

normalises-exp : ∀ {n} (a : Fin n → A) u → Normalises a u → sumᶠ (λ i → exp (a i)) ≈ exp u
normalises-exp a u h = trans (sym (*-identityˡ _)) (trans (*-cong (sym (cancel-exp u)) refl)
  (trans (*-assoc _ _ _) (trans (*-cong refl (trans (sym (factored a u)) h)) (*-identityʳ (exp u)))))

exp-normalises : ∀ {n} (a : Fin n → A) u → sumᶠ (λ i → exp (a i)) ≈ exp u → Normalises a u
exp-normalises a u h = trans (factored a u) (trans (*-cong refl h) (trans (*-comm _ _) (cancel-exp u)))

unique : Unique
unique a u u′ h h′ = exp-injective (trans (sym (normalises-exp a u h)) (normalises-exp a u′ h′))

posteriors : Posteriors
posteriors a b u v ha hb = (λ i → <⇒≤ (exp-pos _)) , ha , trans (sum-cong pointwise) hb
  where
  pointwise : ∀ i → (posterior a u i * exp (- logodds a u b v i)) ≈ exp (b i - v)
  pointwise i = trans (sym (exp-+ (a i - u) (- logodds a u b v i)))
    (exp-cong (solve 2 (λ x y → x :+ (:- (x :+ (:- y))) := y) refl (a i - u) (b i - v)))

cancel : Cancel
cancel a b u v i j =
  solve 6 (λ ai aj bi bj u v →
      ((ai :+ (:- u)) :+ (:- (bi :+ (:- v)))) :+ (:- ((aj :+ (:- u)) :+ (:- (bj :+ (:- v)))))
      := (ai :+ (:- aj)) :+ (:- (bi :+ (:- bj))))
    refl (a i) (a j) (b i) (b j) u v
