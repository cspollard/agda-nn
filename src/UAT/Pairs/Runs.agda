{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The mean and the variance of the loss over training runs (UAT.md, B31e and f; goal 2):
-- the proofs of UAT.Pairs.RunsStatements.
--
--   per-run        eN cancels, and ½ ((p + g) + q)² is split with the weights w, w′
--                  (young); ½ q² = Λ x
--   from-terms     per-run in each run
--   runs-mean      0 ≤ best, and means are linear and monotone
--   runs-square    0 ≤ best ≤ x + y + z, so best² ≤ 3 (x² + y² + z²); and the mean square
--                  of floor + eφ is (floor + E eφ)² + Var eφ
--   runs-variance  best = loss − eN, so remainder-variance, both ways round
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Runs
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Level using (Level)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (0<1/[1+]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; *-mono-≤-nonneg;
  square-nonneg)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.Floor F L using (0≤+)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; ≤-addʳ)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (module Means; remainder-variance)
open import UAT.Pairs.LinearHead F L using (young)
open import UAT.Pairs.FeatureStatements F L using (sq; ½; Square; Products)
open import UAT.Pairs.Feature F L using (square-−)
open import UAT.Pairs.RunsStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  variable
    v : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- One run

private
  0≤½ : 0# ≤ ½
  0≤½ = <⇒≤ (0<1/[1+] 1)

  halves : ∀ x → (½ * (x + x)) ≈ x
  halves x = trans (distribˡ ½ x x) (trans (sym (distribʳ x ½ ½)) (trans (*-cong two refl) (*-identityˡ x)))
    where
    two : (½ + ½) ≈ 1#
    two = trans (+-cong (sym (*-identityˡ ½)) (sym (*-identityˡ ½))) (trans (sym (distribʳ ½ 1# 1#))
      (trans (*-cong (+-cong refl (sym (+-identityʳ 1#))) refl) (1/[1+]-inverse 1)))

per-run : PerRun
per-run loss best eN S p q g Λ x w w′ 0≤w 0≤w′ ww′ split le root =
  ≤-trans best≤ (+-mono-≤ˡ S (≤-respʳ-≈ eq (*-monoˡ 0≤½ squares)))
  where
  u W W′ : A
  u = sq ((p + q) + g)
  W = 1# + w
  W′ = 1# + w′
  cancel : ∀ x y → ((x + y) + (- y)) ≈ x
  cancel = solve 2 (λ x y → (x :+ y) :+ (:- y) := x) refl
  best≤ : best ≤ (S + (½ * u))
  best≤ = ≤-respˡ-≈ (cancel best eN) (≤-respʳ-≈ (cancel _ eN) (+-mono-≤ (- eN) (≤-respˡ-≈ split le)))
  squares : u ≤ ((W * sq (p + g)) + (W′ * sq q))
  squares = young 0≤w 0≤w′ ww′ (p + g) q ((p + q) + g)
    (solve 3 (λ p q g → (p :+ g) :+ q := (p :+ q) :+ g) refl p q g)
  rearrange : ∀ h a s b Λ x → (h * ((a * s) + (b * (Λ * x)))) ≈ (((h * a) * s) + ((b * Λ) * (h * x)))
  rearrange = solve 6 (λ h a s b Λ x → h :* ((a :* s) :+ (b :* (Λ :* x))) :=
    ((h :* a) :* s) :+ ((b :* Λ) :* (h :* x))) refl
  eq : (½ * ((W * sq (p + g)) + (W′ * sq q))) ≈ (((½ * W) * sq (p + g)) + ((W′ * Λ) * x))
  eq = trans (*-cong refl (+-cong refl (*-cong refl root)))
    (trans (rearrange ½ W (sq (p + g)) W′ Λ (x + x)) (+-cong refl (*-cong refl (halves x))))

------------------------------------------------------------------------
-- The runs

module _ {Ω : Set v} (E : Expectation Ω) where

  open Expectation E
  open Means E

  from-terms : FromTerms E
  from-terms loss best eN eφ S G floor Λ w w′ mis gap p q g T 0≤best upper = record
    { split = split
    ; nonneg = 0≤best
    ; bounded = λ r → ≤-respʳ-≈ (+-cong refl (+-cong (*-cong refl (sym (is-G r))) refl))
        (per-run (loss r) (best r) (eN r) (S r) p (q r) (g r) Λ (floor + eφ r) w w′
          0≤w 0≤w′ weights (split r) (upper r) (root r))
    ; square-loss = square-loss
    ; square-eN = square-eN
    ; square-eφ = square-eφ
    ; square-S = square-S
    ; square-G = square-G
    }
    where open Terms T

  private
    module Bounds (loss best eN eφ S G : Ω → A) (floor Λ w w′ : A)
                  (R : Runs E loss best eN eφ S G floor Λ w w′) where

      open Runs R

      c₁ c₂ : A
      c₁ = ½ * (1# + w)
      c₂ = (1# + w′) * Λ

      x bound : Ω → A
      x r = floor + eφ r
      bound r = S r + ((c₁ * G r) + (c₂ * x r))

      ok-x : Ok x
      ok-x = ok-+ (ok-const floor) (proj₁ square-eφ)

      mean-x : mean x ≈ (floor + mean eφ)
      mean-x = mean-sum (ok-const floor) (proj₁ square-eφ) (mean-const floor) refl

      ok-inner : Ok (λ r → (c₁ * G r) + (c₂ * x r))
      ok-inner = ok-+ (ok-* c₁ (proj₁ square-G)) (ok-* c₂ ok-x)

      ok-bound : Ok bound
      ok-bound = ok-+ (proj₁ square-S) ok-inner

      mean-bound : mean bound ≈ (mean S + ((c₁ * mean G) + (c₂ * (floor + mean eφ))))
      mean-bound = mean-sum (proj₁ square-S) ok-inner refl
        (mean-sum (ok-* c₁ (proj₁ square-G)) (ok-* c₂ ok-x)
          (mean-scaled c₁ (proj₁ square-G) refl) (mean-scaled c₂ ok-x mean-x))

  runs-mean : RunsMean E
  runs-mean loss best eN eφ S G floor Λ w w′ prods R = below , above
    where
    open Runs R
    open Bounds loss best eN eφ S G floor Λ w w′ R
    below : mean eN ≤ mean loss
    below = mean-mono (proj₁ square-eN) (proj₁ square-loss) (λ r →
      ≤-respʳ-≈ (trans (+-comm _ _) (sym (split r))) (≤-addʳ (eN r) (nonneg r)))
    above : mean loss ≤ (mean eN + budget E loss best eN eφ S G floor Λ w w′)
    above = ≤-respʳ-≈ (trans (mean-sum ok-bound (proj₁ square-eN) mean-bound refl) (+-comm _ _))
      (mean-mono (proj₁ square-loss) (ok-+ ok-bound (proj₁ square-eN)) (λ r →
        ≤-respˡ-≈ (sym (split r)) (+-mono-≤ (eN r) (bounded r))))

  private
    -- best as the difference of the loss and eN
    module Difference (loss best eN eφ S G : Ω → A) (floor Λ w w′ : A) (prods : Products E)
                      (R : Runs E loss best eN eφ S G floor Λ w w′) where

      open Runs R

      diff : Square E (λ r → loss r - eN r)
      diff = square-− E prods square-loss square-eN

      is-best : ∀ r → (loss r - eN r) ≈ best r
      is-best r = trans (+-cong (split r) refl)
        (solve 2 (λ x y → (x :+ y) :+ (:- y) := x) refl (best r) (eN r))

      best² : Square E best
      best² = ok-cong is-best (proj₁ diff) , ok-cong (λ r → *-cong (is-best r) (is-best r)) (proj₂ diff)

  runs-square : RunsSquare E
  runs-square loss best eN eφ S G floor Λ w w′ prods R =
    ≤-respʳ-≈ mean-D (mean-mono (proj₂ best²) okD pointwise)
    where
    open Runs R
    open Bounds loss best eN eφ S G floor Λ w w′ R
    open Difference loss best eN eφ S G floor Λ w w′ prods R

    -- three times the sum of squares exceeds the square of the sum by three squares
    three : ∀ x y z → ((((x + y) + z) * ((x + y) + z)) +
        ((((x - y) * (x - y)) + ((x - z) * (x - z))) + ((y - z) * (y - z)))) ≈
      (let s = ((x * x) + (y * y)) + (z * z) in s + (s + s))
    three = solve 3 (λ x y z → let d = λ p q → (p :+ (:- q)) :* (p :+ (:- q))
                                   s = ((x :* x) :+ (y :* y)) :+ (z :* z) in
      (((x :+ y) :+ z) :* ((x :+ y) :+ z)) :+ ((d x y :+ d x z) :+ d y z) := s :+ (s :+ s)) refl

    is-three : ∀ s → (s + (s + s)) ≈ (fromℕ 3 * s)
    is-three s = sym (trans (distribʳ s 1# _) (+-cong (*-identityˡ s)
      (trans (distribʳ s 1# _) (+-cong (*-identityˡ s)
        (trans (distribʳ s 1# 0#) (trans (+-cong (*-identityˡ s) (zeroˡ s)) (+-identityʳ s)))))))

    square-of-three : ∀ x y z → sq ((x + y) + z) ≤ (fromℕ 3 * ((sq x + sq y) + sq z))
    square-of-three x y z = ≤-respʳ-≈ (trans (three x y z) (is-three _))
      (≤-addʳ _ (0≤+ (0≤+ (square-nonneg _) (square-nonneg _)) (square-nonneg _)))

    S² G² x² D : Ω → A
    S² r = sq (S r)
    G² r = sq (G r)
    x² r = sq (x r)
    D r = fromℕ 3 * ((S² r + (sq c₁ * G² r)) + (sq c₂ * x² r))

    open-x : ∀ f e → sq (f + e) ≈ (sq e + (((f + f) * e) + (f * f)))
    open-x = solve 2 (λ f e → (f :+ e) :* (f :+ e) := (e :* e) :+ (((f :+ f) :* e) :+ (f :* f))) refl

    ok-rest : Ok (λ r → ((floor + floor) * eφ r) + (floor * floor))
    ok-rest = ok-+ (ok-* _ (proj₁ square-eφ)) (ok-const _)

    ok-x² : Ok x²
    ok-x² = ok-cong (λ r → sym (open-x floor (eφ r))) (ok-+ (proj₂ square-eφ) ok-rest)

    mean-x² : mean x² ≈ (sq (floor + mean eφ) + var eφ)
    mean-x² = trans (mean-cong ok-x² (λ r → open-x floor (eφ r)))
      (trans (mean-sum (proj₂ square-eφ) ok-rest refl
        (mean-sum (ok-* _ (proj₁ square-eφ)) (ok-const _) (mean-* _ (proj₁ square-eφ)) (mean-const _)))
        (gather floor (mean eφ) (mean (λ r → sq (eφ r)))))
      where
      gather : ∀ f m s → (s + (((f + f) * m) + (f * f))) ≈ (((f + m) * (f + m)) + (s - (m * m)))
      gather = solve 3 (λ f m s → s :+ (((f :+ f) :* m) :+ (f :* f)) :=
        ((f :+ m) :* (f :+ m)) :+ (s :+ (:- (m :* m)))) refl

    ok₁ : Ok (λ r → S² r + (sq c₁ * G² r))
    ok₁ = ok-+ (proj₂ square-S) (ok-* _ (proj₂ square-G))

    okS : Ok (λ r → (S² r + (sq c₁ * G² r)) + (sq c₂ * x² r))
    okS = ok-+ ok₁ (ok-* _ ok-x²)

    okD : Ok D
    okD = ok-* (fromℕ 3) okS

    mean-D : mean D ≈ spread E loss best eN eφ S G floor Λ w w′
    mean-D = mean-scaled (fromℕ 3) okS (mean-sum ok₁ (ok-* _ ok-x²)
      (mean-sum (proj₂ square-S) (ok-* _ (proj₂ square-G)) refl (mean-scaled _ (proj₂ square-G) refl))
      (mean-scaled _ ok-x² mean-x²))

    regroup : ∀ c y → sq (c * y) ≈ (sq c * sq y)
    regroup = solve 2 (λ c y → (c :* y) :* (c :* y) := (c :* c) :* (y :* y)) refl

    pointwise : ∀ r → sq (best r) ≤ D r
    pointwise r = ≤-trans (≤-trans (*-monoˡ (nonneg r) (bounded r)) (*-mono-≤-nonneg 0≤bound (bounded r)))
      (≤-respˡ-≈ (sym (*-cong assoc′ assoc′))
        (≤-respʳ-≈ (*-cong refl (+-cong (+-cong refl (regroup c₁ (G r))) (regroup c₂ (x r))))
          (square-of-three (S r) (c₁ * G r) (c₂ * x r))))
      where
      0≤bound : 0# ≤ bound r
      0≤bound = ≤-trans (nonneg r) (bounded r)
      assoc′ : bound r ≈ ((S r + (c₁ * G r)) + (c₂ * x r))
      assoc′ = sym (+-assoc _ _ _)

  runs-variance : RunsVariance E
  runs-variance loss best eN eφ S G floor Λ w w′ prods R s t 0≤s 0≤t st =
    ≤-trans (rv loss eN ok-l ok-e ok-l² ok-e² (prods loss eN square-loss square-eN) s t 0≤s 0≤t st)
      (+-mono-≤ˡ _ (*-monoˡ 0≤1+s (≤-respˡ-≈ (sym forth) small))) ,
    ≤-trans (rv eN loss ok-e ok-l ok-e² ok-l² (prods eN loss square-eN square-loss) s t 0≤s 0≤t st)
      (+-mono-≤ˡ _ (*-monoˡ 0≤1+s (≤-respˡ-≈ (sym back) small)))
    where
    open Runs R
    open Difference loss best eN eφ S G floor Λ w w′ prods R
    rv = remainder-variance E
    ok-l = proj₁ square-loss
    ok-e = proj₁ square-eN
    ok-l² = proj₂ square-loss
    ok-e² = proj₂ square-eN
    0≤1+s : 0# ≤ (1# + s)
    0≤1+s = 0≤+ (<⇒≤ 0<1) 0≤s
    small : mean (λ r → sq (best r)) ≤ spread E loss best eN eφ S G floor Λ w w′
    small = runs-square loss best eN eφ S G floor Λ w w′ prods R
    forth : mean (λ r → sq (loss r - eN r)) ≈ mean (λ r → sq (best r))
    forth = mean-cong (proj₂ diff) (λ r → *-cong (is-best r) (is-best r))
    swap : ∀ x y → ((x - y) * (x - y)) ≈ ((y - x) * (y - x))
    swap = solve 2 (λ x y → (x :+ (:- y)) :* (x :+ (:- y)) := (y :+ (:- x)) :* (y :+ (:- x))) refl
    back : mean (λ r → sq (eN r - loss r)) ≈ mean (λ r → sq (best r))
    back = trans (mean-cong (ok-cong (λ r → swap (loss r) (eN r)) (proj₂ diff)) (λ r → swap (eN r) (loss r))) forth
