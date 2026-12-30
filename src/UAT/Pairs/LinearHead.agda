{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An embedder used at any size with a head that is linear in the pool: the
-- proofs of UAT.Pairs.LinearHeadStatements.
--
--   drawn-sum   the error over n draws, by induction on n
--   precision   with Q = σ² + T t: risk t s = s² Q − 2 s σ² + σ², so that
--               risk t s · Q = (s Q − σ²)² + σ² T t
--   at-size     exp (2 D) is exp (2 (D + entropy)) exp (− 2 entropy): at most
--               the risk times the information
--   ceiling     n T = w + n b, as n t = 1
--   bias        m − θ = (mg − θ) + (m − mg)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.LinearHead
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Level using (Level)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤;
  *-mono-≤-nonneg; *-mono-<-pos; square-nonneg; 0<+0≤)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.Floor F L using (0≤+; 0≤*)
  renaming (mean-cong to law-cong; mean-const to law-const; mean-+ to law-+; mean-*ˡ to law-*)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; ≤-addʳ)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (module Means)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.SandwichStatements F L using (Posterior)
open import UAT.Pairs.Sandwich F L using (module Bounds)
open import UAT.Pairs.LinearHeadStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  sq : A → A
  sq x = x * x

  variable
    w₁ w₂ : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

private
  *-cancel : ∀ {x y c} → 0# < c → (x * c) ≤ (y * c) → x ≤ y
  *-cancel 0<c h y<x = h (*-mono-<-pos 0<c y<x)

  *-cancel-≈ : ∀ {x y c} → 0# < c → (x * c) ≈ (y * c) → x ≈ y
  *-cancel-≈ 0<c e = ≤-antisym (*-cancel 0<c (≤-reflexive e)) (*-cancel 0<c (≤-reflexive (sym e)))

-- (x + y)² ≤ (1 + r) x² + (1 + 1/r) y²
young : ∀ {r r′} → 0# ≤ r → 0# ≤ r′ → (r * r′) ≈ 1# → ∀ x y z → (x + y) ≈ z → sq z ≤ (((1# + r) * sq x) + ((1# + r′) * sq y))
young {r} {r′} 0≤r 0≤r′ rr′ x y z e = ≤-respˡ-≈ (*-cong e e) (≤-respʳ-≈ eq
    (≤-addʳ (sq (x + y)) (0≤* 0≤r (square-nonneg (x - (r′ * y))))))
  where
  eq : (sq (x + y) + (r * sq (x - (r′ * y)))) ≈ (((1# + r) * sq x) + ((1# + r′) * sq y))
  eq = trans (solve 4 (λ x y r r′ → (x :+ y) :* (x :+ y) :+ r :* ((x :+ (:- (r′ :* y))) :* (x :+ (:- (r′ :* y)))) :=
      (x :* x :+ r :* (x :* x)) :+ (y :* y :+ ((r :* r′) :* (r′ :* (y :* y)) :+
        ((x :* y :+ x :* y) :+ (:- ((r :* r′) :* (x :* y :+ x :* y))))))) refl x y r r′)
    (+-cong (one+ r x) (trans (+-cong refl (trans (+-cong (cut _) (trans (+-cong refl (-‿cong (cut _))) (-‿inverseʳ _)))
      (+-identityʳ _))) (one+ r′ y)))
    where
    one+ : ∀ r x → ((x * x) + (r * (x * x))) ≈ ((1# + r) * (x * x))
    one+ r x = trans (+-cong (sym (*-identityˡ _)) refl) (sym (distribʳ _ 1# r))
    cut : ∀ z → ((r * r′) * z) ≈ z
    cut z = trans (*-cong rr′ refl) (*-identityˡ z)

------------------------------------------------------------------------
-- The sum over n draws

module _ {R : ℕ} (law : Law R) (f : Fin R → A) where

  open Law law

  drawn-cong : ∀ n {G H : A → A} → (∀ y → G y ≈ H y) → drawn law f n G ≈ drawn law f n H
  drawn-cong zero    h = h 0#
  drawn-cong (suc n) h = law-cong law (λ r → drawn-cong n (λ y → h (f r + y)))

  drawn-square : ∀ n p c → drawn law f n (λ y → sq ((p * y) - c)) ≈
    (sq ((p * (fromℕ n * mean f)) - c) + ((p * p) * (fromℕ n * var f)))
  drawn-square zero p c = sym (trans
    (+-cong (*-cong (+-cong (*-cong refl (zeroˡ _)) refl) (+-cong (*-cong refl (zeroˡ _)) refl))
      (trans (*-cong refl (zeroˡ _)) (zeroʳ _))) (+-identityʳ _))
  drawn-square (suc n) p c = trans (law-cong law step) (trans means close)
    where
    N μ q k z : A
    N = fromℕ n
    μ = mean f
    q = mean (λ r → f r * f r)
    k = (p * (N * μ)) - c
    z = (k * k) + ((p * p) * (N * var f))
    step : ∀ r → drawn law f n (λ y → sq ((p * (f r + y)) - c)) ≈
      (((p * p) * (f r * f r)) + ((((k + k) * p) * f r) + z))
    step r = trans (drawn-cong n (λ y → *-cong (move y) (move y))) (trans (drawn-square n p (c - (p * f r)))
      (solve 5 (λ p x c m v → ((p :* m :+ (:- (c :+ (:- (p :* x))))) :* (p :* m :+ (:- (c :+ (:- (p :* x)))))) :+ v :=
        ((p :* p) :* (x :* x)) :+ ((((p :* m :+ (:- c)) :+ (p :* m :+ (:- c))) :* p) :* x :+
          ((p :* m :+ (:- c)) :* (p :* m :+ (:- c)) :+ v))) refl p (f r) c (N * μ) ((p * p) * (N * var f))))
      where
      move : ∀ y → ((p * (f r + y)) - c) ≈ ((p * y) - (c - (p * f r)))
      move y = solve 4 (λ p x y c → p :* (x :+ y) :+ (:- c) := p :* y :+ (:- (c :+ (:- (p :* x))))) refl p (f r) y c
    means : mean (λ r → ((p * p) * (f r * f r)) + ((((k + k) * p) * f r) + z)) ≈
      (((p * p) * q) + ((((k + k) * p) * μ) + z))
    means = trans (law-+ law _ _) (+-cong (law-* law (p * p) _)
      (trans (law-+ law _ _) (+-cong (law-* law ((k + k) * p) f) (law-const law z))))
    close : (((p * p) * q) + ((((k + k) * p) * μ) + z)) ≈
      (sq ((p * ((1# + N) * μ)) - c) + ((p * p) * ((1# + N) * var f)))
    close = trans (solve 5 (λ p q μ n c → let k = p :* (n :* μ) :+ (:- c); v = q :+ (:- (μ :* μ)) in
        (p :* p) :* q :+ (((k :+ k) :* p) :* μ :+ (k :* k :+ (p :* p) :* (n :* v))) :=
        ((p :* (μ :+ n :* μ) :+ (:- c)) :* (p :* (μ :+ n :* μ) :+ (:- c))) :+ (p :* p) :* (v :+ n :* v)) refl p q μ N c)
      (+-cong (*-cong inner inner) (*-cong refl (one+ (var f))))
      where
      one+ : ∀ x → (x + (N * x)) ≈ ((1# + N) * x)
      one+ x = trans (+-cong (sym (*-identityˡ x)) refl) (sym (distribʳ x 1# N))
      inner : ((p * (μ + (N * μ))) - c) ≈ ((p * ((1# + N) * μ)) - c)
      inner = +-cong (*-cong refl (one+ μ)) refl

  drawn-sum : Drawn law f
  drawn-sum n t s c tn = trans (drawn-cong n (λ y → *-cong (assoc y) (assoc y)))
    (trans (drawn-square n (s * t) c) (+-cong (*-cong mid mid) (trans
      (solve 4 (λ s t n v → ((s :* t) :* (s :* t)) :* (n :* v) := (t :* n) :* ((s :* s) :* (t :* v))) refl s t (fromℕ n) (var f))
      (trans (*-cong tn refl) (*-identityˡ _)))))
    where
    assoc : ∀ y → ((s * (t * y)) - c) ≈ (((s * t) * y) - c)
    assoc y = +-cong (sym (*-assoc s t y)) refl
    mid : (((s * t) * (fromℕ n * mean f)) - c) ≈ ((s * mean f) - c)
    mid = +-cong (trans (solve 4 (λ s t n v → (s :* t) :* (n :* v) := (t :* n) :* (s :* v)) refl s t (fromℕ n) (mean f))
      (trans (*-cong tn refl) (*-identityˡ _))) refl

------------------------------------------------------------------------
-- One statistic at every size

module _ {Ω : Set w₁} (Π : Expectation Ω) (S : Statistic Π) where

  open Expectation Π
  open Means Π using (mean-cong; mean-nonneg)
  open Statistic S

  private
    ok-square : ∀ s → Ok (λ ω → ((s * s) * (m ω * m ω)) + (((- (s + s)) * (m ω * θ ω)) + (θ ω * θ ω)))
    ok-square s = ok-+ (ok-* _ ok-mm) (ok-+ (ok-* _ ok-mθ) ok-θθ)

    square : ∀ s ω → sq ((s * m ω) - θ ω) ≈
      (((s * s) * (m ω * m ω)) + (((- (s + s)) * (m ω * θ ω)) + (θ ω * θ ω)))
    square s ω = solve 3 (λ s m θ → (s :* m :+ (:- θ)) :* (s :* m :+ (:- θ)) :=
      (s :* s) :* (m :* m) :+ ((:- (s :+ s)) :* (m :* θ) :+ θ :* θ)) refl s (m ω) (θ ω)

    q : A
    q = mean (λ ω → m ω * m ω)

    mean-square : ∀ s → mean (λ ω → ((s * s) * (m ω * m ω)) + (((- (s + s)) * (m ω * θ ω)) + (θ ω * θ ω))) ≈
      (((s * s) * q) + (((- (s + s)) * σ²) + σ²))
    mean-square s = trans (mean-+ (ok-* _ ok-mm) (ok-+ (ok-* _ ok-mθ) ok-θθ)) (+-cong (mean-* _ ok-mm)
      (trans (mean-+ (ok-* _ ok-mθ) ok-θθ) (+-cong (trans (mean-* _ ok-mθ) (*-cong refl scaled)) refl)))

    gap-square : ∀ ω → sq (m ω - θ ω) ≈
      (((1# * 1#) * (m ω * m ω)) + (((- (1# + 1#)) * (m ω * θ ω)) + (θ ω * θ ω)))
    gap-square ω = trans (*-cong one one) (square 1# ω)
      where
      one : (m ω - θ ω) ≈ ((1# * m ω) - θ ω)
      one = +-cong (sym (*-identityˡ _)) refl

    ok-gap : Ok (λ ω → sq (m ω - θ ω))
    ok-gap = ok-cong (λ ω → sym (gap-square ω)) (ok-square 1#)

    q-value : q ≈ (σ² + b)
    q-value = sym (trans (+-cong refl (trans (mean-cong ok-gap gap-square) (trans (mean-square 1#)
        (+-cong (trans (*-cong (*-identityˡ 1#) refl) (*-identityˡ q)) (+-cong two refl)))))
      (solve 2 (λ x q → x :+ (q :+ ((:- (x :+ x)) :+ x)) := q) refl σ² q))
      where
      two : ((- (1# + 1#)) * σ²) ≈ (- (σ² + σ²))
      two = trans (solve 2 (λ o x → (:- (o :+ o)) :* x := :- (o :* x :+ o :* x)) refl 1# σ²)
        (-‿cong (+-cong (*-identityˡ σ²) (*-identityˡ σ²)))

    0≤b : 0# ≤ b
    0≤b = mean-nonneg ok-gap (λ ω → square-nonneg _)

    0≤w : 0# ≤ w
    0≤w = mean-nonneg ok-noise 0≤noise

    0≤T : ∀ {t} → 0# ≤ t → 0# ≤ T t
    0≤T 0≤t = 0≤+ 0≤b (0≤* 0≤t 0≤w)

    Q : A → A
    Q t = σ² + T t

    expand : ∀ t s → risk t s ≈ (((s * s) * Q t) + (((- (s + s)) * σ²) + σ²))
    expand t s = trans (mean-cong ok-all all) (trans (mean-+ (ok-square s) (ok-* _ ok-noise))
      (trans (+-cong (trans (mean-square s) (+-cong (*-cong refl q-value) refl)) (mean-* _ ok-noise))
        (solve 5 (λ s x b t w → ((s :* s) :* (x :+ b) :+ ((:- (s :+ s)) :* x :+ x)) :+ ((s :* s) :* t) :* w :=
          (s :* s) :* (x :+ (b :+ t :* w)) :+ ((:- (s :+ s)) :* x :+ x)) refl s σ² b t w)))
      where
      all : ∀ ω → (sq ((s * m ω) - θ ω) + ((s * s) * (t * noise ω))) ≈
        ((((s * s) * (m ω * m ω)) + (((- (s + s)) * (m ω * θ ω)) + (θ ω * θ ω))) + (((s * s) * t) * noise ω))
      all ω = +-cong (square s ω) (sym (*-assoc _ _ _))
      ok-all : Ok (λ ω → sq ((s * m ω) - θ ω) + ((s * s) * (t * noise ω)))
      ok-all = ok-cong (λ ω → sym (all ω)) (ok-+ (ok-square s) (ok-* _ ok-noise))

    -- the risk times Q
    times : ∀ t s → (risk t s * Q t) ≈ (sq ((s * Q t) - σ²) + (σ² * T t))
    times t s = trans (*-cong (expand t s) refl)
      (solve 3 (λ s x T → ((s :* s) :* (x :+ T) :+ ((:- (s :+ s)) :* x :+ x)) :* (x :+ T) :=
        (s :* (x :+ T) :+ (:- x)) :* (s :* (x :+ T) :+ (:- x)) :+ x :* T) refl s σ² (T t))

    best : ∀ t s → (s * Q t) ≈ σ² → (risk t s * Q t) ≈ (σ² * T t)
    best t s e = trans (times t s) (trans (+-cong (trans (*-cong zero′ refl) (zeroˡ _)) refl) (+-identityˡ _))
      where
      zero′ : ((s * Q t) - σ²) ≈ 0#
      zero′ = trans (+-cong e refl) (-‿inverseʳ σ²)

  precision : Precision Π S
  precision t s u 0<Q es eu = *-cancel-≈ 0<Q (trans (best t s es) (sym eu)) ,
    (λ s′ → *-cancel 0<Q (≤-respˡ-≈ (sym eu) (≤-respʳ-≈ (trans (+-comm _ _) (sym (times t s′)))
      (≤-addʳ (σ² * T t) (square-nonneg _)))))

  bias : Bias Π S
  bias mg δ okx oky le r r′ 0≤r 0≤r′ rr′ = ≤-trans
    (mean-mono ok-gap (ok-+ (ok-* _ okx) (ok-* _ oky)) (λ ω → young 0≤r 0≤r′ rr′ (mg ω - θ ω) (m ω - mg ω) (m ω - θ ω)
      (solve 3 (λ g θ m → (g :+ (:- θ)) :+ (m :+ (:- g)) := m :+ (:- θ)) refl (mg ω) (θ ω) (m ω))))
    (≤-respˡ-≈ (sym (trans (mean-+ (ok-* _ okx) (ok-* _ oky)) (+-cong (mean-* _ okx) (mean-* _ oky))))
      (+-mono-≤ˡ _ (*-monoˡ (0≤+ (<⇒≤ 0<1) 0≤r′) le)))

  module _ (exp : Op₁ A) {Δ : Set w₂} (E : Expectation Δ) (X : Posterior exp E) where

    private
      module Size (ex : Exp exp) {t D : A} (0≤t : 0# ≤ t) (0<σ : 0# < σ²) where

        open Exp ex
        open Bounds exp E ex
        module X′ = Posterior X

        e : A
        e = Expectation.mean E X′.h

        0<Q : 0# < Q t
        0<Q = 0<+0≤ 0<σ (0≤T 0≤t)

        2D 2e 2De : A
        2D = D + D
        2e = e + e
        2De = (D + e) + (D + e)

        0≤2D : 0# ≤ exp 2D
        0≤2D = 0≤exp 2D

        informed : ∀ {u i} → Expectation.mean E X′.info ≤ i → exp 2De ≤ u → exp 2D ≤ (i * u)
        informed le le′ = ≤-respˡ-≈ (trans (sym (exp-+ _ _)) (exp-cong
            (solve 2 (λ d e → (:- (e :+ e)) :+ ((d :+ e) :+ (d :+ e)) := d :+ d) refl D e)))
          (≤-trans (*-mono-≤-nonneg (0≤exp 2De) (≤-trans (sharp X) le))
            (*-monoˡ (≤-trans (0≤exp _) (≤-trans (sharp X) le)) le′))

        spread : ∀ {u} → exp 2De ≈ u → u ≤ (exp 2D * Expectation.mean E X′.spread)
        spread eq = ≤-respˡ-≈ (trans (sym (exp-+ _ _)) (trans (exp-cong
            (solve 2 (λ d e → (d :+ d) :+ (e :+ e) := (d :+ e) :+ (d :+ e)) refl D e)) eq))
          (*-monoˡ 0≤2D (wide X))

    at-size : AtSize Π S exp E X
    at-size ex n t s P I D tn 0≤t 0<σ es info≤ loss≤ = ≤-respʳ-≈ (trans (*-assoc _ _ _) (*-cong refl (best t s es)))
      (*-mono-≤-nonneg (<⇒≤ Z.0<Q) (Z.informed info≤ loss≤))
      where module Z = Size ex {t} {D} 0≤t 0<σ

    ceiling : Ceiling Π S exp E X
    ceiling ex n t s P I D tn 0≤t 0<σ es info≤ loss≤ 1≤Pσ C 1≤C IC = *-cancel Z.0<Q
      (≤-trans (at-size ex n t s P I D tn 0≤t 0<σ es info≤ loss≤)
        (≤-respˡ-≈ (sym left) (≤-respʳ-≈ (sym right) (+-mono-≤-≤ first second))))
      where
      module Z = Size ex {t} {D} 0≤t 0<σ
      N : A
      N = fromℕ n
      0≤C : 0# ≤ C
      0≤C = ≤-trans (<⇒≤ 0<1) 1≤C
      0≤Pσ : 0# ≤ (P * σ²)
      0≤Pσ = ≤-trans (<⇒≤ 0<1) 1≤Pσ
      total : (N * T t) ≈ (w + (N * b))
      total = trans (solve 4 (λ n b t w → n :* (b :+ t :* w) := (t :* n) :* w :+ n :* b) refl N b t w)
        (+-cong (trans (*-cong tn refl) (*-identityˡ w)) refl)
      left : ((P + (N * I)) * (σ² * T t)) ≈ (((P * σ²) * (1# * T t)) + (1# * (σ² * (I * (w + (N * b))))))
      left = trans (solve 5 (λ p n i x T → (p :+ n :* i) :* (x :* T) := (p :* x) :* T :+ x :* (i :* (n :* T))) refl P N I σ² (T t))
        (+-cong (*-cong refl (sym (*-identityˡ _))) (trans (*-cong refl (*-cong refl total)) (sym (*-identityˡ _))))
      right : (((P * σ²) * C) * Q t) ≈ (((P * σ²) * (C * T t)) + ((P * σ²) * (σ² * C)))
      right = solve 4 (λ p c x T → (p :* c) :* (x :+ T) := p :* (c :* T) :+ p :* (x :* c)) refl (P * σ²) C σ² (T t)
      first : ((P * σ²) * (1# * T t)) ≤ ((P * σ²) * (C * T t))
      first = *-monoˡ 0≤Pσ (*-mono-≤-nonneg (0≤T 0≤t) 1≤C)
      second : (1# * (σ² * (I * (w + (N * b))))) ≤ ((P * σ²) * (σ² * C))
      second = ≤-trans (*-monoˡ (<⇒≤ 0<1) (*-monoˡ (<⇒≤ 0<σ) IC)) (*-mono-≤-nonneg (0≤* (<⇒≤ 0<σ) 0≤C) 1≤Pσ)

    from-size : FromSize Π S exp E X
    from-size ex M N t s P I D tn 0≤t 0<σ es info≤ loss≤ 1≤Pσ C G 1≤C 0≤G IC IG =
      ceiling ex N t s P I D tn 0≤t 0<σ es info≤ loss≤ 1≤Pσ (C + G) (≤-trans 1≤C (≤-addʳ C 0≤G))
        (≤-respˡ-≈ (solve 5 (λ i w b m n → i :* (w :+ m :* b) :+ (n :+ (:- m)) :* (i :* b) := i :* (w :+ n :* b))
          refl I w b (fromℕ M) (fromℕ N)) (+-mono-≤-≤ IC IG))

    grows : Grows Π S exp E X
    grows ex t s D 0≤t 0<σ es exact = ≤-trans low (*-mono-≤-nonneg (0≤+ 0≤σ 0≤b) (Z.spread exact))
      where
      module Z = Size ex {t} {D} 0≤t 0<σ
      0≤σ : 0# ≤ σ²
      0≤σ = <⇒≤ 0<σ
      low : (σ² * b) ≤ (risk t s * (σ² + b))
      low = *-cancel Z.0<Q (≤-respʳ-≈ (trans eq (trans (*-cong (sym (best t s es)) refl)
          (solve 3 (λ r q c → (r :* q) :* c := (r :* c) :* q) refl (risk t s) (Q t) (σ² + b))))
        (≤-addʳ _ (0≤* (0≤* 0≤σ 0≤σ) (0≤* 0≤t 0≤w))))
        where
        eq : (((σ² * b) * Q t) + ((σ² * σ²) * (t * w))) ≈ ((σ² * T t) * (σ² + b))
        eq = solve 3 (λ x b y → (x :* b) :* (x :+ (b :+ y)) :+ (x :* x) :* y := (x :* (b :+ y)) :* (x :+ b)) refl σ² b (t * w)
