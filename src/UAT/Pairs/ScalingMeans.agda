{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Means of an Expectation, and the proofs of FiniteLaw, RemainderMean,
-- RemainderVariance, TwoStages and ThreeErrors of
-- UAT.Pairs.ScalingStatements.
--
--   mean-…, ok-…      congruence, finite sums, differences
--   var-centred       var f is the mean of (f − mean f)²
--   remainder-var…    with s t = 1, (g + r)² ≤ (1 + t) g² + (1 + s) r²,
--                     the slack being s (t g − r)²
--   three-errors      pointwise 0 ≤ loss ≤ B, and (x₁ + … + x₄)² ≤ 4 Σ xᵢ²
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.ScalingMeans
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Function.Base using (_∘_)
open import Level using (Level; Lift; lift) renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤;
  *-mono-≤-nonneg; square-nonneg)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.Floor F L using (0≤+; 0≤*; -1*; total-cong)
  renaming (mean-const to law-const; mean-+ to law-+; mean-*ˡ to law-*)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; ≤-addʳ; total-mono)
open import UAT.Pairs.ScalingStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  sq : A → A
  sq x = x * x

  variable
    w w₂ : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- A finite law

finite-law : FiniteLaw
finite-law R law = E , (λ _ → lift tt) , (λ _ → refl)
  where
  open Law law
  E : Expectation (Fin R)
  E = record
    { Ok = λ _ → Lift a ⊤
    ; mean = mean
    ; ok-cong = λ _ _ → lift tt
    ; ok-const = λ _ → lift tt
    ; ok-+ = λ _ _ → lift tt
    ; ok-* = λ _ _ → lift tt
    ; mean-const = law-const law
    ; mean-+ = λ _ _ → law-+ law _ _
    ; mean-* = λ c _ → law-* law c _
    ; mean-mono = λ _ _ h → total-mono R (λ r → *-monoˡ (positive r) (h r))
    }

------------------------------------------------------------------------
-- Means

module Means {Ω : Set w} (E : Expectation Ω) where

  open Expectation E

  mean-cong : ∀ {f g} → Ok f → (∀ r → f r ≈ g r) → mean f ≈ mean g
  mean-cong okf h = ≤-antisym (mean-mono okf okg (λ r → ≤-reflexive (h r)))
    (mean-mono okg okf (λ r → ≤-reflexive (sym (h r))))
    where
    okg : Ok _
    okg = ok-cong h okf

  ok-total : ∀ n {f : Fin n → Ω → A} → (∀ i → Ok (f i)) → Ok (λ r → total n (λ i → f i r))
  ok-total zero    h = ok-const 0#
  ok-total (suc n) h = ok-+ (h zero) (ok-total n (h ∘ suc))

  mean-total : ∀ n {f : Fin n → Ω → A} → (∀ i → Ok (f i)) →
    mean (λ r → total n (λ i → f i r)) ≈ total n (λ i → mean (f i))
  mean-total zero    h = mean-const 0#
  mean-total (suc n) h = trans (mean-+ (h zero) (ok-total n (h ∘ suc)))
    (+-cong refl (mean-total n (h ∘ suc)))

  mean-scaled : ∀ c {f m} → Ok f → mean f ≈ m → mean (λ r → c * f r) ≈ (c * m)
  mean-scaled c okf e = trans (mean-* c okf) (*-cong refl e)

  mean-sum : ∀ {f g m n} → Ok f → Ok g → mean f ≈ m → mean g ≈ n → mean (λ r → f r + g r) ≈ (m + n)
  mean-sum okf okg e e′ = trans (mean-+ okf okg) (+-cong e e′)

  ok-neg : ∀ {f} → Ok f → Ok (λ r → - f r)
  ok-neg okf = ok-cong (λ r → -1* _) (ok-* (- 1#) okf)

  mean-neg : ∀ {f} → Ok f → mean (λ r → - f r) ≈ (- mean f)
  mean-neg okf = trans (mean-cong (ok-neg okf) (λ r → sym (-1* _)))
    (trans (mean-* (- 1#) okf) (-1* _))

  mean-nonneg : ∀ {f} → Ok f → (∀ r → 0# ≤ f r) → 0# ≤ mean f
  mean-nonneg okf h = ≤-respˡ-≈ (mean-const 0#) (mean-mono (ok-const 0#) okf h)

  -- the square of f − c
  private
    open-square : ∀ x m → ((x + (- m)) * (x + (- m))) ≈ ((x * x) + (((- (m + m)) * x) + (m * m)))
    open-square = solve 2 (λ x m → (x :+ (:- m)) :* (x :+ (:- m)) :=
      (x :* x) :+ (((:- (m :+ m)) :* x) :+ (m :* m))) refl

    close-square : ∀ s m → (s + (((- (m + m)) * m) + (m * m))) ≈ (s - (m * m))
    close-square = solve 2 (λ s m → s :+ (((:- (m :+ m)) :* m) :+ (m :* m)) := s :+ (:- (m :* m))) refl

  module _ {f : Ω → A} (okf : Ok f) (okf² : Ok (λ r → sq (f r))) where

    private
      m : A
      m = mean f
      ok-rest : Ok (λ r → ((- (m + m)) * f r) + (m * m))
      ok-rest = ok-+ (ok-* _ okf) (ok-const _)

    ok-centred : Ok (λ r → sq (f r - m))
    ok-centred = ok-cong (λ r → sym (open-square (f r) m)) (ok-+ okf² ok-rest)

    var-centred : var f ≈ mean (λ r → sq (f r - m))
    var-centred = sym (trans (mean-cong ok-centred (λ r → open-square (f r) m))
      (trans (mean-+ okf² ok-rest) (trans (+-cong refl (mean-sum (ok-* _ okf) (ok-const _)
        (mean-* _ okf) (mean-const _))) (close-square _ m))))

    var≤square : var f ≤ mean (λ r → sq (f r))
    var≤square = ≤-respʳ-≈ (undo _ _) (≤-addʳ (var f) (square-nonneg m))
      where
      undo : ∀ s q → ((s - q) + q) ≈ s
      undo = solve 2 (λ s q → (s :+ (:- q)) :+ q := s) refl

------------------------------------------------------------------------
-- What the quadratic form leaves out

module _ {Ω : Set w} (E : Expectation Ω) where

  open Expectation E
  open Means E

  private
    below : ∀ {f g e} → Ok f → Ok g → Ok e → (∀ r → (f r - g r) ≤ e r) → (mean f - mean g) ≤ mean e
    below {f} {g} {e} okf okg oke h = ≤-respʳ-≈ (cancel _ _) (+-mono-≤ (- mean g)
      (≤-respʳ-≈ (mean-+ oke okg) (mean-mono okf (ok-+ oke okg) (λ r →
        ≤-respˡ-≈ (restore (f r) (g r)) (+-mono-≤ (g r) (h r))))))
      where
      cancel : ∀ x y → ((x + y) - y) ≈ x
      cancel = solve 2 (λ x y → (x :+ y) :+ (:- y) := x) refl
      restore : ∀ x y → ((x - y) + y) ≈ x
      restore = solve 2 (λ x y → (x :+ (:- y)) :+ y := x) refl

  remainder-mean : RemainderMean E
  remainder-mean f g e okf okg oke h =
    below okf okg oke (λ r → proj₁ (h r)) , below okg okf oke (λ r → proj₂ (h r))

  private
    young-id : ∀ g r s t → ((((g + r) * (g + r)) + (s * (((t * g) - r) * ((t * g) - r)))) +
        (((s * t) * ((g * r) + (g * r))))) ≈
      (((((g * g) + (((s * t) * t) * (g * g))) + ((r * r) + (s * (r * r))))) + ((g * r) + (g * r)))
    young-id = solve 4 (λ g r s t →
      (((g :+ r) :* (g :+ r)) :+ (s :* (((t :* g) :+ (:- r)) :* ((t :* g) :+ (:- r))))) :+
        ((s :* t) :* ((g :* r) :+ (g :* r))) :=
      (((g :* g) :+ (((s :* t) :* t) :* (g :* g))) :+ ((r :* r) :+ (s :* (r :* r)))) :+
        ((g :* r) :+ (g :* r))) refl

    young : ∀ g r s t → 0# ≤ s → (s * t) ≈ 1# →
      sq (g + r) ≤ (((1# + t) * sq g) + ((1# + s) * sq r))
    young g r s t 0≤s st = ≤-respʳ-≈ eq (≤-addʳ (sq (g + r)) (0≤* 0≤s (square-nonneg ((t * g) - r))))
      where
      cross : A
      cross = (g * r) + (g * r)
      x y : A
      x = sq (g + r) + (s * sq ((t * g) - r))
      y = ((1# + t) * sq g) + ((1# + s) * sq r)
      st-cross : ((s * t) * cross) ≈ cross
      st-cross = trans (*-cong st refl) (*-identityˡ _)
      st-t : (((s * t) * t) * sq g) ≈ (t * sq g)
      st-t = *-cong (trans (*-cong st refl) (*-identityˡ t)) refl
      expand : ∀ one p q s t → (((one + t) * p) + ((one + s) * q)) ≈
        (((one * p) + (t * p)) + ((one * q) + (s * q)))
      expand = solve 5 (λ one p q s t → ((one :+ t) :* p) :+ ((one :+ s) :* q) :=
        ((one :* p) :+ (t :* p)) :+ ((one :* q) :+ (s :* q))) refl
      y≈ : y ≈ ((sq g + (t * sq g)) + (sq r + (s * sq r)))
      y≈ = trans (expand 1# (sq g) (sq r) s t)
        (+-cong (+-cong (*-identityˡ _) refl) (+-cong (*-identityˡ _) refl))
      drop : ∀ u v c → ((u + c) - c) ≈ u
      drop = solve 3 (λ u v c → (u :+ c) :+ (:- c) := u) refl
      with-cross : (x + cross) ≈ (y + cross)
      with-cross = trans (+-cong refl (sym st-cross)) (trans (young-id g r s t)
        (+-cong (trans (+-cong (+-cong refl st-t) refl) (sym y≈)) refl))
      eq : x ≈ y
      eq = trans (sym (drop x 0# cross)) (trans (+-cong with-cross refl) (drop y 0# cross))

  remainder-variance : RemainderVariance E
  remainder-variance f g okf okg okf² okg² okfg s t 0≤s 0≤t st =
    ≤-respˡ-≈ (sym (var-centred okf okf²))
      (≤-trans (≤-respʳ-≈ (mean-sum (ok-* _ okG²) (ok-* _ okR²) (mean-scaled _ okG²
          (sym (var-centred okg okg²))) (mean-* _ okR²))
          (mean-mono (ok-centred okf okf²) (ok-+ (ok-* _ okG²) (ok-* _ okR²)) pointwise))
        (+-mono-≤ˡ _ (*-monoˡ (0≤+ (<⇒≤ 0<1) 0≤s)
          (≤-respˡ-≈ (var-centred okd okd²) (var≤square okd okd²)))))
    where
    d : Ω → A
    d r = f r - g r
    okd : Ok d
    okd = ok-+ okf (ok-neg okg)
    okd² : Ok (λ r → sq (d r))
    okd² = ok-cong (λ r → sym (opened (f r) (g r))) (ok-+ okf² (ok-+ okg² (ok-* (- (1# + 1#)) okfg)))
      where
      opened′ : ∀ x y two → ((x - y) * (x - y)) ≈ ((x * x) + ((y * y) + ((- ((x * y) + (x * y))))))
      opened′ = solve 3 (λ x y two → (x :+ (:- y)) :* (x :+ (:- y)) :=
        (x :* x) :+ ((y :* y) :+ (:- ((x :* y) :+ (x :* y))))) refl
      double : ∀ z → (- (z + z)) ≈ ((- (1# + 1#)) * z)
      double z = trans (-‿cong (trans (+-cong (sym (*-identityˡ z)) (sym (*-identityˡ z)))
        (sym (distribʳ z 1# 1#)))) (-‿distribˡ-* (1# + 1#) z)
        where open import Algebra.Properties.Ring (CommutativeRing.ring CR) using (-‿distribˡ-*)
      opened : ∀ x y → ((x - y) * (x - y)) ≈ ((x * x) + ((y * y) + ((- (1# + 1#)) * (x * y))))
      opened x y = trans (opened′ x y 0#) (+-cong refl (+-cong refl (double _)))
    okG² : Ok (λ r → sq (g r - mean g))
    okG² = ok-centred okg okg²
    okR² : Ok (λ r → sq (d r - mean d))
    okR² = ok-centred okd okd²
    mean-d : mean d ≈ (mean f - mean g)
    mean-d = mean-sum okf (ok-neg okg) refl (mean-neg okg)
    parts : ∀ x y p q → (x - p) ≈ ((y - q) + ((x - y) - (p - q)))
    parts = solve 4 (λ x y p q → x :+ (:- p) :=
      (y :+ (:- q)) :+ ((x :+ (:- y)) :+ (:- (p :+ (:- q))))) refl
    pointwise : ∀ r → sq (f r - mean f) ≤
      (((1# + t) * sq (g r - mean g)) + ((1# + s) * sq (d r - mean d)))
    pointwise r = ≤-respˡ-≈ (sym (*-cong eq eq)) (young (g r - mean g) (d r - mean d) s t 0≤s st)
      where
      eq : (f r - mean f) ≈ ((g r - mean g) + (d r - mean d))
      eq = trans (parts (f r) (g r) (mean f) (mean g)) (+-cong refl (+-cong refl (-‿cong (sym mean-d))))

------------------------------------------------------------------------
-- An embedder, then a head

two-stages : ∀ {Ω₁ : Set w} {Ω₂ : Set w₂} (E₁ : Expectation Ω₁) (E₂ : Ω₁ → Expectation Ω₂) →
  TwoStages E₁ E₂
two-stages E₁ E₂ f okm oks okm² = sym (trans (+-cong inner-var refl) (telescope _ _ _))
  where
  open Expectation E₁
  open Means E₁
  m s : _ → A
  m ω = Expectation.mean (E₂ ω) (f ω)
  s ω = Expectation.mean (E₂ ω) (λ r → sq (f ω r))
  inner-var : mean (λ ω → Expectation.var (E₂ ω) (f ω)) ≈ (mean s - mean (λ ω → sq (m ω)))
  inner-var = mean-sum oks (ok-neg okm²) refl (mean-neg okm²)
  telescope : ∀ x y z → ((x - y) + (y - z)) ≈ (x - z)
  telescope = solve 3 (λ x y z → (x :+ (:- y)) :+ (y :+ (:- z)) := x :+ (:- z)) refl

------------------------------------------------------------------------
-- Three errors

private
  four : ∀ y → (fromℕ 4 * y) ≈ ((y + y) + (y + y))
  four y = trans (step 1# 1# 1# 1# 0# y) (trans (+-cong (+-cong (*-identityˡ y) (*-identityˡ y))
      (+-cong (*-identityˡ y) (+-cong (*-identityˡ y) (zeroˡ y))))
    (+-cong refl (+-cong refl (+-identityʳ y))))
    where
    step′ : ∀ o z y → ((o + (o + (o + (o + z)))) * y) ≈ (((o * y) + (o * y)) + ((o * y) + ((o * y) + (z * y))))
    step′ = solve 3 (λ o z y → (o :+ (o :+ (o :+ (o :+ z)))) :* y :=
      ((o :* y) :+ (o :* y)) :+ ((o :* y) :+ ((o :* y) :+ (z :* y)))) refl
    step : ∀ o₁ o₂ o₃ o₄ z y → ((1# + (1# + (1# + (1# + 0#)))) * y) ≈
      (((1# * y) + (1# * y)) + ((1# * y) + ((1# * y) + (0# * y))))
    step _ _ _ _ _ y = step′ 1# 0# y

  -- four times the sum of squares exceeds the square of the sum by six squares
  six : ∀ x y z u → (((((x + y) + z) + u) * (((x + y) + z) + u)) +
    ((((x - y) * (x - y)) + ((x - z) * (x - z))) + ((((x - u) * (x - u)) + ((y - z) * (y - z))) +
      (((y - u) * (y - u)) + ((z - u) * (z - u)))))) ≈
    (let S = (((x * x) + (y * y)) + (z * z)) + (u * u) in (S + S) + (S + S))
  six = solve 4 (λ x y z u → let d = λ p q → (p :+ (:- q)) :* (p :+ (:- q))
                                 S = (((x :* x) :+ (y :* y)) :+ (z :* z)) :+ (u :* u) in
    ((((x :+ y) :+ z) :+ u) :* (((x :+ y) :+ z) :+ u)) :+
      ((d x y :+ d x z) :+ ((d x u :+ d y z) :+ (d y u :+ d z u))) := (S :+ S) :+ (S :+ S)) refl

  square-of-four : ∀ x y z u →
    sq (((x + y) + z) + u) ≤ (fromℕ 4 * (((sq x + sq y) + sq z) + sq u))
  square-of-four x y z u = ≤-respʳ-≈ (trans (six x y z u) (sym (four _)))
    (≤-addʳ _ (0≤+ (0≤+ (square-nonneg _) (square-nonneg _))
      (0≤+ (0≤+ (square-nonneg _) (square-nonneg _)) (0≤+ (square-nonneg _) (square-nonneg _)))))

module _ {Ω : Set w} (E : Expectation Ω) where

  open Expectation E
  open Means E

  three-errors : ThreeErrors E
  three-errors c loss embedder headM headN rest errors =
    first-moment , second-moment , var≤square (proj₁ okLoss) (proj₂ okLoss)
    where
    open Errors errors
    B : Ω → A
    B r = ((c * (embedder r + headM r)) + headN r) + rest r
    swap-last : ∀ x y z → ((x + y) + z) ≈ ((x + z) + y)
    swap-last = solve 3 (λ x y z → (x :+ y) :+ z := (x :+ z) :+ y) refl
    loss≤B : ∀ r → loss r ≤ B r
    loss≤B r = ≤-respˡ-≈ (sym (split r)) (≤-respʳ-≈ (swap-last _ _ _)
      (+-mono-≤-≤ (≤-trans (best r) (moved r)) ≤-refl))
    okSum : Ok (λ r → embedder r + headM r)
    okSum = ok-+ (proj₁ okEmb) (proj₁ okM)
    okC : Ok (λ r → c * (embedder r + headM r))
    okC = ok-* c okSum
    okCN : Ok (λ r → (c * (embedder r + headM r)) + headN r)
    okCN = ok-+ okC (proj₁ okN)
    first-moment : mean loss ≤ (((c * (mean embedder + mean headM)) + mean headN) + mean rest)
    first-moment = ≤-respʳ-≈ mean-B (mean-mono (proj₁ okLoss) (ok-+ okCN (proj₁ okRest)) loss≤B)
      where
      mean-B : mean B ≈ (((c * (mean embedder + mean headM)) + mean headN) + mean rest)
      mean-B = mean-sum okCN (proj₁ okRest) (mean-sum okC (proj₁ okN)
        (mean-scaled c okSum (mean-+ (proj₁ okEmb) (proj₁ okM))) refl) refl
    emb² headM² : Ω → A
    emb² r = sq (embedder r)
    headM² r = sq (headM r)
    okS₁ : Ok (λ r → emb² r + headM² r)
    okS₁ = ok-+ (proj₂ okEmb) (proj₂ okM)
    okS₂ : Ok (λ r → sq c * (emb² r + headM² r))
    okS₂ = ok-* (sq c) okS₁
    okS₃ : Ok (λ r → (sq c * (emb² r + headM² r)) + sq (headN r))
    okS₃ = ok-+ okS₂ (proj₂ okN)
    D : Ω → A
    D r = fromℕ 4 * (((sq c * (emb² r + headM² r)) + sq (headN r)) + sq (rest r))
    okD : Ok D
    okD = ok-* (fromℕ 4) (ok-+ okS₃ (proj₂ okRest))
    regroup : ∀ c e m → ((sq (c * e) + sq (c * m))) ≈ (sq c * (sq e + sq m))
    regroup = solve 3 (λ c e m → ((c :* e) :* (c :* e)) :+ ((c :* m) :* (c :* m)) :=
      (c :* c) :* ((e :* e) :+ (m :* m))) refl
    pointwise : ∀ r → sq (loss r) ≤ D r
    pointwise r = ≤-trans loss²≤B² (≤-respˡ-≈ (sym (*-cong B≈ B≈)) (≤-respʳ-≈
      (*-cong refl (+-cong (+-cong (regroup c (embedder r) (headM r)) refl) refl))
      (square-of-four (c * embedder r) (c * headM r) (headN r) (rest r))))
      where
      B≈ : B r ≈ ((((c * embedder r) + (c * headM r)) + headN r) + rest r)
      B≈ = +-cong (+-cong (distribˡ c _ _) refl) refl
      0≤B : 0# ≤ B r
      0≤B = ≤-trans (nonneg r) (loss≤B r)
      loss²≤B² : sq (loss r) ≤ sq (B r)
      loss²≤B² = ≤-trans (*-monoˡ (nonneg r) (loss≤B r)) (*-mono-≤-nonneg 0≤B (loss≤B r))
    second-moment : mean (λ r → sq (loss r)) ≤ (fromℕ 4 *
      (((sq c * (mean emb² + mean headM²)) + mean (λ r → sq (headN r))) + mean (λ r → sq (rest r))))
    second-moment = ≤-respʳ-≈ mean-D (mean-mono (proj₂ okLoss) okD pointwise)
      where
      mean-D : mean D ≈ (fromℕ 4 *
        (((sq c * (mean emb² + mean headM²)) + mean (λ r → sq (headN r))) + mean (λ r → sq (rest r))))
      mean-D = mean-scaled (fromℕ 4) (ok-+ okS₃ (proj₂ okRest)) (mean-sum okS₃ (proj₂ okRest)
        (mean-sum okS₂ (proj₂ okN) (mean-scaled (sq c) okS₁ (mean-+ (proj₂ okEmb) (proj₂ okM))) refl) refl)
