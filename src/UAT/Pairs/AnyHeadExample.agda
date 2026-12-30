{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- UAT.Pairs.AnyHead and UAT.Pairs.SmoothHead apply to heads that are not affine
-- in the pool, so that nothing there is vacuous.
--
-- The truths are four points, θ and ψ two independent signs.  One datum is a
-- sign, + with probability ½ (1 + (θ + ψ)/2): 1, ½, ½ or 0.  The head sees the
-- sum of M = 3 data and answers 2 or − 2, the sign of the majority.  Then
--
--   majority   it is a Fit
--   leak, loss b = 1, all of it from ψ, and the mean square error is u = 3
--   clipped    for UAT.Pairs.SmoothHead: the average sign, clipped from above at
--              any u, is Regular with Λ = 1
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.AnyHeadExample
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc; finToFun)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Product.Base using (proj₁)
open import Level using (lift)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Complete F using (1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; 0≤∣x∣; [y-x]²≈∣x-y∣²; ∣x⊓u-y⊓u∣≤)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (finite-law)
open import UAT.Pairs.SizeTransferExample F L using (example-law; sign₁; sign₂; i₂)
open import UAT.Pairs.PowerLaw F L using (power)
open import UAT.Pairs.AnyHeadStatements F L using (Fit)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ)
open import UAT.Pairs.SmoothHeadStatements F L using (Regular)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; con; _:+_; _:*_; :-_; _:=_)

private
  Π : Expectation (Fin 4)
  Π = proj₁ (finite-law 4 example-law)

  open Expectation Π using (mean)

  two : A
  two = 1# + 1#

  halves : (i₂ + i₂) ≈ 1#
  halves = trans (sym (trans (distribʳ i₂ 1# 1#) (+-cong (*-identityˡ i₂) (*-identityˡ i₂))))
    (trans (*-cong (+-cong refl (sym (+-identityʳ 1#))) refl) (1/[1+]-inverse 1))

  0≤i₂ : 0# ≤ i₂
  0≤i₂ = <⇒≤ (0<1/[1+] 1)

  -- the probabilities p of + and p′ of −
  coin : ∀ p p′ → 0# ≤ p → 0# ≤ p′ → (p + p′) ≈ 1# → Law 2
  coin p p′ 0≤p 0≤p′ e = record { weight = weight ; positive = positive ; one = trans (+-cong refl (+-identityʳ p′)) e }
    where
    weight : Fin 2 → A
    weight zero    = p
    weight (suc _) = p′
    positive : ∀ r → 0# ≤ weight r
    positive zero    = 0≤p
    positive (suc _) = 0≤p′

datum : Fin 4 → Law 2
datum zero                = coin 1# 0# (<⇒≤ 0<1) ≤-refl (+-identityʳ 1#)
datum (suc zero)          = coin i₂ i₂ 0≤i₂ 0≤i₂ halves
datum (suc (suc zero))    = coin i₂ i₂ 0≤i₂ 0≤i₂ halves
datum (suc (suc (suc _))) = coin 0# 1# ≤-refl (<⇒≤ 0<1) (+-identityˡ 1#)

-- the head as a function of the number of − among the three data
head : ℕ → A
head 0 = two
head 1 = two
head _ = - two

minuses : Fin (2 ^ 3) → ℕ
minuses z = count (finToFun {2} {3} z zero) (count (finToFun {2} {3} z (suc zero)) (count (finToFun {2} {3} z (suc (suc zero))) 0))
  where
  count : Fin 2 → ℕ → ℕ
  count zero    n = n
  count (suc _) n = Data.Nat.Base.suc n

vote : Fin (2 ^ 3) → A
vote z = head (minuses z)

block : Fin 4 → Law (2 ^ 3)
block ω = power (datum ω) 3

private
  -- the mean of h over a block: h takes the value x if + has the majority, else y
  majority-mean : ∀ p p′ 0≤p 0≤p′ e (h : A → A) → Law.mean (power (coin p p′ 0≤p 0≤p′ e) 3) (λ z → h (vote z)) ≈
    ((((p * p) * (p + ((1# + two) * p′))) * h two) + (((p′ * p′) * (p′ + ((1# + two) * p))) * h (- two)))
  majority-mean p p′ _ _ _ h = solve 4 (λ p q x y →
      let o = con (+ 1); w = λ a b c → a :* (b :* (c :* o)); t = o :+ (o :+ o) in
      w p p p :* x :+ (w p p q :* x :+ (w p q p :* x :+ (w p q q :* y :+ (w q p p :* x :+ (w q p q :* y :+ (w q q p :* y :+ (w q q q :* y :+ con (+ 0)))))))) :=
      ((p :* p) :* (p :+ t :* q)) :* x :+ ((q :* q) :* (q :+ t :* p)) :* y) refl p p′ (h two) (h (- two))

  sure : ∀ h → Law.mean (block zero) (λ z → h (vote z)) ≈ h two
  sure h = trans (majority-mean 1# 0# (<⇒≤ 0<1) ≤-refl (+-identityʳ 1#) h) (solve 2 (λ x y → let o = con (+ 1); n = con (+ 0); t = o :+ (o :+ o) in
    ((o :* o) :* (o :+ t :* n)) :* x :+ ((n :* n) :* (n :+ t :* o)) :* y := x) refl (h two) (h (- two)))

  never : ∀ h → Law.mean (block (suc (suc (suc zero)))) (λ z → h (vote z)) ≈ h (- two)
  never h = trans (majority-mean 0# 1# ≤-refl (<⇒≤ 0<1) (+-identityˡ 1#) h) (solve 2 (λ x y → let o = con (+ 1); n = con (+ 0); t = o :+ (o :+ o) in
    ((n :* n) :* (n :+ t :* o)) :* x :+ ((o :* o) :* (o :+ t :* n)) :* y := y) refl (h two) (h (- two)))

  even : ∀ h → Law.mean (block (suc zero)) (λ z → h (vote z)) ≈ (i₂ * (h two + h (- two)))
  even h = trans (majority-mean i₂ i₂ 0≤i₂ 0≤i₂ halves h) (trans (solve 3 (λ i x y → let o = con (+ 1); t = o :+ (o :+ o) in
      ((i :* i) :* (i :+ t :* i)) :* x :+ ((i :* i) :* (i :+ t :* i)) :* y := ((i :+ i) :* (i :+ i)) :* (i :* (x :+ y))) refl i₂ (h two) (h (- two)))
    (trans (*-cong (trans (*-cong halves halves) (*-identityˡ 1#)) refl) (*-identityˡ _)))

  -- a mean over the truths, from its four values
  four-values : ∀ (f : Fin 4 → A) {p q r s v} → f zero ≈ p → f (suc zero) ≈ q → f (suc (suc zero)) ≈ r → f (suc (suc (suc zero))) ≈ s →
    (p + (q + (r + s))) ≈ ((v + v) + (v + v)) → mean f ≈ v
  four-values f {v = v} ep eq er es e = trans (solve 5 (λ w p q r s → w :* p :+ (w :* q :+ (w :* r :+ (w :* s :+ con (+ 0)))) := w :* (p :+ (q :+ (r :+ s))))
      refl w₀ (f zero) (f (suc zero)) (f (suc (suc zero))) (f (suc (suc (suc zero)))))
    (trans (*-cong refl (trans (+-cong ep (+-cong eq (+-cong er es))) e))
      (trans (solve 2 (λ w v → w :* ((v :+ v) :+ (v :+ v)) := (w :+ (w :+ (w :+ (w :+ con (+ 0))))) :* v) refl w₀ v)
        (trans (*-cong (Law.one example-law) refl) (*-identityˡ v))))
    where
    w₀ : A
    w₀ = Law.weight example-law zero

  centre : Fin 4 → A
  centre ω = Law.mean (block ω) vote

  balanced : centre (suc zero) ≈ 0#
  balanced = trans (even (λ x → x)) (trans (*-cong refl (-‿inverseʳ two)) (zeroʳ i₂))

  square-one : mean (λ ω → sign₁ ω * sign₁ ω) ≈ 1#
  square-one = four-values (λ ω → sign₁ ω * sign₁ ω) refl refl refl refl
    (solve 0 (let o = con (+ 1); n = :- o in (o :* o) :+ ((o :* o) :+ ((n :* n) :+ (n :* n))) := (o :+ o) :+ (o :+ o)) refl)

majority : Fit Π sign₁ block vote
majority = record
  { ok-θθ = lift _ ; ok-mθ = lift _ ; ok-mm = lift _ ; ok-noise = lift _
  ; scaled = trans (four-values (λ ω → centre ω * sign₁ ω) (*-cong (sure (λ x → x)) refl) (*-cong balanced refl) (*-cong balanced refl) (*-cong (never (λ x → x)) refl)
      (solve 0 (let o = con (+ 1); n = :- o; z = con (+ 0) in
        ((o :+ o) :* o) :+ ((z :* o) :+ ((z :* n) :+ ((:- (o :+ o)) :* n))) := (o :+ o) :+ (o :+ o)) refl)) (sym square-one)
  }

open Fit majority using (b; error)

leak : b ≈ 1#
leak = four-values (λ ω → (centre ω - sign₁ ω) * (centre ω - sign₁ ω)) (sq′ (sure (λ x → x))) (sq′ balanced) (sq′ balanced) (sq′ (never (λ x → x)))
  (solve 0 (let o = con (+ 1); n = :- o; z = con (+ 0); s = λ x → x :* x in
    s ((o :+ o) :+ n) :+ (s (z :+ n) :+ (s (z :+ (:- n)) :+ s ((:- (o :+ o)) :+ (:- n)))) := (o :+ o) :+ (o :+ o)) refl)
  where
  sq′ : ∀ {x y c} → x ≈ y → ((x - c) * (x - c)) ≈ ((y - c) * (y - c))
  sq′ e = *-cong (+-cong e refl) (+-cong e refl)

loss : error ≈ (1# + two)
loss = four-values (λ ω → Law.mean (block ω) (λ z → gap ω (vote z))) (sure (gap zero))
    (trans (even (gap (suc zero))) (five (solve 0 (let o = con (+ 1); n = :- o; s = λ x → x :* x in
      s ((o :+ o) :+ n) :+ s ((:- (o :+ o)) :+ n) := (o :+ o) :* (o :+ (o :+ (o :+ (o :+ o))))) refl)))
    (trans (even (gap (suc (suc zero)))) (five (solve 0 (let o = con (+ 1); n = :- o; s = λ x → x :* x in
      s ((o :+ o) :+ (:- n)) :+ s ((:- (o :+ o)) :+ (:- n)) := (o :+ o) :* (o :+ (o :+ (o :+ (o :+ o))))) refl)))
    (never (gap (suc (suc (suc zero)))))
  (solve 0 (let o = con (+ 1); n = :- o; s = λ x → x :* x; f = o :+ (o :+ (o :+ (o :+ o))); t = o :+ (o :+ o) in
    s ((o :+ o) :+ n) :+ (f :+ (f :+ s ((:- (o :+ o)) :+ (:- n)))) := (t :+ t) :+ (t :+ t)) refl)
  where
  gap : Fin 4 → A → A
  gap ω x = (x - sign₁ ω) * (x - sign₁ ω)
  fives : A
  fives = 1# + (1# + (1# + (1# + 1#)))
  five : ∀ {x} → x ≈ (two * fives) → (i₂ * x) ≈ fives
  five e = trans (*-cong refl e) (trans (solve 2 (λ i f → i :* ((con (+ 1) :+ con (+ 1)) :* f) := (i :+ i) :* f) refl i₂ fives)
    (trans (*-cong halves refl) (*-identityˡ fives)))

------------------------------------------------------------------------
-- A smooth head

sign : Fin 1 → Fin 2 → A
sign _ zero    = 1#
sign _ (suc _) = - 1#

clipped : ∀ u → Regular Π sign₁ datum 1 sign (λ x → x zero ⊓ u) 1#
clipped u = record
  { lipschitz = λ x y → ≤-respʳ-≈ (trans (sym (+-identityʳ _)) (sym (*-identityˡ _))) (clip-square (x zero) (y zero))
  ; 0≤Λ = <⇒≤ 0<1
  ; ok-spread = lift _ ; ok-limit = lift _ ; ok-miss = λ _ _ → lift _
  }
  where
  clip-square : ∀ x y → (((x ⊓ u) - (y ⊓ u)) * ((x ⊓ u) - (y ⊓ u))) ≤ ((x - y) * (x - y))
  clip-square x y = ≤-respˡ-≈ (sym ([y-x]²≈∣x-y∣² (y ⊓ u) (x ⊓ u))) (≤-respʳ-≈ (sym ([y-x]²≈∣x-y∣² y x))
    (≤-trans (*-mono-≤-nonneg (0≤∣x∣ _) closer) (*-monoˡ (0≤∣x∣ _) closer)))
    where
    closer : ∣ (y ⊓ u) - (x ⊓ u) ∣ ≤ ∣ y - x ∣
    closer = ∣x⊓u-y⊓u∣≤ ≤-refl
