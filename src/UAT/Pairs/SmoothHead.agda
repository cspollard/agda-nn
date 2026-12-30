{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- One pool and any smooth head: the proofs of UAT.Pairs.SmoothHeadStatements.
--
--   settles      the mean square of each average about its mean is var / n
--                (drawn-sum of LinearHead)
--   forward,     h (average) − θ = (h (centre) − θ) + (h (average) − h (centre))
--   backward     and back, in mean square (young of LinearHead)
--   reused       exp (2 D) is at most the information times the error
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.SmoothHead
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Level using (Level)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; *-mono-≤-nonneg)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.Floor F L using (0≤+; total-cong; total-*ˡ)
  renaming (mean-cong to law-cong; mean-const to law-const; mean-+ to law-+; mean-*ˡ to law-*; mean-total to law-total)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; total-mono)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SandwichStatements F L using (Posterior)
open import UAT.Pairs.Sandwich F L using (module Bounds)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.LinearHead F L using (young; drawn-sum)
open import UAT.Pairs.PowerLaw F L using (power; sum; mean-sum)
open import UAT.Pairs.SmoothHeadStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  sq : A → A
  sq x = x * x

  variable
    w₁ w₂ : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

law-mono : ∀ {K} (law : Law K) {f g : Fin K → A} → (∀ z → f z ≤ g z) → Law.mean law f ≤ Law.mean law g
law-mono {K} law h = total-mono K (λ z → *-monoˡ (Law.positive law z) (h z))

private
  0≤one+ : ∀ {r} → 0# ≤ r → 0# ≤ (1# + r)
  0≤one+ = 0≤+ (<⇒≤ 0<1)

module _ {Ω : Set w₁} (Π : Expectation Ω) (θ : Ω → A) {R : ℕ} (law : Ω → Law R)
  (k : ℕ) (φ : Fin k → Fin R → A) (h : (Fin k → A) → A) (Λ : A) where

  open Expectation Π

  private
    out : ∀ n → A → Ω → Fin _ → Fin k → A
    out = average Π θ law k φ h

    mid : Ω → Fin k → A
    mid = centre Π θ law k φ h

    var-sum : Ω → A
    var-sum = spread Π θ law k φ h

    lim v : A
    lim = limit Π θ law k φ h
    v = V Π θ law k φ h

  one-output : ∀ n t → (t * _) ≈ 1# → ∀ ω j →
    Law.mean (power (law ω) n) (λ z → sq (out n t ω z j - mid ω j)) ≈ (t * Law.var (law ω) (φ j))
  one-output n t e ω j = trans (law-cong (power (law ω) n) (λ z → one-sq (sum (law ω) (φ j) n z)))
    (trans (mean-sum (law ω) (φ j) n (λ y → sq ((1# * (t * y)) - mid ω j)) (λ e → let e′ = +-cong (*-cong refl (*-cong refl e)) refl in *-cong e′ e′))
      (trans (drawn-sum (law ω) (φ j) n t 1# (mid ω j) e)
        (trans (+-cong (trans (*-cong gone refl) (zeroˡ _)) (trans (*-cong (*-identityˡ 1#) refl) (*-identityˡ _))) (+-identityˡ _))))
    where
    gone : ((1# * mid ω j) - mid ω j) ≈ 0#
    gone = trans (+-cong (*-identityˡ _) refl) (-‿inverseʳ _)
    one-sq : ∀ y → sq ((t * y) - mid ω j) ≈ sq ((1# * (t * y)) - mid ω j)
    one-sq y = let e = +-cong (sym (*-identityˡ _)) refl in *-cong e e

  settles : Settles Π θ law k φ h Λ
  settles reg n t e ω = ≤-respʳ-≈ (trans (law-* (power (law ω) n) Λ _) (*-cong refl (trans (law-total (power (law ω) n) k _)
      (trans (total-cong k (one-output n t e ω)) (total-*ˡ k t _)))))
    (law-mono (power (law ω) n) (λ z → Regular.lipschitz reg (out n t ω z) (mid ω)))

  module _ (reg : Regular Π θ law k φ h Λ) (n : ℕ) (t : A) (e : Size Π θ law k φ h n t)
    (r r′ : A) (W : Weights Π θ law k φ h r r′) where

    open Regular reg
    open Weights W

    private
      P : ∀ ω → Law _
      P ω = power (law ω) n

      noise : Ω → A
      noise ω = Λ * (t * var-sum ω)

      ok-noise : Ok noise
      ok-noise = ok-* Λ (ok-* t ok-spread)

      mean-noise : mean noise ≈ (Λ * (t * v))
      mean-noise = trans (mean-* Λ (ok-* t ok-spread)) (*-cong refl (mean-* t ok-spread))

      combine : ∀ {f g} → Ok f → Ok g → (∀ ω → f ω ≤ (((1# + r) * g ω) + ((1# + r′) * noise ω))) →
        mean f ≤ (((1# + r) * mean g) + ((1# + r′) * (Λ * (t * v))))
      combine okf okg le = ≤-respʳ-≈ (trans (mean-+ (ok-* _ okg) (ok-* _ ok-noise))
          (+-cong (mean-* _ okg) (trans (mean-* _ ok-noise) (*-cong refl mean-noise))))
        (mean-mono okf (ok-+ (ok-* _ okg) (ok-* _ ok-noise)) le)

      swap-sq : ∀ x y → sq (x - y) ≈ sq (y - x)
      swap-sq = solve 2 (λ x y → (x :+ (:- y)) :* (x :+ (:- y)) := (y :+ (:- x)) :* (y :+ (:- x))) refl

      chain : ∀ x y z → ((y - z) + (x - y)) ≈ (x - z)
      chain = solve 3 (λ x y z → (y :+ (:- z)) :+ (x :+ (:- y)) := x :+ (:- z)) refl

    forward-step : error Π θ law k φ h n t ≤ (((1# + r) * lim) + ((1# + r′) * (Λ * (t * v))))
    forward-step = combine (ok-miss n t) ok-limit (λ ω → ≤-trans
      (≤-respʳ-≈ (trans (law-+ (P ω) _ _) (+-cong (law-const (P ω) _) (law-* (P ω) _ _)))
        (law-mono (P ω) (λ z → young 0≤r 0≤r′ inverse (h (mid ω) - θ ω) (h (out n t ω z) - h (mid ω)) (h (out n t ω z) - θ ω) (chain _ _ _))))
      (+-mono-≤ˡ _ (*-monoˡ (0≤one+ 0≤r′) (settles reg n t e ω))))

    backward-step : lim ≤ (((1# + r) * error Π θ law k φ h n t) + ((1# + r′) * (Λ * (t * v))))
    backward-step = combine ok-limit (ok-miss n t) (λ ω → ≤-trans
      (≤-respˡ-≈ (law-const (P ω) _) (≤-respʳ-≈ (trans (law-+ (P ω) _ _) (+-cong (law-* (P ω) _ _) (law-* (P ω) _ _)))
        (law-mono (P ω) (λ z → young 0≤r 0≤r′ inverse (h (out n t ω z) - θ ω) (h (mid ω) - h (out n t ω z)) (h (mid ω) - θ ω) (chain _ _ _)))))
      (+-mono-≤ˡ _ (*-monoˡ (0≤one+ 0≤r′) (≤-respˡ-≈ (law-cong (P ω) (λ z → swap-sq _ _)) (settles reg n t e ω)))))

  forward : Forward Π θ law k φ h Λ
  forward = forward-step

  backward : Backward Π θ law k φ h Λ
  backward = backward-step

  module _ (exp : Op₁ A) {Δ : Set w₂} (E : Expectation Δ) (X : Posterior exp E) where

    informed : (ex : Exp exp) → ∀ {D u i} → Expectation.mean E (Posterior.info X) ≤ i → AtMost Π θ law k φ h exp E X D u →
      exp (D + D) ≤ (i * u)
    informed ex {D} {u} {i} le le′ = ≤-respˡ-≈ (trans (sym (exp-+ _ _)) (exp-cong
        (solve 2 (λ d e → (:- (e :+ e)) :+ ((d :+ e) :+ (d :+ e)) := d :+ d) refl D e)))
      (≤-trans (*-mono-≤-nonneg (0≤exp _) low) (*-monoˡ (≤-trans (0≤exp _) low) le′))
      where
      open Exp ex
      open Bounds exp E ex
      e : A
      e = Expectation.mean E (Posterior.h X)
      low : exp (- (e + e)) ≤ i
      low = ≤-trans (sharp X) le

    0≤i : (ex : Exp exp) → ∀ {i} → Expectation.mean E (Posterior.info X) ≤ i → 0# ≤ i
    0≤i ex le = ≤-trans (0≤exp _) (≤-trans (sharp X) le)
      where open Bounds exp E ex

    reused : Reused Π θ law k φ h exp E X Λ
    reused ex reg N tN eN r r′ W i D le loss = ≤-trans (informed ex le loss) (*-monoˡ (0≤i ex le) (forward reg N tN eN r r′ W))

    transferred : Transferred Π θ law k φ h exp E X Λ
    transferred ex reg M tM N tN eM eN r r′ W i D le loss = ≤-trans (reused ex reg N tN eN r r′ W i D le loss)
      (*-monoˡ (0≤i ex le) (+-mono-≤ _ (*-monoˡ (0≤one+ (Weights.0≤r W)) (backward reg M tM eM r r′ W))))
