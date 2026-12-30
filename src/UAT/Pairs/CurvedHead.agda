{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- From size M to size N with a head of bounded curvature: the proofs of
-- UAT.Pairs.CurvedHeadStatements.
--
--   shift        the tangent part of h (average) − h (centre) has mean 0 over
--                the data, and the rest is at most K Σ (average − centre)²
--   split        the error is the squared bias plus a variance, and a variance
--                is at most the mean square about h (centre) (settles)
--   to-limit,    h (centre) − θ = (settled − θ) + (h (centre) − settled), and
--   from-limit   back, in mean square (young of LinearHead)
--   sharp        exp (2 D) is at most the information times the error
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.CurvedHead
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Level using (Level)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper; ∣*∣≤)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; square-nonneg)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.Floor F L using (0≤+; -1*; total-cong; total-zero; total-*ˡ)
  renaming (mean-cong to law-cong; mean-const to law-const; mean-+ to law-+; mean-*ˡ to law-*; mean-total to law-total)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; ≤-addʳ)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SandwichStatements F L using (Posterior)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.LinearHead F L using (young)
open import UAT.Pairs.PowerLaw F L using (power; sum; mean-sum; drawn-linear; about; 0≤var)
open import UAT.Pairs.SmoothHeadStatements F L
  using (centre; average; spread; miss; error; limit; V; Regular; Size; Weights)
open import UAT.Pairs.SmoothHead F L using (law-mono; one-output; settles; informed; 0≤i)
open import UAT.Pairs.CurvedHeadStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  sq : A → A
  sq x = x * x

  variable
    w₁ w₂ : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

private
  0≤one+ : ∀ {r} → 0# ≤ r → 0# ≤ (1# + r)
  0≤one+ = 0≤+ (<⇒≤ 0<1)

module _ {Ω : Set w₁} (Π : Expectation Ω) (θ : Ω → A) {R : ℕ} (law : Ω → Law R)
  (k : ℕ) (φ : Fin k → Fin R → A) (h : (Fin k → A) → A) where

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

    err : ℕ → A → A
    err = error Π θ law k φ h

    set : ∀ n → A → Ω → A
    set = settled Π θ law k φ h

    bia : ℕ → A → A
    bia = bias Π θ law k φ h

    bnd : A → A → A
    bnd = bend Π θ law k φ h

  shift : ∀ K → Shift Π θ law k φ h K
  shift K cur n t e ω = ∣∣≤-intro
      (≤-respˡ-≈ mean-d (≤-respʳ-≈ mean-bound (law-mono P (λ z → ∣∣≤-lower (tangent ω (av z))))))
      (≤-respˡ-≈ (trans (law-* P (- 1#) d) (trans (-1* _) (-‿cong mean-d)))
        (≤-respˡ-≈ (law-cong P (λ z → sym (-1* _))) (≤-respʳ-≈ mean-bound (law-mono P (λ z → ∣∣≤-upper (tangent ω (av z)))))))
    where
    open Curved cur
    P : Law _
    P = power (law ω) n
    av : Fin _ → Fin k → A
    av = out n t ω
    c : Fin k → A
    c = mid ω
    s : Fin k → A
    s = slope ω
    linear : Fin _ → A
    linear z = total k (λ j → s j * (av z j - c j))
    d : Fin _ → A
    d z = (h (av z) - h c) - linear z

    centred : ∀ j → Law.mean P (λ z → av z j) ≈ c j
    centred j = trans (law-cong P (λ z → sym (+-identityʳ _)))
      (trans (mean-sum (law ω) (φ j) n (λ y → (t * y) + 0#) (λ e → +-cong (*-cong refl e) refl))
        (trans (drawn-linear (law ω) (φ j) n t 0#) (trans (+-identityʳ _) (trans (sym (*-assoc _ _ _)) (trans (*-cong e refl) (*-identityˡ _))))))

    off : ∀ j → Law.mean P (λ z → av z j - c j) ≈ 0#
    off j = trans (law-+ P _ _) (trans (+-cong (centred j) (law-const P _)) (-‿inverseʳ _))

    mean-linear : Law.mean P linear ≈ 0#
    mean-linear = trans (law-total P k _) (total-zero k (λ j → trans (law-* P (s j) _) (trans (*-cong refl (off j)) (zeroʳ _))))

    mean-d : Law.mean P d ≈ (set n t ω - h c)
    mean-d = trans (law-+ P _ _) (trans (+-cong (trans (law-+ P _ _) (+-cong refl (law-const P _)))
        (trans (law-cong P (λ z → sym (-1* _))) (trans (law-* P _ linear) (trans (*-cong refl mean-linear) (zeroʳ _)))))
      (+-identityʳ _))

    mean-bound : Law.mean P (λ z → K * total k (λ j → sq (av z j - c j))) ≈ (K * (t * var-sum ω))
    mean-bound = trans (law-* P K _) (*-cong refl (trans (law-total P k _)
      (trans (total-cong k (one-output Π θ law k φ h 0# n t e ω)) (total-*ˡ k t _))))

  module _ (Λ K : A) (reg : Regular Π θ law k φ h Λ) (cur : Curved Π θ law k φ h K)
    (n : ℕ) (t : A) (e : Size Π θ law k φ h n t) where

    open Regular reg
    open Curved cur

    private
      P : ∀ ω → Law _
      P ω = power (law ω) n

      f : ∀ ω → Fin _ → A
      f ω z = h (out n t ω z)

      noise : Ω → A
      noise ω = Λ * (t * var-sum ω)

      ok-noise : Ok noise
      ok-noise = ok-* Λ (ok-* t ok-spread)

      mean-noise : mean noise ≈ (Λ * (t * v))
      mean-noise = trans (mean-* Λ (ok-* t ok-spread)) (*-cong refl (mean-* t ok-spread))

      apart : ∀ ω → miss Π θ law k φ h n t ω ≈ (sq (set n t ω - θ ω) + Law.var (P ω) (f ω))
      apart ω = about (P ω) (f ω) (θ ω)

      below : ∀ ω → Law.var (P ω) (f ω) ≤ noise ω
      below ω = ≤-trans (≤-respʳ-≈ (trans (+-comm _ _) (sym (about (P ω) (f ω) (h (mid ω))))) (≤-addʳ _ (square-nonneg _)))
        (settles Π θ law k φ h Λ reg n t e ω)

    split-step : (bia n t ≤ err n t) × (err n t ≤ (bia n t + (Λ * (t * v))))
    split-step =
      mean-mono (ok-bias n t) (ok-miss n t) (λ ω → ≤-respʳ-≈ (sym (apart ω)) (≤-addʳ _ (0≤var (P ω) (f ω)))) ,
      ≤-respʳ-≈ (trans (mean-+ (ok-bias n t) ok-noise) (+-cong refl mean-noise))
        (mean-mono (ok-miss n t) (ok-+ (ok-bias n t) ok-noise)
          (λ ω → ≤-respˡ-≈ (sym (apart ω)) (+-mono-≤ˡ _ (below ω))))

  module _ (K : A) (cur : Curved Π θ law k φ h K) (n : ℕ) (t : A) (e : Size Π θ law k φ h n t)
    (r r′ : A) (Wt : Weights Π θ law k φ h r r′) where

    open Curved cur
    open Weights Wt

    private
      combine : ∀ {f g} → Ok f → Ok g → (∀ ω → f ω ≤ (((1# + r) * g ω) + ((1# + r′) * (sq (K * t) * sq (var-sum ω))))) →
        mean f ≤ (((1# + r) * mean g) + ((1# + r′) * bnd K t))
      combine okf okg le = ≤-respʳ-≈ (trans (mean-+ (ok-* _ okg) (ok-* _ ok-curve))
          (+-cong (mean-* _ okg) (trans (mean-* _ ok-curve) (*-cong refl (mean-* _ ok-W)))))
        (mean-mono okf (ok-+ (ok-* _ okg) (ok-* _ ok-curve)) le)
        where
        ok-curve : Ok (λ ω → sq (K * t) * sq (var-sum ω))
        ok-curve = ok-* _ ok-W

      chain : ∀ x y z → ((y - z) + (x - y)) ≈ (x - z)
      chain = solve 3 (λ x y z → (y :+ (:- z)) :+ (x :+ (:- y)) := x :+ (:- z)) refl

      swap-sq : ∀ x y → sq (x - y) ≈ sq (y - x)
      swap-sq = solve 2 (λ x y → (x :+ (:- y)) :* (x :+ (:- y)) := (y :+ (:- x)) :* (y :+ (:- x))) refl

      -- the curvature moves the mean by at most K t S, so its square by the square
      moved : ∀ ω → sq (set n t ω - h (mid ω)) ≤ (sq (K * t) * sq (var-sum ω))
      moved ω = ≤-respʳ-≈ (solve 3 (λ K t s → (K :* (t :* s)) :* (K :* (t :* s)) := ((K :* t) :* (K :* t)) :* (s :* s)) refl K t (var-sum ω))
        (∣∣≤-lower (∣*∣≤ near near))
        where near = shift K cur n t e ω

    to-limit-step : Ok (λ ω → sq (h (mid ω) - θ ω)) → lim ≤ (((1# + r) * bia n t) + ((1# + r′) * bnd K t))
    to-limit-step ok-l = combine ok-l (ok-bias n t) (λ ω → ≤-trans
      (young 0≤r 0≤r′ inverse (set n t ω - θ ω) (h (mid ω) - set n t ω) (h (mid ω) - θ ω) (chain _ _ _))
      (+-mono-≤ˡ _ (*-monoˡ (0≤one+ 0≤r′) (≤-respˡ-≈ (swap-sq _ _) (moved ω)))))

    from-bias : Ok (λ ω → sq (h (mid ω) - θ ω)) → bia n t ≤ (((1# + r) * lim) + ((1# + r′) * bnd K t))
    from-bias ok-l = combine (ok-bias n t) ok-l (λ ω → ≤-trans
      (young 0≤r 0≤r′ inverse (h (mid ω) - θ ω) (set n t ω - h (mid ω)) (set n t ω - θ ω) (chain _ _ _))
      (+-mono-≤ˡ _ (*-monoˡ (0≤one+ 0≤r′) (moved ω))))

  split : ∀ Λ K → Split Π θ law k φ h Λ K
  split Λ K reg cur n t e = split-step Λ K reg cur n t e

  to-limit : ∀ Λ K → ToLimit Π θ law k φ h Λ K
  to-limit Λ K reg cur n t e r r′ Wt = to-limit-step K cur n t e r r′ Wt (Regular.ok-limit reg)

  from-limit : ∀ Λ K → FromLimit Π θ law k φ h Λ K
  from-limit Λ K reg cur n t e r r′ Wt = ≤-trans (proj₂ (split-step Λ K reg cur n t e))
    (+-mono-≤ _ (from-bias K cur n t e r r′ Wt (Regular.ok-limit reg)))

  module _ (exp : Op₁ A) {Δ : Set w₂} (E : Expectation Δ) (X : Posterior exp E) where

    sharp : ∀ Λ K → Sharp Π θ law k φ h exp E X Λ K
    sharp Λ K ex reg cur M tM N tN eM eN r r′ Wt p p′ Wp i D le loss =
      ≤-trans (informed Π θ law k φ h Λ exp E X ex le loss) (*-monoˡ (0≤i Π θ law k φ h Λ exp E X ex le)
        (≤-trans (from-limit Λ K reg cur N tN eN r r′ Wt)
          (+-mono-≤ _ (+-mono-≤ _ (*-monoˡ (0≤one+ (Weights.0≤r Wt)) (to-limit Λ K reg cur M tM eM p p′ Wp))))))
