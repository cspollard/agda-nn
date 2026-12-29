{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The spread is at most the mean: the proofs of SpreadByMean and Transfer
-- of UAT.Pairs.ScalingStatements.
--
--   spread-by-mean  by Cauchy–Schwarz over two independent runs,
--                   tr (GC GC) ≤ (tr GC)², and ⟨b , C b⟩ ≤ H₀₀ tr GC
--   transfer        pointwise
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.ScalingSpread
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; suc)
open import Level using (Level)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤;
  *-mono-≤-nonneg; *-mono-<-pos; square-nonneg; <0⇒0<-; 0<+0<)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Vector; Matrix; Symmetric; Nonnegative; form; trace; _⊗_)
open import UAT.Pairs.Floor F L using (0≤+; 0≤*; total-cong; total-+; total-*ˡ; total-zero)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; ≤-addʳ; total-*ʳ; total-swap; total-*-total;
  sum₂; sum₂-cong; sum₂-+; sum₂-*ˡ; sum₂-total)
open import UAT.Pairs.ScalingStatements F L
open import UAT.Pairs.ScalingMeans F L using (module Means)
open import UAT.Pairs.ScalingCauchy F L using (half+half; 0≤½; form-cauchy)
open import UAT.Pairs.ScalingQuadratic F L using (module Form)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  ½ : A
  ½ = 1/[1+ 1 ]

  sq : A → A
  sq x = x * x

  variable
    w : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

module _ {Ω : Set w} (E : Expectation Ω) (p : ℕ) (ξ : Ω → Fin p → A)
         (C : Matrix p) (K₃ : Fin p → Matrix p) (K₄ : Fin p → Fin p → Matrix p)
         (moments : Moments E p ξ C K₃ K₄)
         (H : Matrix (suc p)) (Hs : Symmetric (suc p) H) where

  open Expectation E
  open Means E
  open Moments moments
  open Form E p ξ
  open Laws C K₃ K₄ moments using (ok-quad; mean-quad; ok-bilin; mean-bilin; ok-sum₂; mean-sum₂; S₁;
    trace-sum; mean-Q)

  private
    b : Vector p
    b = mixed E p ξ H
    G : Matrix p
    G = inner E p ξ H
    h₀ : A
    h₀ = H zero zero
    τ : A
    τ = trace p (_⊗_ p G C)
    Gs : Symmetric p G
    Gs i j = Hs (suc i) (suc j)

  module _ (H⪰0 : Nonnegative (suc p) H) where

    private
      e₀ : Vector (suc p)
      e₀ zero    = 1#
      e₀ (suc _) = 0#

      tail : Ω → Vector (suc p)
      tail r zero    = 0#
      tail r (suc i) = ξ r i

      y : Ω → Vector p
      y r i = total p (λ j → G j i * ξ r j)

      zero-left : ∀ (w z : Vector (suc p)) → total (suc p) (λ j → (0# * w j) * z j) ≈ 0#
      zero-left w z = total-zero (suc p) {λ j → (0# * w j) * z j}
        (λ j → trans (*-cong (zeroˡ (w j)) refl) (zeroˡ (z j)))

      drop-head : ∀ (w z : Vector (suc p)) → z zero ≈ 0# →
        total (suc p) (λ j → w j * z j) ≈ total p (λ j → w (suc j) * z (suc j))
      drop-head w z h = trans (+-cong (trans (*-cong refl h) (zeroʳ (w zero))) refl) (+-identityˡ _)

      form-tail : ∀ r (z : Vector (suc p)) → z zero ≈ 0# → form (suc p) H (tail r) z ≈
        total p (λ i → total p (λ j → (ξ r i * G i j) * z (suc j)))
      form-tail r z h = trans (+-cong (zero-left (H zero) z)
          (total-cong p (λ i → drop-head (λ j → ξ r i * H (suc i) j) z h)))
        (+-identityˡ _)

      cross-tail : ∀ r r′ → form (suc p) H (tail r) (tail r′) ≈ dot (y r) r′
      cross-tail r r′ = trans (form-tail r (tail r′) refl)
        (trans (total-swap p p (λ i j → (ξ r i * G i j) * ξ r′ j))
          (total-cong p (λ j → trans (total-*ʳ p (ξ r′ j) (λ i → ξ r i * G i j))
            (*-cong (total-cong p (λ i → *-comm (ξ r i) (G i j))) refl))))

      quad-tail : ∀ r → form (suc p) H (tail r) (tail r) ≈ quad G r
      quad-tail r = trans (form-tail r (tail r) refl) (sum₂-cong p (λ i j → move (ξ r i) (G i j) (ξ r j)))
        where
        move : ∀ x g y → ((x * g) * y) ≈ (g * (x * y))
        move = solve 3 (λ x g y → (x :* g) :* y := g :* (x :* y)) refl

      quad≥0 : ∀ r → 0# ≤ quad G r
      quad≥0 r = ≤-respʳ-≈ (quad-tail r) (H⪰0 (tail r))

      lower : ∀ (z : Vector (suc p)) →
        total p (λ i → total (suc p) (λ j → (0# * H (suc i) j) * z j)) ≈ 0#
      lower z = total-zero p {λ i → total (suc p) (λ j → (0# * H (suc i) j) * z j)}
        (λ i → zero-left (H (suc i)) z)

      head-value : form (suc p) H e₀ e₀ ≈ h₀
      head-value = trans (+-cong
          (trans (+-cong (trans (*-cong (*-identityˡ h₀) refl) (*-identityʳ h₀))
            (total-zero p {λ j → (1# * H zero (suc j)) * 0#} (λ j → zeroʳ _))) (+-identityʳ h₀))
          (lower e₀))
        (+-identityʳ h₀)

      0≤h₀ : 0# ≤ h₀
      0≤h₀ = ≤-respʳ-≈ head-value (H⪰0 e₀)

      head-tail : ∀ r → form (suc p) H e₀ (tail r) ≈ dot b r
      head-tail r = trans (+-cong
          (trans (drop-head (λ j → 1# * H zero j) (tail r) refl)
            (total-cong p (λ j → *-cong (*-identityˡ (b j)) refl)))
          (lower (tail r)))
        (+-identityʳ _)

      0≤τ : 0# ≤ τ
      0≤τ = ≤-respʳ-≈ (mean-quad G) (mean-nonneg (ok-quad G) quad≥0)

      -- ⟨b , C b⟩ ≤ h₀ τ
      lin-bound : form p C b b ≤ (h₀ * τ)
      lin-bound = ≤-respˡ-≈ (mean-bilin b b) (≤-respʳ-≈ (mean-scaled h₀ (ok-quad G) (mean-quad G))
        (mean-mono (ok-bilin b b) (ok-* h₀ (ok-quad G)) (λ r →
          ≤-respˡ-≈ (*-cong (head-tail r) (head-tail r))
            (≤-respʳ-≈ (*-cong head-value (quad-tail r)) (form-cauchy (suc p) H Hs H⪰0 e₀ (tail r))))))

      -- the other run, r fixed
      other : ∀ r → form p C (y r) (y r) ≤ (quad G r * τ)
      other r = ≤-respˡ-≈ (mean-bilin (y r) (y r)) (≤-respʳ-≈
        (mean-scaled (quad G r) (ok-quad G) (mean-quad G))
        (mean-mono (ok-bilin (y r) (y r)) (ok-* (quad G r) (ok-quad G)) (λ r′ →
          ≤-respˡ-≈ (*-cong (cross-tail r r′) (cross-tail r r′))
            (≤-respʳ-≈ (*-cong (quad-tail r) (quad-tail r′))
              (form-cauchy (suc p) H Hs H⪰0 (tail r) (tail r′))))))

      col : Fin p → Vector p
      col i j = G j i

      ok-pair : ∀ i k → Ok (λ r → C i k * (y r i * y r k))
      ok-pair i k = ok-* (C i k) (ok-bilin (col i) (col k))

      ok-both : Ok (λ r → form p C (y r) (y r))
      ok-both = ok-cong (λ r → sum₂-cong p (λ i k → sym (move (y r i) (C i k) (y r k))))
        (ok-sum₂ (λ i k r → C i k * (y r i * y r k)) ok-pair)
        where
        move : ∀ x g y → ((x * g) * y) ≈ (g * (x * y))
        move = solve 3 (λ x g y → (x :* g) :* y := g :* (x :* y)) refl

      mean-both : mean (λ r → form p C (y r) (y r)) ≈ S₁ G
      mean-both = trans (mean-cong ok-both (λ r → sum₂-cong p (λ i k → move (y r i) (C i k) (y r k))))
        (trans (mean-sum₂ (λ i k r → C i k * (y r i * y r k)) ok-pair)
          (trans (sum₂-cong p (λ i k → trans (mean-scaled (C i k) (ok-bilin (col i) (col k))
              (mean-bilin (col i) (col k)))
            (trans (sym (sum₂-*ˡ p (C i k) _)) (sum₂-cong p (λ j n →
              trans (*-cong refl (*-cong (*-cong (Gs j i) refl) refl))
                (shuffle (C i k) (G i j) (C j n) (G n k) (Gs n k)))))))
            (total-cong p (λ i → trans (total-cong p (λ k → refl))
              (total-swap p p (λ k j → total p (λ n → (G i j * G k n) * (C i k * C j n))))))))
        where
        move : ∀ x g y → ((x * g) * y) ≈ (g * (x * y))
        move = solve 3 (λ x g y → (x :* g) :* y := g :* (x :* y)) refl
        shuffle : ∀ c g d h {h′} → h ≈ h′ → (c * ((g * d) * h)) ≈ ((g * h′) * (c * d))
        shuffle c g d h {h′} e = trans (*-cong refl (*-cong refl e))
          (solve 4 (λ c g d h → c :* ((g :* d) :* h) := (g :* h) :* (c :* d)) refl c g d h′)

      trace-bound : S₁ G ≤ (τ * τ)
      trace-bound = ≤-respˡ-≈ mean-both (≤-respʳ-≈
        (trans (mean-scaled τ (ok-quad G) (mean-quad G)) refl)
        (mean-mono ok-both (ok-* τ (ok-quad G)) (λ r → ≤-respʳ-≈ (*-comm _ _) (other r))))

    spread : normalPart E p ξ H C ≤ (sq (mean (Q E p ξ H)) + sq (mean (Q E p ξ H)))
    spread = ≤-respʳ-≈ (sym (*-cong-sum (mean-Q H Hs))) (≤-trans
      (+-mono-≤-≤ (*-monoˡ 0≤½ (≤-respˡ-≈ (sym (trace-sum G Gs)) trace-bound)) lin-bound)
      (≤-respʳ-≈ (sym total-eq) (≤-addʳ _ (0≤* 0≤½ (square-nonneg h₀)))))
      where
      *-cong-sum : ∀ {x y} → x ≈ y → (sq x + sq x) ≈ (sq y + sq y)
      *-cong-sum e = +-cong (*-cong e e) (*-cong e e)
      total-eq : (sq (½ * (h₀ + τ)) + sq (½ * (h₀ + τ))) ≈
        (((½ * (τ * τ)) + (h₀ * τ)) + (½ * (h₀ * h₀)))
      total-eq = trans (first-step ½ h₀ τ) (trans (trans (*-cong half+half refl) (*-identityˡ _))
        (trans (second-step ½ h₀ τ) (+-cong (+-cong refl (trans (*-cong half+half refl) (*-identityˡ _))) refl)))
        where
        first-step : ∀ c h t → (((c * (h + t)) * (c * (h + t))) + ((c * (h + t)) * (c * (h + t)))) ≈
          ((c + c) * (c * ((h + t) * (h + t))))
        first-step = solve 3 (λ c h t → ((c :* (h :+ t)) :* (c :* (h :+ t))) :+ ((c :* (h :+ t)) :* (c :* (h :+ t))) :=
          (c :+ c) :* (c :* ((h :+ t) :* (h :+ t)))) refl
        second-step : ∀ c h t → (c * ((h + t) * (h + t))) ≈ (((c * (t * t)) + ((c + c) * (h * t))) + (c * (h * h)))
        second-step = solve 3 (λ c h t → c :* ((h :+ t) :* (h :+ t)) :=
          ((c :* (t :* t)) :+ ((c :+ c) :* (h :* t))) :+ (c :* (h :* h))) refl

------------------------------------------------------------------------
-- The statements

module _ {Ω : Set w} (E : Expectation Ω) (p : ℕ) (ξ : Ω → Fin p → A) where

  open Expectation E

  spread-by-mean : SpreadByMean E p ξ
  spread-by-mean C K₃ K₄ m H Hs H⪰0 = spread E p ξ C K₃ K₄ m H Hs H⪰0

  transfer : Transfer E p ξ
  transfer C K₃ K₄ m H H′ c le =
    mean-law-free
    where
    open Means E
    x : Ω → Vector (suc p)
    x = run E p ξ
    value : ∀ H → Ok (Q E p ξ H)
    value H = ok-cong (λ r → *-cong refl (sym (expand r))) (ok-* ½ (ok-+ (ok-+ (ok-const _)
        (ok-total p (λ j → ok-* _ (ok₁ j))))
      (ok-total p (λ i → ok-+ (ok-* _ (ok₁ i)) (ok-total p (λ j → ok-* _ (ok₂ i j)))))))
      where
      open Moments m
      move : ∀ x g y → ((x * g) * y) ≈ (g * (x * y))
      move = solve 3 (λ x g y → (x :* g) :* y := g :* (x :* y)) refl
      expand : ∀ r → form (suc p) H (x r) (x r) ≈
        ((((1# * H zero zero) * 1#) + total p (λ j → (1# * H zero (suc j)) * ξ r j)) +
          total p (λ i → ((H (suc i) zero * 1#) * ξ r i) + total p (λ j → H (suc i) (suc j) * (ξ r i * ξ r j))))
      expand r = +-cong refl (total-cong p (λ i → +-cong (col (ξ r i) (H (suc i) zero))
        (total-cong p (λ j → move (ξ r i) (H (suc i) (suc j)) (ξ r j)))))
        where
        col : ∀ x g → ((x * g) * 1#) ≈ ((g * 1#) * x)
        col x g = trans (*-identityʳ _) (trans (*-comm x g) (*-cong (sym (*-identityʳ g)) refl))
    pointwise : ∀ r → Q E p ξ H r ≤ (c * Q E p ξ H′ r)
    pointwise r = ≤-respʳ-≈ (swap ½ c _) (*-monoˡ 0≤½ (le (x r)))
      where
      swap : ∀ h c f → (h * (c * f)) ≈ (c * (h * f))
      swap = solve 3 (λ h c f → h :* (c :* f) := c :* (h :* f)) refl
    mean-law-free : mean (Q E p ξ H) ≤ (c * mean (Q E p ξ H′))
    mean-law-free = ≤-respʳ-≈ (mean-* c (value H′))
      (mean-mono (value H) (ok-* c (value H′)) pointwise)
