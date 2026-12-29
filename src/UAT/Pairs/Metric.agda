{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Errors add over data and pass through whatever removes a nuisance: the
-- proofs of UAT.Pairs.MetricStatements.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Metric
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; fromℕ-zero; fromℕ-suc)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ)
import Data.Real.Abstract.Solver.Ring
open import Upstream.Field.Distance F L
open import UAT.Pairs.MetricStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  addʳ : ∀ {x y} c → x ≤ y → (x + c) ≤ (y + c)
  addʳ c h = ≤-respˡ-≈ (+-comm c _) (≤-respʳ-≈ (+-comm c _) (+-mono-≤ˡ c h))

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; :-_; _:=_)

private
  total-const : ∀ N d → total N (λ _ → d) ≈ (fromℕ N * d)
  total-const zero    d = sym (trans (*-cong fromℕ-zero refl) (zeroˡ d))
  total-const (suc N) d = trans (+-cong (sym (*-identityˡ d)) (total-const N d))
    (trans (sym (distribʳ d 1# (fromℕ N))) (*-cong (sym (fromℕ-suc N)) refl))

near-total : ∀ {i} (I : Set i) → Sum I
near-total I zero    h = near-refl ≤-refl
near-total I (suc N) h = near-+ (h zero) (near-total I N (λ m → h (suc m)))

near-repeated : ∀ {i} (I : Set i) → Repeated I
near-repeated I N {d} h = near-resp (total-const N d) (λ _ → refl) (λ _ → refl) (near-total I N h)

budget : ∀ {i j q} {I : Set i} {J : Set j} (D : (I → A) → Set q) (M : ∀ f → D f → J → A) → Budget D M
budget {I = I} D M topical N w ℓ′ fam lin model statistic Dℓ Dlin = topical-near D M topical Dℓ Dlin
  (near-add w (near-repeated I N (λ m → near-trans (model m) (statistic m))))

sup-topical : ∀ {t p} (Θ : Set t) (Ψ : Set p) → SupTopical Θ Ψ
sup-topical Θ Ψ = record
  { closed = λ { {f} s (m , h) → (λ θ → m θ + s) , λ θ → (λ ψ → addʳ s (proj₁ (h θ) ψ)) ,
      λ b ub → ≤-respʳ-≈ (solve 2 (λ b s → (b :+ (:- s)) :+ s := b) refl b s) (addʳ s (proj₂ (h θ) (b - s) (λ ψ →
        ≤-respˡ-≈ (solve 2 (λ x s → (x :+ s) :+ (:- s) := x) refl (f (θ , ψ)) s) (addʳ (- s) (ub ψ))))) }
  ; mono = λ { (m , h) (n , k) le θ → proj₂ (h θ) (n θ) (λ ψ → ≤-trans (le (θ , ψ)) (proj₁ (k θ) ψ)) }
  ; shift = λ _ _ _ → refl }
