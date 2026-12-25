{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Series.Convergence
-- (UPSTREAM.md).  Same parameters as the target module.
--
--   halves           2⁻ⁿ, as 1/[1+ idx n ] (agda-reals' Inverse.Approx)
--   halves≤          2⁻ⁿ ≤ 1/(n+1)
--   geometric-limit  in an Archimedean Cauchy-complete field a sequence
--                    with ∣ s (n+1) − s n ∣ ≤ C · 2⁻ⁿ has a limit l, with
--                    ∣ s n − l ∣ ≤ 2C · 2⁻ⁿ
--
-- By induction ∣ s (k+n) − s n ∣ ≤ 2C · 2⁻ⁿ − 2C · 2⁻⁽ᵏ⁺ⁿ⁾, so the terms with
-- the indices k ⊗ B, for a natural number B ≥ 2C, are a regular sequence.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Series.Geometric
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality.Core using (subst)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F
  using (1/[1+_]; IsCauchyComplete; IsRegular; mkWithin; module Within)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-lower; ∣∣≤-upper; ∣∣≤-intro; ∣-∣-tri; ∣x-y∣≈∣y-x∣; ≈0⇒∣∣≤; *-mono-≤ˡ; 0≤*0≤)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]-anti; bound-ℕ)
open import Data.Real.Abstract.Field.Properties F using (0≤+0≤; x≤x+y; x-y≤x)
open import Data.Real.Abstract.Inverse.Approx F L using (idx; k≤idx; half; half-idx; half+half)
open import Data.Real.Abstract.Series.Convergence F L using (arch-≤)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

halves : ℕ → A
halves n = 1/[1+ idx n ]

halves≤ : ∀ n → halves n ≤ 1/[1+ n ]
halves≤ n = 1/[1+]-anti (k≤idx n)

private
  -- 2C · 2⁻⁽ⁿ⁺¹⁾ = C · 2⁻ⁿ
  double : ∀ C n → ((C + C) * halves (suc n)) ≈ (C * halves n)
  double C n = trans (*-cong refl (sym (half-idx n)))
    (trans (solve 3 (λ C h x → (C :+ C) :* (h :* x) := C :* ((h :+ h) :* x)) refl C half (halves n))
           (*-cong refl (trans (*-cong half+half refl) (*-identityˡ _))))

  k≤k⊗ : ∀ k B → k ℕ.≤ (k ⊗ B)
  k≤k⊗ k B = ℕP.≤-trans (ℕP.m≤m*n k (suc B)) (ℕP.m≤n+m (k ℕ.* suc B) B)

module Limit (arch : IsArchimedean) (CC : IsCauchyComplete)
    (s : ℕ → A) {C : A} (0≤C : 0# ≤ C) (step : ∀ n → ∣ s (suc n) - s n ∣ ≤ (C * halves n)) where

  private
    D : A
    D = C + C

    0≤D : 0# ≤ D
    0≤D = 0≤+0≤ 0≤C 0≤C

    far : ∀ n k → ∣ s (k ℕ.+ n) - s n ∣ ≤ ((D * halves n) - (D * halves (k ℕ.+ n)))
    far n zero    = ≈0⇒∣∣≤ (-‿inverseʳ (s n)) (≤-respʳ-≈ (sym (-‿inverseʳ _)) ≤-refl)
    far n (suc k) = ≤-respʳ-≈
      (trans (+-cong (sym (double C (k ℕ.+ n))) refl)
      (trans (+-cong refl (+-cong refl (-‿cong (trans (distribʳ (halves (k ℕ.+ n)) C C)
                (+-cong (sym (double C (k ℕ.+ n))) (sym (double C (k ℕ.+ n))))))))
             (solve 2 (λ x y → y :+ (x :- (y :+ y)) := x :- y) refl (D * halves n) (D * halves (suc (k ℕ.+ n))))))
      (∣-∣-tri (step (k ℕ.+ n)) (far n k))

    later : ∀ {n m} → n ℕ.≤ m → ∣ s m - s n ∣ ≤ (D * halves n)
    later {n} {m} n≤m = ≤-trans
      (subst (λ i → ∣ s i - s n ∣ ≤ ((D * halves n) - (D * halves i))) (ℕP.m∸n+n≡m n≤m) (far n (m ℕ.∸ n)))
      (x-y≤x (0≤*0≤ 0≤D (0≤1/[1+] (idx m))))

    B : ℕ
    B = proj₁ (bound-ℕ arch D)

    N : ℕ → ℕ
    N k = k ⊗ B

    small : ∀ k → (D * halves (N k)) ≤ 1/[1+ k ]
    small k = ≤-trans (*-mono-≤ˡ 0≤D (halves≤ (N k))) (*1/[1+]-⊗≤ B k (proj₂ (bound-ℕ arch D)))

    regular : IsRegular (λ k → s (N k))
    regular m n = mkWithin (∣∣≤-lower near)
      (≤-respˡ-≈ (solve 2 (λ x y → :- (x :- y) := y :- x) refl (s (N m)) (s (N n))) (∣∣≤-upper near))
      where
      near : ∣ s (N m) - s (N n) ∣ ≤ (1/[1+ m ] + 1/[1+ n ])
      near = [ (λ m≤n → ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (s (N n)) (s (N m)))
                          (≤-trans (later m≤n) (≤-trans (small m) (x≤x+y (0≤1/[1+] n)))))
             , (λ n≤m → ≤-trans (later n≤m) (≤-trans (small n)
                          (≤-respʳ-≈ (+-comm 1/[1+ n ] 1/[1+ m ]) (x≤x+y (0≤1/[1+] m))))) ]′
             (ℕP.≤-total (N m) (N n))

  has-limit : Σ[ l ∈ A ] (∀ n → ∣ s n - l ∣ ≤ ((C + C) * halves n))
  has-limit = l , λ n → arch-≤ arch (near n)
    where
    lim = IsCauchyComplete.limit CC (λ k → s (N k)) regular

    l : A
    l = proj₁ lim

    at : ∀ k → ∣ s (N k) - l ∣ ≤ 1/[1+ k ]
    at k = ∣∣≤-intro (Within.upper (proj₂ lim k))
      (≤-respˡ-≈ (solve 2 (λ x y → y :- x := :- (x :- y)) refl (s (N k)) l) (Within.lower (proj₂ lim k)))

    near : ∀ n k → ∣ s n - l ∣ ≤ ((D * halves n) + 1/[1+ k ])
    near n k = ∣-∣-tri
      (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (s (N (n ℕ.+ k))) (s n))
                 (later (ℕP.≤-trans (ℕP.m≤m+n n k) (k≤k⊗ (n ℕ.+ k) B))))
      (≤-trans (at (n ℕ.+ k)) (1/[1+]-anti (ℕP.m≤n+m k n)))

geometric-limit : IsArchimedean → IsCauchyComplete → ∀ (s : ℕ → A) {C} → 0# ≤ C →
  (∀ n → ∣ s (suc n) - s n ∣ ≤ (C * halves n)) → Σ[ l ∈ A ] (∀ n → ∣ s n - l ∣ ≤ ((C + C) * halves n))
geometric-limit = Limit.has-limit
