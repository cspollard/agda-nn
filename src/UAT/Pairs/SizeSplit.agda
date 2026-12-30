{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Which part of an embedder's loss grows with the size of the sets: the
-- proofs of UAT.Pairs.SizeSplitStatements.
--
--   split-loss      um − vm is the norm of the difference of the two
--                   estimates at m (sub-norm), and that norm is m E δ² plus
--                   the prior form of p − z
--   split-transfer  the proof of SizeTransfer, but the difference of the two
--                   estimates at N is λ seen + leak exactly: only the first
--                   term has the factor λ = m / N
--   no-leak         a prior form with zero matrices is 0
--   same-loss       with flat priors λ times the maximiser at m is the one at
--                   N, so vN = λ vm and uN = λ um
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.SizeSplit
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ; +-mono-≤-≤)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.SpreadStatements F L using (Law; Matrix; Symmetric; Nonnegative; form)
open import UAT.Pairs.FloorStatements F L
open import UAT.Pairs.Floor F L
open import UAT.Pairs.SizeTransferStatements F L
open import UAT.Pairs.SizeTransferForms F L
open import UAT.Pairs.SizeTransfer F L
open import UAT.Pairs.SizeSplitStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- With flat priors the maximiser scales with the size of the data

private
  module Flat {R : ℕ} (law : Law R) (k n : ℕ) (Hθ : Matrix k) (Hψ : Matrix n)
    (symθ : Symmetric k Hθ) (symψ : Symmetric n Hψ) (posθ : Nonnegative k Hθ) (posψ : Nonnegative n Hψ)
    (T : Fin k → Fin R → A) (U : Fin n → Fin R → A)
    (noP : ∀ z w → Forms.P law k n Hθ Hψ symθ symψ posθ posψ T U z w ≈ 0#) where

    open Law law using (mean)
    open Forms law k n Hθ Hψ symθ symψ posθ posψ T U

    scaled : ∀ m N λ′ → Share m N λ′ → ∀ c vm vN →
      Variance law k n (after law k n Hθ Hψ T U m) c vm →
      Variance law k n (after law k n Hθ Hψ T U N) c vN → vN ≈ (λ′ * vm)
    scaled m N λ′ sh c vm vN varm varN = ≤-antisym′
      (≤-respˡ-≈ (proj₂ (proj₂ (proj₂ varN))) (≤-respʳ-≈ valw (proj₁ at-w _ _)))
      (≤-respˡ-≈ (trans (proj₂ (proj₂ (proj₂ at-w))) valw) (proj₁ varN _ _))
      where
      module Z = Stationary m c vm varm
      zm w : D
      zm = Z.point
      w = comb λ′ zm 0# zm
      Sw : ∀ r → S w r ≈ (λ′ * S zm r)
      Sw r = trans (S-comb λ′ zm 0# zm r) (trans (+-cong refl (zeroˡ _)) (+-identityʳ _))
      lin : ∀ z → dot c z ≈ B N w z
      lin z = trans (Z.lin z) (sym (+-cong (trans (*-cong refl (trans (mean-cong law (λ r →
                trans (*-cong (Sw r) refl) (*-assoc λ′ (S zm r) (S z r)))) (mean-*ˡ law λ′ _)))
              (trans (sym (*-assoc _ _ _)) (*-cong (trans (*-comm _ _) (Share.λN sh)) refl)))
            (trans (noP w z) (sym (noP zm z)))))
      at-w = variance-at N c w lin
      valw : B N w w ≈ (λ′ * vm)
      valw = trans (sym (lin w)) (trans (dot-comb c λ′ zm 0# zm)
        (trans (+-cong refl (zeroˡ _)) (trans (+-identityʳ _) (*-cong refl (trans (Z.lin zm) (sym Z.val))))))

------------------------------------------------------------------------
-- The statements

module _ {R : ℕ} (law : Law R) (k n : ℕ) {l : ℕ} (φ : Fin l → Fin R → A) (M : Model law k n φ) where

  open Law law using (mean)
  open Model M
  open Setting law k n φ M

  private
    -- the norm of the difference of the two estimates at m
    module Diff (m : ℕ) (c : Fin k → A) (vm um : A)
      (var : Variance law k n (full m) c vm) (varp : Variance law k n (pooled m) c um) where

      module Z = At m c vm var
      module Q = Pool.Stationary m c um varp
      zm p : D
      zm = Z.point
      p = Q.point
      d : Fin R → A
      d = sub (Ŝ p) (S zm)

      pool-lin : ∀ z → dot c z ≈ ((fromℕ m * inner law (Ŝ p) (S z)) + P p z)
      pool-lin z = trans (Q.lin z) (+-cong (*-cong refl (sym (linear-score (Ŝ p) (linear-Ŝ p) z))) refl)

      loss : E m d (p ⊖ zm) d (p ⊖ zm) ≈ (um - vm)
      loss = Full.sub-norm m (Ŝ p) p (S zm) zm (sym Q.val) (sym Z.val)
        (trans (sym (pool-lin zm)) (trans (Z.lin zm) (sym Z.val)))

      δ-energy : energy law d ≈ energy law (λ r →
        (along law (proj₁ p) T̂ r + along law (proj₂ p) Û r) - toward law k n φ M (proj₁ zm) (proj₂ zm) r)
      δ-energy = energy-cong law (λ r →
        solve 3 (λ o a b → o :* a :+ (:- o) :* b := o :* a :+ (:- (o :* b))) refl 1# (Ŝ p r) (S zm r)
          ⟨≈⟩ +-cong (*-identityˡ _) (-‿cong (*-identityˡ _)))
        where
        infixr 2 _⟨≈⟩_
        _⟨≈⟩_ : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
        _⟨≈⟩_ = trans

      δ : A
      δ = fromℕ m * energy law (λ r →
        (along law (proj₁ p) T̂ r + along law (proj₂ p) Û r) - toward law k n φ M (proj₁ zm) (proj₂ zm) r)

      leak′ : A
      leak′ = prior law k n φ M (λ i → proj₁ p i - proj₁ zm i) (λ j → proj₂ p j - proj₂ zm j)

      diff-P : P (p ⊖ zm) (p ⊖ zm) ≈ leak′
      diff-P = +-cong (form-cong k Pθ (λ i → eq (proj₁ p i) (proj₁ zm i)))
                      (form-cong n Pψ (λ j → eq (proj₂ p j) (proj₂ zm j)))
        where
        eq : ∀ x y → ((1# * x) + ((- 1#) * y)) ≈ (x - y)
        eq x y = +-cong (*-identityˡ x) (-1* y)
        form-cong : ∀ q (H : Matrix q) {x y : Fin q → A} → (∀ i → x i ≈ y i) → form q H x x ≈ form q H y y
        form-cong q H h = total-cong q (λ i → total-cong q (λ j → *-cong (*-cong (h i) refl) (h j)))

  split-loss : SplitLoss law k n φ M
  split-loss m c v u V U = trans (sym D′.loss) (+-cong (*-cong refl D′.δ-energy) D′.diff-P)
    where
    module D′ = Diff m c v u V U

  split-transfer : SplitTransfer law k n φ M
  split-transfer m N λ′ sh c vm um vN uN w var varp varN varpN re s s′ 0≤s 0≤s′ ss′ =
    ≤-trans uN≤t (≤-respˡ-≈ (solve 2 (λ v t → v :+ (t :+ (:- v)) := t) refl vN t) (+-mono-≤ˡ vN bound))
    where
    module D′ = Diff m c vm um var varp
    open D′ using (module Z; zm; p; d; pool-lin)
    module W = At N c vN varN
    module Sz = Sizes m N λ′ sh c
    zN : D
    zN = W.point
    f₁ f₂ f₃ : Fin R → A
    f₁ r = λ′ * Ŝ p r
    f₂ r = λ′ * S zm r
    f₃ = S zN
    t : A
    t = (λ′ * (fromℕ m * energy law (Ŝ p))) + P p p

    uN≤t : uN ≤ t
    uN≤t = let w′ , h = linear-* law φ λ′ {f = Ŝ p} (linear-Ŝ p) in
      least-pooled N c f₁ t (Sz.reused (Ŝ p) p pool-lin) w′ h uN varpN

    n₁ : E N f₁ p f₁ p ≈ t
    n₁ = +-cong (scaled-size m N λ′ sh (Ŝ p)) refl
    n₂ : E N f₂ zm f₂ zm ≈ w
    n₂ = trans (+-cong (scaled-size m N λ′ sh (S zm)) refl) (sym (reused-is m N λ′ sh c vm var w re))
    n₃ : E N f₃ zN f₃ zN ≈ vN
    n₃ = sym W.val
    c₃ : dot c zN ≈ vN
    c₃ = trans (W.lin zN) (sym W.val)
    c₁₃ : E N f₁ p f₃ zN ≈ vN
    c₁₃ = trans (+-cong (Sz.size-cross (Ŝ p) zN) refl) (trans (sym (pool-lin zN)) c₃)
    c₂₃ : E N f₂ zm f₃ zN ≈ vN
    c₂₃ = trans (+-cong (Sz.size-cross (S zm) zN) refl) (trans (sym (Z.lin zN)) c₃)

    whole : E N (sub f₁ f₃) (p ⊖ zN) (sub f₁ f₃) (p ⊖ zN) ≈ (t - vN)
    whole = Full.sub-norm N f₁ p f₃ zN n₁ n₃ c₁₃
    second : E N (sub f₂ f₃) (zm ⊖ zN) (sub f₂ f₃) (zm ⊖ zN) ≈ (w - vN)
    second = Full.sub-norm N f₂ zm f₃ zN n₂ n₃ c₂₃

    first : E N (sub f₁ f₂) (p ⊖ zm) (sub f₁ f₂) (p ⊖ zm) ≈ ((λ′ * D′.δ) + D′.leak′)
    first = +-cong (trans (*-cong refl (energy-cong law (λ r →
          solve 5 (λ o o′ l a b → o :* (l :* a) :+ o′ :* (l :* b) := l :* (o :* a :+ o′ :* b)) refl
            1# (- 1#) λ′ (Ŝ p r) (S zm r))))
        (trans (scaled-size m N λ′ sh d) (*-cong refl (*-cong refl D′.δ-energy))))
      D′.diff-P

    bound : (t - vN) ≤ (((1# + s) * (w - vN)) + ((1# + s′) * ((λ′ * D′.δ) + D′.leak′)))
    bound = ≤-respˡ-≈ whole (≤-trans (Full.triangle N f₁ p f₂ zm f₃ zN s s′ 0≤s′ ss′)
      (+-mono-≤-≤ (≤-reflexive (*-cong refl second)) (≤-reflexive (*-cong refl first))))

  no-leak : NoLeak law k n φ M
  no-leak flatθ flatψ m c v u V U =
    trans (+-cong (form-flat law k n φ M k Pθ flatθ _ _) (form-flat law k n φ M n Pψ flatψ _ _)) (+-identityˡ 0#)

  same-loss : SameLoss law k n φ M
  same-loss flatθ flatψ m N λ′ sh c vm um vN uN var varp varN varpN =
    trans (*-cong uN≈ refl) (trans (trans (*-assoc λ′ um vm) (trans (*-cong refl (*-comm um vm)) (sym (*-assoc λ′ vm um))))
      (trans (*-comm _ um) (*-cong refl (sym vN≈))))
    where
    noP : ∀ (z w : D) → P z w ≈ 0#
    noP z w = trans (+-cong (form-flat law k n φ M k Pθ flatθ _ _) (form-flat law k n φ M n Pψ flatψ _ _))
      (+-identityˡ 0#)
    vN≈ : vN ≈ (λ′ * vm)
    vN≈ = Flat.scaled law k n Pθ Pψ symθ symψ posθ posψ T U noP m N λ′ sh c vm vN var varN
    uN≈ : uN ≈ (λ′ * um)
    uN≈ = Flat.scaled law k n Pθ Pψ symθ symψ posθ posψ T̂ Û noP m N λ′ sh c um uN varp varpN
