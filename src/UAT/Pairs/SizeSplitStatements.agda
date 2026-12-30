{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Which part of an embedder's loss grows with the size of the sets: the
-- statements (UAT.md, B32a).  The model and the notation are those of
-- UAT.Pairs.SizeTransferStatements, for one direction c of θ.
--
-- Let the variances vm, from m data, and um, from their pool, be attained at
-- z and p.  Then δ = Ŝ p − S z is what the pool's estimate gets wrong on one
-- datum, and p − z is what that error sees of the parameters.
--
--   seen, leak     seen = m E δ², leak = the prior form of p − z
--   SplitLoss      um − vm = seen + leak
--   SplitTransfer  uN ≤ vN + (1 + s) (w − vN) + (1 + s′) (λ seen + leak), λ = m / N:
--                  only the leak is not divided by N / m, as vN nearly is
--   NoLeak         leak = 0 if θ and ψ have flat priors (or there is no ψ)
--   SameLoss       then uN vm = um vN: the mean KL divergence, ½ log (u / v), is
--                  the same at every size
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.SizeSplitStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.FloorStatements F L using (energy; along; Model; Variance)
open import UAT.Pairs.SizeTransferStatements F L using (Share; toward; prior; Reused; Flatθ; Flatψ)

module _ {R : ℕ} (law : Law R) (k n : ℕ) {l : ℕ} (φ : Fin l → Fin R → A) (M : Model law k n φ) where

  open Model M

  seen leak : ∀ m c v u → Variance law k n (full m) c v → Variance law k n (pooled m) c u → A
  seen m _ _ _ (_ , x , y , _) (_ , x′ , y′ , _) =
    fromℕ m * energy law (λ r → (along law x′ T̂ r + along law y′ Û r) - toward law k n φ M x y r)
  leak _ _ _ _ (_ , x , y , _) (_ , x′ , y′ , _) =
    prior law k n φ M (λ i → x′ i - x i) (λ j → y′ j - y j)

  SplitLoss SplitTransfer NoLeak SameLoss : Set _
  SplitLoss = ∀ m c v u (V : Variance law k n (full m) c v) (U : Variance law k n (pooled m) c u) →
    (u - v) ≈ (seen m c v u V U + leak m c v u V U)
  SplitTransfer = ∀ m N λ′ → Share m N λ′ → ∀ c vm um vN uN w →
    (V : Variance law k n (full m) c vm) (U : Variance law k n (pooled m) c um) →
    Variance law k n (full N) c vN → Variance law k n (pooled N) c uN → Reused law k n φ M λ′ m c vm V N w →
    ∀ s s′ → 0# ≤ s → 0# ≤ s′ → (s * s′) ≈ 1# →
    uN ≤ (vN + (((1# + s) * (w - vN)) + ((1# + s′) * ((λ′ * seen m c vm um V U) + leak m c vm um V U))))
  NoLeak = Flatθ law k n φ M → Flatψ law k n φ M → ∀ m c v u
    (V : Variance law k n (full m) c v) (U : Variance law k n (pooled m) c u) → leak m c v u V U ≈ 0#
  SameLoss = Flatθ law k n φ M → Flatψ law k n φ M → ∀ m N λ′ → Share m N λ′ → ∀ c vm um vN uN →
    Variance law k n (full m) c vm → Variance law k n (pooled m) c um →
    Variance law k n (full N) c vN → Variance law k n (pooled N) c uN → (uN * vm) ≈ (um * vN)
