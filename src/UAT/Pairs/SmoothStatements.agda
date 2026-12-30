{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- From size m to size N for any model, with what the linear-Gaussian model
-- leaves out as a parameter: the statements (UAT.md, B31h-1).
--
-- A smooth model looks linear-Gaussian near each truth t, with scores, fits
-- and posterior variances of its own.  A bound for the model has to be
-- averaged over the truths, so it must be linear in the losses; those of
-- UAT.Pairs.SizeTransferStatements are not.
--
--   Exp             exp (x + y) = exp x exp y, 1 + x ≤ exp x, and exp respects ≈
--   Bernoulli       1 + r (exp x − 1) ≤ exp (r x) for r ≥ 1
--   LinearFree      with no mismatch, g ≤ (N/m) κ: κ and g are the mean KL
--                   divergences at m and N
--   LinearLoss      with one, 2 g ≤ (N/m) ((1 + s) t/4 + (1 + s′) 2 κ)
--   AnyModel        truths t with a law, and for each a linear-Gaussian model for
--                   the same outputs φ.  Dm and DN are the losses of the model
--                   itself, whatever it is.  If the mean of κ over the truths is at
--                   most Dm + remm, and DN at most the mean of g plus remN, then
--                   DN ≤ (N/m) (Dm + remm) + remN
--   AnyModelLoss    the same with the mismatch of the sizes at each truth
--
-- The linear-Gaussian model is the case remm = remN = 0.  NOT claimed: any bound
-- for the remainders.  For m = 1 there is none: an embedder that is one to one
-- on the data has Dm = 0.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.SmoothStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (_⊎_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F

open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.FloorStatements F L using (Model; Variance; Gap)
open import UAT.Pairs.SizeTransferStatements F L using (Share; Reused; Flatθ; Flatψ; Free; Known)

record Exp (exp : Op₁ A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    exp-cong : ∀ {x y} → x ≈ y → exp x ≈ exp y
    exp-+    : ∀ x y → exp (x + y) ≈ (exp x * exp y)
    above    : ∀ x → (1# + x) ≤ exp x

Bernoulli : Op₁ A → Set _
Bernoulli exp = Exp exp → ∀ r x → 1# ≤ r → 0# ≤ x → (1# + (r * (exp x - 1#))) ≤ exp (r * x)

private
  four : A
  four = (1# + 1#) + (1# + 1#)

module _ (exp : Op₁ A) {R : ℕ} (law : Law R) (k n : ℕ) {l : ℕ} (φ : Fin l → Fin R → A) (M : Model law k n φ) where

  open Model M

  -- the variances at m and N in the direction c, and the divergences from them
  record Sizes (m N : ℕ) (c : Fin k → A) (κ g : A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
    field
      {vm um vN uN} : A
      Vm  : Variance law k n (full m) c vm
      Um  : Variance law k n (pooled m) c um
      VN  : Variance law k n (full N) c vN
      UN  : Variance law k n (pooled N) c uN
      0<v : 0# < vN
      0≤κ : 0# ≤ κ
      gapm : Gap exp κ vm um
      gapN : Gap exp g vN uN

  -- 1 + 4 q bounds what not knowing ψ costs at size m
  Costs : ℕ → (Fin k → A) → A → Set _
  Costs m c q = ∀ free known → Free law k n φ M m c free → Known law k n φ M m c known →
    free ≤ ((1# + (four * q)) * known)

  Matched : Set _
  Matched = Flatψ law k n φ M ⊎ Uncorrelated

  LinearFree LinearLoss : Set _
  LinearFree = Exp exp → Flatθ law k n φ M → Matched →
    ∀ m N λ′ ratio → Share m N λ′ → 0# ≤ ratio → (ratio * λ′) ≈ 1# → ∀ c κ g → Sizes m N c κ g → g ≤ (ratio * κ)
  LinearLoss = Exp exp → Flatθ law k n φ M →
    ∀ m N λ′ ratio → Share m N λ′ → 0# ≤ ratio → (ratio * λ′) ≈ 1# → ∀ c κ g → Sizes m N c κ g →
    ∀ free known → Free law k n φ M m c free → Known law k n φ M m c known → ∀ q → 0# ≤ q → Costs m c q →
    ∀ s s′ → 0# ≤ s → 0# ≤ s′ → (s * s′) ≈ 1# →
    (g + g) ≤ (ratio * (((1# + s) * q) + ((1# + s′) * (κ + κ))))

module _ (exp : Op₁ A) {Q R : ℕ} (truth : Law Q) (law : Fin Q → Law R) (k n : ℕ) {l : ℕ} (φ : Fin l → Fin R → A)
         (M : ∀ t → Model (law t) k n φ) where

  open Law truth using (mean)

  AnyModel AnyModelLoss : Set _
  AnyModel = Exp exp → (∀ t → Flatθ (law t) k n φ (M t)) → (∀ t → Matched exp (law t) k n φ (M t)) →
    ∀ m N λ′ ratio → Share m N λ′ → 0# ≤ ratio → (ratio * λ′) ≈ 1# →
    ∀ (c : Fin Q → Fin k → A) κ g → (∀ t → Sizes exp (law t) k n φ (M t) m N (c t) (κ t) (g t)) →
    ∀ Dm DN remm remN → mean κ ≤ (Dm + remm) → DN ≤ (mean g + remN) →
    DN ≤ ((ratio * (Dm + remm)) + remN)
  AnyModelLoss = Exp exp → (∀ t → Flatθ (law t) k n φ (M t)) →
    ∀ m N λ′ ratio → Share m N λ′ → 0# ≤ ratio → (ratio * λ′) ≈ 1# →
    ∀ (c : Fin Q → Fin k → A) κ g → (∀ t → Sizes exp (law t) k n φ (M t) m N (c t) (κ t) (g t)) →
    ∀ (free known q : Fin Q → A) → (∀ t → Free (law t) k n φ (M t) m (c t) (free t)) →
    (∀ t → Known (law t) k n φ (M t) m (c t) (known t)) →
    (∀ t → 0# ≤ q t) → (∀ t → Costs exp (law t) k n φ (M t) m (c t) (q t)) →
    ∀ s s′ → 0# ≤ s → 0# ≤ s′ → (s * s′) ≈ 1# →
    ∀ Dm DN remm remN → mean κ ≤ (Dm + remm) → DN ≤ (mean g + remN) →
    (DN + DN) ≤ ((ratio * (((1# + s) * mean q) + ((1# + s′) * ((Dm + remm) + (Dm + remm))))) + (remN + remN))
