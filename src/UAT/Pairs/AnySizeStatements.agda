{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- PAIRS for training sets of every size M: the statements (UAT.md,
-- "Every training size, by hand").  Proved: OneMoreStable and
-- OneMoreEverySize (UAT.Pairs.AnySize) and OneMoreExact
-- (UAT.Pairs.AnySizeExact).  SmallSizesFail is a DRAFT, not proved yet.
--
-- tω : D → Aᵏ is the embedder, k = 1 + d′, f : D → A a scalar function
-- (later a log-likelihood ratio), and m = 1 + m′ is a number of
-- embeddings whose sums fill a box.  UAT.Pairs.TuplesStable needs
-- M ≥ 2m.  Here:
--
--   M ≥ m + 1   OneMoreExact, OneMoreStable, OneMoreEverySize: enough, if
--               the section of the box is steady
--   M ≤ m       SmallSizesFail: can fail completely, for every m
--
--   Steady      the tuple sums fill an outer box, and a small move of the
--               sum can be made by moving one datum after the other
--               without leaving it.  For m = 1 this holds with both boxes
--               equal
--   JoinedTo    every datum is joined to x₀ by at most J steps no longer
--               than the inner box is wide
--   Setting     the hypotheses for a family of functions f
--   oneMoreEps  J ((4k − 2) m + 1) δ, the error per datum from the defect
--               δ at size M.  For m = 1 a step costs (4k − 1) δ, as in
--               UAT.Pairs.StableStatements
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.AnySizeStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Relation.Nullary.Negation.Core using (¬_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Pairs.Connected F L using (Near)
open import UAT.Pairs.StableStatements F L using (Defect; Filled; NearlyAffine; steps)
open import UAT.Pairs.Tuples F L using (tuple-sum)
open import UAT.Pairs.TuplesStable F L using (tuple-value)

oneMoreEps : (d′ m′ J : ℕ) → A → A
oneMoreEps d′ m′ J δ = fromℕ (J ℕ.* ((4 ℕ.* d′ ℕ.+ 2) ℕ.* suc m′ ℕ.+ 1)) * δ

module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Point) (f : D → A) (m′ : ℕ) where

  private
    d m : ℕ
    d = suc d′
    m = suc m′

    tsum : Vec D m → Point
    tsum = tuple-sum d tω m

    tval : Vec D m → A
    tval = tuple-value f

  -- c, after the first n data of v are replaced by those of v′.
  moved : ∀ {n} → Point → Vec D n → Vec D n → ℕ → Point
  moved c []      []        _       = c
  moved c (_ ∷ _) (_ ∷ _)   zero    = c
  moved c (x ∷ v) (x′ ∷ v′) (suc n) = moved (λ i → c i + (tω x′ i - tω x i)) v v′ n

  record Steady (l u l₀ u₀ : Point) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e) where
    field
      wide   : ∀ i → i <ℕ d → l i < u i
      inside : ∀ z → _∈ᴮ[_,_] {d} z l u → _∈ᴮ[_,_] {d} z l₀ u₀
      fill   : Filled d′ tsum tval l₀ u₀
    open Filled fill public
    field
      steady : ∀ c z z′ → _∈ᴮ[_,_] {d} c l u → _∈ᴮ[_,_] {d} z l u → _∈ᴮ[_,_] {d} z′ l u →
        _∈ᴮ[_,_] {d} (λ i → c i + (z′ i - z i)) l u →
        ∀ n → n ≤ℕ m → _∈ᴮ[_,_] {d} (moved c (section z) (section z′) n) l₀ u₀

  JoinedTo : (l u : Point) → D → Set (ℓ₃ ⊔ˡ e)
  JoinedTo l u x₀ = ∀ x → Star (Near d tω (λ i → u i - l i)) x x₀

  module _ {l u l₀ u₀ : Point} (st : Steady l u l₀ u₀) (x₀ : D) (joined : JoinedTo l u x₀) where

    open Steady st

    -- Sufficient at one size M > m, so at every size.
    OneMoreExact : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
    OneMoreExact = IsArchimedean → ∀ M → suc m ≤ℕ M → Defect d tω f M 0# → ∀ N → Defect d tω f N 0#

    -- What the approximate forms assume besides.
    record Bounds (M J : ℕ) (δ : A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e) where
      field
        large   : suc m ≤ℕ M
        defect  : Defect d tω f M δ
        bounded : A
        bound   : ∀ z → _∈ᴮ[_,_] {d} z l u → ∣ tval (section z) ∣ ≤ bounded
        short   : ∀ x → steps (joined x) ≤ℕ J

    OneMoreStable : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
    OneMoreStable = IsArchimedean → ∀ M J δ → Bounds M J δ → NearlyAffine d tω f (oneMoreEps d′ m′ J δ)

    OneMoreEverySize : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
    OneMoreEverySize = IsArchimedean → ∀ M J δ → Bounds M J δ →
      ∀ N → Defect d tω f N (fromℕ N * (oneMoreEps d′ m′ J δ + oneMoreEps d′ m′ J δ))

------------------------------------------------------------------------
-- The hypotheses for a family of functions, such as the likelihood ratios
-- rat θ, with one section for all of them, so that the affine function
-- that OneMoreStable gives depends on θ through values of rat θ only.

record Setting {e t} {D : Set e} {T : Set t} (d′ : ℕ) (tω : D → Point) (rat : T → D → A) (θ₀ : T) (m′ : ℕ)
               (l u l₀ u₀ : Point) (J : ℕ) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t) where
  field
    box     : ∀ θ → Steady d′ tω (rat θ) m′ l u l₀ u₀
    same    : ∀ θ z → Steady.section (box θ) z ≡ Steady.section (box θ₀) z
    bounded : T → A
    bound   : ∀ θ z → _∈ᴮ[_,_] {suc d′} z l u → ∣ tuple-value (rat θ) (Steady.section (box θ₀) z) ∣ ≤ bounded θ
    x₀      : D
    joined  : JoinedTo d′ tω (rat θ₀) m′ l u x₀
    short   : ∀ x → steps (joined x) ≤ℕ J

------------------------------------------------------------------------
-- M ≤ m

infixr 8 _^_
_^_ : A → ℕ → A
x ^ zero  = 1#
x ^ suc n = x * (x ^ n)

-- The embedder x ↦ (x , x² , … , xᵐ) of data on the line, m = 1 + m′.
-- Its sums over m data fill a box.  The pool of at most m data gives the
-- data up to order, so at those sizes it is sufficient for every f; but
-- for x ↦ x^{m+1} it is sufficient at no larger size.
powers : A → Point
powers x i = x ^ suc i

SmallSizesFail : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
SmallSizesFail = IsArchimedean → IsCauchyComplete → ∀ m′ → let m = suc m′; top = λ x → x ^ suc m in
  (Σ[ l ∈ Point ] Σ[ u ∈ Point ] ((∀ i → i <ℕ m → l i < u i) ×
    Filled m′ (tuple-sum m powers m) (tuple-value top) l u)) ×
  (∀ (f : A → A) → (∀ x y → x ≈ y → f x ≈ f y) → ∀ M → M ≤ℕ m → Defect m powers f M 0#) ×
  (∀ N → m <ℕ N → ¬ Defect m powers top N 0#)
