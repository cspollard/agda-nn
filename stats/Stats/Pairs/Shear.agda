{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An example of the PAIRS theorem whose embeddings contain a box but are
-- no box, for every family with two finite natural parameters.
--
-- The data are the pairs (x, y) in the square [ −2 , 2 ]², the statistic
-- is the datum itself, and the embedder is the shear (x, y) ↦ (x, x + y),
-- as a linear network layer with weights (1 0; 1 1).  Its image is a
-- parallelogram.  It contains the square [ −1 , 1 ]².
--
--   shear-contains, shear-from-box, shear-est,
--   shear-sufficient   the hypotheses of box-data-pairs-theorem
--   shear-continuous   what joined-statistic-affine asks besides
--   shear-no-box       the image is not a box, whatever its corners: it
--                      has points with first coordinate 2 and with second
--                      coordinate −4, but not (2, −4).  So pairs-theorem
--                      does not apply
--   shear-theorem      the conclusion
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Shear (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Core using (Op₁; Op₂)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary.Negation.Core using (¬_)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

------------------------------------------------------------------------
-- The arithmetic, over an abstract field (at the signed values the ring
-- solver would compare cuts)

private
  module Arithmetic
    {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
    {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
    (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
    (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

    open IsOrderedHeytingField F
    open import Data.Real.Abstract.Complete F using (1/[1+_])
    open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
    open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣+∣≤; ∣-∣≤; ∣∣≤-resp-≈)
    open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]-half)
    open import Data.Real.Abstract.Field.Properties F
      using (+-mono-≤-≤; -‿anti-≤; +-mono-≤; x≤x+y; 0<+0<; -‿anti-<)

    private
      CR : CommutativeRing a ℓ
      CR = record { isCommutativeRing = isCommutativeRing }

    open import Data.Real.Abstract.Solver.Ring CR

    two : A
    two = 1# + 1#

    0<two : 0# < two
    0<two = 0<+0< 0<1 0<1

    -1<1 : (- 1#) < 1#
    -1<1 = <-trans (<-respʳ-≈ (solve 0 (:- con (+ 0) := con (+ 0)) refl) (-‿anti-< 0<1)) 0<1

    -2<2 : (- two) < two
    -2<2 = <-trans (<-respʳ-≈ (solve 0 (:- con (+ 0) := con (+ 0)) refl) (-‿anti-< 0<two)) 0<two

    -2≤2 : (- two) ≤ two
    -2≤2 = <⇒≤ -2<2

    2≤2 : two ≤ two
    2≤2 = ≤-refl

    -2≤-2 : (- two) ≤ (- two)
    -2≤-2 = ≤-refl

    1≤two : 1# ≤ two
    1≤two = x≤x+y (<⇒≤ 0<1)

    widen : ∀ {x} → x ∈[ - 1# , 1# ] → x ∈[ - two , two ]
    widen x∈ = mk∈ (≤-trans (-‿anti-≤ 1≤two) (_∈[_,_].lo x∈)) (≤-trans (_∈[_,_].hi x∈) 1≤two)

    difference : ∀ {x y} → x ∈[ - 1# , 1# ] → y ∈[ - 1# , 1# ] → (y - x) ∈[ - two , two ]
    difference x∈ y∈ = mk∈
      (≤-respˡ-≈ (solve 1 (λ e → :- e :- e := :- (e :+ e)) refl 1#)
                 (+-mono-≤-≤ (_∈[_,_].lo y∈) (-‿anti-≤ (_∈[_,_].hi x∈))))
      (≤-respʳ-≈ (solve 1 (λ e → e :- (:- e) := e :+ e) refl 1#)
                 (+-mono-≤-≤ (_∈[_,_].hi y∈) (-‿anti-≤ (_∈[_,_].lo x∈))))

    forward : ∀ x y → (x + (y - x)) ≈ y
    forward = solve 2 (λ x y → x :+ (y :- x) := y) refl

    -- At half the precision each coordinate is close, and so are sums and
    -- differences of two.
    half : ∀ n {x} → ∣ x ∣ ≤ 1/[1+ n ⊗ 1 ] → ∣ x ∣ ≤ 1/[1+ n ]
    half n x≤ = ≤-trans x≤ (≤-respʳ-≈ (1/[1+]-half n) (x≤x+y (0≤1/[1+] (n ⊗ 1))))

    sum-close : ∀ n {x x′ y y′} → ∣ x - x′ ∣ ≤ 1/[1+ n ⊗ 1 ] → ∣ y - y′ ∣ ≤ 1/[1+ n ⊗ 1 ] →
                ∣ (x + y) - (x′ + y′) ∣ ≤ 1/[1+ n ]
    sum-close n {x} {x′} {y} {y′} x≤ y≤ =
      ∣∣≤-resp-≈ (solve 4 (λ x x′ y y′ → (x :- x′) :+ (y :- y′) := (x :+ y) :- (x′ :+ y′)) refl x x′ y y′)
                 (≤-respʳ-≈ (1/[1+]-half n) (∣+∣≤ x≤ y≤))

    second-close : ∀ n {x x′ y y′} → ∣ x - x′ ∣ ≤ 1/[1+ n ⊗ 1 ] → ∣ (x + y) - (x′ + y′) ∣ ≤ 1/[1+ n ⊗ 1 ] →
                   ∣ y - y′ ∣ ≤ 1/[1+ n ]
    second-close n {x} {x′} {y} {y′} x≤ s≤ =
      ∣∣≤-resp-≈ (solve 4 (λ x x′ y y′ → ((x :+ y) :- (x′ :+ y′)) :- (x :- x′) := y :- y′) refl x x′ y y′)
                 (≤-respʳ-≈ (1/[1+]-half n) (∣-∣≤ s≤ x≤))

    -- The rows of the inverse matrix (1 0; −1 1).
    row₀ : ∀ x s → x ≈ (((1# * x) + ((0# * s) + 0#)) + 0#)
    row₀ = solve 2 (λ x s → x := ((con (+ 1) :* x) :+ ((con (+ 0) :* s) :+ con (+ 0))) :+ con (+ 0)) refl

    row₁ : ∀ x y → y ≈ ((((- 1#) * x) + ((1# * (x + y)) + 0#)) + 0#)
    row₁ = solve 2 (λ x y → y := (((:- con (+ 1)) :* x) :+ ((con (+ 1) :* (x :+ y)) :+ con (+ 0))) :+ con (+ 0)) refl

    -- x = 2 and x + y = −4 contradict −2 ≤ y.
    clash : ∀ {x y} → x ≈ two → (x + y) ≈ ((- two) + (- two)) → (- two) ≤ y → ⊥
    clash {x} {y} x≈ s≈ ≤y = four≤0 (0<+0< 0<two 0<two)
      where
      0≤s : 0# ≤ ((- two) + (- two))
      0≤s = ≤-respˡ-≈ (-‿inverseʳ two) (≤-respʳ-≈ s≈ (+-mono-≤-≤ (≤-reflexive (sym x≈)) ≤y))

      four≤0 : (two + two) ≤ 0#
      four≤0 = ≤-respˡ-≈ (+-identityˡ (two + two))
        (≤-respʳ-≈ (solve 1 (λ t → (:- t :+ :- t) :+ (t :+ t) := con (+ 0)) refl two) (+-mono-≤ (two + two) 0≤s))

------------------------------------------------------------------------
-- The example

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.PairsTheorem using (module PairsTheorem)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-trans; +S-cong)
open SgLinAlg signedRing using (Vec; Mat)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open PairsTheorem lem₁ using (Affine; sum-sufficient)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to Fˢ; isPseudoOrderedLattice to Lˢ)
open import Data.Real.Abstract.Derivative.Base Fˢ Lˢ using (module _∈[_,_])
open import Data.Real.Abstract.Field.Modulus Fˢ using (_⊗_)

open import Stats.Pairs.Affine lem₁ using (InBox; ContainsBox; FillsBox; FromBox; DatumContinuous; ContinuousOn)
open import Stats.Pairs.Example lem₁ using (clamp; clamp-in; clamp-fixes; sums-sufficient)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt; box-data-pairs-theorem)

private
  module Ar = Arithmetic Fˢ Lˢ

  pair : Sg → Sg → Vec 2
  pair x y zero    = x
  pair x y (suc _) = y

  2S : Sg
  2S = 1S +S 1S

-- The squares [ −2 , 2 ]² of data and [ −1 , 1 ]² of embeddings.
lo₂ hi₂ lo₁ hi₁ : Vec 2
lo₂ _ = -S 2S
hi₂ _ = 2S
lo₁ _ = -S 1S
hi₁ _ = 1S

Square : Set (lsuc 0ℓ)
Square = Σ[ v ∈ Vec 2 ] InBox lo₂ hi₂ v

datum-of shear : Square → Vec 2
datum-of (v , _) = v
shear (v , _) = pair (v zero) (v zero +S v (suc zero))

-- Off the box the section must still give a datum, hence the clamp.
shear-contains : ContainsBox shear lo₁ hi₁
shear-contains = record { section = section ; attains = attains }
  where
  2< = λ (_ : Fin 2) → Ar.-2<2

  back : Vec 2 → Vec 2
  back y = pair (y zero) (y (suc zero) +S -S y zero)

  section : Vec 2 → Square
  section y = clamp lo₂ hi₂ 2< (back y) , clamp-in lo₂ hi₂ 2< (back y)

  back-in : ∀ y → InBox lo₁ hi₁ y → InBox lo₂ hi₂ (back y)
  back-in y y∈ zero    = Ar.widen (y∈ zero)
  back-in y y∈ (suc _) = Ar.difference (y∈ zero) (y∈ (suc zero))

  attains : ∀ y → InBox lo₁ hi₁ y → ∀ i → shear (section y) i ≃ y i
  attains y y∈ zero       = clamp-fixes lo₂ hi₂ 2< (back y) (back-in y y∈) zero
  attains y y∈ (suc zero) = ≃-trans
    (+S-cong (clamp-fixes lo₂ hi₂ 2< (back y) (back-in y y∈) zero)
             (clamp-fixes lo₂ hi₂ 2< (back y) (back-in y y∈) (suc zero)))
    (Ar.forward (y zero) (y (suc zero)))

shear-from-box : FromBox shear lo₂ hi₂
shear-from-box = record { datum = _,_ ; every = λ x → proj₁ x , proj₂ x , λ i → ≃-refl }

shear-est : DatumContinuous shear shear-from-box (λ n → n ⊗ 1)
shear-est n z z′ z∈ z′∈ close zero    = Ar.half n (close zero)
shear-est n z z′ z∈ z′∈ close (suc _) = Ar.sum-close n (close zero) (close (suc zero))

shear-continuous : ContinuousOn shear lo₁ hi₁ datum-of (λ n → n ⊗ 1)
shear-continuous n x x′ _ _ close zero       = Ar.half n (close zero)
shear-continuous n x x′ _ _ close (suc zero) = Ar.second-close n (close zero) (close (suc zero))

-- No box is the image.
shear-no-box : ∀ l u → ¬ FillsBox shear l u
shear-no-box l u fills = Ar.clash (attains y y∈ zero) (attains y y∈ (suc zero)) (_∈[_,_].lo (proj₂ (section y) (suc zero)))
  where
  open FillsBox fills

  top bottom : Square
  top    = hi₂ , λ _ → record { lo = Ar.-2≤2 ; hi = Ar.2≤2 }
  bottom = lo₂ , λ _ → record { lo = Ar.-2≤-2 ; hi = Ar.-2≤2 }

  y : Vec 2
  y = pair 2S (-S 2S +S -S 2S)

  y∈ : InBox l u y
  y∈ zero       = in-box top zero
  y∈ (suc zero) = in-box bottom (suc zero)

private
  inverse : Mat 2 2
  inverse zero    = pair 1S 0S
  inverse (suc _) = pair (-S 1S) 1S

  shear-affine : Affine datum-of shear inverse (λ _ → 0S)
  shear-affine (v , _) zero       = Ar.row₀ (v zero) (v zero +S v (suc zero))
  shear-affine (v , _) (suc zero) = Ar.row₁ (v zero) (v (suc zero))

module _ {Θ : QBS S} (η : Fin 2 → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) where

  shear-sufficient : ∀ N → SufficientAt {Θ} η A-stat finη finA datum-of shear N
  shear-sufficient N xs ys equal = sums-sufficient {Θ} η A-stat finη finA (λ i → datum-of (xs i)) (λ i → datum-of (ys i))
    (sum-sufficient datum-of shear inverse (λ _ → 0S) shear-affine xs ys equal)

  -- The theorem applies; its hypotheses hold.
  shear-theorem : ∀ N → SufficientAt {Θ} η A-stat finη finA datum-of shear N
  shear-theorem = box-data-pairs-theorem {Θ} η A-stat finη finA datum-of shear {lo₁} {hi₁} (λ _ → Ar.-1<1) shear-contains
    shear-from-box shear-est (shear-sufficient 2)
