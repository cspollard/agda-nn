{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The "if" direction of Corollary 2 of the PAIRS paper, without a nuisance.
-- Each proof has the type of the same name in Stats.Pairs.MinimalStatements:
--
--   spans-separates, separates-spans   the differences of natural parameters
--                       span all vectors exactly if they separate them
--   minimal-under-all   minimal under the two-point priors is minimal
--   corollary-2-separates, corollary-2-if   then the statistic is sufficient
--                       and minimal at every size
--   spanning-needed     if the sums of N statistics contain a box and are
--                       minimal, the family separates
--
-- Route.  Sufficiency is Stats.Pairs.Example, sums-sufficient.  Two data sets
-- with the same posterior under all two-point priors have the same contrasts
-- (qbs's PosteriorContrast), so Δη · Σs agrees, and Δη separates.  For
-- spanning-needed, let v and w have the same products with all Δη.  A point c
-- of the box and c + t (v − w), for a small t > 0, are sums of statistics of
-- two data sets with the same contrasts, so with the same posteriors, so
-- equal: v = w.  Spanning and separating are compared in Stats.Pairs.SpanAlg.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Minimal (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Core using (Op₁; Op₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Function.Bundles using (module Equivalence)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using () renaming (zero to 0ℓ; suc to lsuc)
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

------------------------------------------------------------------------
-- The arithmetic of spanning-needed, over an abstract field with a total
-- order

private
  module Arithmetic
    {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
    {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
    (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
    (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

    open IsOrderedHeytingField F hiding (zero)
    open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y)
    open import Data.Real.Abstract.Field.Properties F
    open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)

    private
      CR : CommutativeRing a ℓ
      CR = record { isCommutativeRing = isCommutativeRing }

    open import Data.Real.Abstract.Solver.Ring CR
    open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
    open SgLinAlg CR using (_·_)

    dot-shift : ∀ n (δ c v w : Fin n → A) t →
      (δ · (λ j → c j + (t * (v j + (- w j))))) ≈ ((δ · c) + (t * ((δ · v) + (- (δ · w)))))
    dot-shift zero δ c v w t = solve 1 (λ t → con (+ 0) := con (+ 0) :+ t :* (con (+ 0) :+ (:- con (+ 0)))) refl t
    dot-shift (suc n) δ c v w t = trans (+-cong refl (dot-shift n _ _ _ _ t))
      (solve 8 (λ d c v w t C V W → d :* (c :+ t :* (v :+ (:- w))) :+ (C :+ t :* (V :+ (:- W)))
                                   := (d :* c :+ C) :+ t :* ((d :* v :+ V) :+ (:- (d :* w :+ W)))) refl
         (δ zero) (c zero) (v zero) (w zero) t
         ((λ j → δ (suc j)) · (λ j → c (suc j))) ((λ j → δ (suc j)) · (λ j → v (suc j)))
         ((λ j → δ (suc j)) · (λ j → w (suc j))))

    cancel-shift : ∀ {c t x y} → t # 0# → c ≈ (c + (t * (x + (- y)))) → x ≈ y
    cancel-shift {c} {t} {x} {y} t#0 e = trans (solve 2 (λ x y → x := (x :+ (:- y)) :+ y) refl x y)
      (trans (+-cong zero-diff refl) (+-identityˡ y))
      where
      product : ((x + (- y)) * t) ≈ (0# * t)
      product = trans (solve 2 (λ d t → d :* t := t :* d) refl (x + (- y)) t)
        (trans (solve 2 (λ c z → z := (c :+ z) :+ (:- c)) refl c (t * (x + (- y))))
          (trans (+-cong (sym e) refl) (trans (-‿inverseʳ c) (sym (zeroˡ t)))))

      zero-diff : (x + (- y)) ≈ 0#
      zero-diff = *-cancelʳ t#0 product

    private
      module _ (total : ∀ x y → (x ≤ y) ⊎ (y ≤ x)) where

        size : A → A
        size d = (d ⊔ (- d)) ⊔ 1#

        0<size : ∀ d → 0# < size d
        0<size d = <-≤-trans 0<1 (y≤x⊔y (d ⊔ (- d)) 1#)

        below : ∀ d → d ≤ size d
        below d = ≤-trans (x≤x⊔y d (- d)) (x≤x⊔y (d ⊔ (- d)) 1#)

        above : ∀ d → (- d) ≤ size d
        above d = ≤-trans (y≤x⊔y d (- d)) (x≤x⊔y (d ⊔ (- d)) 1#)

        -- a positive t with t · size (d j) ≤ w j for all j
        small : ∀ n (w d : Fin n → A) → (∀ j → 0# < w j) → Σ[ t ∈ A ] (0# < t × (∀ j → (t * size (d j)) ≤ w j))
        small zero w d 0<w = 1# , 0<1 , λ ()
        small (suc n) w d 0<w = pick (total first (proj₁ rest))
          where
          rest = small n (λ j → w (suc j)) (λ j → d (suc j)) (λ j → 0<w (suc j))

          m : A
          m = size (d zero)

          m#0 : m # 0#
          m#0 = 0<⇒#0 (0<size (d zero))

          first : A
          first = w zero * (m ⁻¹[ m#0 ])

          0<first : 0# < first
          0<first = 0<*0< (0<w zero) (0<⇒0<⁻¹ (0<size (d zero)) m#0)

          first-fits : (first * m) ≤ w zero
          first-fits = ≤-reflexive (trans (*-assoc _ _ _)
            (trans (*-cong refl (⁻¹-inverseˡ m#0)) (*-identityʳ _)))

          mono : ∀ {s t} j → s ≤ t → (s * size (d j)) ≤ (t * size (d j))
          mono j = *-mono-≤-nonneg (<⇒≤ (0<size (d j)))

          pick : (first ≤ proj₁ rest) ⊎ (proj₁ rest ≤ first) →
            Σ[ t ∈ A ] (0# < t × (∀ j → (t * size (d j)) ≤ w j))
          pick (inj₁ le) = first , 0<first ,
            λ { zero → first-fits ; (suc j) → ≤-trans (mono (suc j) le) (proj₂ (proj₂ rest) j) }
          pick (inj₂ ge) = proj₁ rest , proj₁ (proj₂ rest) ,
            λ { zero → ≤-trans (mono zero ge) first-fits ; (suc j) → proj₂ (proj₂ rest) j }

    -- Two points of a box that differ by a small multiple of d.
    shift : (∀ x y → (x ≤ y) ⊎ (y ≤ x)) → ∀ n (l u d : Fin n → A) → (∀ j → l j < u j) →
      Σ[ t ∈ A ] (t # 0#) × (Σ[ c ∈ (Fin n → A) ]
        ((∀ j → c j ∈[ l j , u j ]) × (∀ j → (c j + (t * d j)) ∈[ l j , u j ])))
    shift total n l u d l<u = t , 0<⇒#0 0<t , (λ j → proj₁ (at j)) , (λ j → proj₁ (proj₂ (at j))) ,
      (λ j → proj₂ (proj₂ (at j)))
      where
      width : Fin n → A
      width j = u j + (- l j)

      0<width : ∀ j → 0# < width j
      0<width j = Equivalence.to x<y⇔0<y-x (l<u j)

      found = small total n width d 0<width
      t = proj₁ found
      0<t = proj₁ (proj₂ found)

      scaled : ∀ j x → x ≤ size total (d j) → (t * x) ≤ width j
      scaled j x le = ≤-trans
        (≤-respˡ-≈ (*-comm x t) (≤-respʳ-≈ (*-comm (size total (d j)) t) (*-mono-≤-nonneg (<⇒≤ 0<t) le)))
        (proj₂ (proj₂ found) j)

      nonneg : ∀ x → 0# ≤ x → 0# ≤ (t * x)
      nonneg x 0≤x = ≤-respˡ-≈ (zeroˡ x) (*-mono-≤-nonneg 0≤x (<⇒≤ 0<t))

      back : ∀ j → (l j + width j) ≈ u j
      back j = solve 2 (λ l u → l :+ (u :+ (:- l)) := u) refl (l j) (u j)

      at : ∀ j → Σ[ c ∈ A ] ((c ∈[ l j , u j ]) × ((c + (t * d j)) ∈[ l j , u j ]))
      at j = pick (total 0# (d j))
        where
        l≤u : l j ≤ u j
        l≤u = <⇒≤ (l<u j)

        pick : (0# ≤ d j) ⊎ (d j ≤ 0#) → Σ[ c ∈ A ] ((c ∈[ l j , u j ]) × ((c + (t * d j)) ∈[ l j , u j ]))
        pick (inj₁ 0≤d) = l j , mk∈ ≤-refl l≤u ,
          mk∈ (x≤x+y (nonneg (d j) 0≤d))
              (≤-respʳ-≈ (back j) (+-mono-≤ˡ (l j) (scaled j (d j) (below total (d j)))))
        pick (inj₂ d≤0) = u j , mk∈ l≤u ≤-refl , mk∈ low high
          where
          neg : A
          neg = t * (- d j)

          0≤-d : 0# ≤ (- d j)
          0≤-d = ≤-respˡ-≈ (solve 0 (:- con (+ 0) := con (+ 0)) refl) (-‿anti-≤ d≤0)

          flip : (u j + (- neg)) ≈ (u j + (t * d j))
          flip = solve 3 (λ u t d → u :+ (:- (t :* (:- d))) := u :+ t :* d) refl (u j) t (d j)

          low : l j ≤ (u j + (t * d j))
          low = ≤-respʳ-≈ flip
            (≤-respˡ-≈ (solve 2 (λ l u → u :+ (:- (u :+ (:- l))) := l) refl (l j) (u j))
              (+-mono-≤ˡ (u j) (-‿anti-≤ (scaled j (- d j) (above total (d j))))))

          high : (u j + (t * d j)) ≤ u j
          high = ≤-respˡ-≈ flip
            (≤-respʳ-≈ (solve 1 (λ u → u :+ (:- con (+ 0)) := u) refl (u j))
              (+-mono-≤ˡ (u j) (-‿anti-≤ (nonneg (- d j) 0≤-d))))

------------------------------------------------------------------------
-- The proofs

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-sym; ≃-trans)
open SgLinAlg signedRing using (Vec; _≈V_; _·_; Σ-cong)
open ExpFamAlg signedRing using (sumV)
open SignedField lem₁ using (#⇒invertibleS)
open SignedOrderTotal lem₁ using (_≤S_; _≤S?_; _≃S?_; _#S_; ≤S-antisym; ≤S-total)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open NuisanceStatements lem₁ using (Pt)
open PosteriorContrast lem₁ using (Δη; Δη⇒same; same⇒Δη; contrast⇒posterior; posterior⇒contrast; pairPrior)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to Fˢ; isPseudoOrderedLattice to Lˢ)

open import Stats.Pairs.Affine lem₁ using (ContainsBox)
open import Stats.Pairs.Example lem₁ using (sums-sufficient)
open import Stats.Pairs.MinimalStatements lem₁
import Stats.Pairs.SpanAlg signedRing as SpanAlg

private
  module Ar = Arithmetic Fˢ Lˢ

  -- the field's order is total
  field-total : ∀ x y → (IsOrderedHeytingField._≤_ Fˢ x y) ⊎ (IsOrderedHeytingField._≤_ Fˢ y x)
  field-total x y = go (≤S-total x y)
    where
    go : (x ≤S y) ⊎ (y ≤S x) → (IsOrderedHeytingField._≤_ Fˢ x y) ⊎ (IsOrderedHeytingField._≤_ Fˢ y x)
    go (inj₁ le) = inj₁ (λ y<x → y<x le)
    go (inj₂ ge) = inj₂ (λ x<y → x<y ge)

-- An element of a family is invertible, or all vanish.
find : ∀ {I : Set₁} (g : I → Sg) → (Σ[ x ∈ I ] Σ[ y ∈ Sg ] (g x *S y) ≃ 1S) ⊎ (∀ x → g x ≃ 0S)
find {I} g = go (lem₁ (Σ[ x ∈ I ] (g x ≃ 0S → ⊥)))
  where
  apart : ∀ x → (x ≃ 0S → ⊥) → x #S 0S
  apart x ne = pick (x ≤S? 0S) (0S ≤S? x)
    where
    pick : Dec (x ≤S 0S) → Dec (0S ≤S x) → x #S 0S
    pick (yes p) (yes q) = ⊥-elim (ne (≤S-antisym p q))
    pick (no p) _ = inj₂ p
    pick (yes _) (no q) = inj₁ q

  go : (Σ[ x ∈ I ] (g x ≃ 0S → ⊥)) ⊎ ((Σ[ x ∈ I ] (g x ≃ 0S → ⊥)) → ⊥) →
    (Σ[ x ∈ I ] Σ[ y ∈ Sg ] (g x *S y) ≃ 1S) ⊎ (∀ x → g x ≃ 0S)
  go (inj₁ (x , ne)) = inj₁ (x , #⇒invertibleS (apart (g x) ne))
  go (inj₂ none) = inj₂ (λ x → decide x (g x ≃S? 0S))
    where
    decide : ∀ x → Dec (g x ≃ 0S) → g x ≃ 0S
    decide x (yes e) = e
    decide x (no ne) = ⊥-elim (none (x , ne))

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) where

  private
    gen : Pt Θ × Pt Θ → Vec k
    gen (θ₀ , θ₁) = Δη {Θ} η A-stat finη finA θ₀ θ₁

  module _ {e} {D : Set e} (tstar : D → Vec k) where

    spans-separates : SpansSeparates {Θ} η A-stat finη finA tstar
    spans-separates spans v w same = SpanAlg.spans⇒separates gen pairs v w (λ x → same (proj₁ x) (proj₂ x))
      where
      pairs : SpanAlg.Spanning gen
      pairs c = let n , r , θ₀ , θ₁ , eq = spans c in n , r , (λ i → θ₀ i , θ₁ i) , eq

    separates-spans : SeparatesSpans {Θ} η A-stat finη finA tstar
    separates-spans sep c =
      let n , r , at , eq = SpanAlg.separates⇒spans find k gen (λ v w same → sep v w (λ θ₀ θ₁ → same (θ₀ , θ₁))) c
      in n , r , (λ i → proj₁ (at i)) , (λ i → proj₂ (at i)) , eq

    minimal-under-all : MinimalUnderAll {Θ} η A-stat finη finA tstar
    minimal-under-all N minimal xs ys same = minimal xs ys (λ θ₀ θ₁ → same (pairPrior {Θ} θ₀ θ₁))

    corollary-2-separates : Corollary2Separates {Θ} η A-stat finη finA tstar
    corollary-2-separates sep N = sufficient , minimal
      where
      sufficient = λ xs ys equal →
        sums-sufficient {Θ} η A-stat finη finA (λ i → tstar (xs i)) (λ i → tstar (ys i)) equal

      minimal : MinimalAt {Θ} η A-stat finη finA tstar N
      minimal xs ys same = sep _ _
        (same⇒Δη {Θ} η A-stat finη finA t t′ (posterior⇒contrast {Θ} η A-stat finη finA t t′ same))
        where
        t t′ : Fin N → Vec k
        t i = tstar (xs i)
        t′ i = tstar (ys i)

    corollary-2-if : Corollary2If {Θ} η A-stat finη finA tstar
    corollary-2-if spans = corollary-2-separates (spans-separates spans)

    spanning-needed : SpanningNeeded {Θ} η A-stat finη finA tstar
    spanning-needed N (l , u , l<u , box) minimal v w same j =
      Ar.cancel-shift t#0 (≃-trans (≃-sym (attains c c∈ j)) (≃-trans (equal-sums j) (attains c′ c′∈ j)))
      where
      open ContainsBox box

      moved = Ar.shift field-total k l u (λ i → v i +S -S w i) l<u
      t = proj₁ moved
      t#0 = proj₁ (proj₂ moved)
      c = proj₁ (proj₂ (proj₂ moved))
      c∈ = proj₁ (proj₂ (proj₂ (proj₂ moved)))
      c′∈ = proj₂ (proj₂ (proj₂ (proj₂ moved)))

      c′ : Vec k
      c′ i = c i +S (t *S (v i +S -S w i))

      s s′ : Fin N → Vec k
      s i = tstar (section c i)
      s′ i = tstar (section c′ i)

      dot-cong : ∀ (δ : Vec k) {x y : Vec k} → x ≈V y → δ · x ≃ δ · y
      dot-cong δ e = Σ-cong k (λ i → R.*-cong (R.refl {δ i}) (e i))
        where module R = CommutativeRing signedRing

      contrast : ∀ θ₀ θ₁ → Δη {Θ} η A-stat finη finA θ₀ θ₁ · sumV s ≃ Δη {Θ} η A-stat finη finA θ₀ θ₁ · sumV s′
      contrast θ₀ θ₁ = ≃-trans (dot-cong δ (attains c c∈))
        (≃-sym (≃-trans (dot-cong δ (attains c′ c′∈))
          (≃-trans (Ar.dot-shift k δ c v w t)
            (≃-trans (R.+-cong (R.refl {δ · c}) (R.trans (R.*-cong (R.refl {t})
                        (R.trans (R.+-cong (same θ₀ θ₁) R.refl) (R.-‿inverseʳ (δ · w)))) (R.zeroʳ t)))
              (R.+-identityʳ (δ · c))))))
        where
        module R = CommutativeRing signedRing
        δ = Δη {Θ} η A-stat finη finA θ₀ θ₁

      equal-sums : sumV s ≈V sumV s′
      equal-sums = minimal (section c) (section c′) (λ θ₀ θ₁ →
        contrast⇒posterior {Θ} η A-stat finη finA s s′ (Δη⇒same {Θ} η A-stat finη finA s s′ contrast)
          (pairPrior {Θ} θ₀ θ₁))
