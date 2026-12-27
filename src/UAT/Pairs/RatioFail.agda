{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Pairs can fail when the statistic has more coordinates than the data
-- (UAT.Pairs.RatioStatements, ExpSmallSizes and ExpLargeSizes): data x
-- on the line, embedder x ↦ (x , eˣ), log-likelihood quadratic in x.
--
--   exp-small-sizes   sufficient at sizes 1 and 2
--   exp-large-sizes   at no size N ≥ 3, if η₂ takes two apart values
--   log-exists        over an Archimedean Cauchy-complete field there
--                     are a, b with eᵃ = 2 and eᵇ = 5
--   two-precisions    a family with η₂ apart at two parameters
--
-- Route.  h cancels in every ratio, which is then given by Σ x and
-- Σ x².  At sizes 1 and 2 the pool determines both.  At size 3 the data
-- of RatioFailArithmetic have equal pools and Σ x² apart; zeros are
-- added for N > 3.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; module IsNaturalExp)

module UAT.Pairs.RatioFail
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (N : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Sum.Base using ([_,_]′)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F
open IsNaturalExp N
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-split; Σ-cong; Σ-+; Σ--; Σ-*ˡ)

open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete)
import Data.Real.Abstract.Exp.Log F L N as Exp

open import UAT.Base F L using (Point)
open import UAT.Pairs.RatioStatements F L
open import UAT.Pairs.RatioFailArithmetic F N

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  Σ1 : (g : ℕ → A) → (Σ[< 1 ] g) ≈ g 0
  Σ1 g = +-identityˡ (g 0)

  Σ2 : (g : ℕ → A) → (Σ[< 2 ] g) ≈ (g 0 + g 1)
  Σ2 g = +-cong (Σ1 g) refl

  -- three data, then zeros
  data3 : A → A → A → ℕ → A
  data3 p q r zero                = p
  data3 p q r (suc zero)          = q
  data3 p q r (suc (suc zero))    = r
  data3 p q r (suc (suc (suc _))) = 0#

  sum3 : ∀ n (g : A → A) p q r →
    (Σ[< 3 ℕ.+ n ] (λ i → g (data3 p q r i))) ≈ (g p + (g q + (g r + (Σ[< n ] (λ _ → g 0#)))))
  sum3 n g p q r = trans (Σ-split (λ i → g (data3 p q r i)) 3 n)
    (solve 4 (λ x y z w → (((con (+ 0) :+ x) :+ y) :+ z) :+ w := x :+ (y :+ (z :+ w))) refl
       (g p) (g q) (g r) (Σ[< n ] (λ _ → g 0#)))

module _ {t} {Θ : Set t} (c η₁ η₂ : Θ → A) (h : A → A) where

  private
    s : Θ → A → A
    s = quadratic c η₁ η₂ h

    X Q : ℕ → (ℕ → A) → A
    X M xs = Σ[< M ] (λ i → xs i)
    Q M xs = Σ[< M ] (λ i → xs i * xs i)

    C : ℕ → Θ → Θ → A
    C M θ₀ θ₁ = Σ[< M ] (λ _ → c θ₀ - c θ₁)

    ratio-form : ∀ M xs θ₀ θ₁ →
      logRatio s M xs θ₀ θ₁ ≈ ((C M θ₀ θ₁ + ((η₁ θ₀ - η₁ θ₁) * X M xs)) + ((η₂ θ₀ - η₂ θ₁) * Q M xs))
    ratio-form M xs θ₀ θ₁ =
      trans (sym (Σ-- (λ i → s θ₀ (xs i)) (λ i → s θ₁ (xs i)) M))
      (trans (Σ-cong M (λ i →
               solve 9 (λ c₀ c₁ e₀ e₁ f₀ f₁ x y k →
                   (((c₀ :+ e₀ :* x) :+ f₀ :* y) :+ k) :- (((c₁ :+ e₁ :* x) :+ f₁ :* y) :+ k)
                   := ((c₀ :- c₁) :+ (e₀ :- e₁) :* x) :+ (f₀ :- f₁) :* y)
                 refl (c θ₀) (c θ₁) (η₁ θ₀) (η₁ θ₁) (η₂ θ₀) (η₂ θ₁) (xs i) (xs i * xs i) (h (xs i))))
      (trans (Σ-+ (λ i → (c θ₀ - c θ₁) + ((η₁ θ₀ - η₁ θ₁) * xs i)) (λ i → (η₂ θ₀ - η₂ θ₁) * (xs i * xs i)) M)
      (+-cong (trans (Σ-+ (λ _ → c θ₀ - c θ₁) (λ i → (η₁ θ₀ - η₁ θ₁) * xs i) M)
                     (+-cong refl (Σ-*ˡ (η₁ θ₀ - η₁ θ₁) xs M)))
              (Σ-*ˡ (η₂ θ₀ - η₂ θ₁) (λ i → xs i * xs i) M))))

    moments : ∀ M xs ys → X M xs ≈ X M ys → Q M xs ≈ Q M ys → SameRatios s M xs ys
    moments M xs ys eX eQ θ₀ θ₁ =
      trans (ratio-form M xs θ₀ θ₁)
      (trans (+-cong (+-cong refl (*-cong refl eX)) (*-cong refl eQ)) (sym (ratio-form M ys θ₀ θ₁)))

  exp-small-sizes : ExpSmallSizes c η₁ η₂ h exp
  exp-small-sizes = one , two′
    where
    one : Sufficient s 2 (expEmbed exp) 1
    one xs ys equal = moments 1 xs ys (equal 0 (s≤s z≤n))
      (trans (Σ1 (λ i → xs i * xs i)) (trans (*-cong e e) (sym (Σ1 (λ i → ys i * ys i)))))
      where
      e : xs 0 ≈ ys 0
      e = trans (sym (Σ1 xs)) (trans (equal 0 (s≤s z≤n)) (Σ1 ys))

    two′ : Sufficient s 2 (expEmbed exp) 2
    two′ xs ys equal = moments 2 xs ys (equal 0 (s≤s z≤n))
      (trans (Σ2 (λ i → xs i * xs i))
      (trans (pairs (xs 0) (xs 1) (ys 0) (ys 1) sums exps) (sym (Σ2 (λ i → ys i * ys i)))))
      where
      sums : (xs 0 + xs 1) ≈ (ys 0 + ys 1)
      sums = trans (sym (Σ2 xs)) (trans (equal 0 (s≤s z≤n)) (Σ2 ys))

      exps : (exp (xs 0) + exp (xs 1)) ≈ (exp (ys 0) + exp (ys 1))
      exps = trans (sym (Σ2 (λ i → exp (xs i)))) (trans (equal 1 (s≤s (s≤s z≤n))) (Σ2 (λ i → exp (ys i))))

  module _ (la lb : A) (ea : exp la ≈ two) (eb : exp lb ≈ five) where

    private
      module Da = Data {la} {lb} ea eb

    exp-large-sizes : ExpLargeSizes c η₁ η₂ h exp
    exp-large-sizes θ₀ θ₁ apart n =
      (xs , ys , equal , ratios#) , λ suff → distinct ratios# (suff xs ys equal θ₀ θ₁)
      where
      M : ℕ
      M = 3 ℕ.+ n

      xs ys : ℕ → A
      xs = data3 0# lb Da.c
      ys = data3 la la Da.d

      first : X M xs ≈ X M ys
      first = trans (sum3 n (λ x → x) 0# lb Da.c)
        (trans (Da.sum-x _) (sym (sum3 n (λ x → x) la la Da.d)))

      second : Q M xs ≈ (Q M ys + Da.gap)
      second = trans (sum3 n (λ x → x * x) 0# lb Da.c)
        (trans (Da.sum-sq _) (+-cong (sym (sum3 n (λ x → x * x) la la Da.d)) refl))

      equal : EqualPools s 2 (expEmbed exp) M xs ys
      equal zero          _ = first
      equal (suc zero)    _ = trans (sum3 n exp 0# lb Da.c)
        (trans (Da.sum-exp _) (sym (sum3 n exp la la Da.d)))
      equal (suc (suc _)) (s≤s (s≤s ()))

      E : A
      E = η₂ θ₀ - η₂ θ₁

      difference : (logRatio s M xs θ₀ θ₁ - logRatio s M ys θ₀ θ₁) ≈ (E * Da.gap)
      difference =
        trans (+-cong (ratio-form M xs θ₀ θ₁) (-‿cong (ratio-form M ys θ₀ θ₁)))
        (trans (+-cong (+-cong (+-cong refl (*-cong refl first)) (*-cong refl second)) refl)
          (solve 5 (λ k e x q g → (k :+ e :* (q :+ g)) :- (k :+ e :* q) := e :* g) refl
             (C M θ₀ θ₁ + ((η₁ θ₀ - η₁ θ₁) * X M ys)) E (X M ys) (Q M ys) Da.gap))

      E#0 : E # 0#
      E#0 = Equivalence.to #⇔-#0 apart

      gap#0 : Da.gap # 0#
      gap#0 = Equivalence.from #⇔<⊎> (inj₂ Da.0<gap)

      i j : A
      i = proj₁ (#⇒invertible E#0)
      j = proj₁ (#⇒invertible gap#0)

      product#0 : (E * Da.gap) # 0#
      product#0 = invertible⇒# {y = i * j}
        (trans (solve 4 (λ e g i j → (e :* g) :* (i :* j) := (e :* i) :* (g :* j)) refl E Da.gap i j)
        (trans (*-cong (proj₂ (#⇒invertible E#0)) (proj₂ (#⇒invertible gap#0))) (*-identityˡ 1#)))

      ratios# : logRatio s M xs θ₀ θ₁ # logRatio s M ys θ₀ θ₁
      ratios# = Equivalence.from #⇔-#0 (invertible⇒# {y = proj₁ (#⇒invertible product#0)}
        (trans (*-cong difference refl) (proj₂ (#⇒invertible product#0))))

      distinct : ∀ {x y} → x # y → x ≈ y → ⊥
      distinct x#y x≈y = [ irrefl x≈y , irrefl (sym x≈y) ]′ (Equivalence.to #⇔<⊎> x#y)

------------------------------------------------------------------------
-- The hypotheses can be met

log-exists : IsArchimedean → IsCauchyComplete →
  Σ[ la ∈ A ] Σ[ lb ∈ A ] (exp la ≈ two × exp lb ≈ five)
log-exists arch complete =
  Log.log two 0<two , Log.log five 0<five , Log.exp-log 0<two , Log.exp-log 0<five
  where module Log = Exp.Logs arch complete

-- η₂ false = 0 and η₂ true = 1
two-precisions : (λ b → if b then 1# else 0#) false # (λ b → if b then 1# else 0#) true
two-precisions = Equivalence.from #⇔<⊎> (inj₁ 0<1)
