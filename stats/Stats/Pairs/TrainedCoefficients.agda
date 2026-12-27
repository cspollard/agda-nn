{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The coefficients are measurable (Stats.Pairs.TrainedStatements, B5).
--
--   both       ∣r∣ ≤ ε with r ≃ x − t puts x and t within ε of each other
--   separates  if each ratio θ is within ε of intercept + ⟨slope, tω⟩ at
--              every datum, then Separates ε: there are finite signed
--              tests a and w whose values at θ are the intercept and the
--              slope, and s is Separated by a, w and b x = s x θ₀
--
-- Route.  The slope along i is (ratio θ (neighbour i) − ratio θ corner)
-- times the inverse width, and the corner and its neighbours are data
-- that do not depend on θ.  So wᵢ is a combination of two
-- log-likelihoods and a constant, with a constant coefficient, and a is
-- one more log-likelihood minus ⟨l, w⟩.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.TrainedCoefficients (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Nat.Base using (ℕ; suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _·_; Σ; Σ-cong)
open SignedTest lem₁ using (SgT; FinT; constT; _+T_; -T_; scaleT; FinT-+T; FinT-negT; FinT-scaleT; FinT-constT)
open ExpFamily lem₁ using (dotT; FinT-dotT)
open ExpFamilyPostAux lem₁ using (atSg-+; atSg-neg; atSg-scale; atSg-const; atSg-dot)
open ExpWeight lem₁ using (atSg)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; _#S_; ≤S-stable)
open EmbeddingSizeStatements lem₁ using (at; Separated)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; _-_; trans; sym; refl; +-cong; -‿cong; *-cong; *-comm; *-assoc; *-identityʳ; +-comm;
         ≤-trans; ≤-respˡ-≈; ≤-respʳ-≈; isCommutativeRing)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; x≤∣x∣; -x≤∣x∣)
open import Data.Real.Abstract.Field.Properties F using (_⁻¹[_]; ⁻¹-inverseˡ; +-mono-≤ˡ)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)

open import UAT.Base F L using (Point)
open import UAT.Pairs.StableStatements F L using (Filled; corner; neighbour; width#0; slope; intercept; residual)
open import UAT.Pairs.StableBox F L using (slope-inverse; intercept-with; residual-with)

open import Stats.Pairs.Coordinates lem₁ using (ext; ext-toℕ; all-fin; ≡⇒≃; Σ-ext)
open import Stats.Pairs.TrainedStatements lem₁

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  -- x − y ≤ e gives x ≤ y + e.
  from-diff : ∀ {x y e} → (x - y) ≤ e → x ≤ (y +S e)
  from-diff {x} {y} {e} le = ≤-respˡ-≈ (solve 2 (λ x y → y :+ (x :- y) := x) refl x y) (+-mono-≤ˡ y le)

-- ∣r∣ ≤ ε with r ≃ x − t puts x and t within ε of each other.
both : ∀ {r x t ε} → r ≃ (x - t) → ∣ r ∣ ≤ ε → (x ≤S (t +S ε)) × (t ≤S (x +S ε))
both {r} {x} {t} eq le =
  ≤S-stable (from-diff (≤-respˡ-≈ eq (≤-trans (x≤∣x∣ r) le))) ,
  ≤S-stable (from-diff (≤-respˡ-≈ (trans (-‿cong eq) (solve 2 (λ x t → :- (x :- t) := t :- x) refl x t))
                                  (≤-trans (-x≤∣x∣ r) le)))

-- The slope, intercept and residual of any f, as values of vectors.
-- Stated for a variable f, so that Agda does not unfold a
-- log-likelihood ratio while comparing them.
module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Vec (suc d′)) (f : D → Sg) (l u : Point)
         (l<u : ∀ i → i <ℕ suc d′ → l i <S u i) (fill : Filled d′ (λ x → ext (tω x)) f l u) where

  private
    d : ℕ
    d = suc d′

    tωᵉ : D → Point
    tωᵉ x = ext (tω x)

    sl : Point
    sl = slope d′ tωᵉ f l u l<u fill

    ic : Sg
    ic = intercept d′ tωᵉ f l u l<u fill

  slope-value : ∀ (j : Fin d) (v : Sg) → ((u (toℕ j) - l (toℕ j)) *S v) ≃ 1S →
    sl (toℕ j) ≃ (v *S (f (neighbour d′ tωᵉ f l u l<u fill (toℕ j)) - f (corner d′ tωᵉ f l u l<u fill)))
  slope-value j v inverse = slope-inverse d′ tωᵉ f l u l<u fill (toℕ j) (toℕ<n j) v inverse

  module _ (m : Vec d) (values : ∀ j → m j ≃ sl (toℕ j)) where

    private
      values′ : ∀ i → i <ℕ d → ext m i ≃ sl i
      values′ = all-fin (λ i → ext m i ≃ sl i) (λ j → trans (≡⇒≃ (ext-toℕ m j)) (values j))

      paired : ∀ (α : ℕ → Sg) → (Σ[< d ] (λ i → α i *S ext m i)) ≃ ((λ j → α (toℕ j)) · m)
      paired α = Σ-ext α m

    intercept-value : ic ≃ (f (corner d′ tωᵉ f l u l<u fill) - ((λ j → l (toℕ j)) · m))
    intercept-value = trans (intercept-with d′ tωᵉ f l u l<u fill (ext m) values′)
      (+-cong (refl {f (corner d′ tωᵉ f l u l<u fill)}) (-‿cong (paired l)))

    private
      crossed : ∀ x → (Σ[< d ] (λ i → ext m i *S ext (tω x) i)) ≃ (m · tω x)
      crossed x = trans (Σ-ext (ext m) (tω x)) (Σ-cong d (λ j → *-cong (≡⇒≃ (ext-toℕ m j)) (refl {tω x j})))

    residual-value : ∀ a₀ → a₀ ≃ ic → ∀ x → residual d tωᵉ f ic sl x ≃ (f x - (a₀ +S (m · tω x)))
    residual-value a₀ a₀-value x = trans (residual-with d′ tωᵉ f l u l<u fill a₀ (ext m) a₀-value values′ x)
      (+-cong (refl {f x}) (-‿cong (+-cong (refl {a₀}) (crossed x))))

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : QBS.∣_∣ Θ)
         (l u : Point) (box : Box s fin d′ tω θ₀ l u) where

  open Box box

  private
    d : ℕ
    d = suc d′

    fill₀ : Filled d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ₀) l u
    fill₀ = fill

    c : D
    c = corner d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ₀) l u l<u fill₀

    n : Fin d → D
    n j = neighbour d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ₀) l u l<u fill₀ (toℕ j)

    width : Fin d → Sg
    width j = u (toℕ j) - l (toℕ j)

    -- Abstract: the inverse of a signed value is a large term, built from
    -- decisions, and nothing below depends on how it is built.
    abstract
      apart : ∀ j → width j #S 0S
      apart j = width#0 d′ (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ₀) l u l<u fill₀ (toℕ j) (toℕ<n j)

      inverse : ∀ j → Σ[ v ∈ Sg ] ((width j *S v) ≃ 1S)
      inverse j = width j ⁻¹[ apart j ] , trans (*-comm (width j) _) (⁻¹-inverseˡ (apart j))

    inv : Fin d → Sg
    inv j = proj₁ (inverse j)

    -- s x, shifted by the constant − s x θ₀ of another datum or itself.
    shift : Sg → SgT Θ
    shift v = constT (-S v)

    fin-shift : ∀ v → FinT (shift v)
    fin-shift v = FinT-constT (-S v)

    shift-at : ∀ v θ → atSg (shift v) (fin-shift v) θ ≃ (-S v)
    shift-at v θ = atSg-const {Θ} (-S v) θ

    difference : Fin d → SgT Θ
    difference j = (s (n j) +T (-T s c)) +T shift (at s fin (n j) θ₀ +S (-S at s fin c θ₀))

    fin-diff₁ : ∀ j → FinT (s (n j) +T (-T s c))
    fin-diff₁ j = FinT-+T {f = s (n j)} { -T s c} (fin (n j)) (FinT-negT {f = s c} (fin c))

    fin-diff : ∀ j → FinT (difference j)
    fin-diff j = FinT-+T {f = s (n j) +T (-T s c)} {shift (at s fin (n j) θ₀ +S (-S at s fin c θ₀))}
      (fin-diff₁ j) (fin-shift (at s fin (n j) θ₀ +S (-S at s fin c θ₀)))

    w : Fin d → SgT Θ
    w j = scaleT (inv j) (difference j)

    fw : ∀ j → FinT (w j)
    fw j = FinT-scaleT (inv j) {difference j} (fin-diff j)

    l̂ : Vec d
    l̂ j = l (toℕ j)

    base : SgT Θ
    base = s c +T shift (at s fin c θ₀)

    fin-base : FinT base
    fin-base = FinT-+T {f = s c} {shift (at s fin c θ₀)} (fin c) (fin-shift (at s fin c θ₀))

    a : SgT Θ
    a = base +T (-T dotT d l̂ w)

    fa : FinT a
    fa = FinT-+T {f = base} { -T dotT d l̂ w} fin-base (FinT-negT {f = dotT d l̂ w} (FinT-dotT d l̂ w fw))

    W : QBS.∣_∣ Θ → Vec d
    W θ j = atSg (w j) (fw j) θ

    difference-at : ∀ j θ → atSg (difference j) (fin-diff j) θ ≃
      ((at s fin (n j) θ +S (-S at s fin c θ)) +S (-S (at s fin (n j) θ₀ +S (-S at s fin c θ₀))))
    difference-at j θ = trans (atSg-+ (fin-diff₁ j) (fin-shift v) θ)
      (+-cong (trans (atSg-+ (fin (n j)) (FinT-negT {f = s c} (fin c)) θ)
                     (+-cong (refl {at s fin (n j) θ}) (atSg-neg (fin c) θ)))
              (shift-at v θ))
      where
      v : Sg
      v = at s fin (n j) θ₀ +S (-S at s fin c θ₀)

    w-at : ∀ θ j → W θ j ≃ slopeAt s fin d′ tω θ₀ l u box θ (toℕ j)
    w-at θ j = trans (atSg-scale (inv j) (fin-diff j) θ)
      (trans (*-cong (refl {inv j}) (trans (difference-at j θ)
               (solve 4 (λ p q p₀ q₀ → (p :+ (:- q)) :+ (:- (p₀ :+ (:- q₀)))
                           := (p :+ (:- p₀)) :- (q :+ (:- q₀))) refl
                  (at s fin (n j) θ) (at s fin c θ) (at s fin (n j) θ₀) (at s fin c θ₀))))
             (sym (slope-value d′ tω (ratio s fin d′ tω θ₀ θ) l u l<u (refill s fin d′ tω θ₀ l u box θ)
                     j (inv j) (proj₂ (inverse j)))))

    a-at : ∀ θ → atSg a fa θ ≃ interceptAt s fin d′ tω θ₀ l u box θ
    a-at θ = trans (atSg-+ fin-base (FinT-negT {f = dotT d l̂ w} (FinT-dotT d l̂ w fw)) θ)
      (trans (+-cong (trans (atSg-+ (fin c) (fin-shift (at s fin c θ₀)) θ)
                            (+-cong (refl {at s fin c θ}) (shift-at (at s fin c θ₀) θ)))
                     (trans (atSg-neg (FinT-dotT d l̂ w fw) θ) (-‿cong (atSg-dot d l̂ fw θ))))
             (sym (intercept-value d′ tω (ratio s fin d′ tω θ₀ θ) l u l<u (refill s fin d′ tω θ₀ l u box θ)
                     (W θ) (w-at θ))))

  separates : ∀ ε →
    (∀ θ x → ∣ residual d (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ)
                 (interceptAt s fin d′ tω θ₀ l u box θ) (slopeAt s fin d′ tω θ₀ l u box θ) x ∣ ≤ ε) →
    Separates s fin d′ tω θ₀ l u box ε
  separates ε close = a , w , fa , fw , a-at , w-at , sep
    where
    sep : Separated s fin w a fw fa tω (λ x → at s fin x θ₀) ε
    sep x θ = both eq (close θ x)
      where
      eq : residual d (tωᴾ s fin d′ tω θ₀) (ratio s fin d′ tω θ₀ θ)
             (interceptAt s fin d′ tω θ₀ l u box θ) (slopeAt s fin d′ tω θ₀ l u box θ) x
           ≃ (at s fin x θ - ((atSg a fa θ +S at s fin x θ₀) +S (W θ · tω x)))
      eq = trans (residual-value d′ tω (ratio s fin d′ tω θ₀ θ) l u l<u (refill s fin d′ tω θ₀ l u box θ)
                    (W θ) (w-at θ) (atSg a fa θ) (a-at θ) x)
        (solve 4 (λ p p₀ a m → (p :+ (:- p₀)) :- (a :+ m) := p :- ((a :+ p₀) :+ m)) refl
           (at s fin x θ) (at s fin x θ₀) (atSg a fa θ) (W θ · tω x))
