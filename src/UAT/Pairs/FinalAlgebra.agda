{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N (UAT.md, B13): the KL divergence of the posteriors
-- of two log-weights that differ by at most e, up to a constant, is at
-- most e².  `kl-square` has the type KLSquare of
-- UAT.Pairs.FinalStatements.
--
-- Route: with p the posterior of a, l the log-odds, K = Σ p l and
-- d = a − b − c,
--   * e^{K} ≤ Σ p e^{l}, by the tangent of exp at K;
--   * Σ p e^{l} = (Σ p e^{−d}) (Σ p e^{d}), as l = d + w for a constant w,
--     and Σ p e^{−l} = 1 makes Σ p e^{−d} = e^{w};
--   * e^{d} + e^{−d} ≤ e^{e} + e^{−e} = S, so the two means add up to at
--     most S, and 4 m n ≤ (m + n)²;
--   * so 4 e^{K} ≤ S² ≤ 4 e^{e²} by CoshSquare.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; module IsNaturalExp)

module UAT.Pairs.FinalAlgebra
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)

open IsOrderedHeytingField F
open IsNaturalExp E using (exp-cong; exp-+; 1+≤exp; isExp; exp-0; exp-mono-<)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-lower; ∣∣≤-upper; 0≤*0≤; *-mono-≤ˡ; ≤⇒0≤-; 0≤-⇒≤)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤-≤; *-mono-≤-nonneg;
  *-mono-<-pos; square-nonneg; 0<+0<)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-mono-≤; exp-pos; exp-neg-inverse)

open import UAT.Pairs.SmallStatements F L E using (sumᶠ; four; mean; Normalises; posterior; logodds)
open import UAT.Pairs.SmallSquare F L E using (sum-cong; sum-mono; sum-+; sum-*; sum-nonneg; posteriors)
open import UAT.Pairs.FinalStatements F L E
import UAT.Pairs.SplitStatements F L E as Split

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_; con)
open import Data.Integer.Base using (+_)

private
  0≤exp : ∀ x → 0# ≤ exp x
  0≤exp x = <⇒≤ (exp-pos x)

  0<four : 0# < four
  0<four = 0<+0< (0<+0< 0<1 0<1) (0<+0< 0<1 0<1)

  -- e^{d} + e^{−d} ≤ e^{e} + e^{−e} for ∣d∣ ≤ e, as the difference is
  -- (e^{e} − e^{d}) (1 − e^{−e} e^{−d})
  cosh-mono : ∀ d e → ∣ d ∣ ≤ e → (exp d + exp (- d)) ≤ (exp e + exp (- e))
  cosh-mono d e h = 0≤-⇒≤ (≤-respʳ-≈ value (0≤*0≤ (≤⇒0≤- (exp-mono-≤ (∣∣≤-lower h))) (≤⇒0≤- small)))
    where
    Ee Fe X Y : A
    Ee = exp e
    Fe = exp (- e)
    X  = exp d
    Y  = exp (- d)

    small : (Fe * Y) ≤ 1#
    small = ≤-respˡ-≈ (exp-+ (- e) (- d)) (≤-respʳ-≈ exp-0 (exp-mono-≤
      (≤-respˡ-≈ (+-comm (- d) (- e)) (≤-respʳ-≈ (-‿inverseʳ e) (+-mono-≤ (- e) (∣∣≤-upper h))))))

    value : ((Ee - X) * (1# - (Fe * Y))) ≈ ((Ee + Fe) - (X + Y))
    value = trans (solve 4 (λ E F X Y → (E :+ (:- X)) :* (con (+ 1) :+ (:- (F :* Y)))
                              := (E :+ (:- ((E :* F) :* Y))) :+ ((:- X) :+ (F :* (X :* Y)))) refl Ee Fe X Y)
      (trans (+-cong (+-cong refl (-‿cong (trans (*-cong (exp-neg-inverse e) refl) (*-identityˡ Y))))
                     (+-cong refl (trans (*-cong refl (exp-neg-inverse d)) (*-identityʳ Fe))))
        (solve 4 (λ E F X Y → (E :+ (:- Y)) :+ ((:- X) :+ F) := (E :+ F) :+ (:- (X :+ Y))) refl Ee Fe X Y))

  -- 4 m n ≤ (m + n)²
  four-product : ∀ m n → (four * (m * n)) ≤ ((m + n) * (m + n))
  four-product m n = 0≤-⇒≤ (≤-respʳ-≈ value (square-nonneg (m - n)))
    where
    value : ((m - n) * (m - n)) ≈ (((m + n) * (m + n)) - (four * (m * n)))
    value = solve 2 (λ m n → (m :+ (:- n)) :* (m :+ (:- n))
              := ((m :+ n) :* (m :+ n)) :+ (:- (((con (+ 1) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1))) :* (m :* n))))
              refl m n

  -- the argument over variables: p a probability, l = d + w
  mean-square : CoshSquare → ∀ {n} (p l d : Fin n → A) (w e : A) → (∀ i → 0# ≤ p i) → sumᶠ p ≈ 1# →
    sumᶠ (λ i → p i * exp (- l i)) ≈ 1# → (∀ i → l i ≈ (d i + w)) → (∀ i → ∣ d i ∣ ≤ e) → mean p l ≤ (e * e)
  mean-square cosh p l d w e p≥0 mass tilt split close bad =
    irrefl refl (<-≤-trans (*-mono-<-pos 0<four (exp-mono-< bad)) below)
    where
    K Z m n S : A
    K = mean p l
    Z = sumᶠ (λ i → p i * exp (l i))
    m = sumᶠ (λ i → p i * exp (- d i))
    n = sumᶠ (λ i → p i * exp (d i))
    S = exp e + exp (- e)

    const : ∀ k → sumᶠ (λ i → p i * k) ≈ k
    const k = trans (sum-cong (λ i → *-comm (p i) k)) (trans (sum-* k p) (trans (*-cong refl mass) (*-identityʳ k)))

    -- the tangent of exp at K
    tangent : ∀ i → (exp K * ((p i + (p i * l i)) + (p i * (- K)))) ≤ (p i * exp (l i))
    tangent i = ≤-respˡ-≈ (solve 4 (λ q E t K → q :* (E :* (con (+ 1) :+ (t :+ (:- K))))
                                   := E :* ((q :+ (q :* t)) :+ (q :* (:- K)))) refl (p i) (exp K) (l i) K)
      (*-mono-≤ˡ (p≥0 i) (≤-respʳ-≈ back (*-mono-≤ˡ (0≤exp K) (1+≤exp (l i - K)))))
      where
      back : (exp K * exp (l i - K)) ≈ exp (l i)
      back = trans (sym (exp-+ K (l i - K)))
        (exp-cong (solve 2 (λ t K → K :+ (t :+ (:- K)) := t) refl (l i) K))

    lower : exp K ≤ Z
    lower = ≤-respˡ-≈ total (sum-mono tangent)
      where
      inner : sumᶠ (λ i → (p i + (p i * l i)) + (p i * (- K))) ≈ 1#
      inner = trans (sum-+ (λ i → p i + (p i * l i)) (λ i → p i * (- K)))
        (trans (+-cong (trans (sum-+ p (λ i → p i * l i)) (+-cong mass refl)) (const (- K)))
          (trans (+-assoc _ _ _) (trans (+-cong refl (-‿inverseʳ K)) (+-identityʳ 1#))))
      total : sumᶠ (λ i → exp K * ((p i + (p i * l i)) + (p i * (- K)))) ≈ exp K
      total = trans (sum-* (exp K) (λ i → (p i + (p i * l i)) + (p i * (- K))))
        (trans (*-cong refl inner) (*-identityʳ (exp K)))

    upper : Z ≈ (exp w * n)
    upper = trans (sum-cong (λ i → trans (*-cong refl (trans (exp-cong (trans (split i) (+-comm (d i) w)))
                                                             (exp-+ w (d i))))
                                  (solve 3 (λ q a b → q :* (a :* b) := a :* (q :* b)) refl (p i) (exp w) (exp (d i)))))
      (sum-* (exp w) (λ i → p i * exp (d i)))

    m≈ : m ≈ exp w
    m≈ = trans (sym (*-identityʳ m)) (trans (*-cong refl (sym (trans (*-comm (exp (- w)) (exp w)) (exp-neg-inverse w))))
      (trans (sym (*-assoc _ _ _)) (trans (*-cong (trans (*-comm m (exp (- w))) scaled) refl) (*-identityˡ (exp w)))))
      where
      term : ∀ i → (p i * exp (- l i)) ≈ (exp (- w) * (p i * exp (- d i)))
      term i = trans (*-cong refl (trans (exp-cong (trans (-‿cong (split i))
                        (solve 2 (λ d w → :- (d :+ w) := (:- w) :+ (:- d)) refl (d i) w)))
                      (exp-+ (- w) (- d i))))
        (solve 3 (λ q a b → q :* (a :* b) := a :* (q :* b)) refl (p i) (exp (- w)) (exp (- d i)))
      scaled : (exp (- w) * m) ≈ 1#
      scaled = trans (sym (sum-* (exp (- w)) (λ i → p i * exp (- d i))))
        (trans (sum-cong (λ i → sym (term i))) tilt)

    Z≈ : Z ≈ (m * n)
    Z≈ = trans upper (*-cong (sym m≈) refl)

    0≤m+n : 0# ≤ (m + n)
    0≤m+n = ≤-respˡ-≈ (+-identityʳ 0#) (+-mono-≤-≤
      (sum-nonneg (λ i → 0≤*0≤ (p≥0 i) (0≤exp (- d i)))) (sum-nonneg (λ i → 0≤*0≤ (p≥0 i) (0≤exp (d i)))))

    m+n≤S : (m + n) ≤ S
    m+n≤S = ≤-respˡ-≈ joined (≤-respʳ-≈ (const S) (sum-mono (λ i → *-mono-≤ˡ (p≥0 i) (cosh-mono (d i) e (close i)))))
      where
      joined : sumᶠ (λ i → p i * (exp (d i) + exp (- d i))) ≈ (m + n)
      joined = trans (sum-cong (λ i → distribˡ (p i) _ _))
        (trans (sum-+ (λ i → p i * exp (d i)) (λ i → p i * exp (- d i))) (+-comm n m))

    square-mono : ((m + n) * (m + n)) ≤ (S * S)
    square-mono = ≤-trans (*-mono-≤-nonneg 0≤m+n m+n≤S) (*-mono-≤ˡ (≤-trans 0≤m+n m+n≤S) m+n≤S)

    below : (exp K * four) ≤ (exp (e * e) * four)
    below = ≤-respˡ-≈ (*-comm four (exp K)) (≤-respʳ-≈ (*-comm four (exp (e * e)))
      (≤-trans (*-mono-≤ˡ (<⇒≤ 0<four) (≤-respʳ-≈ Z≈ lower))
        (≤-trans (four-product m n) (≤-trans square-mono (cosh e)))))

kl-square : KLSquare
kl-square cosh a b u v c e na nb close = tilted (posteriors a b u v na nb)
  where
  d : Fin _ → A
  d i = a i - (b i + c)
  tilted : _ → mean (posterior a u) (logodds a u b v) ≤ (e * e)
  tilted (p≥0 , mass , tilt) = mean-square cosh (posterior a u) (logodds a u b v) d ((c - u) + v) e p≥0 mass tilt
    (λ i → solve 5 (λ a b c u v → (a :+ (:- u)) :+ (:- (b :+ (:- v)))
                     := (a :+ (:- (b :+ c))) :+ ((c :+ (:- u)) :+ v)) refl (a i) (b i) c u v)
    close

-- The same for two densities P and Q, given as normalised log-weights J
-- and B.  Over variables, so that the signed values of qbs, in stats/,
-- are never compared as sums of exponentials.
kl-normalised : CoshSquare → ∀ {n} (P Q J B : Fin n → A) (u v c e : A) → Split.Density P → Split.Density Q →
  (∀ i → P i ≈ (J i - u)) → (∀ i → Q i ≈ (B i - v)) → (∀ i → ∣ J i - (B i + c) ∣ ≤ e) →
  Split.kl P Q ≤ (e * e)
kl-normalised cosh P Q J B u v c e dP dQ p≈ q≈ close =
  ≤-respˡ-≈ (sum-cong (λ i → *-cong (exp-cong (sym (p≈ i))) (+-cong (sym (p≈ i)) (-‿cong (sym (q≈ i))))))
    (kl-square cosh J B u v c e
      (trans (sum-cong (λ i → exp-cong (sym (p≈ i)))) dP) (trans (sum-cong (λ i → exp-cong (sym (q≈ i)))) dQ) close)

-- agda-reals' cosh-square writes 4 as two times two.
cosh-four : (∀ x → ((exp x + exp (- x)) * (exp x + exp (- x))) ≤ (((1# + 1#) * (1# + 1#)) * exp (x * x))) →
  CoshSquare
cosh-four h x = ≤-respʳ-≈ (*-cong (trans (distribˡ (1# + 1#) 1# 1#) (+-cong (*-identityʳ _) (*-identityʳ _))) refl) (h x)
