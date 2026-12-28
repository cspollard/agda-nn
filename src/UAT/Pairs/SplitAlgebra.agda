{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The best head is the posterior given the pool: the algebra on a finite
-- set.  Each proof has the type of the same name in
-- UAT.Pairs.SplitStatements:
--
--   split       at each term a − b + w = a − c + u, as u − w = c − b
--   split-self  c − b + w = u
--   neg-bound   e^{c} w ≤ e^{c} e^{b − c} = e^{b}, then sum
--   part-bound  t ≤ 1 + t ≤ e^{t}
--   same-zero   every term is 0
--
-- and two facts that Stats.Pairs.Split uses, so that no step of algebra is
-- done at the signed values of qbs:
--
--   kl-nonneg   Gibbs, for two densities
--   opposite    −(c − b) ≤ e^{b − c}
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; module IsNaturalExp)

module UAT.Pairs.SplitAlgebra
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (_,_; proj₁)

open IsOrderedHeytingField F
open IsNaturalExp E using (exp-cong; exp-+; 1+≤exp; isExp)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos)

open import UAT.Pairs.SmallStatements F L E using (sumᶠ)
open import UAT.Pairs.SmallSquare F L E using (sum-cong; sum-mono; sum-+; sum-*; gibbs)
open import UAT.Pairs.SplitStatements F L E

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

  -- (u − w) + w = u
private
  back : ∀ u w → ((u - w) + w) ≈ u
  back u w = solve 2 (λ u w → (u :+ (:- w)) :+ w := u) refl u w

split : Split
split a b c u w parts = trans (sym (sum-+ (λ i → exp (a i) * (a i - b i)) (λ i → exp (a i) * w i)))
  (trans (sum-cong term) (sum-+ (λ i → exp (a i) * (a i - c i)) (λ i → exp (a i) * u i)))
  where
  term : ∀ i → ((exp (a i) * (a i - b i)) + (exp (a i) * w i)) ≈
               ((exp (a i) * (a i - c i)) + (exp (a i) * u i))
  term i = trans (sym (distribˡ (exp (a i)) (a i - b i) (w i)))
    (trans (*-cong refl inner) (distribˡ (exp (a i)) (a i - c i) (u i)))
    where
    inner : ((a i - b i) + w i) ≈ ((a i - c i) + u i)
    inner = trans (solve 4 (λ a b c w → (a :+ (:- b)) :+ w := (a :+ (:- c)) :+ ((c :+ (:- b)) :+ w)) refl
                    (a i) (b i) (c i) (w i))
      (+-cong refl (trans (+-cong (sym (parts i)) refl) (back (u i) (w i))))

split-self : SplitSelf
split-self b c u w parts = trans (sym (sum-+ (λ i → exp (c i) * (c i - b i)) (λ i → exp (c i) * w i)))
  (sum-cong term)
  where
  term : ∀ i → ((exp (c i) * (c i - b i)) + (exp (c i) * w i)) ≈ (exp (c i) * u i)
  term i = trans (sym (distribˡ (exp (c i)) (c i - b i) (w i)))
    (*-cong refl (trans (+-cong (sym (parts i)) refl) (back (u i) (w i))))

neg-bound : NegBound
neg-bound b c w mass w≤ = ≤-respʳ-≈ mass (sum-mono term)
  where
  term : ∀ i → (exp (c i) * w i) ≤ exp (b i)
  term i = ≤-respˡ-≈ (*-comm (w i) (exp (c i))) (≤-respʳ-≈ product
    (*-mono-≤-nonneg (<⇒≤ (exp-pos (c i))) (w≤ i)))
    where
    product : (exp (b i - c i) * exp (c i)) ≈ exp (b i)
    product = trans (sym (exp-+ (b i - c i) (c i)))
      (exp-cong (solve 2 (λ b c → (b :+ (:- c)) :+ c := b) refl (b i) (c i)))

part-bound : PartBound
part-bound t = ≤-trans (≤-respˡ-≈ (+-identityˡ t) (+-mono-≤ t (<⇒≤ 0<1))) (1+≤exp t) , <⇒≤ (exp-pos t)

same-zero : SameZero
same-zero a c eq = trans (sum-cong term) (trans (sum-* 0# (λ i → exp (a i))) (zeroˡ _))
  where
  term : ∀ i → (exp (a i) * (a i - c i)) ≈ (0# * exp (a i))
  term i = trans (*-cong refl (trans (+-cong (eq i) refl) (-‿inverseʳ (c i))))
    (trans (zeroʳ _) (sym (zeroˡ _)))

kl-nonneg : ∀ {n} (a b : _ → A) → Density {n} a → Density b → 0# ≤ kl a b
kl-nonneg a b mass-a mass-b = gibbs (λ i → exp (a i)) (λ i → a i - b i)
  ((λ i → <⇒≤ (exp-pos (a i))) , mass-a , trans (sum-cong term) mass-b)
  where
  term : ∀ i → (exp (a i) * exp (- (a i - b i))) ≈ exp (b i)
  term i = trans (sym (exp-+ (a i) (- (a i - b i))))
    (exp-cong (solve 2 (λ x y → x :+ (:- (x :+ (:- y))) := y) refl (a i) (b i)))

opposite : ∀ b c → (- (c - b)) ≤ exp (b - c)
opposite b c = ≤-respˡ-≈ (solve 2 (λ b c → b :+ (:- c) := :- (c :+ (:- b))) refl b c)
  (proj₁ (part-bound (b - c)))
