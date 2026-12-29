{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The heads of Stats.Pairs.MeasurableFailModel are measurable functions of
-- (z , θ), where the pool z = p − n is given by p and n in [0, ∞]
-- (UAT.md, B24d): each is a signed test on ([0, ∞] × [0, ∞]) × Θ with the
-- values of the head.  The sum over the atoms is a supremum over the table
-- of Stats.Pairs.MeasurableFailTable.
--
--   head-measurable    q, over the pairs of atoms
--   head₁-measurable   q₁, over the atoms
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import Relation.Binary.Bundles using (Setoid)

module Stats.Pairs.MeasurableFailMeasurable (lem₁ : LEM₁)
  (A : Setoid.Carrier (QBS.Carrier (BoolOn.BoolQ S)) → Bounded.Sg (Lebesgue.A (lemOf lem₁))) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  Leb = Lebesgue.A (lemOf lem₁)

open Bounded Leb using (Bnd; Sg; finite; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong; *S-cong; mk≃)
open import QBS.Analysis.Signed using (SubSemiring)
open SubSemiring finite using (Is-0; Is-+; Is-*)
open SgLinAlg signedRing using (Vec)
open ExpWeight lem₁ using (atSg)
open ExpFamilyPostAux lem₁ using (atSg-+)
open SignedTest lem₁ using (SgT; FinT; _+T_; _*T_; _∘T_; fromW; FinT-+T)
open Weights (lemOf lem₁) using (WQ)
open BoolOn S using (BoolQ)
open Hom using (map)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open OmegaSemiring Leb using (_≈_; 0#; _+_; refl; sym; trans; +-cong; +-comm; +-identityʳ)
open import Function.Bundles using (_⟨$⟩_)

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-trans to ≤F-trans; ≤-refl to ≤F-refl;
  <⇒≤ to <⇒≤F; 0<1 to 0<1S; +-identityʳ to +S-identityʳ; *-identityˡ to *S-identityˡ; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (0≤+0≤; *-mono-≤-nonneg; +-mono-≤-≤)
open import Data.Real.Abstract.Field.Abs F L using (0≤*0≤)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; _:=_; con)
open import Data.Integer.Base using (+_)

open import Stats.Pairs.MeasurableFailAtoms lem₁ using (atom-sums; atom-inj)
open import Stats.Pairs.MeasurableFailModel lem₁ A
open import Stats.Pairs.MeasurableFailStatements lem₁ A
import Stats.Pairs.MeasurableFailTable lem₁ as Table

private
  decode-code : ∀ a → decode (code a) ≡ a
  decode-code z0     = ≡.refl
  decode-code q1     = ≡.refl
  decode-code q3     = ≡.refl
  decode-code (lv n) = ≡.refl

  sq-nonneg : ∀ a → 0S ≤F sq a
  sq-nonneg a = 0≤*0≤ (proj₁ (atom-bounds a)) (proj₁ (atom-bounds a))

------------------------------------------------------------------------
-- A head at1 (θ = 1), at0 (θ = 0), plus G at θ = 1, as a test

private
  θ-of : Hom S (_×Q_ S (_×Q_ S WQ WQ) BoolQ) BoolQ
  θ-of = sndQ S

  module Head (at1 at0 : Sg) (G# : Hom S (_×Q_ S WQ WQ) WQ) where

    base indicator : SgT BoolQ
    base = two-valued at1 at0
    indicator = two-valued 1S 0S

    inner : SgT (_×Q_ S (_×Q_ S WQ WQ) BoolQ)
    inner = fromW (_∘H_ S G# (fstQ S))

    Q : SgT (_×Q_ S (_×Q_ S WQ WQ) BoolQ)
    Q = (base ∘T θ-of) +T ((indicator ∘T θ-of) *T inner)

    base-fin : FinT (base ∘T θ-of)
    base-fin x = two-valued-fin at1 at0 (proj₂ x)

  module Finite (at1 at0 : Sg) (G# : Hom S (_×Q_ S WQ WQ) WQ) (bounded : ∀ x → Bounded.Bnd Leb (map G# ⟨$⟩ x)) where
    open Head at1 at0 G#

    inner-fin : FinT inner
    inner-fin x = bounded (proj₁ x) , Is-0

    product-fin : FinT ((indicator ∘T θ-of) *T inner)
    product-fin x =
      let i = two-valued-fin 1S 0S (proj₂ x)
          g = inner-fin x
      in Is-+ (Is-* (proj₁ i) (proj₁ g)) (Is-* (proj₂ i) (proj₂ g)) ,
         Is-+ (Is-* (proj₁ i) (proj₂ g)) (Is-* (proj₂ i) (proj₁ g))

    Q-fin : FinT Q
    Q-fin = FinT-+T {f = base ∘T θ-of} {g = (indicator ∘T θ-of) *T inner} base-fin product-fin

------------------------------------------------------------------------
-- A head of the form θ G(z) + constant is measurable

private
  module Sum (c w : ℕ → ℕ → Sg)
    (nonneg : ∀ k l → 0S ≤F w k l) (same : ∀ k l k′ l′ → c k l ≃ c k′ l′ → w k l ≃ w k′ l′) where

    module T = Table c w

    G# : Hom S (_×Q_ S WQ WQ) WQ
    G# = T.read nonneg same

    bounded : (∀ k l → w k l ≤F (1S +S 1S)) → ∀ x → Bounded.Bnd Leb (map G# ⟨$⟩ x)
    bounded small = T.read-fin nonneg same small

    -- G# at p − n as a signed value: that of the table at z, or 0
    module _ (small : ∀ k l → w k l ≤F (1S +S 1S)) (z : Sg) where

      number : Sg
      number = record
        { pos = map G# ⟨$⟩ (Sg.pos z , Sg.neg z) ; neg = 0#
        ; pos-fin = bounded small (Sg.pos z , Sg.neg z) ; neg-fin = Is-0 }

      in-table : ∀ k l → z ≃ c k l → number ≃ w k l
      in-table k l h = mk≃ 0# Is-0 (+-cong (trans (+-cong (T.read-at nonneg same (Sg.pos z) (Sg.neg z)
          (Sg.pos-fin z) (Sg.neg-fin z) k l h) refl) (trans (+-comm _ _)
          (trans (T.value+ nonneg same k l) (sym (+-identityʳ _))))) refl)

      off-table : (∀ k l → z ≃ c k l → ⊥) → number ≃ 0S
      off-table no = mk≃ 0# Is-0 (+-cong (+-cong (T.read-off nonneg same (Sg.pos z) (Sg.neg z)
          (Sg.pos-fin z) (Sg.neg-fin z) no) refl) refl)

------------------------------------------------------------------------
-- The two heads

private
  -- the value of the test at (p , n , θ)
  module Value (at1 at0 : Sg) (G# : Hom S (_×Q_ S WQ WQ) WQ) (bounded : ∀ x → Bounded.Bnd Leb (map G# ⟨$⟩ x)) (z : Sg) where
    open Head at1 at0 G#
    open Finite at1 at0 G# bounded

    number : Sg
    number = record
      { pos = map G# ⟨$⟩ (Sg.pos z , Sg.neg z) ; neg = 0#
      ; pos-fin = bounded (Sg.pos z , Sg.neg z) ; neg-fin = Is-0 }

    split : ∀ θ → atSg Q Q-fin ((Sg.pos z , Sg.neg z) , θ) ≃
      (atSg base (two-valued-fin at1 at0) θ +S (atSg indicator (two-valued-fin 1S 0S) θ *S number))
    split θ = ≃-trans (atSg-+ {f = base ∘T θ-of} {g = (indicator ∘T θ-of) *T inner} base-fin product-fin
      ((Sg.pos z , Sg.neg z) , θ)) (+S-cong (mk≃ 0# Is-0 refl) (mk≃ 0# Is-0 refl))

    at-true : ∀ u g → number ≃ g → atSg Q Q-fin ((Sg.pos z , Sg.neg z) , inj₁ u) ≃ (g +S at1)
    at-true u g h = ≃-trans (split (inj₁ u)) (≃-trans (+S-cong (≃-refl {at1}) (*S-cong {1S} {1S} ≃-refl h))
      (solve 2 (λ a g → a :+ (con (+ 1) :* g) := g :+ a) ≃-refl at1 g))

    at-false : ∀ u → atSg Q Q-fin ((Sg.pos z , Sg.neg z) , inj₂ u) ≃ at0
    at-false u = ≃-trans (split (inj₂ u))
      (solve 2 (λ a g → a :+ (con (+ 0) :* g) := a) ≃-refl at0 number)

  small-sq : ∀ a → sq a ≤F 1S
  small-sq a = ≤F-trans (≤F-respʳ (*S-identityˡ (atom a))
    (*-mono-≤-nonneg (proj₁ (atom-bounds a)) (proj₂ (atom-bounds a)))) (proj₂ (atom-bounds a))

  0≤1 : 0S ≤F 1S
  0≤1 = <⇒≤F 0<1S

------------------------------------------------------------------------
-- q

private
  module Pairs where
    c w : ℕ → ℕ → Sg
    c k l = atom (decode k) +S atom (decode l)
    w k l = sq (decode k) +S sq (decode l)

    nonneg : ∀ k l → 0S ≤F w k l
    nonneg k l = 0≤+0≤ (sq-nonneg (decode k)) (sq-nonneg (decode l))

    same : ∀ k l k′ l′ → c k l ≃ c k′ l′ → w k l ≃ w k′ l′
    same k l k′ l′ h = pick (atom-sums (decode k) (decode l) (decode k′) (decode l′) h)
      where
      pick : ((decode k ≡ decode k′) × (decode l ≡ decode l′)) ⊎ ((decode k ≡ decode l′) × (decode l ≡ decode k′)) →
        w k l ≃ w k′ l′
      pick (inj₁ (a , b)) = +S-cong (≡⇒≃ a) (≡⇒≃ b)
        where
        ≡⇒≃ : ∀ {x y} → x ≡ y → sq x ≃ sq y
        ≡⇒≃ ≡.refl = ≃-refl
      pick (inj₂ (a , b)) = ≃-trans (+S-cong (≡⇒≃ a) (≡⇒≃ b))
        (solve 2 (λ x y → x :+ y := y :+ x) ≃-refl (sq (decode l′)) (sq (decode k′)))
        where
        ≡⇒≃ : ∀ {x y} → x ≡ y → sq x ≃ sq y
        ≡⇒≃ ≡.refl = ≃-refl

    small : ∀ k l → w k l ≤F (1S +S 1S)
    small k l = +-mono-≤-≤ (small-sq (decode k)) (small-sq (decode l))

    module M = Sum c w nonneg same

    bounded = M.bounded small

    at1 at0 : Sg
    at1 = -S (A (BoolOn.trueQ S) +S A (BoolOn.trueQ S))
    at0 = -S (A (BoolOn.falseQ S) +S A (BoolOn.falseQ S))

    -- the value of the table is G
    is-G : ∀ z (d : IsPair z ⊎ (IsPair z → ⊥)) → M.number small z ≃ pairSquares d
    is-G z (inj₁ (lift (a , b , h))) = ≃-trans (M.in-table small z (code a) (code b)
        (≡.subst₂ (λ x y → z ≃ (atom x +S atom y)) (≡.sym (decode-code a)) (≡.sym (decode-code b)) h))
      (≡.subst₂ (λ x y → (sq x +S sq y) ≃ (sq a +S sq b)) (≡.sym (decode-code a)) (≡.sym (decode-code b)) ≃-refl)
    is-G z (inj₂ no) = M.off-table small z (λ k l h → no (lift (decode k , decode l , h)))

head-measurable : HeadMeasurable q finq
head-measurable = Head.Q Pairs.at1 Pairs.at0 Pairs.M.G# ,
  Finite.Q-fin Pairs.at1 Pairs.at0 Pairs.M.G# Pairs.bounded , agree
  where
  open Pairs
  agree : ∀ (z : Vec 1) θ → atSg (Head.Q at1 at0 M.G#) (Finite.Q-fin at1 at0 M.G# bounded)
    ((Sg.pos (z zero) , Sg.neg (z zero)) , θ) ≃ atSg (q z) (finq z) θ
  agree z (inj₁ u) = Value.at-true at1 at0 M.G# bounded (z zero) u (G (z zero)) (is-G (z zero) (lem₁ (IsPair (z zero))))
  agree z (inj₂ u) = Value.at-false at1 at0 M.G# bounded (z zero) u

------------------------------------------------------------------------
-- q₁

private
  module Atoms where
    c w : ℕ → ℕ → Sg
    c k _ = atom (decode k)
    w k _ = sq (decode k)

    nonneg : ∀ k l → 0S ≤F w k l
    nonneg k _ = sq-nonneg (decode k)

    same : ∀ k l k′ l′ → c k l ≃ c k′ l′ → w k l ≃ w k′ l′
    same k _ k′ _ h = ≡⇒≃ (atom-inj (decode k) (decode k′) h)
      where
      ≡⇒≃ : ∀ {x y} → x ≡ y → sq x ≃ sq y
      ≡⇒≃ ≡.refl = ≃-refl

    small : ∀ k l → w k l ≤F (1S +S 1S)
    small k _ = ≤F-trans (small-sq (decode k)) (≤F-respˡ (+S-identityʳ 1S) (+-mono-≤-≤ ≤F-refl 0≤1))

    module M = Sum c w nonneg same

    bounded = M.bounded small

    at1 at0 : Sg
    at1 = -S A (BoolOn.trueQ S)
    at0 = -S A (BoolOn.falseQ S)

    is-G : ∀ z (d : IsAtom z ⊎ (IsAtom z → ⊥)) → M.number small z ≃ atomSquare d
    is-G z (inj₁ (lift (a , h))) = ≃-trans (M.in-table small z (code a) 0
        (≡.subst (λ x → z ≃ atom x) (≡.sym (decode-code a)) h))
      (≡.subst (λ x → sq x ≃ sq a) (≡.sym (decode-code a)) ≃-refl)
    is-G z (inj₂ no) = M.off-table small z (λ k _ h → no (lift (decode k , h)))

head₁-measurable : HeadMeasurable q₁ finq₁
head₁-measurable = Head.Q Atoms.at1 Atoms.at0 Atoms.M.G# ,
  Finite.Q-fin Atoms.at1 Atoms.at0 Atoms.M.G# Atoms.bounded , agree
  where
  open Atoms
  agree : ∀ (z : Vec 1) θ → atSg (Head.Q at1 at0 M.G#) (Finite.Q-fin at1 at0 M.G# bounded)
    ((Sg.pos (z zero) , Sg.neg (z zero)) , θ) ≃ atSg (q₁ z) (finq₁ z) θ
  agree z (inj₁ u) = Value.at-true at1 at0 M.G# bounded (z zero) u (G₁ (z zero)) (is-G (z zero) (lem₁ (IsAtom (z zero))))
  agree z (inj₂ u) = Value.at-false at1 at0 M.G# bounded (z zero) u
