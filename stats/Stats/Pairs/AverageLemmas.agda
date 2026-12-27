{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Facts about [0, ∞] and about integrals used by Stats.Pairs.Average*.
-- None mentions the model; they belong in qbs.
--
--   ab≤, two-ab     a b ≤ a² + b²  and  2 a b ≤ a² + b², infinite values
--                   included
--   le-square       a ≤ a² + 1
--   Unit m          m · (1/m) = 1; it holds exactly for 0 < m < ∞
--   unit≤1          m · (1/m) ≤ 1 always
--   logN≤rec        log⁻ m ≤ 1/m when Unit m
--   null-mul        ∫ f = 0 gives ∫ f h = 0, for any test h
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageLemmas (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit.Base using (tt)
open import Function.Bundles using (_⟨$⟩_)
import Data.Rational.Unnormalised.Base as ℚ
import Data.Rational.Unnormalised.Properties as ℚP

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module Cut; _⊑_; mk⊑; module _⊑_; zeroC; infC)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (0ℚᵘ; 1ℚᵘ; 0<1; dense; <-irrefl) renaming (≃-refl to ≃ℚ-refl)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.IntegrableFinite using (module IntegrableFinite)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (module LogRecip; recC)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.Weights using (module Weights)

open _⊑_ using (ap)
open Cut using (mem; down; open′; neg)
open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  *-assoc; *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ; distribˡ; distribʳ; ≤-refl; ≤-trans;
  ≤-reflexive; ≤-antisym; +-mono; *-mono; ≤-+ʳ; 0-least; commutativeSemiring)
open Bounded A using (Bnd; finite; nat)
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open MonusAlg lem₁ using (cut-total; rat-bnd)
open Monus lem₁ using (monus; monus-add)
open LogRecip (lemOf lem₁) using (recC-mul≤1; recC-mul)
open SFiniteNorm (lemOf lem₁) using (inv-pos; inv-fin)
open SignedLog lem₁ using (PosQ; logN)
open KLDiv lem₁ using (xlogN-le)
open IntegrableFinite lem₁ using (infχ; infχ-in; infχ-out; zero-of; ∫-null)
open QBS
open Hom

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

----------------------------------------------------------------------------
-- order

-- b ≈ a + d gives 2 a b ≤ a² + b²
private
  two-ab-le : ∀ a b → a ≤ b → a * b + a * b ≤ a * a + b * b
  two-ab-le a b a≤b = go (lem₁ (Bnd a))
    where
    go : Bnd a ⊎ (Bnd a → ⊥) → a * b + a * b ≤ a * a + b * b
    go (inj₁ ba) = ≤-trans (≤-reflexive (trans (+-cong (*-cong refl b≈) (*-cong refl b≈))
                     (solve 2 (λ a d → a :* (a :+ d) :+ a :* (a :+ d) := (a :* a :+ a :* a) :+ (a :* d :+ a :* d)) refl a d)))
                   (≤-trans (≤-+ʳ {(a * a + a * a) + (a * d + a * d)} {d * d})
                     (≤-reflexive (trans
                       (solve 2 (λ a d → ((a :* a :+ a :* a) :+ (a :* d :+ a :* d)) :+ d :* d
                                          := a :* a :+ (a :+ d) :* (a :+ d)) refl a d)
                       (+-cong refl (sym (*-cong b≈ b≈))))))
      where
      d = monus b a
      b≈ : b ≈ a + d
      b≈ = sym (monus-add b a ba a≤b)
    -- a is not bounded: then b ≤ a
    go (inj₂ nb) = +-mono (*-mono a b≤a) (≤-trans (≤-reflexive (*-comm a b)) (*-mono b a≤b))
      where
      b≤a : b ≤ a
      b≤a = mk⊑ (λ q _ → all q)
        where
        all : ∀ q → mem a q
        all q = decide (lemOf lem₁ (mem a q))
          where
          decide : mem a q ⊎ (mem a q → ⊥) → mem a q
          decide (inj₁ m) = m
          decide (inj₂ n) = ⊥-elim (nb (rat-bnd a (q , λ r mr → below r mr (lemOf lem₁ (r ℚ.< q)))))
            where
            below : ∀ r → mem a r → (r ℚ.< q) ⊎ (r ℚ.< q → ⊥) → r ℚ.< q
            below r mr (inj₁ lt) = lt
            below r mr (inj₂ nlt) = ⊥-elim (n (down a (ℚP.≮⇒≥ nlt) mr))

two-ab : ∀ a b → a * b + a * b ≤ a * a + b * b
two-ab a b =
  [ two-ab-le a b
  , (λ ge → ≤-trans (≤-reflexive (+-cong (*-comm a b) (*-comm a b)))
              (≤-trans (two-ab-le b a ge) (≤-reflexive (+-comm (b * b) (a * a))))) ]′ (cut-total a b)

ab≤ : ∀ a b → a * b ≤ a * a + b * b
ab≤ a b = ≤-trans (≤-+ʳ {a * b} {a * b}) (two-ab a b)

le-square : ∀ a → a ≤ a * a + 1#
le-square a =
  [ (λ le → ≤-trans le (≤-trans (≤-+ʳ {1#} {a * a}) (≤-reflexive (+-comm 1# (a * a)))))
  , (λ ge → ≤-trans (≤-reflexive (sym (*-identityʳ a))) (≤-trans (*-mono a ge) (≤-+ʳ {a * a} {1#}))) ]′
  (cut-total a 1#)

----------------------------------------------------------------------------
-- reciprocals

Unit : Cut → Set₁
Unit m = m * recC m ≈ 1#

unit≤1 : ∀ m → m * recC m ≤ 1#
unit≤1 m = ≤-trans (≤-reflexive (*-comm m (recC m))) (recC-mul≤1 m)

unit-pos : ∀ {m} → Unit m → PosQ m
unit-pos {m} u = let a , _ , 0<a , _ , ma , _ = inv-pos m (recC m) u in a , 0<a , ma

unit-bnd : ∀ {m} → Unit m → BndQ m
unit-bnd {m} u =
  let ρ , n = inv-fin m (recC m) u
  in ρ , λ r mr → below r mr (lemOf lem₁ (r ℚ.< ρ)) n
  where
  below : ∀ {ρ} r → mem m r → (r ℚ.< ρ) ⊎ (r ℚ.< ρ → ⊥) → (mem m ρ → ⊥) → r ℚ.< ρ
  below r mr (inj₁ lt) n = lt
  below r mr (inj₂ nlt) n = ⊥-elim (n (down m (ℚP.≮⇒≥ nlt) mr))

unit-of : ∀ {m} → PosQ m → BndQ m → Unit m
unit-of {m} (s , 0<s , ms) (M , bd) =
  trans (*-comm m (recC m)) (recC-mul m M bd 0<s ms)

-- a lower real without a positive member is 0
not-pos : ∀ m → (PosQ m → ⊥) → m ≈ 0#
not-pos m n = mk⊑ (λ q mq → below q mq (lemOf lem₁ (q ℚ.< 0ℚᵘ))) , 0-least
  where
  below : ∀ q → mem m q → (q ℚ.< 0ℚᵘ) ⊎ (q ℚ.< 0ℚᵘ → ⊥) → q ℚ.< 0ℚᵘ
  below q mq (inj₁ lt) = lt
  below q mq (inj₂ nlt) =
    let q′ , q<q′ , mq′ = open′ m mq
    in ⊥-elim (n (q′ , ℚP.≤-<-trans (ℚP.≮⇒≥ nlt) q<q′ , mq′))

-- finite values are 0 or have Unit
zero-or-unit : ∀ m → Bnd m → BndQ m → (m ≈ 0#) ⊎ Unit m
zero-or-unit m _ b = go (lemOf lem₁ (PosQ m))
  where
  go : PosQ m ⊎ (PosQ m → ⊥) → (m ≈ 0#) ⊎ Unit m
  go (inj₁ p) = inj₂ (unit-of p b)
  go (inj₂ n) = inj₁ (not-pos m n)

logN≤rec : ∀ x → Unit x → logN x ≤ recC x
logN≤rec x u = ≤-trans (≤-reflexive (trans (sym (*-identityˡ _)) (trans (*-cong (sym u) refl)
    (solve 3 (λ x r l → (x :* r) :* l := r :* (x :* l)) refl x (recC x) (logN x)))))
  (≤-trans (*-mono (recC x) (xlogN-le x)) (≤-reflexive (*-identityʳ (recC x))))

----------------------------------------------------------------------------
-- null sets

module _ {X : QBS S} (M : C.Pre (XW X)) where

  null-mul : (f h : Hom S X WQ) → ∫ᴹ {X} M f ≈ 0# → ∫ᴹ {X} M (mulH {X} f h) ≈ 0#
  null-mul f h f0 = trans (∫ᴹ-cong {X} M {mulH {X} f h} {mulH {X} (infχ G) (mulH {X} f h)} pointwise)
                          (∫-null M G (mulH {X} f h) bndG)
    where
    G : Hom S X WQ
    G = mulH {X} (constW {X} infC) f

    bndG : Bnd (∫ᴹ {X} M G)
    bndG = bnd (trans (cmul M infC f) (trans (*-cong refl f0) (zeroʳ infC)))
      where
      bnd : ∀ {a} → a ≈ 0# → Bnd a
      bnd {a} e = 0 , ≤-trans (≤-reflexive e) 0-least

    pointwise : ∀ x → map (mulH {X} f h) ⟨$⟩ x ≈ map (mulH {X} (infχ G) (mulH {X} f h)) ⟨$⟩ x
    pointwise x = go (lemOf lem₁ (BndQ (map G ⟨$⟩ x)))
      where
      u = map (mulH {X} f h) ⟨$⟩ x
      go : BndQ (map G ⟨$⟩ x) ⊎ (BndQ (map G ⟨$⟩ x) → ⊥) → u ≈ (map (infχ G) ⟨$⟩ x) * u
      go (inj₂ nb) = sym (trans (*-cong (infχ-in G x nb) refl) (*-identityˡ u))
      go (inj₁ b) = trans u0 (sym (trans (*-cong refl u0) (zeroʳ _)))
        where
        -- ∞ · f x is bounded only if f x = 0
        f0x : map f ⟨$⟩ x ≈ 0#
        f0x = let n , le = rat-bnd _ b
                  fx = map f ⟨$⟩ x
              in zero-of fx n (λ k → ≤-trans (≤-reflexive (*-comm (nat k) fx))
                   (≤-trans (*-mono fx (mk⊑ (λ _ _ → tt))) (≤-trans (≤-reflexive (*-comm fx infC)) le)))
        u0 : u ≈ 0#
        u0 = trans (*-cong f0x refl) (zeroˡ _)
