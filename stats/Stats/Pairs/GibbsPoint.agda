{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The pointwise inequalities behind the Gibbs variational inequality
-- (KLWithin and WithinKL of Stats.Pairs.QualityStatements), and what
-- both proofs use of a density.
--
--   tilt   x + x s⁺ + x log⁻ x + x log⁻ eˢ  ≤  x log⁺ x + eˢ + x s⁻ + x log⁻ eˢ,
--          the inequality x log x + u ≥ x + x log u at u = eˢ
--          (Stats.Pairs.ProcessingPoint), with log⁻ eˢ finite.
--   cap    e^{f_n} ≤ t + e^{−n} for f_n = (log⁺ t ⊓ n) − (log⁻ t ⊓ n).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GibbsPoint (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
import Data.Rational.Unnormalised.Properties as ℚP

open import QBS.Core
open import QBS.Analysis.Archimedean using (module Arch)
open import QBS.Analysis.ExpLower using (expC; expC-zero; expC-mono; expC-cong; 1+≤expC)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module Cut; _⊑_; module _⊑_; mk⊑; infC; zeroC; oneC; unionC)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.LowerRealsMin using (_⊓_)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.NegExpAdd using (module NegExpAdd)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (0<1; ≤-<-trans; ≃-<ʳ; ≃-sym; lt-add; nat-suc; nat-bound)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.InfAlg using (module InfAlg)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; ≤-trans; ≤-reflexive; ≤-antisym; ≤-+ʳ;
  +-mono; *-mono; 0-least; distribˡ; commutativeSemiring)
open Bounded A using (Sg; module Sg; Bnd; nat; _−_[_,_])
open Arch (lowerRealsArch (lemOf lem₁)) using (hp; half; half-twice; half+half) renaming (arch to archC)
open NegExp (lemOf lem₁) using (negExp; negExp-anti; negExp-cong; negExp-zero; negExp≤1; negExp-expC≤1)
open NegExpAdd (lemOf lem₁) using (negExp-⊕)
open MonusAlg lem₁ using (cut-total)
open InfAlg lem₁ using (nat-mem; not-bnd-top; cancel-bnd; top-ge)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open SignedLog lem₁ using (logP; logN; PosQ; logP-le; logN-ge; logP-ge; logN-le; logP-mono; logN-anti; log-exp)
open ExpWeight lem₁ using (expW; log-expW-eq; negExp-pos)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open Entropy lem₁ using (densPre; ∫-dens)
open Cut using (mem; down)
open _⊑_ using (ap)
open Hom using (map)
open Bounded A using (_≃_)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (≤-antisym to ≤F-antisym; ≤-reflexive to ≤F-reflexive; sym to ≃F-sym)
open import UAT.Pairs.ScalingStatements F L using (Expectation)

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
open import Stats.Pairs.HeadAtNStatements lem₁ using (IsDensity; Mass₁)
open import Stats.Pairs.ProcessingPoint lem₁ using (point)

cancel≤ : ∀ {a x y} → Bnd a → a + x ≤ a + y → x ≤ y
cancel≤ {a} {x} {y} ba le = go (cut-total x y)
  where
  go : (x ≤ y) ⊎ (y ≤ x) → x ≤ y
  go (inj₁ h) = h
  go (inj₂ h) = ≤-reflexive (cancel-bnd ba (≤-antisym le (+-mono (≤-reflexive refl) h)))

⊓≤ˡ : ∀ a b → a ⊓ b ≤ a
⊓≤ˡ a b = mk⊑ λ _ → proj₁

⊓≤ʳ : ∀ a b → a ⊓ b ≤ b
⊓≤ʳ a b = mk⊑ λ _ → proj₂

⊓-glb : ∀ {a b c} → c ≤ a → c ≤ b → c ≤ a ⊓ b
⊓-glb p q = mk⊑ λ r m → ap p r m , ap q r m

------------------------------------------------------------------------
-- At u = eˢ

tilt : ∀ x (s : Sg) →
  (logN (expW s) ≤ Sg.neg s) ×
  (((x + x * Sg.pos s) + x * logN x) + x * logN (expW s) ≤ ((x * logP x + expW s) + x * Sg.neg s) + x * logN (expW s))
tilt x s = small , big
  where
  a b u : Cut
  a = Sg.pos s
  b = Sg.neg s
  u = expW s

  le-a : logP u ≤ a
  le-a = ≤-trans (logP-mono {u} {expC (lemOf lem₁) a}
      (≤-trans (*-mono (expC (lemOf lem₁) a) (negExp≤1 b)) (≤-reflexive (*-identityʳ _))))
    (≤-reflexive (proj₁ (log-exp a (bnd-rat a (Sg.pos-fin s)))))

  eq : logP u + b ≈ a + logN u
  eq = log-expW-eq s

  small : logN u ≤ b
  small = cancel≤ (Sg.pos-fin s) (≤-trans (≤-reflexive (sym eq)) (+-mono le-a (≤-reflexive refl)))

  big : ((x + x * a) + x * logN x) + x * logN u ≤ ((x * logP x + u) + x * b) + x * logN u
  big = ≤-trans (≤-reflexive (trans
          (solve 4 (λ x a nx nu → x :+ x :* a :+ nx :+ x :* nu := x :+ x :* (a :+ nu) :+ nx)
            refl x a (x * logN x) (logN u))
          (trans (+-cong (+-cong refl (*-cong refl (sym eq))) refl)
            (solve 5 (λ x lp b nx o → x :+ x :* (lp :+ b) :+ nx := (x :+ x :* lp :+ nx) :+ x :* b)
              refl x (logP u) b (x * logN x) 0#))))
    (≤-trans (+-mono (point x u) (≤-reflexive refl))
      (≤-reflexive (solve 4 (λ p n u xb → (p :+ n :+ u) :+ xb := (p :+ u :+ xb) :+ n)
        refl (x * logP x) (x * logN u) u (x * b))))

------------------------------------------------------------------------
-- The capped logarithm

cap : ∀ t n → expC (lemOf lem₁) (logP t ⊓ nat n) * negExp (logN t ⊓ nat n) ≤ t + negExp (nat n)
cap t n = go (cut-total t 1#)
  where
  c d e : Cut
  c = nat n
  d = negExp c
  e = expC (lemOf lem₁) (logP t ⊓ c) * negExp (logN t ⊓ c)

  -- log⁻ e^{−n} = n
  logN-d : logN d ≈ c
  logN-d = trans (SignedLog.logN-cong lem₁ {d} {expW m} (sym dm)) (trans (sym (+-identityˡ _))
      (trans (sym (log-expW-eq m)) (trans (+-cong (logP-le (expW m) (≤-trans (≤-reflexive dm) (negExp≤1 c))) refl)
        (+-identityˡ c))))
    where
    m : Sg
    m = 0# − c [ (0 , ≤-reflexive refl) , (n , ≤-reflexive refl) ]
    dm : expW m ≈ d
    dm = trans (*-cong (expC-zero (lemOf lem₁)) refl) (*-identityˡ d)

  go : (t ≤ 1#) ⊎ (1# ≤ t) → e ≤ t + d
  go (inj₁ t1) = low (cut-total t d)
    where
    one : expC (lemOf lem₁) (logP t ⊓ c) ≈ 1#
    one = trans (expC-cong (lemOf lem₁) {logP t ⊓ c} {0#}
        (≤-antisym (≤-trans (⊓≤ˡ (logP t) c) (≤-reflexive (logP-le t t1))) 0-least))
      (expC-zero (lemOf lem₁))

    e≈ : e ≈ negExp (logN t ⊓ c)
    e≈ = trans (*-cong one refl) (*-identityˡ _)

    low : (t ≤ d) ⊎ (d ≤ t) → e ≤ t + d
    low (inj₁ td) = ≤-trans (≤-reflexive e≈) (≤-trans (negExp-anti {c} {logN t ⊓ c}
        (⊓-glb (≤-trans (≤-reflexive (sym logN-d)) (logN-anti {t} {d} td)) (≤-reflexive refl)))
      (≤-trans (≤-+ʳ {d} {t}) (≤-reflexive (+-comm d t))))
    low (inj₂ dt) = ≤-trans (≤-reflexive e≈) (≤-trans (negExp-anti {logN t} {logN t ⊓ c}
        (⊓-glb (≤-reflexive refl) (≤-trans (logN-anti {d} {t} dt) (≤-reflexive logN-d))))
      (≤-trans (≤-reflexive (logN-le t pt t1)) (≤-+ʳ {t} {d})))
      where
      pt : PosQ t
      pt = let q , 0<q , mq = negExp-pos (n , ≤-reflexive refl) in q , 0<q , ap dt q mq
  go (inj₂ 1t) = ≤-trans high (≤-+ʳ {t} {d})
    where
    one : negExp (logN t ⊓ c) ≈ 1#
    one = trans (negExp-cong {logN t ⊓ c} {0#}
        (≤-antisym (≤-trans (⊓≤ˡ (logN t) c) (≤-reflexive (logN-ge t 1t))) 0-least)) negExp-zero

    fin : BndQ t ⊎ (BndQ t → ⊥) → expC (lemOf lem₁) (logP t) ≤ t
    fin (inj₁ bt) = ≤-reflexive (logP-ge t 1t bt)
    fin (inj₂ nt) = top-ge (not-bnd-top t (λ b → nt (bnd-rat t b))) _

    high : e ≤ t
    high = ≤-trans (≤-reflexive (trans (*-cong refl one) (*-identityʳ _)))
      (≤-trans (expC-mono (lemOf lem₁) (⊓≤ˡ (logP t) c)) (fin (lemOf lem₁ (BndQ t))))

cap-union : ∀ a → a ≤ unionC (λ n → a ⊓ nat n)
cap-union a = mk⊑ λ q mq → let k , qk = nat-bound q in
  suc k , mq , nat-mem k q (≤-<-trans qk (≃-<ʳ (≃-sym (nat-suc k)) (lt-add 0<1)))

------------------------------------------------------------------------
-- e^{−n} ≤ 2^{−n}

private
  e1 : negExp 1# ≤ half
  e1 = ≤-trans (≤-reflexive (sym (half-twice e)))
    (≤-trans (*-mono half sum) (≤-reflexive (*-identityʳ half)))
    where
    e : Cut
    e = negExp 1#
    two : 1# + 1# ≤ expC (lemOf lem₁) 1#
    two = 1+≤expC (lemOf lem₁) 1#
    sum : e + e ≤ 1#
    sum = ≤-trans (≤-reflexive (sym (trans (distribˡ e 1# 1#) (+-cong (*-identityʳ e) (*-identityʳ e)))))
      (≤-trans (*-mono e two) (negExp-expC≤1 1#))

negExp-hp : ∀ n → negExp (nat n) ≤ hp n
negExp-hp zero    = ≤-reflexive negExp-zero
negExp-hp (suc n) = ≤-trans (≤-reflexive (negExp-⊕ 1# (nat n)))
  (≤-trans (*-mono (negExp 1#) (negExp-hp n)) (≤-trans (≤-reflexive (*-comm _ _))
    (≤-trans (*-mono (hp n) e1) (≤-reflexive (*-comm _ _)))))

nat-mono : ∀ m n → nat n ≤ nat (m Data.Nat.Base.+ n)
nat-mono zero    n = ≤-reflexive refl
nat-mono (suc m) n = ≤-trans (nat-mono m n) (≤-trans (≤-+ʳ {nat (m Data.Nat.Base.+ n)} {1#})
  (≤-reflexive (+-comm _ 1#)))

-- the limit, from errors e^{−n}
limit : ∀ {x y} → (∀ n → x ≤ y + negExp (nat n)) → x ≤ y
limit h = archC (λ n → ≤-trans (h n) (+-mono (≤-reflexive refl) (negExp-hp n)))

------------------------------------------------------------------------
-- A density of P by Q, and the mass of P

module _ {Y : QBS S} where

  ∫const : ∀ (P : C.Pre (XW Y)) → Mass₁ {Y} P → ∀ c → ∫ᴹ {Y} P (constW {Y} c) ≈ c
  ∫const P m c = trans (∫ᴹ-cong {Y} P {constW {Y} c} {mulH {Y} (constW {Y} c) (constW {Y} 1#)}
      (λ _ → sym (*-identityʳ c)))
    (trans (cmul P c (constW {Y} 1#)) (trans (*-cong refl m) (*-identityʳ c)))

  module _ (P Q : C.Pre (XW Y)) (t : Hom S Y WQ) (d : IsDensity {Y} P Q t) where

    ∫P : ∀ (g : Hom S Y WQ) → ∫ᴹ {Y} P g ≈ ∫ᴹ {Y} Q (mulH {Y} t g)
    ∫P g = trans (sym (d g)) (∫-dens {Y} Q t g)

    ∫μ : ∀ (g : Hom S Y WQ) → ∫ᴹ {Y} (densPre {Y} Q t) g ≈ ∫ᴹ {Y} P g
    ∫μ g = d g

    ∫t : Mass₁ {Y} P → ∫ᴹ {Y} Q t ≈ 1#
    ∫t m = trans (∫ᴹ-cong {Y} Q {t} {mulH {Y} t (constW {Y} 1#)} (λ _ → sym (*-identityʳ _)))
      (trans (sym (∫P (constW {Y} 1#))) m)

------------------------------------------------------------------------
-- A mean depends on the values only

mean-cong : ∀ {X : Set₁} (E : Expectation X) {g h : X → Sg} → (∀ y → g y ≃ h y) →
  Expectation.Ok E g → Expectation.Ok E h → Expectation.mean E g ≃ Expectation.mean E h
mean-cong E e okg okh = ≤F-antisym
  (Expectation.mean-mono E okg okh (λ y → ≤F-reflexive (e y)))
  (Expectation.mean-mono E okh okg (λ y → ≤F-reflexive (≃F-sym (e y))))
