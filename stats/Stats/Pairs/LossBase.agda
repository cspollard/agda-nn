{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Facts used by Stats.Pairs.Loss*; none mentions the model.
--
--   Val s c         the signed number s is c ∈ [0, ∞]
--   nn s            c with Val s c, for s ≥ 0
--   canon-val       e^{s}'s logarithm has the value s
--   canon⁺≤1, …     and parts at most 1 where |s| ≤ 1
--   half            a + a ≤ b + b gives a ≤ b
--   bounded         a test with bounded parts is square-integrable
--   square-diff     (a − b)² ≤ 2 a² + 2 b²
--   exp≤1           e^{s} ≤ 1 for s ≤ 0
--   exp-square      t² ≤ 4 (t + e^{−t} − 1) for |t| ≤ 1
--   pair-sq         d bounded, x₁ x₂ independent with one law:
--                   2 E d² ≤ E (d x₁ + d x₂)²
--
-- exp-square: with u = −t/2, 1 + u ≤ e^{u} and 1 + u ≥ 0 give
-- (1 + u)² ≤ e^{−t}, and (1 + u)² = 1 − t + t²/4.  The constant e of the
-- hand proof is sharper.
-- pair-sq: the cross term is (E d)² ≥ 0, taken on the parts of d.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.LossBase (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Function.Bundles using (_⟨$⟩_)
import Data.Rational.Unnormalised.Base as ℚ
import Data.Rational.Unnormalised.Properties as ℚP

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; _⊑_; mk⊑)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (0ℚᵘ)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.RationalSigned using (module RationalSigned)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  +-assoc; *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; distribʳ; ≤-refl; ≤-trans; ≤-reflexive;
  +-mono; *-mono; ≤-+ʳ; commutativeSemiring)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; ≃-sym; ≃-trans)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open FinProd lem₁ using (ΠQ; prodⁿ; prodT; ∫-rectⁿ)
open ExpWeight lem₁ using (expW; expW-+; expW-0; expW-cong; expW-pos; expW-bnd; log-expW)
open SignedLog lem₁ using (logP; logN; logP-le; logN-ge; logP-fin; logN-fin)
open SignedLimitsAlg lem₁ using (cancel-le)
open Product (lemOf lem₁) using (cmul)
open SignedExpect lem₁ using (bnd≤; bnd≈)
open SignedTest lem₁ using (posT; negT)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-stable; ≤S⇒≯S; ≤S-total; ≃⇒≤S; ≤S-trans)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open RationalSigned (lemOf lem₁) using (ratS; ratS-+; ratS-1; ratS-mono; ratS-0; ratS-cong; rc-nonpos)
open Hom using (map)

open import Stats.Pairs.AverageFreeBase lem₁ using (F; FT; test; sqᵗ; module Expect)
import Stats.Pairs.LossAlg
open import Stats.Pairs.AverageLemmas lem₁ using (two-ab)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (sym to sym-S; trans to trans-S; _≤_ to _≤F_)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (1+≤exp)

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

private
  module Q = Stats.Pairs.LossAlg.Semiring commutativeSemiring

----------------------------------------------------------------------------
-- values of [0, ∞] as signed numbers

Val : Sg → Cut → Set₁
Val s c = pos s ≈ c + neg s

val-+ : ∀ {s t x y} → Val s x → Val t y → Val (s +S t) (x + y)
val-+ {s} {t} {x} {y} e f = trans (+-cong e f) (Q.swap-+ x (neg s) y (neg t))

val-* : ∀ {s t x y} → Val s x → Val t y → Val (s *S t) (x * y)
val-* {s} {t} {x} {y} e f = trans (+-cong (*-cong e f) refl)
  (trans (Q.prod-val x (neg s) y (neg t))
    (+-cong refl (sym (+-cong (*-cong e refl) (*-cong refl f)))))

val-≃ : ∀ {s t x} → s ≃ t → Val s x → Val t x
val-≃ {s} {t} {x} e v = cancel-bnd-≈ (neg-fin s) (trans (+-comm (neg s) (pos t))
    (trans (sym (both e)) (trans (+-cong v refl)
      (solve 3 (λ x a b → (x :+ a) :+ b := a :+ (x :+ b)) refl x (neg s) (neg t)))))
  where
  open OmegaSemiring A using (≤-antisym)
  both : s ≃ t → pos s + neg t ≈ pos t + neg s
  both e = ≤-antisym (≤S-cancel {s} {t} (≃⇒≤S {s} {t} e)) (≤S-cancel {t} {s} (≃⇒≤S {t} {s} (sym-S e)))

  cancel-bnd-≈ : ∀ {k a b} → Bnd k → k + a ≈ k + b → a ≈ b
  cancel-bnd-≈ {k} {a} {b} bk eq = ≤-antisym (cancel-le bk (≤-reflexive eq)) (cancel-le bk (≤-reflexive (sym eq)))

val-le : ∀ {s t x y} → Val s x → Val t y → s ≤S t → x ≤ y
val-le {s} {t} {x} {y} e f le = cancel-le (Is-+ (neg-fin s) (neg-fin t))
  (≤-trans (≤-reflexive (sym (trans (+-cong e refl)
      (solve 3 (λ x a b → (x :+ a) :+ b := (a :+ b) :+ x) refl x (neg s) (neg t)))))
    (≤-trans (≤S-cancel {s} {t} le) (≤-reflexive (trans (+-cong f refl)
      (solve 3 (λ y b a → (y :+ b) :+ a := (a :+ b) :+ y) refl y (neg t) (neg s))))))

-- the signed number with parts c and 0
ι : ∀ c → Bnd c → Sg
ι c b = record { pos = c ; neg = 0# ; pos-fin = b ; neg-fin = Is-0 }

val-ι : ∀ c b → Val (ι c b) c
val-ι c b = sym (+-identityʳ c)

val-ι≃ : ∀ {s c} (v : Val s c) (b : Bnd c) → ι c b ≃ s
val-ι≃ {s} {c} v b = mk≃ 0# Is-0 (+-cong (trans (sym v) (sym (+-identityʳ (pos s)))) refl)

----------------------------------------------------------------------------
-- the logarithm of e^{s}

canon⁺ canon⁻ : Sg → Cut
canon⁺ s = logP (expW s)
canon⁻ s = logN (expW s)

canon⁺-fin : ∀ s → Bnd (canon⁺ s)
canon⁺-fin s = logP-fin (expW s) (expW-bnd s)

canon⁻-fin : ∀ s → Bnd (canon⁻ s)
canon⁻-fin s = logN-fin (expW s) (expW-pos s)

canonS : Sg → Sg
canonS s = record { pos = canon⁺ s ; neg = canon⁻ s ; pos-fin = canon⁺-fin s ; neg-fin = canon⁻-fin s }

canon-val : ∀ s → canonS s ≃ s
canon-val s = log-expW s

private
  -- 1 ≤ e^{s} for s ≥ 0
  exp≥1 : ∀ s → 0S ≤S s → 1# ≤ expW s
  exp≥1 s h = cancel-le (neg-fin s)
    (≤-trans (≤-reflexive (+-comm (neg s) 1#)) (≤-trans (+-mono ≤-refl neg≤pos)
      (≤-trans (≤-reflexive (sym (+-identityʳ (1# + pos s))))
        (≤-trans (≤S-cancel {1S +S s} {expS s} (≤S-stable (1+≤exp s)))
          (≤-reflexive (trans (+-cong refl (+-identityˡ (neg s))) (+-comm _ _)))))))
    where
    neg≤pos : neg s ≤ pos s
    neg≤pos = ≤-trans (≤-reflexive (sym (+-identityˡ (neg s))))
      (≤-trans (≤S-cancel {0S} {s} h) (≤-reflexive (+-identityʳ _)))

-- e^{s} ≤ 1 for s ≤ 0
exp≤1 : ∀ s → s ≤S 0S → expW s ≤ 1#
exp≤1 s h = ≤-trans (≤-reflexive (sym (*-identityʳ _)))
  (≤-trans (*-mono (expW s) (exp≥1 (-S s) flip)) (≤-reflexive inverse))
  where
  flip : 0S ≤S (-S s)
  flip = ≤S-intro (≤-trans (≤-reflexive (+-comm 0# (pos s)))
           (≤-trans (≤S-cancel {s} {0S} h) (≤-reflexive (+-comm 0# (neg s)))))
  inverse : expW s * expW (-S s) ≈ 1#
  inverse = trans (sym (expW-+ s (-S s)))
    (trans (expW-cong {s +S (-S s)} {0S} (Bounded.+S-inverseʳ A s)) expW-0)

canon-nonneg : ∀ s → 0S ≤S s → canon⁻ s ≈ 0#
canon-nonneg s h = logN-ge (expW s) (exp≥1 s h)

canon-nonpos : ∀ s → s ≤S 0S → canon⁺ s ≈ 0#
canon-nonpos s h = logP-le (expW s) (exp≤1 s h)

nn : Sg → Cut
nn = canon⁺

nn-val : ∀ s → 0S ≤S s → Val s (nn s)
nn-val s h = val-≃ (canon-val s) (sym (trans (+-cong refl (canon-nonneg s h)) (+-identityʳ (canon⁺ s))))

canon⁺≤1 : ∀ s → s ≤S 1S → canon⁺ s ≤ 1#
canon⁺≤1 s h = [ up , (λ le → ≤-trans (≤-reflexive (canon-nonpos s le)) 0≤1) ]′ (≤S-total 0S s)
  where
  open OmegaSemiring A using (0-least)
  0≤1 : 0# ≤ 1#
  0≤1 = 0-least
  up : 0S ≤S s → canon⁺ s ≤ 1#
  up 0≤s = val-le (nn-val s 0≤s) (val-ι 1# Is-1) (≤S-trans h (≃⇒≤S {1S} {ι 1# Is-1} (mk≃ 0# Is-0 refl)))

canon⁻≤1 : ∀ s → (-S 1S) ≤S s → canon⁻ s ≤ 1#
canon⁻≤1 s h = [ (λ le → ≤-trans (≤-reflexive (canon-nonneg s le)) 0-least) , down ]′ (≤S-total 0S s)
  where
  open OmegaSemiring A using (0-least)
  down : s ≤S 0S → canon⁻ s ≤ 1#
  down s≤0 = val-le v (val-ι 1# Is-1) flip
    where
    -- −s is canon⁻ s
    v : Val (-S s) (canon⁻ s)
    v = val-≃ {s = -S canonS s} (IsOrderedHeytingField.-‿cong F (canon-val s))
          (sym (trans (+-cong refl (canon-nonpos s s≤0)) (+-identityʳ (canon⁻ s))))
    flip : (-S s) ≤S ι 1# Is-1
    flip = ≤S-intro (≤-trans (≤-reflexive (+-comm (neg s) 0#))
             (≤-trans (≤S-cancel {(-S 1S)} {s} h) (≤-reflexive (+-comm (pos s) 1#))))

----------------------------------------------------------------------------
-- halves

private
  ½ : ℚ.ℚᵘ
  ½ = ℚ.mkℚᵘ (+ 1) 1

h½ : Sg
h½ = ratS ½

h+h : (h½ +S h½) ≃ 1S
h+h = trans-S (sym-S (ratS-+ ½ ½)) (trans-S (ratS-cong {½ ℚ.+ ½} {ℚ.1ℚᵘ} (ℚ.*≡* refl≡)) ratS-1)
  where
  open import Relation.Binary.PropositionalEquality.Core using () renaming (refl to refl≡)

private
  0≤h : 0S ≤S h½
  0≤h = ≤S-trans (≃⇒≤S {0S} {ratS ℚ.0ℚᵘ} (sym-S ratS-0)) (ratS-mono {ℚ.0ℚᵘ} {½} (ℚ.*≤* (Data.Integer.Base.+≤+ Data.Nat.Base.z≤n)))
    where
    import Data.Integer.Base
    import Data.Nat.Base

  h≤1 : h½ ≤S 1S
  h≤1 = ≤S-trans (ratS-mono {½} {ℚ.1ℚᵘ} (ℚ.*≤* (Data.Integer.Base.+≤+ (Data.Nat.Base.s≤s Data.Nat.Base.z≤n))))
                 (≃⇒≤S {ratS ℚ.1ℚᵘ} {1S} ratS-1)
    where
    import Data.Integer.Base
    import Data.Nat.Base

  h-cut : neg h½ ≈ 0#
  h-cut = rc-nonpos (ℚ.*≤* Data.Integer.Base.-≤+)
    where
    import Data.Integer.Base

half : ∀ {a b} → a + a ≤ b + b → a ≤ b
half {a} {b} le = ≤-trans (≤-reflexive (split a)) (≤-trans (*-mono (pos h½) le) (≤-reflexive (sym (split b))))
  where
  one : pos h½ + pos h½ ≈ 1#
  one = sym (trans (val-≃ {s = h½ +S h½} {t = 1S} {x = pos h½ + pos h½} h+h
    (sym (trans (+-cong refl (trans (+-cong h-cut h-cut) (+-identityʳ 0#))) (+-identityʳ (pos h½ + pos h½)))))
    (+-identityʳ (pos h½ + pos h½)))
  split : ∀ c → c ≈ pos h½ * (c + c)
  split c = sym (trans (solve 2 (λ h c → h :* (c :+ c) := (h :+ h) :* c) refl (pos h½) c)
                  (trans (*-cong one refl) (*-identityˡ c)))

----------------------------------------------------------------------------
-- two inequalities

private
  module Q² = Stats.Pairs.LossAlg.Square F isNaturalExp
  module H = Q².Half h½ h+h (≤S⇒≯S 0≤h) (≤S⇒≯S h≤1)

  square≥0 : ∀ x → 0S ≤F (x *S x)
  square≥0 x = [ (λ le → Q².square-nonneg x (≤S⇒≯S le)) , (λ le → Q².square-nonpos x (≤S⇒≯S le)) ]′ (≤S-total 0S x)

square-nonneg : ∀ x → 0S ≤S (x *S x)
square-nonneg x = ≤S-stable (square≥0 x)

square-diff : ∀ a b → ((a +S (-S b)) *S (a +S (-S b))) ≤F (((a *S a) +S (a *S a)) +S ((b *S b) +S (b *S b)))
square-diff a b = Q².square-diff a b (square≥0 (a +S b))

four : Sg
four = (1S +S 1S) +S (1S +S 1S)

-- t² + 4 ≤ 4 (e^{−t} + t)
exp-square-F : ∀ t → t ≤S 1S → ((t *S t) +S four) ≤F (four *S (expS (-S t) +S t))
exp-square-F t high = H.exp-square t (≤S⇒≯S high)

----------------------------------------------------------------------------
-- a test with bounded parts, under a measure of mass 1

module _ {X : QBS S} (J : C.Pre (XW X)) (J-mass : ∫ᴹ {X} J (constW {X} 1#) ≈ 1#) where

  open Expect J J-mass

  private
    sq≤ : ∀ B a → a ≤ B → a * a ≤ B * B
    sq≤ B a h = ≤-trans (*-mono a h) (≤-trans (≤-reflexive (*-comm a B)) (*-mono B h))

  ∫const₁ : ∀ k → ∫ᴹ {X} J (constW {X} k) ≈ k
  ∫const₁ k = trans (∫ᴹ-cong {X} J {constW {X} k} {mulH {X} (constW {X} k) (constW {X} 1#)} (λ _ → sym (*-identityʳ _)))
    (trans (cmul J k (constW {X} 1#)) (trans (*-cong refl J-mass) (*-identityʳ _)))

  bounded : ∀ (f : FT X) (B : Cut) → Bnd B →
    (∀ z → (map (posT (test f)) ⟨$⟩ z ≤ B) × (map (negT (test f)) ⟨$⟩ z ≤ B)) → SqInt f
  bounded f B bB le = bnd≤ {X} (∫ᴹ-monoX J {posT (test (sqᵗ f))} {constW {X} (B * B + B * B)}
        (λ z → +-mono (sq≤ B _ (proj₁ (le z))) (sq≤ B _ (proj₂ (le z)))))
      (bnd≈ {X} (∫const₁ (B * B + B * B)) (Is-+ (Is-* bB bB) (Is-* bB bB)))

----------------------------------------------------------------------------
-- two independent data with one law

module _ {D : QBS S} (P : C.Pre (XW D)) (mass : ∫ᴹ {D} P (constW {D} 1#) ≈ 1#) where

  private
    DD : QBS S
    DD = ΠQ 2 (λ _ → D)

  P² : C.Pre (XW DD)
  P² = prodⁿ 2 (λ _ → D) (λ _ → P)

  d₁ d₂ : Hom S DD D
  d₁ = fstQ S
  d₂ = _∘H_ S (fstQ S) (sndQ S)

  -- ∫ f(x₁) g(x₂) = ∫ f ∫ g
  rect² : ∀ (f g : Hom S D WQ) →
    ∫ᴹ {DD} P² (mulH {DD} (_∘H_ S f d₁) (_∘H_ S g d₂)) ≈ ∫ᴹ {D} P f * ∫ᴹ {D} P g
  rect² f g = trans (∫ᴹ-cong {DD} P² {mulH {DD} (_∘H_ S f d₁) (_∘H_ S g d₂)} {prodT 2 (λ _ → D) gs}
                       (λ _ → *-cong refl (sym (*-identityʳ _))))
    (trans (∫-rectⁿ 2 (λ _ → D) (λ _ → P) gs) (*-cong refl (*-identityʳ _)))
    where
    gs : Fin 2 → Hom S D WQ
    gs zero    = f
    gs (suc _) = g

  first : ∀ (f : Hom S D WQ) → ∫ᴹ {DD} P² (_∘H_ S f d₁) ≈ ∫ᴹ {D} P f
  first f = trans (∫ᴹ-cong {DD} P² {_∘H_ S f d₁} {mulH {DD} (_∘H_ S f d₁) (_∘H_ S (constW {D} 1#) d₂)}
                     (λ _ → sym (*-identityʳ _)))
    (trans (rect² f (constW {D} 1#)) (trans (*-cong refl mass) (*-identityʳ _)))

  second : ∀ (f : Hom S D WQ) → ∫ᴹ {DD} P² (_∘H_ S f d₂) ≈ ∫ᴹ {D} P f
  second f = trans (∫ᴹ-cong {DD} P² {_∘H_ S f d₂} {mulH {DD} (_∘H_ S (constW {D} 1#) d₁) (_∘H_ S f d₂)}
                      (λ _ → sym (*-identityˡ _)))
    (trans (rect² (constW {D} 1#) f) (trans (*-cong mass refl) (*-identityˡ _)))

  -- a, b the parts of d, s its square, s² the square of d x₁ + d x₂
  module _ (a b s : Hom S D WQ) (s² : Hom S DD WQ)
           (a-fin : Bnd (∫ᴹ {D} P a)) (b-fin : Bnd (∫ᴹ {D} P b))
           (pt-fin : ∀ x → Bnd (map a ⟨$⟩ x) × Bnd (map b ⟨$⟩ x))
           (square : ∀ x → let u = map a ⟨$⟩ x
                               v = map b ⟨$⟩ x
                           in u * u + v * v ≈ (map s ⟨$⟩ x) + (u * v + v * u))
           (square² : ∀ y → let u = (map a ⟨$⟩ (map d₁ ⟨$⟩ y)) + (map a ⟨$⟩ (map d₂ ⟨$⟩ y))
                                v = (map b ⟨$⟩ (map d₁ ⟨$⟩ y)) + (map b ⟨$⟩ (map d₂ ⟨$⟩ y))
                            in u * u + v * v ≈ (map s² ⟨$⟩ y) + (u * v + v * u)) where

    private
      K : Hom S D WQ → Hom S D WQ → Hom S DD WQ
      K f g = mulH {DD} (_∘H_ S f d₁) (_∘H_ S g d₂)

      L R′ : Hom S DD WQ
      L  = addX {DD} s² (addX {DD} (addX {DD} (K a b) (K b a)) (addX {DD} (K a b) (K b a)))
      R′ = addX {DD} (addX {DD} (_∘H_ S s d₁) (_∘H_ S s d₂)) (addX {DD} (addX {DD} (K a a) (K b b)) (addX {DD} (K a a) (K b b)))

      pointwise : ∀ y → map L ⟨$⟩ y ≈ map R′ ⟨$⟩ y
      pointwise y = cancel
          (Is-+ (Is-+ (Is-* a1f b1f) (Is-* a2f b2f)) (Is-+ (Is-* a1f b1f) (Is-* a2f b2f)))
          (trans (Q.mixed a1 a2 b1 b2 Q′)
            (trans (sym (square² y))
              (trans (Q.squares a1 a2 b1 b2)
                (trans (+-cong (+-cong (square x1) (square x2)) refl)
                  (Q.regroup a1 a2 b1 b2 s1 s2 ((a1 * a2 + b1 * b2) + (a1 * a2 + b1 * b2)))))))
        where
        x1 x2 : _
        x1 = map d₁ ⟨$⟩ y
        x2 = map d₂ ⟨$⟩ y
        a1 a2 b1 b2 s1 s2 Q′ : Cut
        a1 = map a ⟨$⟩ x1
        a2 = map a ⟨$⟩ x2
        b1 = map b ⟨$⟩ x1
        b2 = map b ⟨$⟩ x2
        s1 = map s ⟨$⟩ x1
        s2 = map s ⟨$⟩ x2
        Q′ = map s² ⟨$⟩ y
        a1f = proj₁ (pt-fin x1)
        a2f = proj₁ (pt-fin x2)
        b1f = proj₂ (pt-fin x1)
        b2f = proj₂ (pt-fin x2)
        cancel : ∀ {k u v} → Bnd k → k + u ≈ k + v → u ≈ v
        cancel bk e = ≤-antisym (cancel-le bk (≤-reflexive e)) (cancel-le bk (≤-reflexive (sym e)))
          where open OmegaSemiring A using (≤-antisym)

    pair-sq : ∫ᴹ {D} P s + ∫ᴹ {D} P s ≤ ∫ᴹ {DD} P² s²
    pair-sq = cancel-le (Is-+ (Is-+ (Is-* a-fin b-fin) (Is-* a-fin b-fin)) (Is-+ (Is-* a-fin b-fin) (Is-* a-fin b-fin)))
      (≤-trans (+-mono (+-mono cross cross) ≤-refl)
        (≤-reflexive (trans (+-comm _ _) (trans (sym right) (trans (sym whole) (trans left (+-comm _ _)))))))
      where
      α β σ : Cut
      α = ∫ᴹ {D} P a
      β = ∫ᴹ {D} P b
      σ = ∫ᴹ {D} P s

      cross : α * β + α * β ≤ α * α + β * β
      cross = two-ab α β

      pair : ∀ (f g : Hom S D WQ) → ∫ᴹ {DD} P² (addX {DD} (K f g) (K g f)) ≈ ∫ᴹ {D} P f * ∫ᴹ {D} P g + ∫ᴹ {D} P g * ∫ᴹ {D} P f
      pair f g = trans (∫ᴹ-addX {DD} P² (K f g) (K g f)) (+-cong (rect² f g) (rect² g f))

      diag : ∫ᴹ {DD} P² (addX {DD} (K a a) (K b b)) ≈ α * α + β * β
      diag = trans (∫ᴹ-addX {DD} P² (K a a) (K b b)) (+-cong (rect² a a) (rect² b b))

      mixed : ∫ᴹ {DD} P² (addX {DD} (K a b) (K b a)) ≈ α * β + α * β
      mixed = trans (pair a b) (+-cong refl (*-comm β α))

      left : ∫ᴹ {DD} P² L ≈ ∫ᴹ {DD} P² s² + ((α * β + α * β) + (α * β + α * β))
      left = trans (∫ᴹ-addX {DD} P² s² _)
        (+-cong refl (trans (∫ᴹ-addX {DD} P² (addX {DD} (K a b) (K b a)) (addX {DD} (K a b) (K b a))) (+-cong mixed mixed)))

      right : ∫ᴹ {DD} P² R′ ≈ (σ + σ) + ((α * α + β * β) + (α * α + β * β))
      right = trans (∫ᴹ-addX {DD} P² (addX {DD} (_∘H_ S s d₁) (_∘H_ S s d₂)) _)
        (+-cong (trans (∫ᴹ-addX {DD} P² (_∘H_ S s d₁) (_∘H_ S s d₂)) (+-cong (first s) (second s)))
          (trans (∫ᴹ-addX {DD} P² (addX {DD} (K a a) (K b b)) (addX {DD} (K a a) (K b b))) (+-cong diag diag)))

      whole : ∫ᴹ {DD} P² L ≈ ∫ᴹ {DD} P² R′
      whole = ∫ᴹ-cong {DD} P² {L} {R′} pointwise
