{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Random training (UAT.md, B14): the proofs of
-- Stats.Pairs.RandomStatements, for any Ω, law R, loss, excess and Good.
--
--   threshold         W = r · pre
--   high-probability  W = W₀ + r · excess
--   large-runs        an indicator of failing runs is below that weight
--   chebyshev         W = W₀ + r² · sq
--   mean-bound        loss ≤ (β + excess) + ∞ · (the null weight)
--   mean-cap          integrate the pointwise bound
--
-- Where r · e ≤ 1 and r τ ≥ 1, e = e · 1 ≤ e (r τ) = (r e) τ ≤ τ; no
-- cancellation, so e need not be finite beforehand.  Where excess is
-- unbounded, it is above every value (cut-total), so mean-bound needs
-- nothing there.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Random (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; _<_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Level)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; infC; mk⊑; module _⊑_)
open import QBS.Analysis.LowerInverse using (pos-of-inverse)
open import QBS.Analysis.ExpLower using (natE≋)
open import QBS.Analysis.RationalLemmas using (<-trans; <-≤; ≤-<-trans; ≃-refl; ≃-<ʳ; ≃-sym; *-pos; inv; lt-add; 0<1; nat-suc; nat-bound)
  renaming (nat to natℚ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.LebesgueDyadicAlg using (module LebesgueDyadicAlg)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  *-assoc; *-identityʳ; zeroʳ; ≤-refl; ≤-trans; ≤-reflexive; ≤-antisym; +-mono; *-mono; ≤-+ʳ; 0-least)
open Bounded A using (Bnd; nat; Sg; _≃_; _+S_; _*S_; -S_; 0S; finite; mk≃; signedRing)
open Sg
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open Product (lemOf lem₁) using (cmul)
open MonusAlg lem₁ using (cut-total)
open LebesgueDyadicAlg (lemOf lem₁) using (natE≈nat)
open SignedLog lem₁ using (PosQ)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-stable; ≃⇒≤S; ≤S-total; ≤S-trans)
open SignedOrder A using (+S-mono-≤; ≤S-refl)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)
open Cut using (mem; open′)
open _⊑_ using (ap)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; isCommutativeRing) renaming (_≤_ to _≤F_; refl to refl-S; sym to sym-S;
  trans to trans-S)
open import Data.Real.Abstract.Field.Properties F using (square-nonneg; 0≤+0≤)

open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

open import Stats.Pairs.LossBase lem₁ using (Val; nn; nn-val; val-le; val-ι; ι)
  renaming (val-+ to Val-+; val-* to Val-*)
open import Stats.Pairs.RandomStatements lem₁

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; :-_; _:=_)

----------------------------------------------------------------------------
-- values of cuts as signed numbers

val-back : ∀ {s t x y} → Val s x → Val t y → x ≤ y → s ≤S t
val-back {s} {t} {x} {y} e f le = ≤S-intro (≤-trans (≤-reflexive (+-cong e refl))
  (≤-trans (+-mono (+-mono le ≤-refl) ≤-refl) (≤-reflexive
    (trans (shuffle y (neg s) (neg t)) (sym (+-cong f refl))))))
  where
  open OmegaSemiring A using (+-assoc)
  shuffle : ∀ a b c → (a + b) + c ≈ (a + c) + b
  shuffle a b c = trans (+-assoc a b c) (trans (+-cong refl (+-comm b c)) (sym (+-assoc a c b)))

val-nonneg : ∀ {s x} → Val s x → 0S ≤S s
val-nonneg v = val-back (val-ι 0# (SubSemiring.Is-0 finite)) v 0-least

val-eq : ∀ {s t x y} → Val s x → Val t y → s ≃ t → x ≈ y
val-eq {s} {t} e f q = ≤-antisym (val-le e f (≃⇒≤S {s} {t} q)) (val-le f e (≃⇒≤S {t} {s} (sym-S q)))

nn-* : ∀ a b → 0S ≤F a → 0S ≤F b → nn (a *S b) ≈ (nn a * nn b)
nn-* a b 0≤a 0≤b = val-eq {a *S b} {a *S b} (nn-val (a *S b) (val-nonneg {a *S b} {nn a * nn b} v)) v refl-S
  where
  v : Val (a *S b) (nn a * nn b)
  v = Val-* {a} {b} {nn a} {nn b} (nn-val a (≤S-stable 0≤a)) (nn-val b (≤S-stable 0≤b))

nn-+ : ∀ a b → 0S ≤F a → 0S ≤F b → nn (a +S b) ≈ (nn a + nn b)
nn-+ a b 0≤a 0≤b = val-eq {a +S b} {a +S b} (nn-val (a +S b) (val-nonneg {a +S b} {nn a + nn b} v)) v refl-S
  where
  v : Val (a +S b) (nn a + nn b)
  v = Val-+ {a} {b} {nn a} {nn b} (nn-val a (≤S-stable 0≤a)) (nn-val b (≤S-stable 0≤b))

----------------------------------------------------------------------------
-- cuts

private
  -- multiplication on both sides
  *-mono₂ : ∀ {a b c d} → a ≤ b → c ≤ d → (a * c) ≤ (b * d)
  *-mono₂ {a} {b} {c} {d} p q = ≤-trans (*-mono a q)
    (≤-trans (≤-reflexive (*-comm a d)) (≤-trans (*-mono d p) (≤-reflexive (*-comm d b))))

-- e ≤ τ when r e ≤ 1 ≤ r τ
below : ∀ {e r τ : Cut} → 1# ≤ (r * τ) → (r * e) ≤ 1# → e ≤ τ
below {e} {r} {τ} one le = ≤-trans (≤-reflexive (sym (*-identityʳ e)))
  (≤-trans (*-mono e one) (≤-trans (≤-reflexive (trans (sym (*-assoc e r τ)) (*-cong (*-comm e r) refl)))
    (≤-trans (*-mono₂ le ≤-refl) (≤-reflexive (trans (*-comm 1# τ) (*-identityʳ τ))))))

-- a value that is not positive is below every value
zero-or-positive : ∀ (x : Cut) → (PosQ x → ⊥) → x ≤ 0#
zero-or-positive x not = mk⊑ under
  where
  under : ∀ p → mem x p → p < 0ℚᵘ
  under p mp = decide (lemOf lem₁ _)
    where
    decide : _ → p < 0ℚᵘ
    decide (inj₁ p<0) = p<0
    decide (inj₂ p≮0) = ⊥-elim (positive (open′ x mp))
      where
      positive : Σ[ r ∈ ℚᵘ ] (p < r × mem x r) → ⊥
      positive (r , p<r , mr) = not (r , ℚP.≤-<-trans (ℚP.≮⇒≥ p≮0) p<r , mr)

-- ∞ times a positive value is above every value
below-infinity : ∀ (x y : Cut) → PosQ y → x ≤ (infC * y)
below-infinity x y positive = mk⊑ above
  where
  above : ∀ p → mem x p → mem (infC * y) p
  above p mp = decide (open′ x mp) (lemOf lem₁ (p < 0ℚᵘ))
    where
    decide : Σ[ r ∈ ℚᵘ ] (p < r × mem x r) → _ → mem (infC * y) p
    decide _ (inj₁ p<0) = inj₁ p<0
    decide (r , p<r , mr) (inj₂ p≮0) = product positive
      where
      0<r = ℚP.≤-<-trans (ℚP.≮⇒≥ p≮0) p<r

      product : PosQ y → mem (infC * y) p
      product (s , 0<s , ms) = inj₂ (r Data.Rational.Unnormalised.Base.* i , s , *-pos 0<r 0<i , 0<s , _ , ms ,
        <-≤ (ℚP.<-≤-trans p<r (ℚP.≤-reflexive (ℚP.≃-sym whole))))
        where
        i = proj₁ (inv 0<s)
        0<i = pos-of-inverse 0<s (proj₂ (inv 0<s))
        whole = ℚP.≃-trans (ℚP.*-assoc r i s)
          (ℚP.≃-trans (ℚP.*-cong (≃-refl {r}) (proj₂ (inv 0<s))) (ℚP.*-identityʳ r))

-- an unbounded value is above every value
unbounded : ∀ (x c : Cut) → (Bnd c → ⊥) → x ≤ c
unbounded x c not = mk⊑ above
  where
  above : ∀ p → mem x p → mem c p
  above p _ = ap (c-above (cut-total c (nat (suc k)))) p
      (ap (≤-reflexive (natE≈nat (suc k))) p (ap (proj₂ (natE≋ (lemOf lem₁) k)) p p<k))
    where
    k = proj₁ (nat-bound p)
    p<k : p < natℚ (suc k)
    p<k = ≤-<-trans (proj₂ (nat-bound p)) (≃-<ʳ (≃-sym (nat-suc k)) (lt-add 0<1))
    c-above : c ≤ nat (suc k) ⊎ nat (suc k) ≤ c → nat (suc k) ≤ c
    c-above (inj₁ le) = ⊥-elim (not (suc k , le))
    c-above (inj₂ ge) = ge

----------------------------------------------------------------------------
-- integrals

module _ {Ω : QBS S} (R : C.Pre (XW Ω)) where

  ∫const : Total {Ω} R → ∀ c → ∫ᴹ {Ω} R (constW {Ω} c) ≈ c
  ∫const total c = trans (∫ᴹ-cong {Ω} R {constW {Ω} c} {mulH {Ω} (constW {Ω} c) (constW {Ω} 1#)}
                            (λ _ → sym (*-identityʳ c)))
    (trans (cmul R c (constW {Ω} 1#)) (trans (*-cong refl total) (*-identityʳ c)))

  -- W₀ + c · f
  private
    plus : Weight {Ω} R → Cut → Weight {Ω} R → Weight {Ω} R
    plus W₀ c f = addX {Ω} W₀ (mulH {Ω} (constW {Ω} c) f)

    ∫plus : ∀ W₀ c f {a b} → ∫ᴹ {Ω} R W₀ ≤ a → ∫ᴹ {Ω} R f ≤ b → ∫ᴹ {Ω} R (plus W₀ c f) ≤ (a + (c * b))
    ∫plus W₀ c f p q = ≤-trans (≤-reflexive (trans (∫ᴹ-addX {Ω} R W₀ (mulH {Ω} (constW {Ω} c) f))
      (+-cong refl (cmul R c f)))) (+-mono p (*-mono c q))

    in-first : ∀ (a b : Cut) → 1# ≤ a → 1# ≤ (a + b)
    in-first a b h = ≤-trans h ≤-+ʳ

    in-second : ∀ (a b : Cut) → 1# ≤ b → 1# ≤ (a + b)
    in-second a b h = ≤-trans h (≤-trans ≤-+ʳ (≤-reflexive (+-comm b a)))

  threshold : ∀ {g} (Good : Pt Ω → Set g) → Threshold {Ω} R Good
  threshold Good pre κ r K 0≤κ 0≤r 0≤K one good rare =
    mulH {Ω} (constW {Ω} (nn r)) pre ,
    ≤-trans (≤-reflexive (cmul R (nn r) pre))
      (≤-trans (*-mono (nn r) rare) (≤-reflexive (sym (nn-* r K 0≤r 0≤K)))) ,
    λ ω → decide ω (cut-total 1# (nn r * (map pre ⟨$⟩ ω)))
    where
    decide : ∀ ω → _ ⊎ _ → Good ω ⊎ (1# ≤ (nn r * (map pre ⟨$⟩ ω)))
    decide ω (inj₁ big)   = inj₂ big
    decide ω (inj₂ small) = inj₁ (good ω (below {r = nn r} one small))

  module _ (loss excess : Weight {Ω} R) where

    -- a run-by-run bound at a finite value
    private
      run : ∀ {g β} {Good : Pt Ω → Set g} → RunBound {Ω} R loss excess β Good → ∀ ω → Good ω →
        ∀ x → 0S ≤F x → (map excess ⟨$⟩ ω) ≤ nn x → (map loss ⟨$⟩ ω) ≤ (nn β + nn x)
      run bound ω good x 0≤x le = bound ω good x 0≤x le

    module _ {g : Level} (Good : Pt Ω → Set g) where

      high-probability : HighProbability {Ω} R loss excess Good
      high-probability β v K r τ 0≤v 0≤K 0≤r 0≤τ one bound W₀ rare₀ off₀ rare =
        plus W₀ (nn r) excess ,
        ≤-trans (∫plus W₀ (nn r) excess rare₀ rare) (+-mono ≤-refl (≤-reflexive (sym (nn-* r K 0≤r 0≤K)))) ,
        λ ω → decide ω (off₀ ω)
        where
        e : Pt Ω → Cut
        e ω = map excess ⟨$⟩ ω
        w : Pt Ω → Cut
        w ω = map W₀ ⟨$⟩ ω
        decide : ∀ ω → Good ω ⊎ (1# ≤ w ω) → Within {Ω} R loss excess β τ ω ⊎ (1# ≤ (w ω + (nn r * e ω)))
        decide ω (inj₂ off) = inj₂ (in-first _ _ off)
        decide ω (inj₁ good) = small (cut-total 1# (nn r * e ω))
          where
          small : _ ⊎ _ → Within {Ω} R loss excess β τ ω ⊎ (1# ≤ (w ω + (nn r * e ω)))
          small (inj₁ big) = inj₂ (in-second _ _ big)
          small (inj₂ le)  = inj₁ (run bound ω good τ 0≤τ (below {r = nn r} one le))

      large-runs : LargeRuns {Ω} R loss excess Good
      large-runs β v K r τ 0≤v 0≤K 0≤r 0≤τ one bound W₀ rare₀ off₀ rare U (U≤1 , failing) =
        let W , ∫W , off = high-probability β v K r τ 0≤v 0≤K 0≤r 0≤τ one bound W₀ rare₀ off₀ rare
        in ≤-trans (∫ᴹ-monoX R {U} {W} (λ ω → under W ω (off ω) (lemOf lem₁ (PosQ (map U ⟨$⟩ ω))))) ∫W
        where
        under : ∀ (W : Weight {Ω} R) ω → Within {Ω} R loss excess β τ ω ⊎ (1# ≤ (map W ⟨$⟩ ω)) →
          PosQ (map U ⟨$⟩ ω) ⊎ (PosQ (map U ⟨$⟩ ω) → ⊥) → (map U ⟨$⟩ ω) ≤ (map W ⟨$⟩ ω)
        under W ω (inj₂ off) _ = ≤-trans (U≤1 ω) off
        under W ω (inj₁ within) (inj₁ positive) = ⊥-elim (failing ω positive within)
        under W ω (inj₁ within) (inj₂ none) = ≤-trans (zero-or-positive _ none) 0-least

      chebyshev : Chebyshev {Ω} R loss excess Good
      chebyshev β v m V r τ 0≤v 0≤m 0≤V 0≤r 0≤τ one bound W₀ rare₀ off₀ sq squares rare =
        plus W₀ (nn (r *S r)) sq ,
        ≤-trans (∫plus W₀ (nn (r *S r)) sq rare₀ rare)
          (+-mono ≤-refl (≤-reflexive (sym (nn-* (r *S r) V (square-nonneg r) 0≤V)))) ,
        λ ω → decide ω (off₀ ω)
        where
        s : Pt Ω → Cut
        s ω = map sq ⟨$⟩ ω
        w : Pt Ω → Cut
        w ω = map W₀ ⟨$⟩ ω

        Result : Pt Ω → Set₁
        Result ω = (map loss ⟨$⟩ ω) ≤ (nn β + (nn m + nn τ))

        0≤mτ : 0S ≤F (m +S τ)
        0≤mτ = 0≤+0≤ 0≤m 0≤τ

        add-back : ∀ x → (m +S (x - m)) ≃ x
        add-back x = solve 2 (λ x m → m :+ (x :+ (:- m)) := x) refl-S x m

        near : ∀ ω → (nn (r *S r) * s ω) ≤ 1# → ∀ x → Val x (map excess ⟨$⟩ ω) →
          Val ((x - m) *S (x - m)) (s ω) → 0S ≤S (x - m) ⊎ (x - m) ≤S 0S → x ≤S (m +S τ)
        near ω le x vx vs (inj₂ neg-side) = ≤S-trans (≃⇒≤S {x} {m +S (x - m)} (sym-S (add-back x)))
          (+S-mono (≤S-trans neg-side (≤S-stable 0≤τ)))
          where
          +S-mono : ∀ {a b} → a ≤S b → (m +S a) ≤S (m +S b)
          +S-mono = +S-mono-≤ (≤S-refl {m})
        near ω le x vx vs (inj₁ pos-side) = ≤S-trans (≃⇒≤S {x} {m +S (x - m)} (sym-S (add-back x)))
          (+S-mono-≤ (≤S-refl {m}) (val-back vd (nn-val τ (≤S-stable 0≤τ)) D≤τ))
          where
          D = nn (x - m)
          vd : Val (x - m) D
          vd = nn-val (x - m) pos-side
          s≈ : s ω ≈ (D * D)
          s≈ = val-eq {(x - m) *S (x - m)} {(x - m) *S (x - m)} vs (Val-* {x - m} {x - m} {D} {D} vd vd) refl-S
          rD² : ((nn r * D) * (nn r * D)) ≤ 1#
          rD² = ≤-trans (≤-reflexive (trans (interchange (nn r) D)
                  (sym (*-cong (nn-* r r 0≤r 0≤r) s≈)))) le
            where
            interchange : ∀ a b → ((a * b) * (a * b)) ≈ ((a * a) * (b * b))
            interchange a b = trans (*-assoc a b (a * b)) (trans (*-cong refl (trans (sym (*-assoc b a b))
              (trans (*-cong (*-comm b a) refl) (*-assoc a b b)))) (sym (*-assoc a a (b * b))))
          rD≤1 : (nn r * D) ≤ 1#
          rD≤1 = [ (λ big → ≤-trans (≤-trans (≤-reflexive (sym (*-identityʳ (nn r * D)))) (*-mono (nn r * D) big)) rD²)
                 , (λ small → small) ]′ (cut-total 1# (nn r * D))
          D≤τ : D ≤ nn τ
          D≤τ = below {r = nn r} one rD≤1

        decide : ∀ ω → Good ω ⊎ (1# ≤ w ω) → Result ω ⊎ (1# ≤ (w ω + (nn (r *S r) * s ω)))
        decide ω (inj₂ off) = inj₂ (in-first _ _ off)
        decide ω (inj₁ good) = small (cut-total 1# (nn (r *S r) * s ω))
          where
          small : _ ⊎ _ → Result ω ⊎ (1# ≤ (w ω + (nn (r *S r) * s ω)))
          small (inj₁ big) = inj₂ (in-second _ _ big)
          small (inj₂ le) =
            let x , vx , vs = squares ω
                x≤ = near ω le x vx vs (≤S-total 0S (x - m))
                e≤ = val-le vx (nn-val (m +S τ) (≤S-stable 0≤mτ)) x≤
            in inj₁ (≤-trans (run bound ω good (m +S τ) 0≤mτ e≤)
                 (+-mono ≤-refl (≤-reflexive (nn-+ m τ 0≤m 0≤τ))))

      mean-bound : MeanBound {Ω} R loss excess Good
      mean-bound β K 0≤β 0≤K total bound (B , null , good) rare =
        ≤-trans (∫ᴹ-monoX R {loss} {plus (addX {Ω} (constW {Ω} (nn β)) excess) infC B}
                  (λ ω → point ω (lemOf lem₁ (PosQ (map B ⟨$⟩ ω)))))
          (≤-trans (∫plus (addX {Ω} (constW {Ω} (nn β)) excess) infC B first (≤-reflexive null))
            (≤-reflexive (trans (+-cong refl (zeroʳ infC)) (+-identityʳ (nn β + nn K)))))
        where
        open OmegaSemiring A using (+-identityʳ)
        first : ∫ᴹ {Ω} R (addX {Ω} (constW {Ω} (nn β)) excess) ≤ (nn β + nn K)
        first = ≤-trans (≤-reflexive (trans (∫ᴹ-addX {Ω} R (constW {Ω} (nn β)) excess)
          (+-cong (∫const total (nn β)) refl))) (+-mono ≤-refl rare)

        finite-case : ∀ ω → Good ω → Bnd (map excess ⟨$⟩ ω) ⊎ (Bnd (map excess ⟨$⟩ ω) → ⊥) →
          (map loss ⟨$⟩ ω) ≤ (nn β + (map excess ⟨$⟩ ω))
        finite-case ω g (inj₂ not) = ≤-trans (unbounded _ _ not) (≤-trans ≤-+ʳ (≤-reflexive (+-comm _ (nn β))))
        finite-case ω g (inj₁ b) =
          let e = map excess ⟨$⟩ ω
              x = ι e b
              0≤x = val-nonneg {x} {e} (val-ι e b)
              nx = nn-val x 0≤x
              same = val-eq {x} {x} nx (val-ι e b) refl-S
          in ≤-trans (run bound ω g x (val-stable 0≤x) (≤-reflexive (sym same)))
               (+-mono ≤-refl (≤-reflexive same))
          where
          val-stable : ∀ {a b} → a ≤S b → a ≤F b
          val-stable h = λ k → k h

        point : ∀ ω → PosQ (map B ⟨$⟩ ω) ⊎ (PosQ (map B ⟨$⟩ ω) → ⊥) →
          (map loss ⟨$⟩ ω) ≤ ((nn β + (map excess ⟨$⟩ ω)) + (infC * (map B ⟨$⟩ ω)))
        point ω (inj₁ positive) = ≤-trans (below-infinity _ _ positive)
          (≤-trans ≤-+ʳ (≤-reflexive (+-comm _ _)))
        point ω (inj₂ none) = ≤-trans
          (finite-case ω (good ω (≤-antisym (zero-or-positive _ none) 0-least))
            (lem₁ (Bnd (map excess ⟨$⟩ ω))))
          ≤-+ʳ

    mean-cap : MeanCap {Ω} R loss excess
    mean-cap β K v cap 0≤β 0≤K 0≤v 0≤cap total W₀ rare₀ rare point =
      ≤-trans (∫ᴹ-monoX R {loss} {addX {Ω} (constW {Ω} (nn β)) (plus excess (nn cap) W₀)} point)
        (≤-trans (≤-reflexive (trans (∫ᴹ-addX {Ω} R (constW {Ω} (nn β)) (plus excess (nn cap) W₀))
            (+-cong (∫const total (nn β)) refl)))
          (+-mono ≤-refl (≤-trans (∫plus excess (nn cap) W₀ rare rare₀)
            (+-mono ≤-refl (≤-reflexive (sym (nn-* cap v 0≤cap 0≤v)))))))
