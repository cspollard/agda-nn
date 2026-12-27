{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Equality in Gibbs' inequality.  Q is a measure of mass 1 on X and ρ
-- a density with ∫ ρ dQ = 1.  qbs has KL (ρ·Q ‖ Q) ≥ 0 (KL-nonneg).
--
--   KLZeroEqual   if KL (ρ·Q ‖ Q) = 0 then ρ·Q = Q
--
-- Route.  Put c = (x + 1)/2 and u = x/c, so that u c = x and c is the
-- mean of x and 1.  Gibbs' pointwise inequality at u and at c gives
--
--   sharp    2x + x log⁻ x ≤ x log⁺ x + c + u
--
-- which, integrated at x = ρ with ∫ ρ log ρ dQ = 0, gives 1 ≤ ∫ u dQ.
-- Since u ≤ c (that is, x ≤ c²) and ∫ c dQ = 1, the deviation c − u has
-- integral 0.  It vanishes only at x = 1 (c² = x + ((c − 1))², so
-- c ≤ u forces c = 1), and hence ρ h ≤ h + ∞ · (c − u) for every h.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.PerfectGibbs (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; _<_) renaming (_*_ to _*ℚ_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; infC; mk⊑; module _⊑_)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.LowerRealsNear using (BndQ; module Near)
open import QBS.Analysis.BoundedCancel using (module BoundedCancel)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerInverse using (pos-of-inverse)
open import QBS.Analysis.RationalLemmas using (<-irrefl; <-trans; <-≤; ≃-refl; *-pos; inv)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.InfAlg using (module InfAlg)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.LogRecip using (module LogRecip; recC; recC-cong)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.XLog using (module XLog)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm; *-assoc; *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; zeroʳ; distribˡ; distribʳ; +-mono; *-mono; ≤-trans; ≤-reflexive; ≤-antisym; ≤-+ʳ; 0-least; commutativeSemiring)
open Bounded A using (Bnd; finite; mk≃)
open SubSemiring finite using (Is-1; Is-+)
open Arch (lowerRealsArch (lemOf lem₁)) using (half) renaming (half+half to hh)
open BoundedCancel A half hh using (cancel-bnd)
open Near (lemOf lem₁) using (cancel-bnd-⊑)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open LogRecip (lemOf lem₁) using (Meas-recC; recC-mul≤1; recC-mul)
open Monus lem₁ using (monus; monus-add)
open MonusAlg lem₁ using (cut-total; BndQ-≤; BndQ-add)
open Product (lemOf lem₁) using (cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX; monusH)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open InfAlg lem₁ using (not-bnd-top)
open SignedLog lem₁ using (logP; logN; PosQ; logS; PosQ-one; BndQ-one; PosQ-mul; BndQ-mul; log-mul; logP-fin;
  logP-cong; logN-cong)
open XLog lem₁ using (nonpos)
open KLDiv lem₁ using (KLInt; KL; gibbs-pt)
open SignedInf lem₁ using (mk≃∞; _≃∞_; fromPos)
open Entropy lem₁ using (densPre; logPH; logNH; ∫-dens)
open Cut using (mem; open′)
open _⊑_ using (ap)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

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
      product (s , 0<s , ms) = inj₂ (r *ℚ i , s , *-pos 0<r 0<i , 0<s , _ , ms , <-≤ (ℚP.<-≤-trans p<r
        (ℚP.≤-reflexive (ℚP.≃-sym whole))))
        where
        i = proj₁ (inv 0<s)
        0<i = pos-of-inverse 0<s (proj₂ (inv 0<s))
        whole = ℚP.≃-trans (ℚP.*-assoc r i s)
          (ℚP.≃-trans (ℚP.*-cong (≃-refl {r}) (proj₂ (inv 0<s))) (ℚP.*-identityʳ r))

-- the same, if x is positive only where y is
below-infinity-if : ∀ (x y : Cut) → (PosQ x → PosQ y) → x ≤ (infC * y)
below-infinity-if x y positive = mk⊑ above
  where
  above : ∀ p → mem x p → mem (infC * y) p
  above p mp = decide (lemOf lem₁ (PosQ x))
    where
    decide : PosQ x ⊎ (PosQ x → ⊥) → mem (infC * y) p
    decide (inj₁ px) = _⊑_.ap (below-infinity x y (positive px)) p mp
    decide (inj₂ np) = inj₁ (_⊑_.ap (nonpos x np) p mp)

private
  two : Cut
  two = 1# + 1#

  two-bnd : Bnd two
  two-bnd = Is-+ Is-1 Is-1

  -- every value is below ∞
  below-∞ : ∀ (x : Cut) → x ≤ infC
  below-∞ x = mk⊑ (λ _ _ → tt)

  pos-⊑ : ∀ {a b : Cut} → PosQ a → a ≤ b → PosQ b
  pos-⊑ (q , 0<q , m) le = q , 0<q , ap le q m

  ¬pos-0 : PosQ 0# → ⊥
  ¬pos-0 (q , 0<q , q<0) = <-irrefl ≃-refl (<-trans 0<q q<0)

  one-pos : ∀ {a : Cut} → 1# ≤ a → PosQ a
  one-pos = pos-⊑ PosQ-one

  -- qbs's bounds with the cuts written out, which Agda cannot infer
  bnd+ : ∀ (a b : Cut) → BndQ a → BndQ b → BndQ (a + b)
  bnd+ a b = BndQ-add {a} {b}

  bnd* : ∀ (a b : Cut) → BndQ a → BndQ b → BndQ (a * b)
  bnd* a b = BndQ-mul {a} {b}

  pos* : ∀ (a b : Cut) → PosQ a → PosQ b → PosQ (a * b)
  pos* a b = PosQ-mul {a} {b}

  halves : ∀ y → half * y + half * y ≈ y
  halves y = trans (sym (distribʳ y half half)) (trans (*-cong hh refl) (*-identityˡ y))

------------------------------------------------------------------------
-- The pointwise inequality

-- the mean of x and 1, and x divided by it
mid har : Cut → Cut
mid x = half * (x + 1#)
har x = x * recC (mid x)

mid+mid : ∀ x → mid x + mid x ≈ x + 1#
mid+mid x = halves (x + 1#)

private
  rec≤1 : ∀ x → recC (mid x) * mid x ≤ 1#
  rec≤1 x = recC-mul≤1 (mid x)

  x≤mid+mid : ∀ x → x ≤ mid x + mid x
  x≤mid+mid x = ≤-trans ≤-+ʳ (≤-reflexive (sym (mid+mid x)))

  -- c² = x + f², where f is |c − 1|
  square : ∀ x → Σ[ f ∈ Cut ] ((mid x * mid x ≈ x + f * f) × ((mid x + f ≈ 1#) ⊎ (mid x ≈ 1# + f)))
  square x = split (cut-total x 1#)
    where
    c = mid x

    split : (x ≤ 1#) ⊎ (1# ≤ x) → Σ[ f ∈ Cut ] ((c * c ≈ x + f * f) × ((c + f ≈ 1#) ⊎ (c ≈ 1# + f)))
    split (inj₁ x≤1) = f , sq , inj₁ c+f
      where
      e = monus 1# x
      f = half * e
      bx : Bnd x
      bx = proj₁ Is-1 , ≤-trans x≤1 (proj₂ Is-1)
      x+e : x + e ≈ 1#
      x+e = monus-add 1# x bx x≤1
      x+f+f : x + (f + f) ≈ 1#
      x+f+f = trans (+-cong refl (halves e)) x+e
      c+f : c + f ≈ 1#
      c+f = trans (sym (distribˡ half (x + 1#) e))
        (trans (*-cong refl (trans (solve 3 (λ x o e → (x :+ o) :+ e := (x :+ e) :+ o) refl x 1# e)
                              (+-cong x+e refl)))
          (trans (distribˡ half 1# 1#) (trans (+-cong (*-identityʳ half) (*-identityʳ half)) hh)))
      bf : Bnd f
      bf = proj₁ Is-1 , ≤-trans (≤-+ʳ {f} {c}) (≤-trans (≤-reflexive (trans (+-comm f c) c+f)) (proj₂ Is-1))
      c≈ : c ≈ x + f
      c≈ = cancel-bnd bf (trans (+-comm f c) (trans c+f (trans (sym x+f+f)
             (solve 2 (λ x f → x :+ (f :+ f) := f :+ (x :+ f)) refl x f))))
      sq : c * c ≈ x + f * f
      sq = trans (*-cong refl c≈) (trans (distribˡ c x f) (trans (+-cong refl (*-cong c≈ refl))
             (trans (solve 3 (λ c x f → c :* x :+ (x :+ f) :* f := x :* (c :+ f) :+ f :* f) refl c x f)
               (+-cong (trans (*-cong refl c+f) (*-identityʳ x)) refl))))
    split (inj₂ 1≤x) = f , sq , inj₂ c≈
      where
      e = monus x 1#
      f = half * e
      1+e : 1# + e ≈ x
      1+e = monus-add x 1# Is-1 1≤x
      x≈ : x ≈ 1# + (f + f)
      x≈ = trans (sym 1+e) (+-cong refl (sym (halves e)))
      c≈ : c ≈ 1# + f
      c≈ = trans (*-cong refl (trans (+-cong (sym 1+e) refl)
             (solve 2 (λ o e → (o :+ e) :+ o := (o :+ o) :+ e) refl 1# e)))
        (trans (distribˡ half (1# + 1#) e) (+-cong (trans (distribˡ half 1# 1#)
          (trans (+-cong (*-identityʳ half) (*-identityʳ half)) hh)) refl))
      sq : c * c ≈ x + f * f
      sq = trans (*-cong c≈ c≈) (trans (distribʳ (1# + f) 1# f)
             (trans (+-cong (*-identityˡ (1# + f)) (trans (distribˡ f 1# f) (+-cong (*-identityʳ f) refl)))
               (trans (solve 3 (λ o f g → (o :+ f) :+ (f :+ g) := (o :+ (f :+ f)) :+ g) refl 1# f (f * f))
                 (+-cong (sym x≈) refl))))

  x≤mid² : ∀ x → x ≤ mid x * mid x
  x≤mid² x = let f , sq , _ = square x in ≤-trans ≤-+ʳ (≤-reflexive (sym sq))

har≤mid : ∀ x → har x ≤ mid x
har≤mid x = ≤-trans (≤-reflexive (*-comm x r)) (≤-trans (*-mono r (x≤mid² x))
  (≤-trans (≤-reflexive (solve 2 (λ c r → r :* (c :* c) := c :* (r :* c)) refl c r))
    (≤-trans (*-mono c (rec≤1 x)) (≤-reflexive (*-identityʳ c)))))
  where
  c = mid x
  r = recC c

har≤two : ∀ x → har x ≤ two
har≤two x = ≤-trans (≤-reflexive (*-comm x (recC (mid x)))) (≤-trans (*-mono (recC (mid x)) (x≤mid+mid x))
  (≤-trans (≤-reflexive (solve 2 (λ c r → r :* (c :+ c) := r :* c :+ r :* c) refl (mid x) (recC (mid x))))
    (+-mono (rec≤1 x) (rec≤1 x))))

private
  -- for 0 < x < ∞, from Gibbs' inequality at u = x / c and at c
  sharp-finite : ∀ x → PosQ x → BndQ x → (x + x) + x * logN x ≤ x * logP x + (mid x + har x)
  sharp-finite x px bx = cancel-bnd-⊑ {m} bm
    (≤-trans (≤-reflexive left) (≤-trans (+-mono combined ≤-refl′) (≤-reflexive right)))
    where
    c = mid x
    u = har x
    r = recC c

    ≤-refl′ : ∀ {a : Cut} → a ≤ a
    ≤-refl′ = ≤-reflexive refl

    bx+1 : BndQ (x + 1#)
    bx+1 = bnd+ x 1# bx BndQ-one

    bc : BndQ c
    bc = BndQ-≤ (≤-trans ≤-+ʳ (≤-reflexive (mid+mid x))) bx+1

    pc : PosQ c
    pc = decide (lemOf lem₁ (PosQ c))
      where
      decide : PosQ c ⊎ (PosQ c → ⊥) → PosQ c
      decide (inj₁ p) = p
      decide (inj₂ np) = ⊥-elim (¬pos-0 (pos-⊑ (one-pos {x + 1#} (≤-trans ≤-+ʳ (≤-reflexive (+-comm 1# x))))
        (≤-trans (≤-reflexive (sym (mid+mid x))) (≤-trans (+-mono (nonpos c np) (nonpos c np))
          (≤-reflexive (+-identityˡ 0#))))))

    rc : r * c ≈ 1#
    rc = recC-mul c (proj₁ bc) (proj₂ bc) (proj₁ (proj₂ pc)) (proj₂ (proj₂ pc))

    uc : u * c ≈ x
    uc = trans (*-assoc x r c) (trans (*-cong refl rc) (*-identityʳ x))

    pr : PosQ r
    pr = decide (lemOf lem₁ (PosQ r))
      where
      decide : PosQ r ⊎ (PosQ r → ⊥) → PosQ r
      decide (inj₁ p) = p
      decide (inj₂ np) = ⊥-elim (¬pos-0 (pos-⊑ PosQ-one (≤-trans (≤-reflexive (sym (trans (*-comm c r) rc)))
        (≤-trans (*-mono c (nonpos r np)) (≤-reflexive (zeroʳ c))))))

    pu : PosQ u
    pu = pos* x r px pr

    bu : BndQ u
    bu = BndQ-≤ {u} {two} (har≤two x) (bnd+ 1# 1# BndQ-one BndQ-one)

    lPu = logP u
    lNu = logN u
    lPc = logP c
    lNc = logN c

    -- log u + log c = log x
    logs : lPc + lPu + logN x ≈ logP x + (lNu + lNc)
    logs = go (log-mul u c pu pc bu bc)
      where
      go : Bounded._≃_ A (logS (u * c) (PosQ-mul {u} {c} pu pc) (BndQ-mul {u} {c} bu bc)) (Bounded._+S_ A (logS u pu bu) (logS c pc bc)) →
           lPc + lPu + logN x ≈ logP x + (lNu + lNc)
      go (mk≃ k kf e) = trans (solve 3 (λ a b n → b :+ a :+ n := (a :+ b) :+ n) refl lPu lPc (logN x))
        (sym (cancel-bnd kf (trans (+-comm k _) (trans (trans (+-cong (+-cong (sym (logP-cong uc)) refl) refl)
          (trans e (+-cong (+-cong refl (logN-cong uc)) refl))) (+-comm _ k)))))

    m = x * (lPu + lPc)

    bm : BndQ m
    bm = bnd* x (lPu + lPc) bx (bnd+ lPu lPc (bnd-rat lPu (logP-fin u bu)) (bnd-rat lPc (logP-fin c bc)))

    combined : (x + x) + x * (lNu + lNc) ≤ x * (lPu + lPc) + (c + u)
    combined = ≤-trans (≤-reflexive split-left) (≤-trans (+-mono at-u at-c) (≤-reflexive split-right))
      where
      at-u : x + x * lNu ≤ x * lPu + c
      at-u = ≤-trans (≤-reflexive (trans (+-cong (sym uc) (*-cong (sym uc) refl))
          (solve 3 (λ u c n → u :* c :+ (u :* c) :* n := c :* (u :+ u :* n)) refl u c lNu)))
        (≤-trans (*-mono c (gibbs-pt u))
          (≤-reflexive (trans (solve 4 (λ u c p o → c :* (u :* p :+ o) := (u :* c) :* p :+ o :* c) refl u c lPu 1#)
            (+-cong (*-cong uc refl) (*-identityˡ c)))))
      at-c : x + x * lNc ≤ x * lPc + u
      at-c = ≤-trans (≤-reflexive (trans (+-cong (sym uc) (*-cong (sym uc) refl))
          (solve 3 (λ u c n → u :* c :+ (u :* c) :* n := u :* (c :+ c :* n)) refl u c lNc)))
        (≤-trans (*-mono u (gibbs-pt c))
          (≤-reflexive (trans (solve 4 (λ u c p o → u :* (c :* p :+ o) := (u :* c) :* p :+ o :* u) refl u c lPc 1#)
            (+-cong (*-cong uc refl) (*-identityˡ u)))))
      split-left : (x + x) + x * (lNu + lNc) ≈ (x + x * lNu) + (x + x * lNc)
      split-left = solve 3 (λ x a b → (x :+ x) :+ x :* (a :+ b) := (x :+ x :* a) :+ (x :+ x :* b)) refl x lNu lNc
      split-right : (x * lPu + c) + (x * lPc + u) ≈ x * (lPu + lPc) + (c + u)
      split-right = solve 5 (λ x a b c u → (x :* a :+ c) :+ (x :* b :+ u) := x :* (a :+ b) :+ (c :+ u))
                      refl x lPu lPc c u

    left : m + ((x + x) + x * logN x) ≈ ((x + x) + x * (lNu + lNc)) + x * logP x
    left = trans (solve 4 (λ x a b n → x :* (a :+ b) :+ ((x :+ x) :+ x :* n) := (x :+ x) :+ x :* (b :+ a :+ n))
                    refl x lPu lPc (logN x))
      (trans (+-cong refl (*-cong refl logs))
        (solve 3 (λ x p s → (x :+ x) :+ x :* (p :+ s) := ((x :+ x) :+ x :* s) :+ x :* p) refl x (logP x) (lNu + lNc)))

    right : (x * (lPu + lPc) + (c + u)) + x * logP x ≈ m + (x * logP x + (c + u))
    right = solve 3 (λ m s p → (m :+ s) :+ p := m :+ (p :+ s)) refl m (c + u) (x * logP x)

sharp : ∀ x → (x + x) + x * logN x ≤ x * logP x + (mid x + har x)
sharp x = split (lemOf lem₁ (PosQ x)) (lemOf lem₁ (BndQ x))
  where
  split : PosQ x ⊎ (PosQ x → ⊥) → BndQ x ⊎ (BndQ x → ⊥) → (x + x) + x * logN x ≤ x * logP x + (mid x + har x)
  split (inj₂ np) _ = ≤-trans (+-mono (+-mono (nonpos x np) (nonpos x np)) (≤-trans (≤-reflexive (*-comm x (logN x))) (*-mono (logN x) (nonpos x np))))
    (≤-trans (≤-reflexive (trans (+-cong (+-identityˡ 0#) (zeroʳ (logN x))) (+-identityˡ 0#))) 0-least)
  split (inj₁ px) (inj₁ bx) = sharp-finite x px bx
  split (inj₁ px) (inj₂ nb) = ≤-trans (below-∞ _) (≤-trans (≤-reflexive (sym c∞))
      (≤-trans ≤-+ʳ (≤-trans (≤-reflexive (+-comm (mid x) (har x)))
        (≤-trans (≤-reflexive (+-comm (har x) (mid x))) (≤-trans ≤-+ʳ (≤-reflexive (+-comm _ _)))))))
    where
    c∞ : mid x ≈ infC
    c∞ = not-bnd-top (mid x) (λ h → nb (BndQ-≤ (x≤mid+mid x)
      (bnd+ (mid x) (mid x) (bnd-rat (mid x) h) (bnd-rat (mid x) h))))

------------------------------------------------------------------------
-- The deviation c − u, and where it vanishes

dev : Cut → Cut
dev x = monus (mid x) (har x)

private
  bnd-har : ∀ x → Bnd (har x)
  bnd-har x = proj₁ two-bnd , ≤-trans (har≤two x) (proj₂ two-bnd)

dev+har : ∀ x → dev x + har x ≈ mid x
dev+har x = trans (+-comm (dev x) (har x)) (monus-add (mid x) (har x) (bnd-har x) (har≤mid x))

dev-zero : ∀ x → dev x ≤ 0# → x ≈ 1#
dev-zero x d0 = at-one (proj₂ (proj₂ sq))
  where
  c = mid x
  sq = square x
  f = proj₁ sq

  c≤har : c ≤ har x
  c≤har = ≤-trans (≤-reflexive (sym (dev+har x)))
    (≤-trans (+-mono d0 (≤-reflexive refl)) (≤-reflexive (+-identityˡ (har x))))

  c≤two : c ≤ two
  c≤two = ≤-trans c≤har (har≤two x)

  bx : BndQ x
  bx = BndQ-≤ (≤-trans (x≤mid+mid x) (+-mono c≤two c≤two))
    (bnd+ two two (bnd+ 1# 1# BndQ-one BndQ-one) (bnd+ 1# 1# BndQ-one BndQ-one))

  c²≤x : c * c ≤ x
  c²≤x = ≤-trans (*-mono c c≤har)
    (≤-trans (≤-reflexive (solve 3 (λ x r c → c :* (x :* r) := x :* (r :* c)) refl x (recC c) c))
      (≤-trans (*-mono x (recC-mul≤1 c)) (≤-reflexive (*-identityʳ x))))

  ff≤0 : f * f ≤ 0#
  ff≤0 = cancel-bnd-⊑ {x} bx (≤-trans (≤-reflexive (sym (proj₁ (proj₂ sq))))
    (≤-trans c²≤x (≤-reflexive (sym (+-identityʳ x)))))

  f≤0 : f ≤ 0#
  f≤0 = nonpos f (λ pf → ¬pos-0 (pos-⊑ (pos* f f pf pf) ff≤0))

  f≈0 : ∀ y → y + f ≈ y
  f≈0 y = trans (+-cong refl (≤-antisym f≤0 0-least)) (+-identityʳ y)

  at-one : (c + f ≈ 1#) ⊎ (c ≈ 1# + f) → x ≈ 1#
  at-one h = cancel-bnd Is-1 (trans (+-comm 1# x) (trans (sym (mid+mid x)) (+-cong c≈1 c≈1)))
    where
    c≈1 : c ≈ 1#
    c≈1 = decide h
      where
      decide : (c + f ≈ 1#) ⊎ (c ≈ 1# + f) → c ≈ 1#
      decide (inj₁ e) = trans (sym (f≈0 c)) e
      decide (inj₂ e) = trans e (f≈0 1#)

------------------------------------------------------------------------
-- The measures

private
  recH : Hom S WQ WQ
  recH = record { map = record { to = recC ; cong = recC-cong } ; map-random = λ mα → Meas-recC mα }

module _ {X : QBS S} (Q : C.Pre (XW X)) (ρ : Hom S X WQ) where

  -- KL (ρ·Q ‖ Q) = 0 gives ρ·Q = Q
  KLZeroEqual : Set₁
  KLZeroEqual = ∫ᴹ {X} Q (constW {X} 1#) ≈ 1# → ∫ᴹ {X} Q ρ ≈ 1# →
    (i : KLInt {X} Q ρ) → KL {X} Q ρ i ≃∞ fromPos 0# → _≈ᴹ_ {X} (densPre Q ρ) Q

  kl-zero : KLZeroEqual
  kl-zero Q1 ρ1 i zero-kl = λ h → trans (∫-dens Q ρ h) (≤-antisym (upper h) (lower h))
    where
    one midH harH devH ρlP ρlN : Hom S X WQ
    one = constW {X} 1#
    midH = mulH {X} (constW {X} half) (addX ρ one)
    harH = mulH {X} ρ (_∘H_ S recH midH)
    devH = monusH midH harH (λ x → bnd-rat _ (bnd-har (map ρ ⟨$⟩ x)))
    ρlP = mulH {X} ρ (_∘H_ S logPH ρ)
    ρlN = mulH {X} ρ (_∘H_ S logNH ρ)

    L = ∫ᴹ {X} Q ρlN

    bL : Bnd L
    bL = proj₁ i , ≤-trans (≤-reflexive (sym (∫-dens Q ρ (_∘H_ S logNH ρ)))) (proj₂ i)

    -- the two parts of ∫ ρ log ρ dQ agree
    parts : ∫ᴹ {X} Q ρlP ≈ L
    parts = go zero-kl
      where
      go : KL {X} Q ρ i ≃∞ fromPos 0# → ∫ᴹ {X} Q ρlP ≈ L
      go (mk≃∞ k kf e) = trans (sym (∫-dens Q ρ (_∘H_ S logPH ρ))) (cancel-bnd kf (trans (+-comm k _)
        (trans (trans (+-cong (sym (+-identityʳ _)) refl) (trans e (+-cong (+-identityˡ _) refl)))
          (trans (+-comm _ k) (+-cong refl (∫-dens Q ρ (_∘H_ S logNH ρ)))))))

    mid1 : ∫ᴹ {X} Q midH ≈ 1#
    mid1 = trans (cmul Q half (addX ρ one)) (trans (*-cong refl (trans (∫ᴹ-addX {X} Q ρ one) (+-cong ρ1 Q1)))
      (trans (distribˡ half 1# 1#) (trans (+-cong (*-identityʳ half) (*-identityʳ half)) hh)))

    H = ∫ᴹ {X} Q harH
    E = ∫ᴹ {X} Q devH

    -- the integrated inequality
    two≤ : two + L ≤ L + (1# + H)
    two≤ = ≤-trans (≤-reflexive (sym left)) (≤-trans
      (∫ᴹ-monoX Q {addX (addX ρ ρ) ρlN} {addX ρlP (addX midH harH)} pt) (≤-reflexive right))
      where
      left : ∫ᴹ {X} Q (addX (addX ρ ρ) ρlN) ≈ two + L
      left = trans (∫ᴹ-addX {X} Q (addX ρ ρ) ρlN) (+-cong (trans (∫ᴹ-addX {X} Q ρ ρ) (+-cong ρ1 ρ1)) refl)
      right : ∫ᴹ {X} Q (addX ρlP (addX midH harH)) ≈ L + (1# + H)
      right = trans (∫ᴹ-addX {X} Q ρlP (addX midH harH))
        (+-cong parts (trans (∫ᴹ-addX {X} Q midH harH) (+-cong mid1 refl)))
      pt : ∀ x → map (addX (addX ρ ρ) ρlN) ⟨$⟩ x ≤ map (addX ρlP (addX midH harH)) ⟨$⟩ x
      pt x = sharp (map ρ ⟨$⟩ x)

    one≤H : 1# ≤ H
    one≤H = cancel-bnd-⊑ {1#} BndQ-one (cancel-bnd-⊑ {L} (bnd-rat L bL)
      (≤-trans (≤-reflexive (+-comm L two)) two≤))

    E+H : E + H ≈ 1#
    E+H = trans (sym (∫ᴹ-addX {X} Q devH harH))
      (trans (∫ᴹ-cong {X} Q {addX devH harH} {midH} (λ x → dev+har (map ρ ⟨$⟩ x))) mid1)

    E0 : E ≤ 0#
    E0 = cancel-bnd-⊑ {H} (BndQ-≤ (≤-trans ≤-+ʳ (≤-reflexive (trans (+-comm H E) E+H))) BndQ-one)
      (≤-trans (≤-reflexive (trans (+-comm H E) E+H)) (≤-trans one≤H (≤-reflexive (sym (+-identityʳ H)))))

    -- ∞ · dev, whose integral is 0
    ∞dev : Hom S X WQ
    ∞dev = mulH {X} (constW {X} infC) devH

    ∫∞dev : ∫ᴹ {X} Q ∞dev ≈ 0#
    ∫∞dev = trans (cmul Q infC devH) (trans (*-cong (refl {infC}) (≤-antisym E0 0-least)) (zeroʳ infC))

    -- away from where dev is positive, ρ = 1
    off : ∀ x (a b : Cut) → (map ρ ⟨$⟩ x ≈ 1# → a ≤ b) → a ≤ b + infC * dev (map ρ ⟨$⟩ x)
    off x a b at1 = split (lemOf lem₁ (PosQ (dev (map ρ ⟨$⟩ x))))
      where
      d = dev (map ρ ⟨$⟩ x)
      split : PosQ d ⊎ (PosQ d → ⊥) → a ≤ b + infC * d
      split (inj₁ pd) = ≤-trans (below-infinity a d pd) (≤-trans ≤-+ʳ (≤-reflexive (+-comm (infC * d) b)))
      split (inj₂ np) = ≤-trans (at1 (dev-zero _ (nonpos d np))) ≤-+ʳ

    bound : ∀ (f g : Hom S X WQ) → (∀ x → map f ⟨$⟩ x ≤ (map g ⟨$⟩ x) + (map ∞dev ⟨$⟩ x)) → ∫ᴹ {X} Q f ≤ ∫ᴹ {X} Q g
    bound f g le = ≤-trans (∫ᴹ-monoX Q {f} {addX g ∞dev} le)
      (≤-reflexive (trans (∫ᴹ-addX {X} Q g ∞dev) (trans (+-cong refl ∫∞dev) (+-identityʳ _))))

    upper : ∀ h → ∫ᴹ {X} Q (mulH {X} ρ h) ≤ ∫ᴹ {X} Q h
    upper h = bound (mulH {X} ρ h) h (λ x → off x _ _
      (λ e → ≤-reflexive (trans (*-cong e refl) (*-identityˡ _))))

    lower : ∀ h → ∫ᴹ {X} Q h ≤ ∫ᴹ {X} Q (mulH {X} ρ h)
    lower h = bound h (mulH {X} ρ h) (λ x → off x _ _
      (λ e → ≤-reflexive (sym (trans (*-cong e refl) (*-identityˡ _)))))
