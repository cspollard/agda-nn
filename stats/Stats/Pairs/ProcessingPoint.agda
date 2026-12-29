{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The pointwise inequality behind Processing
-- (Stats.Pairs.NearLinearHiddenStatements): for all x, u in [0, ∞],
--
--   x + x log⁺ u + x log⁻ x  ≤  x log⁺ x + x log⁻ u + u
--
-- that is, x log x + u ≥ x + x log u.  No case is excluded.
--
-- Idea.  x = 0: the left side is 0.  u = ∞: the right side is ∞.  u = 0 and
-- x > 0: x log⁻ 0 = ∞.  x = ∞: x log⁺ x = ∞.  Otherwise it is Gibbs'
-- inequality s log s ≥ s − 1 (KLDiv.gibbs-pt) at s = x / u, times u.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.ProcessingPoint (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
import Data.Rational.Unnormalised.Base as ℚ
import Data.Rational.Unnormalised.Properties as ℚP

open import QBS.Analysis.ExpLower using (expC)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module Cut; _⊑_; module _⊑_; mk⊑; infC; zeroC; oneC)
open import QBS.Analysis.LowerRealsMin using (_⊓_)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (0ℚᵘ; 1ℚᵘ; 0<1; ≤-refl; <-trans; pos-or-nonpos; ≤-<-trans;
  ≃-<ˡ; ≃-<ʳ; ≃-sym; lt-add; nat-suc; nat-bound)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.InfAlg using (module InfAlg; module TopMulPos)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.LogRecip using (module LogRecip; recC; recC-anti)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.XLog using (module XLog)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  *-assoc; *-identityʳ; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ; ≤-trans; ≤-reflexive; ≤-antisym; ≤-+ʳ;
  +-mono; *-mono; 0-least; distribˡ; commutativeSemiring)
open Bounded A using (Bnd; _≃_; _+S_; mk≃; finite)
open SubSemiring finite using (Is-+; Is-*)
open MonusAlg lem₁ using (cut-total)
open InfAlg lem₁ using (nat-mem; top-sum; top-ge; not-bnd-top; cancel-bnd)
open KLDiv lem₁ using (gibbs-pt)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open LogRecip (lemOf lem₁) using (recC-mul)
open SFiniteNorm (lemOf lem₁) using (inv-pos; inv-fin)
open SignedLog lem₁ using (logP; logN; PosQ; logS; log-mul; log-exp; logP-mono; logP-cong; logN-cong; logN-fin;
  PosQ-mul; BndQ-mul)
open XLog lem₁ using (unb)
open Cut using (mem; down)
open _⊑_ using (ap)

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

private
  ≤top : ∀ a {t} → t ≈ infC → a ≤ t
  ≤top a e = top-ge e a

  -- log⁺ ∞ = ∞
  logP-top : infC ≤ logP infC
  logP-top = mk⊑ λ q _ → let k , qk = nat-bound q in
    ap (le k) q (nat-mem k q (≤-<-trans qk (≃-<ʳ (≃-sym (nat-suc k)) (lt-add 0<1))))
    where
    open Bounded A using (nat)
    le : ∀ k → nat (suc k) ≤ logP infC
    le k = ≤-trans (≤-reflexive (sym (proj₁ (log-exp (nat (suc k)) (bnd-rat (nat (suc k)) (suc k , OmegaSemiring.≤-refl A))))))
      (logP-mono {expC (lemOf lem₁) (nat (suc k))} {infC} (mk⊑ (λ _ _ → tt)))

  -- 1 / 0 = ∞
  recC-zero : infC ≤ recC zeroC
  recC-zero = mk⊑ λ q _ → go q (pos-or-nonpos q)
    where
    at : ∀ q p → q ℚ.< p → 0ℚᵘ ℚ.< p → mem (recC zeroC) q
    at q p q<p 0<p = p , q<p , λ s s<0 → <-trans (≤-<-trans (ℚP.≤-reflexive ℚP.≃-refl) (neg s s<0)) 0<1
      where
      neg : ∀ s → s ℚ.< 0ℚᵘ → p ℚ.* s ℚ.< 0ℚᵘ
      neg s s<0 = ≃-<ʳ (ℚP.*-zeroʳ p) (ℚP.*-monoʳ-<-pos p {{ℚ.positive 0<p}} s<0)
    go : ∀ q → (0ℚᵘ ℚ.< q) ⊎ (q ℚ.≤ 0ℚᵘ) → mem (recC zeroC) q
    go q (inj₁ 0<q) = at q (q ℚ.+ 1ℚᵘ) lt (<-trans 0<q lt)
      where lt = ≃-<ˡ (ℚP.+-identityʳ q) (ℚP.+-mono-≤-< (≤-refl {q}) 0<1)
    go q (inj₂ q≤0) = at q 1ℚᵘ (≤-<-trans q≤0 0<1) 0<1

  -- log⁻ 0 = ∞
  logN-zero : ∀ u → u ≈ 0# → logN u ≈ infC
  logN-zero u u0 = ≤-antisym {logN u} {infC} (mk⊑ (λ _ _ → tt)) (≤-trans logP-top (logP-mono {infC} {recC (u ⊓ oneC)}
    (≤-trans recC-zero (recC-anti (mk⊑ λ { q (a , _) → ap (≤-reflexive u0) q a })))))

  -- x · ∞ = ∞
  times-top : ∀ x t → (x ≈ 0# → ⊥) → t ≈ infC → x * t ≈ infC
  times-top x t nz e = trans (*-comm x t) (trans (*-cong e refl) (TopMulPos.top-pos (lemOf lem₁) x nz))

  cancel≤ : ∀ {a x y} → Bnd a → a + x ≤ a + y → x ≤ y
  cancel≤ {a} {x} {y} ba le = go (cut-total x y)
    where
    go : (x ≤ y) ⊎ (y ≤ x) → x ≤ y
    go (inj₁ h) = h
    go (inj₂ h) = ≤-reflexive (cancel-bnd ba (≤-antisym le (+-mono (≤-reflexive refl) h)))

  -- both finite and positive
  finite-case : ∀ x u → PosQ x → BndQ x → Bnd x → (B : Σ ℚ.ℚᵘ (λ M → ∀ r → mem u r → r ℚ.< M)) → PosQ u →
    x + x * logP u + x * logN x ≤ x * logP x + x * logN u + u
  finite-case x u px bx fx bu@(M , bdu) pu@(s₀ , 0<s₀ , m₀) = go (log-mul s u ps pu bs bu)
    where
    r s : Cut
    r = recC u
    s = x * r

    ur : u * r ≈ 1#
    ur = trans (*-comm u r) (recC-mul u M bdu 0<s₀ m₀)

    us : u * s ≈ x
    us = trans (solve 3 (λ u x r → u :* (x :* r) := x :* (u :* r)) refl u x r) (trans (*-cong refl ur) (*-identityʳ x))

    pr : PosQ r
    pr = let a , _ , 0<a , _ , ma , _ = inv-pos r u (trans (*-comm r u) ur) in a , 0<a , ma

    br : BndQ r
    br = let ρ , n = inv-fin r u (trans (*-comm r u) ur) in ρ , λ q mq → below q mq (lemOf lem₁ (q ℚ.< ρ)) n
      where
      below : ∀ {ρ} q → mem r q → (q ℚ.< ρ) ⊎ (q ℚ.< ρ → ⊥) → (mem r ρ → ⊥) → q ℚ.< ρ
      below q mq (inj₁ lt) n = lt
      below q mq (inj₂ nlt) n = ⊥-elim (n (down r (ℚP.≮⇒≥ nlt) mq))

    ps : PosQ s
    ps = PosQ-mul {x} {r} px pr

    bs : BndQ s
    bs = BndQ-mul {x} {r} bx br

    Ps Ns Pu Nu Px Nx : Cut
    Ps = logP s
    Ns = logN s
    Pu = logP u
    Nu = logN u
    Px = logP x
    Nx = logN x

    su : s * u ≈ x
    su = trans (*-comm s u) us

    gibbs : x + x * Ns ≤ x * Ps + u
    gibbs = ≤-trans (≤-reflexive (sym (trans (distribˡ u s (s * Ns))
        (+-cong us (trans (sym (*-assoc u s Ns)) (*-cong us refl))))))
      (≤-trans (*-mono u (gibbs-pt s))
        (≤-reflexive (trans (distribˡ u (s * Ps) 1#)
          (+-cong (trans (sym (*-assoc u s Ps)) (*-cong us refl)) (*-identityʳ u)))))

    go : logS (s * u) (PosQ-mul {s} {u} ps pu) (BndQ-mul {s} {u} bs bu) ≃ logS s ps bs +S logS u pu bu →
      x + x * Pu + x * Nx ≤ x * Px + x * Nu + u
    go (mk≃ k fk e) = cancel≤ {x * (Ns + k)} fm
      (≤-trans (≤-reflexive (solve 6 (λ x ns k pu nx o → x :* (ns :+ k) :+ (x :+ x :* pu :+ x :* nx)
          := (x :+ x :* ns) :+ x :* (pu :+ nx :+ k)) refl x Ns k Pu Nx 0#))
        (≤-trans (+-mono gibbs (≤-reflexive refl))
          (≤-reflexive (trans (solve 6 (λ x ps u pu nx k → (x :* ps :+ u) :+ x :* (pu :+ nx :+ k)
                := x :* ((ps :+ pu) :+ nx :+ k) :+ u) refl x Ps u Pu Nx k)
            (trans (+-cong (*-cong refl (sym e′)) refl)
              (solve 6 (λ x px ns nu k u → x :* (px :+ (ns :+ nu) :+ k) :+ u
                := x :* (ns :+ k) :+ (x :* px :+ x :* nu :+ u)) refl x Px Ns Nu k u))))))
      where
      e′ : Px + (Ns + Nu) + k ≈ (Ps + Pu) + Nx + k
      e′ = trans (+-cong (+-cong (sym (logP-cong {s * u} {x} su)) refl) refl)
        (trans e (+-cong (+-cong refl (logN-cong {s * u} {x} su)) refl))

      fm : Bnd (x * (Ns + k))
      fm = Is-* fx (Is-+ (logN-fin s ps) fk)

point : ∀ x u → x + x * logP u + x * logN x ≤ x * logP x + x * logN u + u
point x u = c0 (lem₁ (x ≈ 0#))
  where
  L R : Cut
  L = x + x * logP u + x * logN x
  R = x * logP x + x * logN u + u

  module _ (nz : x ≈ 0# → ⊥) where

    c3 : Bnd u → PosQ u → Bnd x ⊎ (Bnd x → ⊥) → L ≤ R
    c3 fu pu (inj₁ fx) = finite-case x u (TopMulPos.ex-pos (lemOf lem₁) x nz) (bnd-rat x fx) fx (bnd-rat u fu) pu
    c3 fu pu (inj₂ nx) = ≤top L (top-sum (top-sum
      (≤-antisym {x * logP x} {infC} (mk⊑ (λ _ _ → tt)) big) (x * logN u)) u)
      where
      xt : x ≈ infC
      xt = not-bnd-top x nx
      big : infC ≤ x * logP x
      big = ≤-trans (≤-reflexive (sym (trans (*-identityʳ x) xt)))
        (*-mono x (unb x (λ b → nx (bnd-of b))))
        where
        bnd-of : BndQ x → Bnd x
        bnd-of = MonusAlg.rat-bnd lem₁ x

    c2 : Bnd u → (u ≈ 0#) ⊎ (u ≈ 0# → ⊥) → L ≤ R
    c2 fu (inj₁ u0) = ≤top L (top-sum (trans (+-comm (x * logP x) (x * logN u))
      (top-sum (times-top x (logN u) nz (logN-zero u u0)) (x * logP x))) u)
    c2 fu (inj₂ nu) = c3 fu (TopMulPos.ex-pos (lemOf lem₁) u nu) (lem₁ (Bnd x))

    c1 : Bnd u ⊎ (Bnd u → ⊥) → L ≤ R
    c1 (inj₁ fu) = c2 fu (lem₁ (u ≈ 0#))
    c1 (inj₂ nu) = ≤top L (trans (+-comm (x * logP x + x * logN u) u) (top-sum (not-bnd-top u nu) _))

  c0 : (x ≈ 0#) ⊎ (x ≈ 0# → ⊥) → L ≤ R
  c0 (inj₁ x0) = ≤-trans (≤-reflexive (trans (+-cong (+-cong x0 (trans (*-cong x0 refl) (zeroˡ _)))
    (trans (*-cong x0 refl) (zeroˡ _))) (trans (+-identityʳ _) (+-identityʳ _)))) 0-least
  c0 (inj₂ nz) = c1 nz (lem₁ (Bnd u))
