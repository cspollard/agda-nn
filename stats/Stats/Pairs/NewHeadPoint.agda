{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The pointwise inequality behind NewHead
-- (Stats.Pairs.HeadAtNStatements): for all v, t, u, w in [0, ∞], with
-- a = t u (1/v) (1/w),
--
--   v (1 + log t + log u)  ≤  v (log v + log w + a)
--
-- with the negative parts of the logarithms moved across.  No case is
-- excluded (1/0 = ∞, 1/∞ = 0).
--
-- Idea.  Where all is finite and positive it is log a ≤ a − 1 (from
-- ProcessingPoint.point at x = 1).  Elsewhere the right side is ∞, or v = 0.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NewHeadPoint (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
import Data.Rational.Unnormalised.Base as ℚ
import Data.Rational.Unnormalised.Properties as ℚP

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module Cut; _⊑_; module _⊑_; mk⊑; infC; zeroC; oneC)
open import QBS.Analysis.LowerRealsMin using (_⊓_)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (0ℚᵘ; 1ℚᵘ; 0<1; ≤-refl; <-trans; pos-or-nonpos; ≤-<-trans;
  ≃-<ˡ; ≃-<ʳ; lt-add; nat-suc; nat-bound)
open import QBS.Analysis.RationalLemmas using () renaming (≃-sym to ≃ℚ-sym)
open import QBS.Analysis.ExpLower using (expC)
open import Data.Nat.Base using (suc)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.InfAlg using (module InfAlg; module TopMulPos)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.LogRecip using (module LogRecip; recC; recC-anti)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SignedLog using (module SignedLog)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  *-assoc; *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ; distribˡ; ≤-trans; ≤-reflexive; ≤-antisym;
  +-mono; *-mono; 0-least; commutativeSemiring)
open Bounded A using (Bnd; finite)
open SubSemiring finite using (Is-+)
open MonusAlg lem₁ using (cut-total)
open InfAlg lem₁ using (nat-mem; top-sum; top-ge; not-bnd-top; cancel-bnd)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open LogRecip (lemOf lem₁) using (recC-mul)
open SFiniteNorm (lemOf lem₁) using (inv-pos; inv-fin)
open SignedLog lem₁ using (logP; logN; PosQ; log-mul; logP-cong; logN-cong; logN-fin; logP-le; logN-ge;
  PosQ-mul; BndQ-mul; log-exp)
open Cut using (mem; down)
open _⊑_ using (ap)

open import Stats.Pairs.ProcessingPoint lem₁ using (point)
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

private
  ≤top : ∀ a {t} → t ≈ infC → a ≤ t
  ≤top a e = top-ge e a

  cancel≤ : ∀ {a x y} → Bnd a → a + x ≤ a + y → x ≤ y
  cancel≤ {a} {x} {y} ba le = go (cut-total x y)
    where
    go : (x ≤ y) ⊎ (y ≤ x) → x ≤ y
    go (inj₁ h) = h
    go (inj₂ h) = ≤-reflexive (cancel-bnd ba (≤-antisym le (+-mono (≤-reflexive refl) h)))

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

  recC-top : ∀ w → w ≈ 0# → recC w ≈ infC
  recC-top w w0 = ≤-antisym {recC w} {infC} (mk⊑ (λ _ _ → tt))
    (≤-trans recC-zero (recC-anti (mk⊑ λ q a → ap (≤-reflexive w0) q a)))

  top-logP : infC ≤ logP infC
  top-logP = mk⊑ λ q _ → let k , qk = nat-bound q in
    ap (le k) q (nat-mem k q (≤-<-trans qk (≃-<ʳ (≃ℚ-sym (nat-suc k)) (lt-add 0<1))))
    where
    open Bounded A using (nat)
    le : ∀ k → nat (suc k) ≤ logP infC
    le k = ≤-trans (≤-reflexive (sym (proj₁ (log-exp (nat (suc k))
        (bnd-rat (nat (suc k)) (suc k , OmegaSemiring.≤-refl A))))))
      (SignedLog.logP-mono lem₁ {expC (lemOf lem₁) (nat (suc k))} {infC} (mk⊑ (λ _ _ → tt)))

  logN-zero : ∀ u → u ≈ 0# → logN u ≈ infC
  logN-zero u u0 = ≤-antisym {logN u} {infC} (mk⊑ (λ _ _ → tt)) (≤-trans top-logP
    (SignedLog.logP-mono lem₁ {infC} {recC (u ⊓ oneC)}
      (≤-trans recC-zero (recC-anti (mk⊑ λ { q (a , _) → ap (≤-reflexive u0) q a })))))

  logP-unb : ∀ x → (Bnd x → ⊥) → logP x ≈ infC
  logP-unb x n = ≤-antisym {logP x} {infC} (mk⊑ (λ _ _ → tt))
    (≤-trans top-logP (SignedLog.logP-mono lem₁ {infC} {x} (≤-reflexive (sym (not-bnd-top x n)))))

  pos-nz : ∀ x → PosQ x → x ≈ 0# → ⊥
  pos-nz x (q , 0<q , m) e = ℚP.<-asym 0<q (ap (≤-reflexive e) q m)

  nz-pos : ∀ x → (x ≈ 0# → ⊥) → PosQ x
  nz-pos x nz = TopMulPos.ex-pos (lemOf lem₁) x nz

  nz-* : ∀ x y → (x ≈ 0# → ⊥) → (y ≈ 0# → ⊥) → x * y ≈ 0# → ⊥
  nz-* x y nx ny = pos-nz (x * y) (PosQ-mul {x} {y} (nz-pos x nx) (nz-pos y ny))

  -- x · ∞ = ∞
  times-top : ∀ x t → (x ≈ 0# → ⊥) → t ≈ infC → x * t ≈ infC
  times-top x t nz e = trans (*-comm x t) (trans (*-cong e refl) (TopMulPos.top-pos (lemOf lem₁) x nz))

  inverse : ∀ x → BndQ x → PosQ x → (x * recC x ≈ 1#) × PosQ (recC x) × BndQ (recC x)
  inverse x (M , bd) (s₀ , 0<s₀ , m₀) = trans (*-comm x r) rx , pr , br
    where
    r = recC x
    rx : r * x ≈ 1#
    rx = recC-mul x M bd 0<s₀ m₀
    pr : PosQ r
    pr = let a , _ , 0<a , _ , ma , _ = inv-pos r x rx in a , 0<a , ma
    br : BndQ r
    br = let ρ , n = inv-fin r x rx in ρ , λ q mq → below q mq (lemOf lem₁ (q ℚ.< ρ)) n
      where
      below : ∀ {ρ} q → mem r q → (q ℚ.< ρ) ⊎ (q ℚ.< ρ → ⊥) → (mem r ρ → ⊥) → q ℚ.< ρ
      below q mq (inj₁ lt) n = lt
      below q mq (inj₂ nlt) n = ⊥-elim (n (down r (ℚP.≮⇒≥ nlt) mq))

  -- log s ≤ s − 1
  log≤ : ∀ s → 1# + logP s ≤ logN s + s
  log≤ s = ≤-trans (≤-reflexive (sym (trans (+-cong (+-cong refl (*-identityˡ (logP s)))
      (trans (*-identityˡ (logN 1#)) n1)) (+-identityʳ _))))
    (≤-trans (point 1# s) (≤-reflexive (trans (+-cong (+-cong (trans (*-identityˡ (logP 1#)) p1)
      (*-identityˡ (logN s))) refl) (+-cong (+-identityˡ _) refl))))
    where
    p1 : logP 1# ≈ 0#
    p1 = logP-le 1# (≤-reflexive refl)
    n1 : logN 1# ≈ 0#
    n1 = logN-ge 1# (≤-reflexive refl)

  -- the semiring steps, over variables
  scale : ∀ v a p q r s n m o l → 1# + (p + q + r + s) ≤ (n + m + o + l) + a →
          v + v * (p + q + r + s) ≤ v * (n + m + o + l) + v * a
  scale v a p q r s n m o l h = ≤-trans (≤-reflexive (solve 2 (λ v x → v :+ v :* x := v :* (con 1 :+ x))
      refl v (p + q + r + s)))
    (≤-trans (*-mono v h) (≤-reflexive (distribˡ v (n + m + o + l) a)))

  arith : ∀ Pa Pv Pw Nt Nu Pt Pu Na Nv Nw k a → Bnd (Na + k) →
    (Pa + Pv + Pw) + (Nt + Nu) + k ≈ (Pt + Pu) + (Na + Nv + Nw) + k → 1# + Pa ≤ Na + a →
    1# + (Pt + Pu + Nv + Nw) ≤ (Nt + Nu + Pv + Pw) + a
  arith Pa Pv Pw Nt Nu Pt Pu Na Nv Nw k a f h lg = cancel≤ {Na + k} f
    (≤-trans (≤-reflexive (trans e1 (trans (+-cong (sym h) refl) e2)))
      (≤-trans (+-mono (≤-reflexive refl) lg) (≤-reflexive e3)))
    where
    e1 : (Na + k) + (1# + (Pt + Pu + Nv + Nw)) ≈ ((Pt + Pu) + (Na + Nv + Nw) + k) + 1#
    e1 = solve 6 (λ na k p nv nw o → (na :+ k) :+ (o :+ (p :+ nv :+ nw)) := (p :+ (na :+ nv :+ nw) :+ k) :+ o)
      refl Na k (Pt + Pu) Nv Nw 1#
    e2 : ((Pa + Pv + Pw) + (Nt + Nu) + k) + 1# ≈ (Nt + Nu + Pv + Pw + k) + (1# + Pa)
    e2 = solve 6 (λ pa pv pw n k o → ((pa :+ pv :+ pw) :+ n :+ k) :+ o := (n :+ pv :+ pw :+ k) :+ (o :+ pa))
      refl Pa Pv Pw (Nt + Nu) k 1#
    e3 : (Nt + Nu + Pv + Pw + k) + (Na + a) ≈ (Na + k) + ((Nt + Nu + Pv + Pw) + a)
    e3 = solve 4 (λ x k na a → (x :+ k) :+ (na :+ a) := (na :+ k) :+ (x :+ a)) refl (Nt + Nu + Pv + Pw) k Na a

  -- log a + log v + log w = log t + log u where a v w = t u
  logs : ∀ a v w t u (pa : PosQ a) (ba : BndQ a) (pv : PosQ v) (bv : BndQ v) (pw : PosQ w) (bw : BndQ w)
         (pt : PosQ t) (bt : BndQ t) (pu : PosQ u) (bu : BndQ u) → a * v * w ≈ t * u →
         Σ Cut (λ k → Bnd k × ((logP a + logP v + logP w) + (logN t + logN u) + k
                               ≈ (logP t + logP u) + (logN a + logN v + logN w) + k))
  logs a v w t u pa ba pv bv pw bw pt bt pu bu avw = _≃_.k e , _≃_.k-fin e , _≃_.eq e
    where
    open Bounded A using (_≃_; _+S_; mk≃; ≃-sym; ≃-trans; +S-cong; ≃-refl)
    open SubSemiring finite using (Is-0)
    open SignedLog lem₁ using (logS)
    pav = PosQ-mul {a} {v} pa pv
    bav = BndQ-mul {a} {v} ba bv
    lavw = logS (a * v * w) (PosQ-mul {a * v} {w} pav pw) (BndQ-mul {a * v} {w} bav bw)
    ltu = logS (t * u) (PosQ-mul {t} {u} pt pu) (BndQ-mul {t} {u} bt bu)
    same : lavw ≃ ltu
    same = mk≃ 0# Is-0 (+-cong (+-cong (logP-cong {a * v * w} {t * u} avw)
      (logN-cong {t * u} {a * v * w} (sym avw))) refl)
    e : (logS a pa ba +S logS v pv bv) +S logS w pw bw ≃ logS t pt bt +S logS u pu bu
    e = ≃-trans (≃-sym (≃-trans (log-mul (a * v) w pav pw bav bw) (+S-cong (log-mul a v pa pv ba bv) ≃-refl)))
      (≃-trans same (log-mul t u pt pu bt bu))

  real-case : ∀ v t u w → BndQ v → PosQ v → BndQ w → PosQ w → BndQ t → PosQ t → BndQ u → PosQ u →
    1# + (logP t + logP u + logN v + logN w) ≤ (logN t + logN u + logP v + logP w) + t * u * recC v * recC w
  real-case v t u w bv pv bw pw bt pt bu pu = finish (inverse v bv pv) (inverse w bw pw)
    where
    finish : (v * recC v ≈ 1#) × PosQ (recC v) × BndQ (recC v) → (w * recC w ≈ 1#) × PosQ (recC w) × BndQ (recC w) →
      1# + (logP t + logP u + logN v + logN w) ≤ (logN t + logN u + logP v + logP w) + t * u * recC v * recC w
    finish (ev , prv , brv) (ew , prw , brw) = go (recC v) (recC w) ev prv brv ew prw brw
      where
      go : ∀ rv rw → v * rv ≈ 1# → PosQ rv → BndQ rv → w * rw ≈ 1# → PosQ rw → BndQ rw →
        1# + (logP t + logP u + logN v + logN w) ≤ (logN t + logN u + logP v + logP w) + t * u * rv * rw
      go rv rw ev prv brv ew prw brw = use (t * u * rv * rw)
          (PosQ-mul {t * u * rv} {rw} (PosQ-mul {t * u} {rv} (PosQ-mul {t} {u} pt pu) prv) prw)
          (BndQ-mul {t * u * rv} {rw} (BndQ-mul {t * u} {rv} (BndQ-mul {t} {u} bt bu) brv) brw)
          (trans (solve 6 (λ t u rv rw v w → t :* u :* rv :* rw :* v :* w := t :* u :* ((v :* rv) :* (w :* rw)))
              refl t u rv rw v w)
            (trans (*-cong refl (trans (*-cong ev ew) (*-identityʳ 1#))) (*-identityʳ _)))
        where
        use : ∀ a → PosQ a → BndQ a → a * v * w ≈ t * u →
          1# + (logP t + logP u + logN v + logN w) ≤ (logN t + logN u + logP v + logP w) + a
        use a pa ba avw = end (logs a v w t u pa ba pv bv pw bw pt bt pu bu avw)
          where
          end : Σ Cut (λ k → Bnd k × ((logP a + logP v + logP w) + (logN t + logN u) + k
                                       ≈ (logP t + logP u) + (logN a + logN v + logN w) + k)) →
            1# + (logP t + logP u + logN v + logN w) ≤ (logN t + logN u + logP v + logP w) + a
          end (k , fk , h) = arith (logP a) (logP v) (logP w) (logN t) (logN u) (logP t) (logP u) (logN a)
            (logN v) (logN w) k a (Is-+ (logN-fin a pa) fk) h (log≤ a)

  module _ (v t u w : Cut) where

    rv rw a L R : Cut
    rv = recC v
    rw = recC w
    a = t * u * rv * rw
    L = v + v * (logP t + logP u + logN v + logN w)
    R = v * (logN t + logN u + logP v + logP w) + v * a

    finite-case : Bnd v → PosQ v → Bnd w → PosQ w → Bnd t → PosQ t → Bnd u → PosQ u → L ≤ R
    finite-case bv pv bw pw bt pt bu pu = scale v a (logP t) (logP u) (logN v) (logN w)
      (logN t) (logN u) (logP v) (logP w) (real-case v t u w
        (bnd-rat v bv) pv (bnd-rat w bw) pw (bnd-rat t bt) pt (bnd-rat u bu) pu)

    point⁺ : L ≤ R
    point⁺ = c0 (lem₁ (v ≈ 0#))
      where
      module _ (nv : v ≈ 0# → ⊥) where

        -- the right side is ∞
        by-a : a ≈ infC → L ≤ R
        by-a e = ≤top L (trans (+-comm _ _) (top-sum (times-top v a nv e) _))

        by-log : logN t + logN u + logP v + logP w ≈ infC → L ≤ R
        by-log e = ≤top L (top-sum (times-top v _ nv e) _)

        topNt : logN t ≈ infC → L ≤ R
        topNt e = by-log (top-sum (top-sum (top-sum e _) _) _)

        topNu : logN u ≈ infC → L ≤ R
        topNu e = by-log (top-sum (top-sum (trans (+-comm _ _) (top-sum e _)) _) _)

        topPv : logP v ≈ infC → L ≤ R
        topPv e = by-log (top-sum (trans (+-comm _ _) (top-sum e _)) _)

        topPw : logP w ≈ infC → L ≤ R
        topPw e = by-log (trans (+-comm _ _) (top-sum e _))

        module _ (bv : Bnd v) (bw : Bnd w) where
          nrv : rv ≈ 0# → ⊥
          nrv = pos-nz rv (proj₁ (proj₂ (inverse v (bnd-rat v bv) (nz-pos v nv))))

          module _ (nt : t ≈ 0# → ⊥) (nu : u ≈ 0# → ⊥) where

            zero-w : w ≈ 0# → L ≤ R
            zero-w w0 = by-a (times-top (t * u * rv) rw (nz-* (t * u) rv (nz-* t u nt nu) nrv) (recC-top w w0))

            module _ (nw : w ≈ 0# → ⊥) where
              nrw : rw ≈ 0# → ⊥
              nrw = pos-nz rw (proj₁ (proj₂ (inverse w (bnd-rat w bw) (nz-pos w nw))))

              c5 : Bnd t ⊎ (Bnd t → ⊥) → Bnd u ⊎ (Bnd u → ⊥) → L ≤ R
              c5 (inj₁ bt) (inj₁ bu) = finite-case bv (nz-pos v nv) bw (nz-pos w nw) bt (nz-pos t nt) bu (nz-pos u nu)
              c5 (inj₂ xt) _ = by-a (trans (solve 4 (λ t u rv rw → t :* u :* rv :* rw := (u :* rv :* rw) :* t)
                refl t u rv rw)
                (times-top (u * rv * rw) t (nz-* (u * rv) rw (nz-* u rv nu nrv) nrw) (not-bnd-top t xt)))
              c5 (inj₁ _) (inj₂ xu) = by-a (trans (solve 4 (λ t u rv rw → t :* u :* rv :* rw := (t :* rv :* rw) :* u)
                refl t u rv rw)
                (times-top (t * rv * rw) u (nz-* (t * rv) rw (nz-* t rv nt nrv) nrw) (not-bnd-top u xu)))

          c4 : (t ≈ 0#) ⊎ (t ≈ 0# → ⊥) → (u ≈ 0#) ⊎ (u ≈ 0# → ⊥) → (w ≈ 0#) ⊎ (w ≈ 0# → ⊥) → L ≤ R
          c4 (inj₁ t0) _ _ = topNt (logN-zero t t0)
          c4 (inj₂ _) (inj₁ u0) _ = topNu (logN-zero u u0)
          c4 (inj₂ nt) (inj₂ nu) (inj₁ w0) = zero-w nt nu w0
          c4 (inj₂ nt) (inj₂ nu) (inj₂ nw) = c5 nt nu nw (lem₁ (Bnd t)) (lem₁ (Bnd u))

        c2 : Bnd v ⊎ (Bnd v → ⊥) → Bnd w ⊎ (Bnd w → ⊥) → L ≤ R
        c2 (inj₂ xv) _ = topPv (logP-unb v xv)
        c2 (inj₁ _) (inj₂ xw) = topPw (logP-unb w xw)
        c2 (inj₁ bv) (inj₁ bw) = c4 bv bw (lem₁ (t ≈ 0#)) (lem₁ (u ≈ 0#)) (lem₁ (w ≈ 0#))

      c0 : (v ≈ 0#) ⊎ (v ≈ 0# → ⊥) → L ≤ R
      c0 (inj₁ v0) = ≤-trans (≤-reflexive (trans (+-cong v0 (trans (*-cong v0 refl) (zeroˡ _))) (+-identityʳ _)))
        0-least
      c0 (inj₂ nv) = c2 nv (lem₁ (Bnd v)) (lem₁ (Bnd w))

abstract
  new-point : ∀ v t u w →
    v + v * (logP t + logP u + logN v + logN w)
      ≤ v * (logN t + logN u + logP v + logP w) + v * (t * u * recC v * recC w)
  new-point = point⁺
