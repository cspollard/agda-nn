{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- NewHead of Stats.Pairs.HeadAtNStatements: with dP/dU = v, dR/dU = u ∘ G
-- and dR/dH = w ∘ G, where P and R have the same image under G,
--
--   KL (P ‖ H) ≤ KL (P ‖ U) + KL (R ‖ H).
--
-- Idea.  Let t = dP/dH and a = t (u∘G) (1/v) (1/(w∘G)).  Then v a integrates
-- against U to at most 1 (v (1/v) ≤ 1, then U (u∘G) = R = H (w∘G), and
-- H t = P).  Integrating the pointwise log a ≤ a − 1
-- (Stats.Pairs.NewHeadPoint) against v U gives
--   E_P (log t + log u∘G) ≤ E_P (log v + log w∘G).
-- E_P log u∘G = E_R log u∘G is Gibbs' divergence of R from U, so it is not
-- negative.  If its positive part is infinite, then by Processing so is
-- that of KL (P ‖ U), and there is nothing to prove.  No null sets are
-- needed, and H need not have mass 1.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NewHead (lem₁ : LEM₁) where

open import Data.Empty using (⊥)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (infC; mk⊑)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.InfAlg using (module InfAlg)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (module LogRecip; recC)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  *-identityʳ; +-identityˡ; +-identityʳ; ≤-trans; ≤-reflexive; ≤-antisym; +-mono; *-mono; 0-least;
  commutativeSemiring)
open Bounded A using (Bnd; finite)
open SubSemiring finite using (Is-0; Is-1)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-map; _≈ᴹ_; mapM; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open LogRecip (lemOf lem₁) using (recC-mul≤1)
open MonusAlg lem₁ using (cut-total)
open InfAlg lem₁ using (top-sum; top-ge; not-bnd-top; cancel-bnd; sum-top-bnd)
open Entropy lem₁ using (densPre; logPH; logNH; ∫-dens)
open KLDiv lem₁ using (KLInt; KL; KLInt-fin; KL-nonneg)
open SignedInf lem₁ using (_≤∞_; mk≤∞; _+∞_; module Sg∞)
open Hom using (map)

open import Stats.Pairs.AverageStatements lem₁ using (recH)
open import Stats.Pairs.HeadAtNStatements lem₁ using (NewHead; IsDensity; Mass₁; SameImage)
open import Stats.Pairs.NewHeadPoint lem₁ using (new-point)
open import Stats.Pairs.Processing lem₁ using (processing)

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

private
  cancel≤ : ∀ {a x y} → Bnd a → a + x ≤ a + y → x ≤ y
  cancel≤ {a} {x} {y} ba le = go (cut-total x y)
    where
    go : (x ≤ y) ⊎ (y ≤ x) → x ≤ y
    go (inj₁ h) = h
    go (inj₂ h) = ≤-reflexive (cancel-bnd ba (≤-antisym le (+-mono (≤-reflexive refl) h)))

module Head {Y Z : QBS S} (G : Hom S Y Z) (P R H U : C.Pre (XW Y))
  (P1 : Mass₁ {Y} P) (U1 : Mass₁ {Y} U) (same : SameImage {Y} {Z} G P R)
  (v : Hom S Y WQ) (ev : IsDensity {Y} P U v) (u : Hom S Z WQ) (eu : IsDensity {Y} R U (_∘H_ S u G))
  (w : Hom S Z WQ) (ew : IsDensity {Y} R H (_∘H_ S w G)) (t : Hom S Y WQ) (et : IsDensity {Y} P H t) where

  u′ w′ one a : Hom S Y WQ
  u′ = _∘H_ S u G
  w′ = _∘H_ S w G
  one = constW {Y} 1#
  a = mulH {Y} (mulH {Y} (mulH {Y} t u′) (_∘H_ S recH v)) (_∘H_ S recH w′)

  I : Hom S Y WQ → _
  I h = ∫ᴹ {Y} P h

  lP lN : Hom S Y WQ → Hom S Y WQ
  lP h = _∘H_ S logPH h
  lN h = _∘H_ S logNH h

  dens : ∀ {Q M : C.Pre (XW Y)} (d h : Hom S Y WQ) → IsDensity {Y} M Q d → ∫ᴹ {Y} M h ≈ ∫ᴹ {Y} Q (mulH {Y} d h)
  dens {Q} d h e = trans (sym (e h)) (∫-dens {Y} Q d h)

  -- a function of G has the same integral under P and R
  image : ∀ (h : Hom S Z WQ) → I (_∘H_ S h G) ≈ ∫ᴹ {Y} R (_∘H_ S h G)
  image h = trans (sym (∫ᴹ-map {Y} {Z} G P h)) (trans (same h) (∫ᴹ-map {Y} {Z} G R h))

  R1 : ∫ᴹ {Y} R one ≈ 1#
  R1 = trans (sym (image (constW {Z} 1#))) P1

  u1 : ∫ᴹ {Y} U u′ ≈ 1#
  u1 = trans (∫ᴹ-cong {Y} U {u′} {mulH {Y} u′ one} (λ _ → sym (*-identityʳ _))) (trans (sym (dens u′ one eu)) R1)

  v1 : ∫ᴹ {Y} U v ≈ 1#
  v1 = trans (∫ᴹ-cong {Y} U {v} {mulH {Y} v one} (λ _ → sym (*-identityʳ _))) (trans (sym (dens v one ev)) P1)

  -- ∫ v a dU ≤ 1
  abstract
    a≤1 : ∫ᴹ {Y} U (mulH {Y} v a) ≤ 1#
    a≤1 = ≤-trans (∫ᴹ-monoX U {mulH {Y} v a} {mulH {Y} u′ k} (λ y → first (map v ⟨$⟩ y) (map t ⟨$⟩ y)
        (map u′ ⟨$⟩ y) (recC (map v ⟨$⟩ y)) (recC (map w′ ⟨$⟩ y))
        (≤-trans (≤-reflexive (*-comm _ _)) (recC-mul≤1 (map v ⟨$⟩ y)))))
      (≤-trans (≤-reflexive (trans (sym (dens u′ k eu)) (dens w′ k ew)))
      (≤-trans (∫ᴹ-monoX H {mulH {Y} w′ k} {mulH {Y} t one} (λ y → second (map w′ ⟨$⟩ y) (map t ⟨$⟩ y)
          (recC (map w′ ⟨$⟩ y)) (≤-trans (≤-reflexive (*-comm _ _)) (recC-mul≤1 (map w′ ⟨$⟩ y)))))
        (≤-reflexive (trans (sym (dens t one et)) P1))))
      where
      k : Hom S Y WQ
      k = mulH {Y} t (_∘H_ S recH w′)
      first : ∀ x t u r s → x * r ≤ 1# → x * (t * u * r * s) ≤ u * (t * s)
      first x t u r s h = ≤-trans (≤-reflexive (solve 5 (λ x t u r s → x :* (t :* u :* r :* s)
          := (u :* (t :* s)) :* (x :* r)) refl x t u r s))
        (≤-trans (*-mono (u * (t * s)) h) (≤-reflexive (*-identityʳ _)))
      second : ∀ w t s → w * s ≤ 1# → w * (t * s) ≤ t * 1#
      second w t s h = ≤-trans (≤-reflexive (solve 3 (λ w t s → w :* (t :* s) := t :* (w :* s)) refl w t s))
        (*-mono t h)

  -- E_P (log t + log u∘G) ≤ E_P (log v + log w∘G)
  L R′ : Hom S Y WQ
  L = addX {Y} (addX {Y} (addX {Y} (lP t) (lP u′)) (lN v)) (lN w′)
  R′ = addX {Y} (addX {Y} (addX {Y} (lN t) (lN u′)) (lP v)) (lP w′)

  sum4 : ∀ (f g h k : Hom S Y WQ) → I (addX {Y} (addX {Y} (addX {Y} f g) h) k) ≈ I f + I g + I h + I k
  sum4 f g h k = trans (∫ᴹ-addX {Y} P (addX {Y} (addX {Y} f g) h) k)
    (+-cong (trans (∫ᴹ-addX {Y} P (addX {Y} f g) h) (+-cong (∫ᴹ-addX {Y} P f g) refl)) refl)

  abstract
    main : I (lP t) + I (lP u′) + I (lN v) + I (lN w′) ≤ I (lN t) + I (lN u′) + I (lP v) + I (lP w′)
    main = ≤-trans (≤-reflexive (sym (sum4 (lP t) (lP u′) (lN v) (lN w′))))
      (≤-trans (cancel≤ {1#} Is-1 step) (≤-reflexive (sum4 (lN t) (lN u′) (lP v) (lP w′))))
      where
      step : 1# + I L ≤ 1# + I R′
      step = ≤-trans (≤-reflexive (sym (trans (∫ᴹ-addX {Y} U v (mulH {Y} v L)) (+-cong v1 (sym (dens v L ev))))))
        (≤-trans (∫ᴹ-monoX U {addX {Y} v (mulH {Y} v L)} {addX {Y} (mulH {Y} v R′) (mulH {Y} v a)}
            (λ y → new-point (map v ⟨$⟩ y) (map t ⟨$⟩ y) (map u′ ⟨$⟩ y) (map w′ ⟨$⟩ y)))
        (≤-trans (≤-reflexive (trans (∫ᴹ-addX {Y} U (mulH {Y} v R′) (mulH {Y} v a))
            (+-cong (sym (dens v R′ ev)) refl)))
          (≤-trans (+-mono (≤-reflexive refl) a≤1) (≤-reflexive (+-comm _ _)))))

  GU : C.Pre (XW Z)
  GU = mapM {Y} {Z} G U

  -- u is the density of G P by G U
  push : ∀ (h : Hom S Z WQ) → ∫ᴹ {Z} (densPre {Z} GU u) h ≈ I (_∘H_ S h G)
  push h = trans (∫-dens {Z} GU u h) (trans (∫ᴹ-map {Y} {Z} G U (mulH {Z} u h))
    (trans (sym (dens u′ (_∘H_ S h G) eu)) (sym (image h))))

  image-dens : _≈ᴹ_ {Z} (densPre {Z} GU u) (mapM {Y} {Z} G (densPre {Y} U v))
  image-dens h = trans (push h) (trans (sym (ev (_∘H_ S h G))) (sym (∫ᴹ-map {Y} {Z} G (densPre {Y} U v) h)))

  GU1 : ∫ᴹ {Z} GU (constW {Z} 1#) ≈ 1#
  GU1 = trans (∫ᴹ-map {Y} {Z} G U (constW {Z} 1#)) U1

  k-int : KLInt {Z} GU u
  k-int = KLInt-fin {Z} GU u (SubSemiring.Is-resp finite (sym GU1) Is-1)

  result : ∀ (i : KLInt {Y} U v) (j : KLInt {Y} H w′) (l : KLInt {Y} H t) →
    KL {Y} H t l ≤∞ (KL {Y} U v i +∞ KL {Y} H w′ j)
  result i j l = go (lem₁ (Bnd (I (lP u′))))
    where
    Pt Nt Pu Nu Pv Nv Pw Nw : _
    Pt = I (lP t)
    Nt = I (lN t)
    Pu = I (lP u′)
    Nu = I (lN u′)
    Pv = I (lP v)
    Nv = I (lN v)
    Pw = I (lP w′)
    Nw = I (lN w′)

    -- the parts of the three divergences
    qP : ∫ᴹ {Y} (densPre {Y} H t) (lP t) ≈ Pt
    qP = et (lP t)
    qN : ∫ᴹ {Y} (densPre {Y} H t) (lN t) ≈ Nt
    qN = et (lN t)
    vP : ∫ᴹ {Y} (densPre {Y} U v) (lP v) ≈ Pv
    vP = ev (lP v)
    vN : ∫ᴹ {Y} (densPre {Y} U v) (lN v) ≈ Nv
    vN = ev (lN v)
    wP : ∫ᴹ {Y} (densPre {Y} H w′) (lP w′) ≈ Pw
    wP = trans (ew (lP w′)) (sym (image (_∘H_ S logPH w)))
    wN : ∫ᴹ {Y} (densPre {Y} H w′) (lN w′) ≈ Nw
    wN = trans (ew (lN w′)) (sym (image (_∘H_ S logNH w)))

    finish : ∀ k → Bnd k → Pt + (Nv + Nw) + k ≤ (Pv + Pw) + Nt + k →
      KL {Y} H t l ≤∞ (KL {Y} U v i +∞ KL {Y} H w′ j)
    finish k fk h = mk≤∞ k fk (≤-trans (≤-reflexive (+-cong (+-cong qP (+-cong vN wN)) refl))
      (≤-trans h (≤-reflexive (sym (+-cong (+-cong (+-cong vP wP) qN) refl)))))

    go : Bnd Pu ⊎ (Bnd Pu → ⊥) → KL {Y} H t l ≤∞ (KL {Y} U v i +∞ KL {Y} H w′ j)
    go (inj₁ fu) = finish 0# Is-0 (+-mono (cancel≤ {Pu} fu le) (≤-reflexive refl))
      where
      -- Gibbs' inequality for R and U
      gibbs : Nu ≤ Pu
      gibbs = nonneg (KL-nonneg {Z} GU u k-int GU1 (trans (∫ᴹ-cong {Z} GU {u} {mulH {Z} u (constW {Z} 1#)}
          (λ _ → sym (*-identityʳ _))) (trans (sym (∫-dens {Z} GU u (constW {Z} 1#))) (trans (push (constW {Z} 1#)) P1))))
        where
        nonneg : _ → Nu ≤ Pu
        nonneg (mk≤∞ c fc le′) = cancel≤ {c} fc (≤-trans (≤-reflexive (trans (+-comm c Nu)
            (sym (+-cong (trans (+-identityˡ _) (push (_∘H_ S logNH u))) refl))))
          (≤-trans le′ (≤-reflexive (trans (+-cong (trans (+-identityʳ _) (push (_∘H_ S logPH u))) refl)
            (+-comm Pu c)))))
      le : Pu + (Pt + (Nv + Nw)) ≤ Pu + ((Pv + Pw) + Nt)
      le = ≤-trans (≤-reflexive (solve 4 (λ p t n m → p :+ (t :+ (n :+ m)) := t :+ p :+ n :+ m) refl Pu Pt Nv Nw))
        (≤-trans main (≤-trans (+-mono (+-mono (+-mono (≤-reflexive refl) gibbs) (≤-reflexive refl)) (≤-reflexive refl))
          (≤-reflexive (solve 5 (λ n p v w o → n :+ p :+ v :+ w := p :+ ((v :+ w) :+ n)) refl Nt Pu Pv Pw 0#))))
    -- KL (P ‖ U) is infinite
    go (inj₂ nu) = infinite (processing {Y} {Z} G U v u U1 v1 image-dens i k-int)
      where
      infinite : KL {Z} GU u k-int ≤∞ KL {Y} U v i → KL {Y} H t l ≤∞ (KL {Y} U v i +∞ KL {Y} H w′ j)
      infinite (mk≤∞ c fc le′) = finish 0# Is-0 (top-ge (top-sum (top-sum (top-sum Pv∞ Pw) Nt) 0#) _)
        where
        Zp : ∫ᴹ {Z} (densPre {Z} GU u) (_∘H_ S logPH u) ≈ infC
        Zp = trans (push (_∘H_ S logPH u)) (not-bnd-top Pu nu)
        big : (∫ᴹ {Y} (densPre {Y} U v) (lP v) + ∫ᴹ {Z} (densPre {Z} GU u) (_∘H_ S logNH u)) + c ≈ infC
        big = ≤-antisym (mk⊑ (λ _ _ → tt)) (≤-trans (≤-reflexive (sym (top-sum (top-sum Zp
          (∫ᴹ {Y} (densPre {Y} U v) (lN v))) c))) le′)
        Pv∞ : Pv ≈ infC
        Pv∞ = trans (sym vP) (sum-top-bnd (Sg∞.neg∞-fin (KL {Z} GU u k-int)) (sum-top-bnd fc big))

new-head : NewHead
new-head {Y} {Z} G P R H U P1 _ U1 same v ev u eu w ew t et i j l =
  Head.result {Y} {Z} G P R H U P1 U1 same v ev u eu w ew t et i j l
