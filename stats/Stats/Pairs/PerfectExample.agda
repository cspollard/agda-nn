{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of a perfect optimum (Stats.Pairs.PerfectStatements)
-- can be met, with data that depend on θ.
--
--   Θ           two points; the prior is δ_true + δ_false
--   data        x ∈ [0, ∞] with density e^{η(θ) t(x) − A(θ)} against the
--               uniform measure ν on [0, 1), where t x = min (x, 1),
--               η(true) = 0, η(false) = 1 and A = log ∫ e^{η t} dν:
--               uniform against truncated exponential (normalised)
--   embedder    tω = t, the statistic itself; its image is [0, 1]
--   head        q z θ = η(θ) z − 2 A(θ), the exact head
--   data sets   pairs (M = 2); the law is the marginal law of the data,
--               of total mass 2 as the prior's is
--
--   normalised  e^{η t − A} has ν-integral 1 at both θ
--   regular     the image of tω contains a box and fills it
--   support     the law has full support on pairs
--   loss-zero   the loss 0 is the divergence of the two posteriors at
--               every pair
--   example     every hypothesis of PerfectPairs holds, and hence its
--               conclusion: tω is sufficient at every size
--
-- What it does not show: that training reaches such a head (the head is
-- chosen exact), nor anything about a head whose loss is not 0.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.PerfectExample (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; mk⊑; module _⊑_; module Cut)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.LowerRealsMin using (_⊓_)
open import QBS.Analysis.LowerRealsNear using (BndQ; module Near)
open import QBS.Analysis.Meas using (module Meas)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (<-irrefl; <-trans; ≃-refl)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Half using (module Half)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.HalfLine using (module HalfLine)
open import QBS.Continuous.Intervals using (module Intervals)
open import QBS.Continuous.LebesgueDyadic using (module LebesgueDyadic)
open import QBS.Continuous.LebesgueDyadicAlg using (module LebesgueDyadicAlg)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Bnd; finite; signedRing; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; mk≃)
open Sg
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; sym; trans; +-cong; *-cong; *-comm; *-identityˡ; *-identityʳ;
  +-identityˡ; +-identityʳ; +-comm; zeroˡ; zeroʳ; distribʳ; distribˡ; +-mono; *-mono; ≤-trans; ≤-reflexive; ≤-antisym;
  0-least; ≤-+ʳ; commutativeSemiring)
  renaming (_+_ to _⊕_; _*_ to _·_; refl to ≈refl)
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
private module R = CommutativeRing signedRing
open SgLinAlg signedRing using (Vec)
open ExpFamAlg signedRing using (scaleA)
open Arch (lowerRealsArch (lemOf lem₁)) using (arch; half) renaming (half+half to hh)
open Near (lemOf lem₁) using (cancel-bnd-⊑)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ; ∫ᴹ-cong)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteNorm (lemOf lem₁) using (massP; inv-unique; ∫-normPre)
open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
open Product (lemOf lem₁) using (prodPre; ∫-rect; cmul)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open Monus lem₁ using (monus; monus-add)
open MonusAlg lem₁ using (cut-total)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open LebesgueDyadicAlg (lemOf lem₁) using (natE≈nat; natE-mono)
open import QBS.Analysis.Exp using (module Exp)
open Exp A using (natE)
open Intervals (lemOf lem₁) using (dy; χI; InIv; χIv-in; χIv-out)
open HalfLine lem₁ using (lebPre)
open LebesgueDyadic lem₁ using (leb-χI)
open Half A half hh using (hp; hp-zero; hp-double)
open Meas (lemOf lem₁) using (Meas-⊓; Meas-const)
open SignedTest lem₁ using (SgT; FinT; FinTs; _+T_; -T_; _*T_; _∘T_)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong; expC-add; expW-fin)
open ExpFamilyPost lem₁ using (module Posteriors)
open SignedLog lem₁ using (PosQ; PosQ-mul; logP; logP-ge; logP-fin; PosQ-one)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-intro; ≤S-cancel; ≤S-stable; 0<1S)
open HeadsStatements lem₁ using (Seen)
open PosteriorContrast lem₁ using (pairPrior)
open BoolOn S using (BoolQ; trueQ; falseQ; ifQ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (≤-respˡ-≈)
open _⊑_ using (ap)
open Hom using (map)

open import QBS.Analysis.ExpLower using (expC; 1+≤expC; expC-zero)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+])
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L using (∣∣≤-intro; ∣∣-cong; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; :-_; _:*_; _:=_; con)
import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring as N

open import Stats.Pairs.Affine lem₁ using (FillsBox; _≤1/_; fills⇒contains; fills⇒joined)
open import Stats.Pairs.CorollaryStatements lem₁ using (Regular)
open import Stats.Pairs.ProperPriors lem₁ using (pair-proper)
open import Stats.Pairs.Theorem lem₁ using (two)
open import Stats.Pairs.AlmostStatements lem₁
open import Stats.Pairs.PerfectStatements lem₁
open import Stats.Pairs.Perfect lem₁ using (right-zero; perfect-pairs)
open import Stats.Pairs.PerfectLaw lem₁ using (law-support)

private
  -- the field's x ≤ y is ¬ (y < x)
  up≤ : ∀ {x y : Sg} → x ≤S y → y <S x → ⊥
  up≤ le lt = lt le

  e^ : Cut → Cut
  e^ = expC (lemOf lem₁)

  Point : Set₁
  Point = Setoid.Carrier (QBS.Carrier WQ)

------------------------------------------------------------------------
-- The statistic t x = min (x, 1), and the base measure

clamp : Cut → Cut
clamp x = x ⊓ 1#

private
  clamp≤1 : ∀ x → clamp x ≤ 1#
  clamp≤1 x = mk⊑ (λ _ m → proj₂ m)

  clamp≤ : ∀ x → clamp x ≤ x
  clamp≤ x = mk⊑ (λ _ m → proj₁ m)

  clamp-glb : ∀ {a x : Cut} → a ≤ x → a ≤ 1# → a ≤ clamp x
  clamp-glb f g = mk⊑ (λ q m → ap f q m , ap g q m)

  clamp-id : ∀ x → x ≤ 1# → clamp x ≈ x
  clamp-id x le = ≤-antisym (clamp≤ x) (clamp-glb (≤-reflexive ≈refl) le)

  clamp-cong : ∀ {x y : Cut} → x ≈ y → clamp x ≈ clamp y
  clamp-cong {x} {y} e = ≤-antisym (clamp-glb (≤-trans (clamp≤ x) (≤-reflexive e)) (clamp≤1 x))
    (clamp-glb (≤-trans (clamp≤ y) (≤-reflexive (sym e))) (clamp≤1 y))

  clamp-bnd : ∀ x → Bnd (clamp x)
  clamp-bnd x = proj₁ Is-1 , ≤-trans (clamp≤1 x) (proj₂ Is-1)

clampH : Hom S WQ WQ
clampH = record
  { map = record { to = clamp ; cong = clamp-cong }
  ; map-random = λ mα → Meas-⊓ mα (Meas-const 1#)
  }

t : Point → Vec 1
t x _ = record { pos = clamp x ; neg = 0# ; pos-fin = clamp-bnd x ; neg-fin = Is-0 }

tT : SgT WQ
tT = clampH , constW {WQ} 0#

finT : FinT tT
finT x = clamp-bnd x , Is-0

ν : C.Pre (XW WQ)
ν = reweightPre {WQ} (χI 0 0) lebPre

------------------------------------------------------------------------
-- Dyadic intervals

private
  cells : ℕ → ℕ
  cells zero    = 1
  cells (suc n) = cells n ℕ.+ cells n

  cells-suc : ∀ n → Σ[ K ∈ ℕ ] cells n ≡ suc K
  cells-suc zero = 0 , ≡.refl
  cells-suc (suc n) = let K , e = cells-suc n in K ℕ.+ suc K , ≡.cong₂ ℕ._+_ e e

  natE-suc : ∀ k → natE (suc k) ≈ 1# ⊕ natE k
  natE-suc k = +-comm (natE k) 1#

  dy-zero : ∀ n → dy n 0 ≈ 0#
  dy-zero n = trans (*-cong (natE≈nat 0) ≈refl) (zeroˡ (hp n))

  dy-suc : ∀ n k → dy n (suc k) ≈ dy n k ⊕ hp n
  dy-suc n k = trans (*-cong (natE-suc k) ≈refl) (trans (distribʳ (hp n) 1# _)
    (trans (+-cong (*-identityˡ (hp n)) ≈refl) (+-comm (hp n) (dy n k))))

  dy-cells : ∀ n → dy n (cells n) ≈ 1#
  dy-cells n = trans (*-cong (natE≈nat (cells n)) ≈refl) (go n)
    where
    go : ∀ n → Bounded.nat A (cells n) · hp n ≈ 1#
    go zero = trans (*-cong (+-identityʳ 1#) hp-zero) (*-identityˡ 1#)
    go (suc n) = trans (*-cong (Bounded.nat-+ A (cells n) (cells n)) ≈refl)
      (trans (distribʳ (hp (suc n)) _ _) (trans (sym (distribˡ _ (hp (suc n)) (hp (suc n))))
        (trans (*-cong ≈refl (hp-double n)) (go n))))

  dy≤1 : ∀ n k → k ℕ.≤ cells n → dy n k ≤ 1#
  dy≤1 n k le = ≤-trans (≤-trans (≤-reflexive (*-comm _ _)) (≤-trans (*-mono (hp n) (natE-mono le))
    (≤-reflexive (*-comm _ _)))) (≤-reflexive (dy-cells n))

  -- the cell of a point of [0, 1]
  find : ∀ n (s : Cut) K → s ≤ dy n (suc K) → Σ[ k ∈ ℕ ] (k ℕ.≤ K × (dy n k ≤ s) × (s ≤ dy n (suc k)))
  find n s zero le = 0 , z≤n , ≤-trans (≤-reflexive (dy-zero n)) 0-least , le
  find n s (suc K) le = split (cut-total s (dy n (suc K)))
    where
    split : (s ≤ dy n (suc K)) ⊎ (dy n (suc K) ≤ s) →
            Σ[ k ∈ ℕ ] (k ℕ.≤ suc K × (dy n k ≤ s) × (s ≤ dy n (suc k)))
    split (inj₁ below) = let k , k≤ , lo , up = find n s K below in k , ℕP.m≤n⇒m≤1+n k≤ , lo , up
    split (inj₂ above) = suc K , ℕP.≤-refl , above , le

  cell : ∀ n (s : Cut) → s ≤ 1# → Σ[ k ∈ ℕ ] (suc k ℕ.≤ cells n × (dy n k ≤ s) × (s ≤ dy n (suc k)))
  cell n s le =
    let K , e = cells-suc n
        k , k≤ , lo , up = find n s K (≤-trans le (≤-reflexive (trans (sym (dy-cells n))
                             (≡.subst (λ c → dy n (cells n) ≈ dy n c) e ≈refl))))
    in k , ≡.subst (suc k ℕ.≤_) (≡.sym e) (s≤s k≤) , lo , up

  ¬pos-0 : PosQ 0# → ⊥
  ¬pos-0 (q , 0<q , q<0) = <-irrefl ≃-refl (<-trans 0<q q<0)

  pos-hp : ∀ n → PosQ (hp n)
  pos-hp n = decide (lemOf lem₁ (PosQ (hp n)))
    where
    decide : PosQ (hp n) ⊎ (PosQ (hp n) → ⊥) → PosQ (hp n)
    decide (inj₁ p) = p
    decide (inj₂ np) = ⊥-elim (¬pos-0 (let q , 0<q , m = PosQ-one in
      q , 0<q , ap (≤-trans (≤-reflexive (sym (dy-cells n))) (≤-trans (*-mono _ (nonpos (hp n) np))
        (≤-reflexive (zeroʳ _)))) q m))
      where open import QBS.Continuous.XLog using (module XLog)
            open XLog lem₁ using (nonpos)

  -- a cell inside [0, 1]: its membership and its ν-measure
  inside : ∀ n k → suc k ℕ.≤ cells n → ∀ y → InIv (dy n k) (dy n (suc k)) y → (dy n k ≤ y) × (y ≤ dy n (suc k))
  inside n k _ y (ge , not) = mk⊑ ge , split (cut-total y (dy n (suc k)))
    where
    split : (y ≤ dy n (suc k)) ⊎ (dy n (suc k) ≤ y) → y ≤ dy n (suc k)
    split (inj₁ le) = le
    split (inj₂ ge′) = ⊥-elim (not (ap ge′))

  χ-in : ∀ n k y → PosQ (map (χI n k) ⟨$⟩ y) → InIv (dy n k) (dy n (suc k)) y
  χ-in n k y p = decide (lemOf lem₁ (InIv (dy n k) (dy n (suc k)) y))
    where
    decide : InIv (dy n k) (dy n (suc k)) y ⊎ (InIv (dy n k) (dy n (suc k)) y → ⊥) →
             InIv (dy n k) (dy n (suc k)) y
    decide (inj₁ i) = i
    decide (inj₂ no) = ⊥-elim (¬pos-0 (let q , 0<q , m = p in
      q , 0<q , ap (≤-reflexive (χIv-out (dy n k) (dy n (suc k)) y no)) q m))

  χ-mass : ∀ n k → suc k ℕ.≤ cells n → ∫ᴹ {WQ} ν (χI n k) ≈ hp n
  χ-mass n k le = trans (∫ᴹ-reweight {WQ} (χI 0 0) lebPre (χI n k))
    (trans (∫ᴹ-cong {WQ} lebPre {mulH {WQ} (χI 0 0) (χI n k)} {χI n k} pt) (leb-χI n k))
    where
    pt : ∀ y → (map (χI 0 0) ⟨$⟩ y) · (map (χI n k) ⟨$⟩ y) ≈ (map (χI n k) ⟨$⟩ y)
    pt y = decide (lemOf lem₁ (InIv (dy n k) (dy n (suc k)) y))
      where
      decide : InIv (dy n k) (dy n (suc k)) y ⊎ (InIv (dy n k) (dy n (suc k)) y → ⊥) →
               (map (χI 0 0) ⟨$⟩ y) · (map (χI n k) ⟨$⟩ y) ≈ (map (χI n k) ⟨$⟩ y)
      decide (inj₂ no) = let z = χIv-out (dy n k) (dy n (suc k)) y no in
        trans (*-cong ≈refl z) (trans (zeroʳ _) (sym z))
      decide (inj₁ i@(_ , not)) = trans (*-cong (χIv-in (dy 0 0) (dy 0 1) y unit) ≈refl)
        (*-identityˡ _)
        where
        one : dy 0 1 ≈ 1#
        one = dy-cells 0
        unit : InIv (dy 0 0) (dy 0 1) y
        unit = ap {dy 0 0} {y} (≤-trans (≤-reflexive (dy-zero 0)) 0-least) ,
          (λ ge → not (ap {dy n (suc k)} {y} (≤-trans (dy≤1 n (suc k) le) (≤-trans (≤-reflexive (sym one)) (mk⊑ ge)))))

------------------------------------------------------------------------
-- The model

η : Fin 1 → SgT BoolQ
η _ = ifQ {WQ} 0# 1# , constW {BoolQ} 0#

finη : FinTs η
finη _ (inj₁ _) = Is-0 , Is-0
finη _ (inj₂ _) = Is-1 , Is-0

private
  eT : Hom S WQ WQ
  eT = expWT tT

  -- the normaliser ∫ e^t dν of the second density
  Z : Cut
  Z = ∫ᴹ {WQ} ν eT

  ν-mass : ∫ᴹ {WQ} ν (constW {WQ} 1#) ≈ 1#
  ν-mass = trans (∫ᴹ-reweight {WQ} (χI 0 0) lebPre (constW {WQ} 1#))
    (trans (∫ᴹ-cong {WQ} lebPre {mulH {WQ} (χI 0 0) (constW {WQ} 1#)} {χI 0 0} (λ _ → *-identityʳ _))
      (trans (leb-χI 0 0) hp-zero))

  negExp-0 : ∀ x → (map eT ⟨$⟩ x) ≈ e^ (clamp x)
  negExp-0 x = trans (*-cong ≈refl n0) (*-identityʳ _)
    where
    open import QBS.Analysis.NegExp using (module NegExp)
    n0 = trans (sym (*-identityˡ _)) (trans (*-cong (sym (expC-zero (lemOf lem₁))) ≈refl) expW-0)

  one≤e : ∀ x → 1# ≤ (map eT ⟨$⟩ x)
  one≤e x = ≤-trans (≤-+ʳ {1#} {clamp x}) (≤-trans (1+≤expC (lemOf lem₁) (clamp x)) (≤-reflexive (sym (negExp-0 x))))

  e≤e1 : ∀ x → (map eT ⟨$⟩ x) ≤ e^ 1#
  e≤e1 x = ≤-trans (≤-reflexive (trans (negExp-0 x) (sym (*-identityʳ _))))
    (≤-trans (*-mono (e^ (clamp x)) (≤-trans (≤-+ʳ {1#} {d}) (1+≤expC (lemOf lem₁) d)))
      (≤-reflexive (trans (sym (expC-add (clamp x) d))
        (expC-cong′ (monus-add 1# (clamp x) (clamp-bnd x) (clamp≤1 x))))))
    where
    d = monus 1# (clamp x)
    open import QBS.Analysis.ExpLower using () renaming (expC-cong to expC-cong′′)
    expC-cong′ : ∀ {a b : Cut} → a ≈ b → e^ a ≈ e^ b
    expC-cong′ = expC-cong′′ (lemOf lem₁)

  1≤Z : 1# ≤ Z
  1≤Z = ≤-trans (≤-reflexive (sym ν-mass)) (∫ᴹ-monoX ν {constW {WQ} 1#} {eT} one≤e)

  bndZ : BndQ Z
  bndZ = bnd-rat Z (let b , le = e1 in b ,
    ≤-trans (∫ᴹ-monoX ν {eT} {constW {WQ} (e^ 1#)} e≤e1)
      (≤-trans (≤-reflexive (trans (∫ᴹ-cong {WQ} ν {constW {WQ} (e^ 1#)} {mulH {WQ} (constW {WQ} (e^ 1#)) (constW {WQ} 1#)}
                                      (λ _ → sym (*-identityʳ _)))
          (trans (cmul ν (e^ 1#) (constW {WQ} 1#)) (trans (*-cong ≈refl ν-mass) (*-identityʳ _))))) le))
    where
    e1 : Bnd (e^ 1#)
    e1 = let b , le = expW-fin 1S in b ,
      ≤-trans (≤-reflexive (sym (trans (*-cong ≈refl (trans (sym (*-identityˡ _))
        (trans (*-cong (sym (expC-zero (lemOf lem₁))) ≈refl) expW-0))) (*-identityʳ _)))) le

  logZ : Cut
  logZ = logP Z

  logZ-bnd : Bnd logZ
  logZ-bnd = logP-fin Z bndZ

A-stat : SgT BoolQ
A-stat = ifQ {WQ} 0# logZ , constW {BoolQ} 0#

finA : FinT A-stat
finA (inj₁ _) = Is-0 , Is-0
finA (inj₂ _) = logZ-bnd , Is-0

private
  Pr : C.Pre (XW BoolQ)
  Pr = pairPrior {BoolQ} trueQ falseQ

  module P = Posteriors {BoolQ} Pr η A-stat finη finA

-- the exact head
q : Vec 1 → SgT BoolQ
q z = P.priorTest (z , 2)

finq : ∀ z → FinT (q z)
finq z = P.priorTest-fin (z , 2)

------------------------------------------------------------------------
-- The data are a normalised family

-- the log-density of one datum, jointly in (θ , x)
draw : SgT (_×Q_ S BoolQ WQ)
draw = ((η zero ∘T fstQ S) *T (tT ∘T sndQ S)) +T (-T (A-stat ∘T fstQ S))

fin-draw : FinT draw
fin-draw (θ , x) =
  Is-+ (Is-+ (Is-* (proj₁ (finη zero θ)) (clamp-bnd x)) (Is-* (proj₂ (finη zero θ)) Is-0)) (proj₂ (finA θ)) ,
  Is-+ (Is-+ (Is-* (proj₁ (finη zero θ)) Is-0) (Is-* (proj₂ (finη zero θ)) (clamp-bnd x))) (proj₁ (finA θ))

private
  draw-at : ∀ θ x → atSg draw fin-draw (θ , x) ≃ atSg (P.drawTest (t x)) (P.drawTest-fin (t x)) θ
  draw-at θ x = R.trans split (R.sym (P.drawTest-at (t x) θ))
    where
    e a s : Sg
    e = P.ηAt θ zero
    a = P.AAt θ
    s = t x zero
    split : atSg draw fin-draw (θ , x) ≃ ((s *S e) +S 0S) +S (-S a)
    split = R.trans (mk≃ 0# Is-0 ≈refl {- atSg draw = e s − a -})
      (R.+-cong {(e *S s)} {(s *S e) +S 0S} {(-S a)} {(-S a)}
        (R.trans (R.*-comm e s) (R.sym (R.+-identityʳ (s *S e)))) R.refl)

normalised : ∀ θ → ∫ᴹ {WQ} ν (fixH {BoolQ} {WQ} θ (expWT draw)) ≈ 1#
normalised (inj₁ u) = trans (∫ᴹ-cong {WQ} ν {fixH {BoolQ} {WQ} (inj₁ u) (expWT draw)} {constW {WQ} 1#} pt) ν-mass
  where
  pt : ∀ x → expW (atSg draw fin-draw (inj₁ u , x)) ≈ 1#
  pt x = trans (expW-cong {atSg draw fin-draw (inj₁ u , x)} {0S}
    (R.trans (mk≃ 0# Is-0 ≈refl) (R.trans (R.+-cong (R.zeroˡ (t x zero)) R.refl) (R.-‿inverseʳ 0S)))) expW-0
normalised (inj₂ u) =
  trans (∫ᴹ-cong {WQ} ν {fixH {BoolQ} {WQ} (inj₂ u) (expWT draw)} {mulH {WQ} (constW {WQ} (expW (-S a))) eT} pt)
    (trans (cmul ν (expW (-S a)) eT) (trans (*-cong ≈refl (sym expW-a)) inverse))
  where
  a : Sg
  a = P.AAt (inj₂ u)

  expW-a : expW a ≈ Z
  expW-a = trans (*-cong ≈refl (trans (sym (*-identityˡ _)) (trans (*-cong (sym (expC-zero (lemOf lem₁))) ≈refl) expW-0)))
    (trans (*-identityʳ _) (logP-ge Z 1≤Z bndZ))

  inverse : expW (-S a) · expW a ≈ 1#
  inverse = trans (sym (expW-+ (-S a) a)) (trans (expW-cong {(-S a) +S a} {0S} (R.-‿inverseˡ a)) expW-0)

  pt : ∀ x → expW (atSg draw fin-draw (inj₂ u , x)) ≈ expW (-S a) · (map eT ⟨$⟩ x)
  pt x = trans (expW-cong {atSg draw fin-draw (inj₂ u , x)} {(-S a) +S s}
      (R.trans (mk≃ 0# Is-0 ≈refl) (R.trans (R.+-cong (R.*-identityˡ s) R.refl) (R.+-comm s (-S a)))))
    (expW-+ (-S a) s)
    where
    s : Sg
    s = t x zero

------------------------------------------------------------------------
-- Pairs of data

𝒳 : QBS S
𝒳 = _×Q_ S WQ WQ

sets : Setoid.Carrier (QBS.Carrier 𝒳) → Fin 2 → Point
sets x = two (proj₁ x) (proj₂ x)

ν² : C.Pre (XW 𝒳)
ν² = prodPre {WQ} {WQ} ν ν

private
  x₁ x₂ : Hom S (_×Q_ S BoolQ 𝒳) (_×Q_ S BoolQ WQ)
  x₁ = pairQ S (fstQ S) (_∘H_ S (fstQ S) (sndQ S))
  x₂ = pairQ S (fstQ S) (_∘H_ S (sndQ S) (sndQ S))

-- the log-likelihood of a pair, jointly in (θ , x); it is also the head's log-weight
ℓ : SgT (_×Q_ S BoolQ 𝒳)
ℓ = (draw ∘T x₁) +T (draw ∘T x₂)

finℓ : FinT ℓ
finℓ y = Is-+ (proj₁ (fin-draw (map x₁ ⟨$⟩ y))) (proj₁ (fin-draw (map x₂ ⟨$⟩ y))) ,
         Is-+ (proj₂ (fin-draw (map x₁ ⟨$⟩ y))) (proj₂ (fin-draw (map x₂ ⟨$⟩ y)))

private
  truth : (Fin 2 → Point) → Hom S BoolQ WQ
  truth xs = trueWeight {BoolQ} η A-stat finη finA t t 2 q finq Pr xs

  head : (Fin 2 → Point) → Hom S BoolQ WQ
  head xs = headWeight {BoolQ} η A-stat finη finA t t 2 q finq (pool {BoolQ} η A-stat finη finA t t 2 q finq xs)

  -- the exact head has the likelihood as its weight
  head≈truth : ∀ xs θ → (map (head xs) ⟨$⟩ θ) ≈ (map (truth xs) ⟨$⟩ θ)
  head≈truth xs θ = sym (P.likData-factor (λ i → t (xs i)) θ)

likely : LogLikelihood {BoolQ} η A-stat finη finA t t 2 q finq 𝒳 sets ν² ℓ ℓ finℓ finℓ Pr
likely θ x = trans (expW-cong {atSg ℓ finℓ (θ , x)} {atSg draw fin-draw (θ , proj₁ x) +S atSg draw fin-draw (θ , proj₂ x)}
      (mk≃ 0# Is-0 ≈refl))
  (trans (expW-+ (atSg draw fin-draw (θ , proj₁ x)) (atSg draw fin-draw (θ , proj₂ x)))
    (*-cong (one (proj₁ x)) (trans (one (proj₂ x)) (sym (*-identityʳ _)))))
  where
  one : ∀ y → expW (atSg draw fin-draw (θ , y)) ≈ (map (expWT (P.drawTest (t y))) ⟨$⟩ θ)
  one y = expW-cong {atSg draw fin-draw (θ , y)} {atSg (P.drawTest (t y)) (P.drawTest-fin (t y)) θ} (draw-at θ y)

head-log : HeadLogWeight {BoolQ} η A-stat finη finA t t 2 q finq 𝒳 sets ν² ℓ ℓ finℓ finℓ
head-log θ x = trans (likely θ x) (sym (head≈truth (sets x) θ))

------------------------------------------------------------------------
-- The hypotheses

private
  Θ-two : ∀ θ → Setoid._≈_ (QBS.Carrier BoolQ) θ trueQ ⊎ Setoid._≈_ (QBS.Carrier BoolQ) θ falseQ
  Θ-two (inj₁ _) = inj₁ (Setoid.refl (QBS.Carrier BoolQ) {trueQ})
  Θ-two (inj₂ _) = inj₂ (Setoid.refl (QBS.Carrier BoolQ) {falseQ})

  proper = pair-proper {BoolQ} η A-stat finη finA t trueQ falseQ Θ-two 2

  same-mass : ∀ xs → massP {BoolQ} (reweightPre {BoolQ} (head xs) Pr) ≈ massP {BoolQ} (reweightPre {BoolQ} (truth xs) Pr)
  same-mass xs = trans (∫ᴹ-reweight {BoolQ} (head xs) Pr (constW {BoolQ} 1#))
    (trans (∫ᴹ-cong {BoolQ} Pr {mulH {BoolQ} (head xs) (constW {BoolQ} 1#)}
              {mulH {BoolQ} (truth xs) (constW {BoolQ} 1#)} (λ θ → *-cong (head≈truth xs θ) ≈refl))
      (sym (∫ᴹ-reweight {BoolQ} (truth xs) Pr (constW {BoolQ} 1#))))

posteriors : ∀ x → Posteriors {BoolQ} η A-stat finη finA t t 2 q finq Pr (sets x)
posteriors x =
  let n , inv = proj₁ proper (sets x)
  in (n , trans (*-cong (same-mass (sets x)) ≈refl) inv) , (n , inv)

private
  seen-cong : ∀ (v v′ w w′ : Hom S BoolQ WQ) → (∀ θ → (map v ⟨$⟩ θ) ≈ (map v′ ⟨$⟩ θ)) →
    (∀ θ → (map w ⟨$⟩ θ) ≈ (map w′ ⟨$⟩ θ)) → ∀ θ → Seen {BoolQ} Pr v w θ → Seen {BoolQ} Pr v′ w′ θ
  seen-cong v v′ w w′ ev ew θ seen a b₀ b in-v not-w lt =
    let U , le , near , charged = seen a b₀ b (ap (proj₂ (ev θ)) a in-v) (λ m → not-w (ap (proj₁ (ew θ)) b₀ m)) lt
    in U , le , (λ y p → ap (proj₁ (ev y)) a (proj₁ (near y p)) ,
                         (λ m → proj₂ (near y p) (ap (proj₂ (ew y)) b m))) , charged

sees : ∀ x θ → Seen {BoolQ} Pr (head (sets x)) (truth (sets x)) θ × Seen {BoolQ} Pr (truth (sets x)) (head (sets x)) θ
sees x θ =
  let all = proj₂ proper (sets x) (sets x) θ
      h≈ = head≈truth (sets x)
  in seen-cong v (head (sets x)) v v (λ θ′ → sym (h≈ θ′)) (λ _ → ≈refl) θ all ,
     seen-cong v v v (head (sets x)) (λ _ → ≈refl) (λ θ′ → sym (h≈ θ′)) θ all
  where v = truth (sets x)

right : ∀ x → RightAt {BoolQ} η A-stat finη finA t t 2 q finq Pr (sets x)
right x m m′ hm hm′ f = trans (∫-normPre {BoolQ} (reweightPre {BoolQ} (head (sets x)) Pr) m hm f)
  (trans (*-cong (inv-unique {massP {BoolQ} (reweightPre {BoolQ} (truth (sets x)) Pr)}
                    (trans (*-cong (sym (same-mass (sets x))) ≈refl) hm) hm′)
                 (trans (∫ᴹ-reweight {BoolQ} (head (sets x)) Pr f)
                   (trans (∫ᴹ-cong {BoolQ} Pr {mulH {BoolQ} (head (sets x)) f} {mulH {BoolQ} (truth (sets x)) f}
                             (λ θ → *-cong (head≈truth (sets x) θ) ≈refl))
                     (sym (∫ᴹ-reweight {BoolQ} (truth (sets x)) Pr f)))))
    (sym (∫-normPre {BoolQ} (reweightPre {BoolQ} (truth (sets x)) Pr) m′ hm′ f)))

loss-zero : LossIsKL {BoolQ} η A-stat finη finA t t 2 q finq 𝒳 sets (constW {𝒳} 0#) Pr
loss-zero x = right-zero {BoolQ} η A-stat finη finA t t 2 q finq Pr (sets x) (posteriors x) (right x)

regular : Regular t
regular = (λ _ → 0S) , (λ _ → 1S) , (λ _ → 0<1S) , fills⇒contains t box , fills⇒joined t box
  where
  in-box : ∀ x i → t x i ∈[ 0S , 1S ]
  in-box x i = mk∈ (up≤ (≤S-intro (≤-trans (≤-reflexive (+-identityˡ 0#)) 0-least)))
                   (up≤ (≤S-intro (≤-trans (≤-reflexive (+-identityʳ _)) (≤-trans (clamp≤1 x)
                      (≤-reflexive (sym (+-identityʳ 1#)))))))

  section : Vec 1 → Point
  section y = monus (pos (y zero)) (neg (y zero))

  attains : ∀ y → (∀ i → y i ∈[ 0S , 1S ]) → ∀ i → t (section y) i ≃ y i
  attains y h zero = mk≃ 0# Is-0 (+-cong (trans (+-cong (clamp-id d d≤1) ≈refl)
      (trans (+-comm d n) (trans n+d (sym (+-identityʳ p))))) ≈refl)
    where
    p = pos (y zero)
    n = neg (y zero)
    d = monus p n
    n≤p : n ≤ p
    n≤p = ≤-trans (≤-reflexive (sym (+-identityˡ n)))
      (≤-trans (≤S-cancel (≤S-stable (_∈[_,_].lo (h zero)))) (≤-reflexive (+-identityʳ p)))
    p≤ : p ≤ 1# ⊕ n
    p≤ = ≤-trans (≤-reflexive (sym (+-identityʳ p)))
      (≤-trans (≤S-cancel (≤S-stable (_∈[_,_].hi (h zero)))) (≤-reflexive ≈refl))
    n+d : n ⊕ d ≈ p
    n+d = monus-add p n (neg-fin (y zero)) n≤p
    d≤1 : d ≤ 1#
    d≤1 = cancel-bnd-⊑ {n} (bnd-rat n (neg-fin (y zero)))
      (≤-trans (≤-reflexive n+d) (≤-trans p≤ (≤-reflexive (+-comm 1# n))))

  box : FillsBox t (λ _ → 0S) (λ _ → 1S)
  box = record { in-box = in-box ; section = section ; attains = attains }

continuous : HeadContinuous q finq
continuous θ z n = n , λ z′ near → bound z′ (near zero)
  where
  constant : Sg
  constant = scaleA 2 1S *S P.AAt θ

  -- q z′ θ − q z θ = η(θ) (z′ − z)
  difference : ∀ z′ → (atSg (q z′) (finq z′) θ +S (-S atSg (q z) (finq z) θ)) ≃
    ((z′ zero +S (-S z zero)) *S P.ηAt θ zero)
  difference z′ = R.trans (R.+-cong (P.priorTest-at z′ 2 θ) (R.-‿cong (P.priorTest-at z 2 θ)))
    (solve 4 (λ a b e c → ((b :* e :+ con (+ 0)) :+ :- c) :+ :- ((a :* e :+ con (+ 0)) :+ :- c) := (b :+ :- a) :* e)
       R.refl (z zero) (z′ zero) (P.ηAt θ zero) constant)

  small : ∀ θ′ (d : Sg) → d ≤1/ n → (d *S P.ηAt θ′ zero) ≤1/ n
  small (inj₁ u) d _ = ≈0⇒∣∣≤ (R.trans (R.*-cong {d} {d} R.refl (mk≃ 0# Is-0 ≈refl)) (R.zeroʳ d)) (0≤1/[1+] n)
  small (inj₂ u) d h = ≤-respˡ-≈ (∣∣-cong (R.sym (R.trans (R.*-cong {d} {d} R.refl (mk≃ 0# Is-0 ≈refl)) (R.*-identityʳ d)))) h

  bound : ∀ z′ → (z′ zero +S (-S z zero)) ≤1/ n →
    (atSg (q z′) (finq z′) θ +S (-S atSg (q z) (finq z) θ)) ≤1/ n
  bound z′ h = ≤-respˡ-≈ (∣∣-cong (R.sym (difference z′))) (small θ _ h)

support : FullSupport {BoolQ} η A-stat finη finA t t 2 q finq 𝒳 sets ν²
support xs n = U , charged , λ x p → let near = close x p in near , near
  where
  e : Sg
  e = 1/[1+ n ]

  ep em d : Cut
  ep = pos e
  em = neg e
  d = monus ep em

  e-pos : ep ≤ em → ⊥
  e-pos le = 0<1/[1+] n (≤S-intro (≤-trans (≤-reflexive (+-identityʳ ep)) (≤-trans le (≤-reflexive (sym (+-identityˡ em))))))

  em≤ep : em ≤ ep
  em≤ep = split (cut-total ep em)
    where
    split : (ep ≤ em) ⊎ (em ≤ ep) → em ≤ ep
    split (inj₁ le) = ⊥-elim (e-pos le)
    split (inj₂ ge) = ge

  em+d : em ⊕ d ≈ ep
  em+d = monus-add ep em (neg-fin e) em≤ep

  d-pos : d ≤ 0# → ⊥
  d-pos le = e-pos (≤-trans (≤-reflexive (sym em+d))
    (≤-trans (+-mono (≤-reflexive ≈refl) le) (≤-reflexive (+-identityʳ em))))

  -- a dyadic length below 1/(n+1)
  small : Σ[ m ∈ ℕ ] (hp m ≤ d)
  small = decide (lem₁ (Σ[ m ∈ ℕ ] (hp m ≤ d)))
    where
    decide : (Σ[ m ∈ ℕ ] (hp m ≤ d)) ⊎ ((Σ[ m ∈ ℕ ] (hp m ≤ d)) → ⊥) → Σ[ m ∈ ℕ ] (hp m ≤ d)
    decide (inj₁ found) = found
    decide (inj₂ none) = ⊥-elim (d-pos (arch (λ m → ≤-trans (below m (cut-total d (hp m)))
      (≤-reflexive (sym (+-identityˡ (hp m)))))))
      where
      below : ∀ m → (d ≤ hp m) ⊎ (hp m ≤ d) → d ≤ hp m
      below m (inj₁ le) = le
      below m (inj₂ ge) = ⊥-elim (none (m , ge))

  m : ℕ
  m = proj₁ small

  h≤d : hp m ≤ d
  h≤d = proj₂ small

  -- the cells of the two statistics
  s₁ s₂ : Cut
  s₁ = clamp (xs zero)
  s₂ = clamp (xs (suc zero))

  c₁ = cell m s₁ (clamp≤1 (xs zero))
  c₂ = cell m s₂ (clamp≤1 (xs (suc zero)))

  k₁ k₂ : ℕ
  k₁ = proj₁ c₁
  k₂ = proj₁ c₂

  χ₁ χ₂ : Hom S WQ WQ
  χ₁ = χI m k₁
  χ₂ = χI m k₂

  U : Hom S 𝒳 WQ
  U = mulH {𝒳} (_∘H_ S χ₁ (fstQ S)) (_∘H_ S χ₂ (sndQ S))

  charged : PosQ (∫ᴹ {𝒳} ν² U)
  charged =
    let r , 0<r , mr = PosQ-mul {hp m} {hp m} (pos-hp m) (pos-hp m)
    in r , 0<r , ap (≤-reflexive (sym (trans (∫-rect ν ν χ₁ χ₂)
         (*-cong (χ-mass m k₁ (proj₁ (proj₂ c₁))) (χ-mass m k₂ (proj₁ (proj₂ c₂))))))) r mr

  -- a point of the cell of s is within 1/(n+1) of s
  near-one : ∀ (s : Cut) → s ≤ 1# → ∀ k → suc k ℕ.≤ cells m → dy m k ≤ s → s ≤ dy m (suc k) →
    ∀ y → InIv (dy m k) (dy m (suc k)) y → (clamp y ≤ s ⊕ hp m) × (s ≤ clamp y ⊕ hp m)
  near-one s s≤1 k k< lo up y here =
    let dk≤y , y≤ = inside m k k< y here
        dk≤y′ = clamp-glb dk≤y (≤-trans lo s≤1)
    in ≤-trans (clamp≤ y) (≤-trans y≤ (≤-trans (≤-reflexive (dy-suc m k)) (+-mono lo (≤-reflexive ≈refl)))) ,
       ≤-trans up (≤-trans (≤-reflexive (dy-suc m k)) (+-mono dk≤y′ (≤-reflexive ≈refl)))

  solve3 : ∀ (a b c : Cut) → (a ⊕ b) ⊕ c ≈ (c ⊕ b) ⊕ a
  solve3 a b c = N.solve 3 (λ a b c → (a N.:+ b) N.:+ c N.:= (c N.:+ b) N.:+ a) ≈refl a b c

  ≡⇒≈ : ∀ {a b : Cut} → a ≡ b → a ≈ b
  ≡⇒≈ ≡.refl = ≈refl

  within : ∀ (y s : Cut) → clamp y ≤ s ⊕ hp m → s ≤ clamp y ⊕ hp m → (z : Sg) →
    pos z ≡ clamp y ⊕ 0# → neg z ≡ 0# ⊕ s → z ≤1/ n
  within y s up down z ep≡ en≡ = ∣∣≤-intro
    (up≤ (≤S-intro upper)) (up≤ (≤S-intro lower))
    where
    y′ = clamp y

    upper : pos z ⊕ em ≤ ep ⊕ neg z
    upper = ≤-trans (≤-reflexive (+-cong (trans (≡⇒≈ ep≡) (+-identityʳ y′)) ≈refl))
      (≤-trans (+-mono up (≤-reflexive ≈refl)) (≤-trans (+-mono (+-mono (≤-reflexive ≈refl) h≤d) (≤-reflexive ≈refl))
        (≤-reflexive (trans (solve3 s d em) (+-cong em+d (sym (trans (≡⇒≈ en≡) (+-identityˡ s))))))))

    lower : neg z ⊕ em ≤ ep ⊕ pos z
    lower = ≤-trans (≤-reflexive (+-cong (trans (≡⇒≈ en≡) (+-identityˡ s)) ≈refl))
      (≤-trans (+-mono down (≤-reflexive ≈refl)) (≤-trans (+-mono (+-mono (≤-reflexive ≈refl) h≤d) (≤-reflexive ≈refl))
        (≤-reflexive (trans (solve3 y′ d em) (+-cong em+d (sym (trans (≡⇒≈ ep≡) (+-identityʳ y′))))))))

  close : ∀ x → PosQ (map U ⟨$⟩ x) → ∀ i j → (t (sets x i) j +S (-S t (xs i) j)) ≤1/ n
  close x p = λ { zero zero → first ; (suc zero) zero → second }
    where
    factor : ∀ (a b : Cut) → PosQ (a · b) → PosQ a × PosQ b
    factor a b ab = decide (lemOf lem₁ (PosQ a)) (lemOf lem₁ (PosQ b))
      where
      open import QBS.Continuous.XLog using (module XLog)
      open XLog lem₁ using (nonpos)
      zero-product : a · b ≤ 0# → PosQ a × PosQ b
      zero-product le = ⊥-elim (¬pos-0 (let r , 0<r , mr = ab in r , 0<r , ap le r mr))
      decide : PosQ a ⊎ (PosQ a → ⊥) → PosQ b ⊎ (PosQ b → ⊥) → PosQ a × PosQ b
      decide (inj₁ pa) (inj₁ pb) = pa , pb
      decide (inj₂ na) _ = zero-product (≤-trans (≤-reflexive (*-comm a b))
        (≤-trans (*-mono b (nonpos a na)) (≤-reflexive (zeroʳ b))))
      decide (inj₁ _) (inj₂ nb) = zero-product (≤-trans (*-mono a (nonpos b nb)) (≤-reflexive (zeroʳ a)))

    both = factor (map χ₁ ⟨$⟩ proj₁ x) (map χ₂ ⟨$⟩ proj₂ x) p

    first : (t (proj₁ x) zero +S (-S t (xs zero) zero)) ≤1/ n
    first =
      let _ , k< , lo , up = c₁
          a , b = near-one s₁ (clamp≤1 (xs zero)) k₁ k< lo up (proj₁ x) (χ-in m k₁ (proj₁ x) (proj₁ both))
      in within (proj₁ x) s₁ a b (t (proj₁ x) zero +S (-S t (xs zero) zero)) ≡.refl ≡.refl

    second : (t (proj₂ x) zero +S (-S t (xs (suc zero)) zero)) ≤1/ n
    second =
      let _ , k< , lo , up = c₂
          a , b = near-one s₂ (clamp≤1 (xs (suc zero))) k₂ k< lo up (proj₂ x) (χ-in m k₂ (proj₂ x) (proj₂ both))
      in within (proj₂ x) s₂ a b (t (proj₂ x) zero +S (-S t (xs (suc zero)) zero)) ≡.refl ≡.refl

------------------------------------------------------------------------
-- All together

-- the marginal law of a pair
pair-law : C.Pre (XW 𝒳)
pair-law = law {BoolQ} η A-stat finη finA t t 2 q finq 𝒳 sets ν² ℓ ℓ finℓ finℓ Pr

private
  zero-mean : ∫ᴹ {𝒳} pair-law (constW {𝒳} 0#) ≈ 0#
  zero-mean = trans (∫ᴹ-cong {𝒳} pair-law {constW {𝒳} 0#} {mulH {𝒳} (constW {𝒳} 0#) (constW {𝒳} 0#)}
      (λ _ → sym (zeroˡ _))) (trans (cmul pair-law 0# (constW {𝒳} 0#)) (zeroˡ _))

example : EverySizeSufficient {BoolQ} η A-stat finη finA t t 2 q finq
example = perfect-pairs {BoolQ} η A-stat finη finA t t 2 q finq 𝒳 sets pair-law (constW {𝒳} 0#) Pr loss-zero zero-mean
  (law-support {BoolQ} η A-stat finη finA t t 2 q finq 𝒳 sets ν² ℓ ℓ finℓ finℓ Pr likely posteriors support)
  continuous (λ x _ θ → sees x θ) regular (s≤s (s≤s z≤n))
