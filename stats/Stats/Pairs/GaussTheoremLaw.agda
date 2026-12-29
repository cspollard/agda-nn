{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The law of the precision for Stats.Pairs.GaussTheoremExample: the
-- nuisance ψ is a finite number ≥ 0 with the exponential law e^{−ψ} dψ,
-- τ = 1 + ψ and b = −½ log τ, so that e^{−2b} = τ, as in the Gaussian
-- density.  Proved here: ρ is a probability, τ ≥ 0, Spread, τ is at
-- least any K on a set of positive mass, and e^{−2b} = τ.
--
-- Route: ρ is Lebesgue measure on [0, ∞) as qbs's countable sum of unit
-- pieces, on the space of the finite points of [0, ∞], with density
-- e^{−ψ}; sets of positive mass are step functions, which are 1 on a
-- piece.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussTheoremLaw (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as ℕₚ
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (Func; _⟨$⟩_; module Equivalence)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.Construct.On as On

open import QBS.Core
import QBS.Probes as Probes
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Analysis.ExpLower using (expC; expC-zero)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Meas using (module Meas)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.SignedIntegral using (module SignedIntegral)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpWeightLower using (module ExpWeightLower)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.FairCoin using (module FairCoin)
open import QBS.Continuous.HalfLine using (module HalfLine)
open import QBS.Continuous.HalfLineNegExp using (module HalfLineNegExp)
open import QBS.Continuous.HalfLineNorm using (module HalfLineNorm)
open import QBS.Continuous.HalfLineRate using (module HalfLineRate)
open import QBS.Continuous.HalfLineScale using (module HalfLineScale)
open import QBS.Continuous.ExpDist using (module ExpDist)
open import QBS.Continuous.LebesgueDyadicAlg using (module LebesgueDyadicAlg)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.MonoTest using (module MonoTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)
open import QBS.Analysis.CoinIntegral using (module Daniell)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open Lebesgue lem using (J; J-mono)
open SignedIntegral lem using (J-const)
open OmegaSemiring A
  using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; ≤-trans; ≤-reflexive; ≤-refl; 0-least; ≤-antisym; +-mono; +-cong; +-identityʳ; +-comm; *-cong; *-mono; *-identityˡ; *-identityʳ; *-comm; *-assoc; zeroˡ)
open Bounded A using (Sg; Bnd; finite; nat; ι; ι-+; ι-*; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*; Is-resp)
open Exp A using (natE)
open Series A using (∑ᶠ; ∑ᶠ-cong; ≤-∑ᶠ)
open ExpFamAlg signedRing using (scaleA)
open Arch (lowerRealsArch lem) using (half) renaming (half+half to hh)
open LebesgueDyadicAlg lem using (natE≈nat)
open LebesgueShiftAlg lem using (bnd-rat)
open Weights lem using (WQ; constW)
open Meas lem using (Meas-const)
open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-cong; ψ; mψ)
open SFiniteNorm lem using (massP)
open SFiniteReweight lem using (mulH; reweightPre; ∫ᴹ-reweight)
open SFiniteSum lem using (sumPre; ∫ᴹ-sum)
open Product lem using (cmul)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-cong; expW-+; expW-0; expW-fin; expW-pos; negExp-pos)
open ExpWeightLower lem₁ using (1+≤expW; expW-inverse)
open ExpFamilyKL lem₁ using (expW-logS)
open ExpSieve lem₁ using (expW-mono)
open Entropy lem₁ using (logT)
open FairCoin lem₁ using (fairCoin)
open HalfLine lem₁ using (lebPre; shiftPt; shiftF; Meas-shift)
open HalfLineNegExp lem₁ using (negExpH; unit-bd; shift-bd)
open HalfLineNorm lem₁ using (∫ᴹ-leb-negExp-norm)
open HalfLineRate lem₁ using (scaleH)
open HalfLineScale lem₁ using (∫-half)
open ExpDist lem₁ using (idW)
open MonoTest lem₁ using (monoH; antiH)
open SignedLog lem₁ using (PosQ; PosQ-one; logS; logP-fin; logN-fin)
open SignedField lem₁ using (ι-cong)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-resp; ≤S-stable)
open SignedTest lem₁ using (SgT; FinT; _+T_; -T_; fromW; at⁺; at⁻; scaleT; FinT-scaleT)
open NuisanceStatements lem₁ using (pow)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Daniell lem₁ using (L-one)
open C using (Pre; mk)
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; <⇒≤ to <⇒≤F; 0<1 to 0<1F; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; ≤-trans to ≤F-trans; *-pos to *F-pos; <-respʳ-≈ to <F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; +-mono-≤; x<y⇔0<y-x)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; fromℕ-+)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_; con)

open import Stats.Pairs.GaussIntegral lem₁ using (pos≤0; ∫-mono; ι≤)
open import Stats.Pairs.GaussNuisanceStatements lem₁
open import Stats.Pairs.GaussTheoremMoments lem₁ using (integrand-at)
open import Stats.Pairs.GaussTheoremStatements lem₁
open import Data.Integer.Base using (+_)
open import Stats.Pairs.GaussWeight lem₁ using (e)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import UAT.Pairs.GaussCornerArithmetic F L using (log-bound)

module _ where
  module R = CommutativeRing signedRing

  fromS : ∀ {x y : Sg} → x ≤S y → x ≤F y
  fromS h lt = lt h

  ----------------------------------------------------------------------
  -- the space: the finite points of [0, ∞]

  Finite : Setoid.Carrier (QBS.Carrier WQ) → Set _
  Finite x = Bnd x

  carrier : Setoid _ _
  carrier = On.setoid (QBS.Carrier WQ) (proj₁ {B = Finite})

  forget : Func carrier (QBS.Carrier WQ)
  forget = record { to = proj₁ ; cong = λ eq → eq }

  Ψ : QBS S
  Ψ = record
    { Carrier = carrier
    ; probes = record
        { Random = λ α → Probes.Random (QBS.probes WQ) (forget ∘ₛ α)
        ; random-resp = λ eq → Probes.random-resp (QBS.probes WQ) eq
        ; const-random = λ (x , _) → Probes.const-random (QBS.probes WQ) x
        ; pre-random = Probes.pre-random (QBS.probes WQ)
        }
    ; glue-random = λ {j} pj α p → Probes.random-glue-∘ (QBS.probes WQ) {j = j} forget α
        (QBS.glue-random WQ {j} pj (λ k → forget ∘ₛ α k) p)
    }

  incl : Hom S Ψ WQ
  incl = record { map = forget ; map-random = λ p → p }

  *-mono′ : ∀ {a b c d : Cut} → a ≤ b → c ≤ d → a * c ≤ b * d
  *-mono′ {a} {b} {c} {d} h k = ≤-trans (*-mono a k)
    (≤-trans (≤-reflexive (*-comm a d)) (≤-trans (*-mono d h) (≤-reflexive (*-comm d b))))

  ----------------------------------------------------------------------
  -- cuts

  natE-bnd : ∀ k → Bnd (natE k)
  natE-bnd k = k , ≤-reflexive (natE≈nat k)

  whole : ∀ k → ι (natE-bnd k) ≃ fromℕ k
  whole zero    = ι-cong (natE-bnd zero) Is-0 refl
  whole (suc k) = ≃-trans (ι-cong (natE-bnd (suc k)) (Is-+ (natE-bnd k) Is-1) refl)
    (≃-trans (ι-+ (natE-bnd k) Is-1) (≃-trans (R.+-cong (whole k) (R.refl {1S})) (R.+-comm (fromℕ k) 1S)))

  ----------------------------------------------------------------------
  -- step functions

  pick : {P : Set₁} → P ⊎ (P → ⊥) → Cut
  pick (inj₁ _) = 1#
  pick (inj₂ _) = 0#

  pick-mono : {P Q : Set₁} (p : P ⊎ (P → ⊥)) (q : Q ⊎ (Q → ⊥)) → (P → Q) → pick p ≤ pick q
  pick-mono (inj₁ p) (inj₁ _)  f = ≤-refl
  pick-mono (inj₁ p) (inj₂ nq) f = ⊥-elim (nq (f p))
  pick-mono (inj₂ _) q         f = 0-least

  pick≤1 : {P : Set₁} (p : P ⊎ (P → ⊥)) → pick p ≤ 1#
  pick≤1 (inj₁ _) = ≤-refl
  pick≤1 (inj₂ _) = 0-least

  pick-pos : {P : Set₁} (p : P ⊎ (P → ⊥)) → PosQ (pick p) → P
  pick-pos (inj₁ p) _ = p
  pick-pos (inj₂ _) h = ⊥-elim (pos≤0 h ≤-refl)

  pick-one : {P : Set₁} (p : P ⊎ (P → ⊥)) → P → 1# ≤ pick p
  pick-one (inj₁ _) _ = ≤-refl
  pick-one (inj₂ n) p = ⊥-elim (n p)

  -- 1 [a ≤ x] and 1 [x ≤ a]
  above below : Cut → Cut → Cut
  above a x = pick (lem₁ (a ≤ x))
  below a x = pick (lem₁ (x ≤ a))

  aboveW belowW : Cut → Hom S WQ WQ
  aboveW a = monoH (above a)
    (λ {x} {y} e → ≤-antisym (pick-mono (lem₁ (a ≤ x)) (lem₁ (a ≤ y)) (λ h → ≤-trans h (≤-reflexive e)))
                             (pick-mono (lem₁ (a ≤ y)) (lem₁ (a ≤ x)) (λ h → ≤-trans h (≤-reflexive (sym e)))))
    (λ {x} {y} le → pick-mono (lem₁ (a ≤ x)) (lem₁ (a ≤ y)) (λ h → ≤-trans h le))
  belowW a = antiH (below a)
    (λ {x} {y} e → ≤-antisym (pick-mono (lem₁ (x ≤ a)) (lem₁ (y ≤ a)) (λ h → ≤-trans (≤-reflexive (sym e)) h))
                             (pick-mono (lem₁ (y ≤ a)) (lem₁ (x ≤ a)) (λ h → ≤-trans (≤-reflexive e) h)))
    (λ {x} {y} le → pick-mono (lem₁ (y ≤ a)) (lem₁ (x ≤ a)) (λ h → ≤-trans le h))

  ----------------------------------------------------------------------
  -- the law: e^{−ψ} dψ

  point-bnd : ∀ n r → Bnd (shiftPt n r)
  point-bnd n r = suc n , ≤-trans (shift-bd n r) (≤-reflexive (natE≈nat (suc n)))

  probe : ℕ → Func (RandomSource.Rˢ S) (QBS.Carrier (XW Ψ))
  probe n = record
    { to = λ r → 1# , (shiftPt n r , point-bnd n r)
    ; cong = λ eq → refl , Func.cong (shiftF n) eq }

  pieces : ℕ → Pre (XW Ψ)
  pieces n = mk (probe n) (Meas-const 1# , Meas-shift n) fairCoin L-one

  ρ₀ : Pre (XW Ψ)
  ρ₀ = sumPre {Ψ} pieces

  -- the density
  negΨ : Hom S Ψ WQ
  negΨ = _∘H_ S negExpH incl

  ρ : Prior Ψ
  ρ = reweightPre {Ψ} negΨ ρ₀

  abstract
    -- ρ₀ is Lebesgue measure
    lebesgue : ∀ (g : Hom S WQ WQ) → ∫ᴹ {Ψ} ρ₀ (_∘H_ S g incl) ≈ ∫ᴹ {WQ} lebPre g
    lebesgue g = trans (∫ᴹ-sum {Ψ} pieces (_∘H_ S g incl))
      (trans (∑ᶠ-cong piece) (sym (∫ᴹ-sum {WQ} (HalfLine.shiftPre lem₁) g)))
      where
      piece : ∀ n → ∫ᴹ {Ψ} (pieces n) (_∘H_ S g incl) ≈ ∫ᴹ {WQ} (HalfLine.shiftPre lem₁ n) g
      piece n = Lebesgue.J-cong lem fairCoin (mψ {Ψ} (pieces n) (_∘H_ S g incl))
        (mψ {WQ} (HalfLine.shiftPre lem₁ n) g) (λ r → refl)

    mass : massP {Ψ} ρ ≈ 1#
    mass = trans (∫ᴹ-reweight {Ψ} negΨ ρ₀ (constW {Ψ} 1#))
      (trans (∫ᴹ-cong {Ψ} ρ₀ {mulH {Ψ} negΨ (constW {Ψ} 1#)} {_∘H_ S negExpH incl} (λ x → *-identityʳ _))
        (trans (lebesgue negExpH) ∫ᴹ-leb-negExp-norm))

    -- a weight that is 1 on the n-th piece has positive integral
    seen : ∀ n (V : Hom S WQ WQ) → (∀ r → 1# ≤ map V ⟨$⟩ shiftPt n r) → PosQ (∫ᴹ {Ψ} ρ (_∘H_ S V incl))
    seen n V one = proj₁ positive , proj₁ (proj₂ positive) ,
      _⊑_.ap lower≤ (proj₁ positive) (proj₂ (proj₂ positive))
      where
      c : Cut
      c = map negExpH ⟨$⟩ natE (suc n)
      positive : PosQ c
      positive = negExp-pos (natE-bnd (suc n))
      f : Hom S Ψ WQ
      f = mulH {Ψ} negΨ (_∘H_ S V incl)
      pointwise : ∀ r → c ≤ ψ {Ψ} (pieces n) f r
      pointwise r = ≤-trans (≤-reflexive (sym (trans (*-identityˡ _) (*-identityʳ c))))
        (≤-trans (*-mono′ (≤-refl {1#}) (*-mono′ (antitone r) (one r))) ≤-refl)
        where
        antitone : ∀ r → c ≤ map negExpH ⟨$⟩ shiftPt n r
        antitone r = NegExp.negExp-anti lem (shift-bd n r)
      first : c ≤ ∫ᴹ {Ψ} (pieces n) f
      first = ≤-trans (≤-reflexive (sym (J-const L-one c)))
        (J-mono fairCoin (Meas-const c) (mψ {Ψ} (pieces n) f) pointwise)
      lower≤ : c ≤ ∫ᴹ {Ψ} ρ (_∘H_ S V incl)
      lower≤ = ≤-trans first (≤-trans (≤-∑ᶠ (λ k → ∫ᴹ {Ψ} (pieces k) f) n)
        (≤-reflexive (trans (sym (∫ᴹ-sum {Ψ} pieces f)) (sym (∫ᴹ-reweight {Ψ} negΨ ρ₀ (_∘H_ S V incl))))))

  ----------------------------------------------------------------------
  -- τ = 1 + ψ

  value : QBS.∣_∣ Ψ → Cut
  value = proj₁

  value-bnd : ∀ x → Bnd (value x)
  value-bnd = proj₂

  τW : Hom S Ψ WQ
  τW = _∘H_ S (monoH (λ x → 1# + x) (λ e → +-cong refl e) (λ le → +-mono ≤-refl le)) incl

  rate : SgT Ψ
  rate = fromW τW

  finrate : FinT rate
  finrate x = Is-+ Is-1 (value-bnd x) , Is-0

  τ : QBS.∣_∣ Ψ → Sg
  τ x = atSg rate finrate x

  abstract
    τ-pos : ∀ x → PosQ (map τW ⟨$⟩ x)
    τ-pos x = proj₁ PosQ-one , proj₁ (proj₂ PosQ-one) ,
      _⊑_.ap (≤-trans (≤-reflexive (sym (+-identityʳ 1#))) (+-mono ≤-refl (0-least {value x}))) (proj₁ PosQ-one) (proj₂ (proj₂ PosQ-one))

  lg : SgT Ψ
  lg = logT τW

  finlg : FinT lg
  finlg x = logP-fin (map τW ⟨$⟩ x) (bnd-rat (map τW ⟨$⟩ x) (proj₁ (finrate x))) , logN-fin (map τW ⟨$⟩ x) (τ-pos x)

  -- log τ, and e^{log τ} = τ
  l : QBS.∣_∣ Ψ → Sg
  l x = atSg lg finlg x

  abstract
    exp-l : ∀ x → expW (l x) ≈ map τW ⟨$⟩ x
    exp-l x = trans (expW-cong {l x} {logS (map τW ⟨$⟩ x) (τ-pos x) (bnd-rat (map τW ⟨$⟩ x) (proj₁ (finrate x)))} ≃-refl)
      (expW-logS (map τW ⟨$⟩ x) (τ-pos x) (bnd-rat (map τW ⟨$⟩ x) (proj₁ (finrate x))))

  ----------------------------------------------------------------------
  -- one half

  half-bnd : Bnd half
  half-bnd = proj₁ Is-1 , ≤-trans (≤-trans (≤-reflexive (sym (+-identityʳ half))) (≤-trans (+-mono ≤-refl 0-least) (≤-reflexive hh)))
    (proj₂ Is-1)

  h : Sg
  h = ι half-bnd

  abstract
    h+h : (h +S h) ≃ 1S
    h+h = ≃-trans (≃-sym (ι-+ half-bnd half-bnd)) (ι-cong (Is-+ half-bnd half-bnd) Is-1 hh)

    0≤h : 0S ≤S h
    0≤h = ι≤ Is-0 half-bnd 0-least

    0<h : 0S <S h
    0<h le = 1≤0 (≤F-respˡ h+h (≤F-respʳ (R.+-identityʳ 0S) (+-mono-both (fromS le) (fromS le))))
      where
      +-mono-both : ∀ {x y u v : Sg} → x ≤F y → u ≤F v → (x +S u) ≤F (y +S v)
      +-mono-both {x} {y} {u} {v} p q = ≤F-trans (+-mono-≤ u p)
        (≤F-respˡ (R.+-comm u y) (≤F-respʳ (R.+-comm v y) (+-mono-≤ y q)))
      1≤0 : 1S ≤F 0S → ⊥
      1≤0 k = k 0<1F

  -- c = 1/4
  c : Sg
  c = h *S h

  0<c : 0S <S c
  0<c = *F-pos 0<h 0<h

  -- b = −½ log τ
  base : SgT Ψ
  base = scaleT (-S h) lg

  finbase : FinT base
  finbase = FinT-scaleT (-S h) {f = lg} finlg

  B : QBS.∣_∣ Ψ → Sg
  B x = atSg base finbase x

  abstract
    B-at : ∀ x → B x ≃ ((-S h) *S l x)
    B-at x = ≃-refl

    tie : ∀ x → (at⁺ {Ψ} rate x ≈ map (expWT {Ψ} (-T (base +T base))) ⟨$⟩ x) × (at⁻ {Ψ} rate x ≈ 0#)
    tie x = trans (sym (exp-l x)) (expW-cong {l x} { -S (B x +S B x)} (≃-sym twice)) , refl
      where
      twice : (-S (B x +S B x)) ≃ l x
      twice = ≃-trans (R.-‿cong (R.+-cong (B-at x) (B-at x))) (≃-trans
        (solve 2 (λ a b → :- ((:- a) :* b :+ (:- a) :* b) := (a :+ a) :* b) R.refl h (l x))
        (≃-trans (R.*-cong h+h R.refl) (R.*-identityˡ (l x))))

  nonneg : Nonnegative {Ψ} rate finrate
  nonneg x = ι≤ Is-0 (proj₁ (finrate x)) 0-least

  ----------------------------------------------------------------------
  -- the values of τ

  +-identityˡ′ : ∀ x → 0# + x ≈ x
  +-identityˡ′ x = trans (+-comm 0# x) (+-identityʳ x)

  num : ℕ → Sg
  num k = ι (Is-+ Is-1 (natE-bnd k))

  num≃ : ∀ k → num k ≃ (1S +S fromℕ k)
  num≃ k = ≃-trans (ι-+ Is-1 (natE-bnd k)) (R.+-cong (R.refl {1S}) (whole k))

  abstract
    1<2 : num 1 <S num 2
    1<2 le = fromS le (Equivalence.from (x<y⇔0<y-x {num 1} {num 2}) (<F-respʳ (R.sym difference) 0<1F))
      where
      difference : (num 2 +S -S (num 1)) ≃ 1S
      difference = ≃-trans (R.+-cong (num≃ 2) (R.-‿cong (num≃ 1)))
        (solve 1 (λ z → (con (+ 1) :+ (con (+ 1) :+ z)) :+ (:- (con (+ 1) :+ z)) := con (+ 1)) R.refl (fromℕ 1))

  abstract
    spread : Spread {Ψ} rate finrate ρ
    spread = num 1 , num 2 , 1<2 , (U , U≤1 , U-low , U-mass) , (V , V≤1 , V-high , V-mass)
      where
      U V : Hom S Ψ WQ
      U = _∘H_ S (belowW (natE 1)) incl
      V = _∘H_ S (aboveW (natE 2)) incl
      U≤1 : ∀ x → map U ⟨$⟩ x ≤ 1#
      U≤1 x = pick≤1 (lem₁ (value x ≤ natE 1))
      V≤1 : ∀ x → map V ⟨$⟩ x ≤ 1#
      V≤1 x = pick≤1 (lem₁ (natE 2 ≤ value x))
      U-low : ∀ x → PosQ (map U ⟨$⟩ x) → τ x ≤S num 1
      U-low x p = ι≤ (Is-+ Is-1 (value-bnd x)) (Is-+ Is-1 (natE-bnd 1)) (+-mono ≤-refl (pick-pos (lem₁ (value x ≤ natE 1)) p))
      V-high : ∀ x → PosQ (map V ⟨$⟩ x) → num 2 ≤S τ x
      V-high x p = ι≤ (Is-+ Is-1 (natE-bnd 2)) (Is-+ Is-1 (value-bnd x)) (+-mono ≤-refl (pick-pos (lem₁ (natE 2 ≤ value x)) p))
      U-mass : PosQ (∫ᴹ {Ψ} ρ U)
      U-mass = seen 0 (belowW (natE 1)) (λ r → pick-one (lem₁ (shiftPt 0 r ≤ natE 1))
        (≤-trans (≤-reflexive (+-identityˡ′ _)) (≤-trans (unit-bd r) ≤-refl)))
      V-mass : PosQ (∫ᴹ {Ψ} ρ V)
      V-mass = seen 2 (aboveW (natE 2)) (λ r → pick-one (lem₁ (natE 2 ≤ shiftPt 2 r))
        (≤-trans (≤-reflexive (sym (+-identityʳ (natE 2)))) (+-mono ≤-refl 0-least)))

    unbounded : ∀ K → Σ[ V ∈ Hom S Ψ WQ ] (∀ x → map V ⟨$⟩ x ≤ 1#) ×
      (∀ x → PosQ (map V ⟨$⟩ x) → fromℕ K ≤S atSg rate finrate x) × PosQ (∫ᴹ {Ψ} ρ V)
    unbounded K = V , V≤1 , V-high , V-mass
      where
      V : Hom S Ψ WQ
      V = _∘H_ S (aboveW (natE K)) incl
      V≤1 : ∀ x → map V ⟨$⟩ x ≤ 1#
      V≤1 x = pick≤1 (lem₁ (natE K ≤ value x))
      V-high : ∀ x → PosQ (map V ⟨$⟩ x) → fromℕ K ≤S τ x
      V-high x p = ≤S-resp (whole K) ≃-refl
        (ι≤ (natE-bnd K) (Is-+ Is-1 (value-bnd x))
          (≤-trans (pick-pos (lem₁ (natE K ≤ value x)) p)
            (≤-trans (≤-reflexive (sym (+-identityˡ′ _))) (+-mono 0-least ≤-refl))))
      V-mass : PosQ (∫ᴹ {Ψ} ρ V)
      V-mass = seen K (aboveW (natE K)) (λ r → pick-one (lem₁ (natE K ≤ shiftPt K r))
        (≤-trans (≤-reflexive (sym (+-identityʳ (natE K)))) (+-mono ≤-refl 0-least)))
