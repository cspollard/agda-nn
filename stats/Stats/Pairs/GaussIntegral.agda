{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Two facts about integrals of weights, for Stats.Pairs.GaussNuisance.
-- All values are cuts in [ 0 , ∞ ].
--
--   witness    a weight with a positive integral is positive somewhere
--   pos-int    f is positive where U ≤ 1 is, and ∫ U > 0: then ∫ f > 0
--   strictly   f₂ ≤ f₁, strictly where V > 0, and ∫ V > 0: then ∫ f₂ < ∫ f₁
--   chebyshev  F > 0, and for all x, y
--                g x h y + g y h x + κ U x V y ≤ g x h x + g y h y
--              with κ > 0 and ∫ U, ∫ V > 0: then (∫ F h)(∫ F g) is not
--              (∫ F g h)(∫ F)
--
-- Route.  pos-int: if ∫ f = 0 then ∫ n f = 0 for every n, and n f grows
-- above U, so ∫ U = 0 by monotone convergence.  chebyshev: multiply by
-- F x F y and integrate over y and then over x; only linearity is used, as
-- each term is a product of a function of x and one of y.  This gives
-- 2 (∫ F g h)(∫ F) ≥ 2 (∫ F g)(∫ F h) + κ (∫ F U)(∫ F V).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussIntegral (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module Cut; mk⊑; module _⊑_)
open import QBS.Analysis.LowerRealsNear using (module Near)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.RationalLemmas using (neg-or-nonneg; ≤-<-trans; <-trans; <-irrefl) renaming (≃-refl to ≃ℚ-refl)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.ExpFamilyRate using (module ExpFamilyRate)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A
  using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; ≤-refl; ≤-trans; ≤-reflexive; ≤-+ʳ; 0-least; +-cong; +-comm; +-mono; +-identityʳ; *-comm; *-assoc; *-mono; *-identityˡ; zeroˡ; distribʳ)
open Bounded A using (Bnd; nat; finite; ι)
open SubSemiring finite using (Is-1; Is-+; Is-*)
open Weights lem using (WQ; constW)
open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight lem using (mulH)
open Product lem using (cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX; monusH)
open Monus lem₁ using (monus-add)
open SupTest lem using (supH; ∫ᴹ-sup; ∫ᴹ-monoX)
open SignedLog lem₁ using (PosQ; PosQ-mul)
open ExpFamilyRate lem₁ using (recC-bnd; mul-recC)
open MonusAlg lem₁ using (rat-bnd; monus-le)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel)
open Near lem using (cancel-bnd-⊑)
open LebesgueShiftAlg lem using (bnd-rat)
open Cut using (mem; open′)
open _⊑_ using (ap)
open Hom

-- a cut without a positive element is 0
no-pos : ∀ d → (PosQ d → ⊥) → d ≤ 0#
no-pos d np = mk⊑ (λ q m → go q m (neg-or-nonneg q))
  where
  go : ∀ q → mem d q → _ → mem 0# q
  go q m (inj₁ q<0) = q<0
  go q m (inj₂ 0≤q) = let q′ , q<q′ , m′ = open′ d m in ⊥-elim (np (q′ , ≤-<-trans 0≤q q<q′ , m′))

pos≤0 : ∀ {d} → PosQ d → d ≤ 0# → ⊥
pos≤0 {d} (q , 0<q , m) le = <-irrefl ≃ℚ-refl (<-trans 0<q (ap le q m))

-- bounded cuts and their order as signed values
ι≤ : ∀ {a b} (ba : Bnd a) (bb : Bnd b) → a ≤ b → ι ba ≤S ι bb
ι≤ ba bb le = ≤S-intro (+-mono le ≤-refl)

≤ι : ∀ {a b} {ba : Bnd a} {bb : Bnd b} → ι ba ≤S ι bb → a ≤ b
≤ι h = ≤-trans (≤-reflexive (sym (+-identityʳ _))) (≤-trans (≤S-cancel h) (≤-reflexive (+-identityʳ _)))

≤1⇒bnd : ∀ {a} → a ≤ 1# → Bnd a
≤1⇒bnd le = proj₁ Is-1 , ≤-trans le (proj₂ Is-1)

module _ {X : QBS S} (p : C.Pre (XW X)) where

  private
    ∫ : Hom S X WQ → Cut
    ∫ = ∫ᴹ {X} p

  ∫-mono : ∀ {f g : Hom S X WQ} → (∀ x → map f ⟨$⟩ x ≤ map g ⟨$⟩ x) → ∫ f ≤ ∫ g
  ∫-mono {f} {g} = ∫ᴹ-monoX p {f} {g}

  ∫-add : ∀ f g → ∫ (addX f g) ≈ ∫ f + ∫ g
  ∫-add f g = ∫ᴹ-addX p f g

  ∫-scale : ∀ c f → ∫ (mulH {X} (constW {X} c) f) ≈ c * ∫ f
  ∫-scale c f = cmul {X} p c f

  private
    ∫-null : ∀ (U : Hom S X WQ) → (∀ x → map U ⟨$⟩ x ≤ 0#) → ∫ U ≤ 0#
    ∫-null U h = ≤-trans (∫-mono {U} {mulH {X} (constW {X} 0#) U} (λ x → ≤-trans (h x) 0-least))
      (≤-reflexive (trans (∫-scale 0# U) (zeroˡ _)))

  witness : ∀ (U : Hom S X WQ) → PosQ (∫ U) → (∀ x → PosQ (map U ⟨$⟩ x) → ⊥) → ⊥
  witness U pos none = pos≤0 pos (∫-null U (λ x → no-pos _ (none x)))

  private
    -- some multiple of a positive value is at least 1
    multiple : ∀ {a} → Bnd a → PosQ a → Σ[ n ∈ ℕ ] 1# ≤ nat n * a
    multiple {a} ba pa = proj₁ bound , ≤-trans (≤-reflexive (sym (mul-recC pa (bnd-rat a ba))))
      (≤-trans (*-mono a (proj₂ bound)) (≤-reflexive (*-comm a _)))
      where bound = rat-bnd (recC a) (recC-bnd pa)

  pos-int : ∀ (U f : Hom S X WQ) → (∀ x → map U ⟨$⟩ x ≤ 1#) →
    (∀ x → PosQ (map U ⟨$⟩ x) → PosQ (map f ⟨$⟩ x) × Bnd (map f ⟨$⟩ x)) → PosQ (∫ U) → PosQ (∫ f)
  pos-int U f U≤1 on posU = decide (lem (PosQ (∫ f)))
    where
    h : ℕ → Hom S X WQ
    h n = mulH {X} (constW {X} (nat n)) f

    inc : ∀ n x → map (h n) ⟨$⟩ x ≤ map (h (suc n)) ⟨$⟩ x
    inc n x = ≤-trans (≤-trans (≤-+ʳ {nat n * (map f ⟨$⟩ x)} {1# * (map f ⟨$⟩ x)}) (≤-reflexive (+-comm _ _)))
      (≤-reflexive (sym (distribʳ _ _ _)))

    above : ∀ x → map U ⟨$⟩ x ≤ map (supH h) ⟨$⟩ x
    above x = decideU (lem (PosQ (map U ⟨$⟩ x)))
      where
      decideU : PosQ (map U ⟨$⟩ x) ⊎ (PosQ (map U ⟨$⟩ x) → ⊥) → map U ⟨$⟩ x ≤ map (supH h) ⟨$⟩ x
      decideU (inj₂ np) = ≤-trans (no-pos _ np) 0-least
      decideU (inj₁ pu) = ≤-trans (U≤1 x) (≤-trans (proj₂ n) (mk⊑ (λ q m → proj₁ n , m)))
        where n = multiple (proj₂ (on x pu)) (proj₁ (on x pu))

    null : (PosQ (∫ f) → ⊥) → ⊥
    null np = pos≤0 posU (≤-trans (∫-mono {U} {supH h} above) (≤-trans (≤-reflexive (∫ᴹ-sup p h inc))
      (mk⊑ (λ q (n , m) → ap (≤-trans (≤-reflexive (∫-scale (nat n) f))
        (≤-trans (*-mono (nat n) (no-pos _ np)) (≤-reflexive (trans (*-comm _ _) (zeroˡ _))))) q m))))

    decide : PosQ (∫ f) ⊎ (PosQ (∫ f) → ⊥) → PosQ (∫ f)
    decide (inj₁ pf) = pf
    decide (inj₂ np) = ⊥-elim (null np)

  -- ∫ f₂ < ∫ f₁ if f₂ ≤ f₁, strictly where V > 0
  strictly : ∀ (f₁ f₂ V : Hom S X WQ) → (∀ x → map V ⟨$⟩ x ≤ 1#) → (∀ x → Bnd (map f₁ ⟨$⟩ x)) →
    (∀ x → Bnd (map f₂ ⟨$⟩ x)) → (∀ x → map f₂ ⟨$⟩ x ≤ map f₁ ⟨$⟩ x) →
    (∀ x → PosQ (map V ⟨$⟩ x) → map f₁ ⟨$⟩ x ≤ map f₂ ⟨$⟩ x → ⊥) →
    PosQ (∫ V) → Bnd (∫ f₂) → ∫ f₁ ≤ ∫ f₂ → ⊥
  strictly f₁ f₂ V V≤1 b₁ b₂ below apart massV b∫ le = pos≤0 D-mass
    (cancel-bnd-⊑ {∫ f₂} (bnd-rat (∫ f₂) b∫)
      (≤-trans (≤-reflexive (+-comm _ _)) (≤-trans (≤-reflexive (sym split))
        (≤-trans le (≤-reflexive (sym (+-identityʳ _)))))))
    where
    D : Hom S X WQ
    D = monusH f₁ f₂ (λ x → bnd-rat (map f₂ ⟨$⟩ x) (b₂ x))

    total : ∀ x → map (addX D f₂) ⟨$⟩ x ≈ map f₁ ⟨$⟩ x
    total x = trans (+-comm _ _) (monus-add (map f₁ ⟨$⟩ x) (map f₂ ⟨$⟩ x) (b₂ x) (below x))

    split : ∫ f₁ ≈ ∫ D + ∫ f₂
    split = trans (sym (∫ᴹ-cong {X} p {addX D f₂} {f₁} total)) (∫-add D f₂)

    D-on : ∀ x → PosQ (map V ⟨$⟩ x) → PosQ (map D ⟨$⟩ x) × Bnd (map D ⟨$⟩ x)
    D-on x pv = positive (lem (PosQ (map D ⟨$⟩ x)))
      , (proj₁ (b₁ x) , ≤-trans (monus-le _ _ (b₂ x)) (proj₂ (b₁ x)))
      where
      positive : PosQ (map D ⟨$⟩ x) ⊎ (PosQ (map D ⟨$⟩ x) → ⊥) → PosQ (map D ⟨$⟩ x)
      positive (inj₁ y) = y
      positive (inj₂ no) = ⊥-elim (apart x pv (≤-trans (≤-reflexive (sym (total x)))
        (≤-trans (≤-reflexive (+-comm _ _)) (≤-trans (+-mono ≤-refl (no-pos _ no))
          (≤-reflexive (+-identityʳ _))))))

    D-mass : PosQ (∫ D)
    D-mass = pos-int V D V≤1 D-on massV

  private
    -- a x + b y + c z, as one weight
    comb : (a b c : Cut) (f g h : Hom S X WQ) → Hom S X WQ
    comb a b c f g h = addX (addX (mulH {X} (constW {X} a) f) (mulH {X} (constW {X} b) g)) (mulH {X} (constW {X} c) h)

    ∫-comb : ∀ a b c f g h → ∫ (comb a b c f g h) ≈ ((a * ∫ f) + (b * ∫ g)) + (c * ∫ h)
    ∫-comb a b c f g h = trans (∫-add _ _) (+-cong (trans (∫-add _ _) (+-cong (∫-scale a f) (∫-scale b g)))
      (∫-scale c h))

  module _ (F g h U V : Hom S X WQ) (κ : Cut)
    (key : ∀ x y → (((map g ⟨$⟩ x) * (map h ⟨$⟩ y)) + ((map g ⟨$⟩ y) * (map h ⟨$⟩ x)))
                     + (κ * ((map U ⟨$⟩ x) * (map V ⟨$⟩ y)))
                   ≤ ((map g ⟨$⟩ x) * (map h ⟨$⟩ x)) + ((map g ⟨$⟩ y) * (map h ⟨$⟩ y))) where

    private
      gh = mulH {X} g h
      FU = mulH {X} F U
      FV = mulH {X} F V
      I₁ = ∫ F
      Igh = ∫ (mulH {X} F gh)
      Ig = ∫ (mulH {X} F g)
      Ih = ∫ (mulH {X} F h)
      IU = ∫ FU
      IV = ∫ FV

      module R where
        open import Algebra.Solver.Ring.NaturalCoefficients.Default (OmegaSemiring.commutativeSemiring A) public

      -- the inequality times F x F y, integrated over y
      over-y : ∀ x → (((map g ⟨$⟩ x) * Ih) + ((map h ⟨$⟩ x) * Ig)) + ((κ * (map U ⟨$⟩ x)) * IV)
                     ≤ ((map gh ⟨$⟩ x) * I₁) + (1# * Igh)
      over-y x = ≤-trans (≤-reflexive (sym (∫-comb a b c (mulH {X} F h) (mulH {X} F g) FV)))
        (≤-trans (∫-mono {comb a b c (mulH {X} F h) (mulH {X} F g) FV}
                        {comb (map gh ⟨$⟩ x) 1# 0# F (mulH {X} F gh) F} pt)
          (≤-reflexive (trans (∫-comb (map gh ⟨$⟩ x) 1# 0# F (mulH {X} F gh) F)
            (trans (+-cong refl (zeroˡ _)) (+-identityʳ _)))))
        where
        a = map g ⟨$⟩ x
        b = map h ⟨$⟩ x
        c = κ * (map U ⟨$⟩ x)

        pt : ∀ y → map (comb a b c (mulH {X} F h) (mulH {X} F g) FV) ⟨$⟩ y
                   ≤ map (comb (map gh ⟨$⟩ x) 1# 0# F (mulH {X} F gh) F) ⟨$⟩ y
        pt y = ≤-trans (≤-reflexive (R.solve 8 (λ a b k u f g′ h′ v →
            (a R.:* (f R.:* h′) R.:+ b R.:* (f R.:* g′)) R.:+ (k R.:* u) R.:* (f R.:* v)
            R.:= f R.:* ((a R.:* h′ R.:+ g′ R.:* b) R.:+ k R.:* (u R.:* v))) refl
            a b κ (map U ⟨$⟩ x) (map F ⟨$⟩ y) (map g ⟨$⟩ y) (map h ⟨$⟩ y) (map V ⟨$⟩ y)))
          (≤-trans (*-mono (map F ⟨$⟩ y) (key x y))
            (≤-trans (≤-reflexive (trans (R.solve 3 (λ p f q → f R.:* (p R.:+ q) R.:= p R.:* f R.:+ (f R.:* q))
                refl (map gh ⟨$⟩ x) (map F ⟨$⟩ y) (map gh ⟨$⟩ y))
              (+-cong refl (sym (*-identityˡ _)))))
              (≤-reflexive (sym (trans (+-cong refl (zeroˡ _)) (+-identityʳ _))))))

      -- and then over x
      over-x : ((Ih * Ig) + (Ig * Ih)) + (κ * (IV * IU)) ≤ (I₁ * Igh) + (Igh * I₁)
      over-x = ≤-trans (≤-reflexive (trans (+-cong refl (sym (*-assoc κ IV IU)))
          (sym (∫-comb Ih Ig (κ * IV) (mulH {X} F g) (mulH {X} F h) FU))))
        (≤-trans (∫-mono {comb Ih Ig (κ * IV) (mulH {X} F g) (mulH {X} F h) FU}
                        {comb I₁ Igh 0# (mulH {X} F gh) F F} pt)
          (≤-reflexive (trans (∫-comb I₁ Igh 0# (mulH {X} F gh) F F)
            (trans (+-cong refl (zeroˡ _)) (+-identityʳ _)))))
        where
        pt : ∀ x → map (comb Ih Ig (κ * IV) (mulH {X} F g) (mulH {X} F h) FU) ⟨$⟩ x
                   ≤ map (comb I₁ Igh 0# (mulH {X} F gh) F F) ⟨$⟩ x
        pt x = ≤-trans (≤-reflexive (R.solve 8 (λ ih ig k iv f a b u →
            (ih R.:* (f R.:* a) R.:+ ig R.:* (f R.:* b)) R.:+ (k R.:* iv) R.:* (f R.:* u)
            R.:= f R.:* ((a R.:* ih R.:+ b R.:* ig) R.:+ (k R.:* u) R.:* iv)) refl
            Ih Ig κ IV (map F ⟨$⟩ x) (map g ⟨$⟩ x) (map h ⟨$⟩ x) (map U ⟨$⟩ x)))
          (≤-trans (*-mono (map F ⟨$⟩ x) (over-y x))
            (≤-reflexive (trans (R.solve 4 (λ f p i j → f R.:* (p R.:* i R.:+ R.con 1 R.:* j)
                R.:= i R.:* (f R.:* p) R.:+ j R.:* f) refl (map F ⟨$⟩ x) (map gh ⟨$⟩ x) I₁ Igh)
              (sym (trans (+-cong refl (zeroˡ _)) (+-identityʳ _))))))

    chebyshev : PosQ κ → PosQ IU → PosQ IV → Bnd Igh → Bnd I₁ → Ih * Ig ≈ Igh * I₁ → ⊥
    chebyshev pκ pU pV bgh b1 same = pos≤0 (PosQ-mul {κ} {IV * IU} pκ (PosQ-mul {IV} {IU} pV pU))
      (cancel-bnd-⊑ {T} (bnd-rat T bT) (≤-trans le (≤-reflexive (sym (+-identityʳ T)))))
      where
      T : Cut
      T = (Igh * I₁) + (Igh * I₁)
      bT : Bnd T
      bT = Is-+ (Is-* bgh b1) (Is-* bgh b1)
      le : T + (κ * (IV * IU)) ≤ T
      le = ≤-trans (≤-reflexive (+-cong (+-cong (sym same) (trans (sym same) (*-comm Ih Ig))) refl))
        (≤-trans over-x (≤-reflexive (+-cong (*-comm I₁ Igh) refl)))
