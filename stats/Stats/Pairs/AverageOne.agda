{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Steps 1 and 2 of B11a (Stats.Pairs.AverageStatements).
--
--   pair-identity    PairIdentity
--   pair-bound       PairBound: mean square κ on pairs gives E r² ≤ κ / 2
--   mean-square-KL   MeanSquareKL
--   per-datum-KL     PerDatumKL
--
-- Route.  All integrals are in [0, ∞], on the two parts of r separately,
-- so nothing is subtracted.  The parts of (r x₁ + r x₂)² are the parts
-- of r² at x₁ and at x₂, and two cross terms, whose integrals factor
-- over θ (Fubini, data independent given θ).  Step 2 is AverageExp.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageOne (lem₁ : LEM₁) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm; +-assoc;
  *-assoc; *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; ≤-refl; ≤-trans; ≤-reflexive; +-mono; ≤-+ʳ;
  commutativeSemiring)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; ≃-sym; ≃-trans)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-prod′; ∫-rect)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; _*T_; _∘T_)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong; log-expW-eq)
open Entropy lem₁ using (densPre; logT; logPH; logNH; ∫-dens)
open KLDiv lem₁ using (KLInt; KL; KLInt-fin)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈)
open SignedInf lem₁ using (ι∞; _≃∞_; mk≃∞)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-trans)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageLemmas lem₁ using (ab≤; two-ab)
import Stats.Pairs.AverageExp lem₁ as E

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

private
  bnd1 : ∀ {m} → m ≈ 1# → Bnd m
  bnd1 e = let n , h = Is-1 in n , ≤-trans (≤-reflexive e) h

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
         (r : SgT (_×Q_ S Θ D)) (fin : FinT r) (norm : Normalised π ν p r fin) where

  open Normalised norm

  private
    X Y : QBS S
    X = _×Q_ S Θ D
    Y = _×Q_ S Θ (_×Q_ S D D)

    J₁ : C.Pre (XW X)
    J₁ = J1 π ν p r fin

    J₂ : C.Pre (XW Y)
    J₂ = J2 π ν p r fin

    y₁ y₂ : Hom S Y X
    y₁ = x₁ π ν p r fin
    y₂ = x₂ π ν p r fin

    qq : Hom S X WQ
    qq = q π ν p r fin

    -- θ ↦ ∫ p f dν
    mean : Hom S X WQ → Hom S Θ WQ
    mean f = intR {Θ} {D} ν (mulH {X} p f)

    mean-pt : ∀ f θ → map (mean f) ⟨$⟩ θ ≈ ∫ᴹ {D} ν (mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ f))
    mean-pt f θ = trans (intR-pt {Θ} {D} ν (mulH {X} p f) θ)
      (∫ᴹ-cong {D} ν {fixH {Θ} {D} θ (mulH {X} p f)} {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ f)} (λ _ → refl))

    one : Hom S X WQ
    one = constW {X} 1#

    mean-one : ∀ θ → map (mean one) ⟨$⟩ θ ≈ 1#
    mean-one θ = trans (mean-pt one θ) (trans (∫ᴹ-cong {D} ν
      {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ one)} {fixH {Θ} {D} θ p} (λ _ → *-identityʳ _)) (p-mass θ))

    J1-int : ∀ f → ∫ᴹ {X} J₁ f ≈ ∫ᴹ {Θ} π (mean f)
    J1-int f = trans (∫-dens {X} (prodPre {Θ} {D} π ν) p f) (∫-prod′ {Θ} {D} π ν (mulH {X} p f))

    mass₁ : ∫ᴹ {X} J₁ one ≈ 1#
    mass₁ = trans (J1-int one) (trans (∫ᴹ-cong {Θ} π {mean one} {constW {Θ} 1#} mean-one) π-mass)

    -- data independent given θ
    J2-prod : ∀ f g → ∫ᴹ {Y} J₂ (mulH {Y} (_∘H_ S f y₁) (_∘H_ S g y₂)) ≈ ∫ᴹ {Θ} π (mulH {Θ} (mean f) (mean g))
    J2-prod f g = trans (∫-dens {Y} base w h)
      (trans (∫-prod′ {Θ} {DD π ν p r fin} π (prodPre {D} {D} ν ν) (mulH {Y} w h))
        (∫ᴹ-cong {Θ} π {intR {Θ} {DD π ν p r fin} (prodPre {D} {D} ν ν) (mulH {Y} w h)} {mulH {Θ} (mean f) (mean g)}
          pointwise))
      where
      base : C.Pre (XW Y)
      base = prodPre {Θ} {DD π ν p r fin} π (prodPre {D} {D} ν ν)

      w h : Hom S Y WQ
      w = mulH {Y} (_∘H_ S p y₁) (_∘H_ S p y₂)
      h = mulH {Y} (_∘H_ S f y₁) (_∘H_ S g y₂)

      pointwise : ∀ θ → map (intR {Θ} {DD π ν p r fin} (prodPre {D} {D} ν ν) (mulH {Y} w h)) ⟨$⟩ θ
                        ≈ (map (mean f) ⟨$⟩ θ) * (map (mean g) ⟨$⟩ θ)
      pointwise θ = trans (intR-pt {Θ} {DD π ν p r fin} (prodPre {D} {D} ν ν) (mulH {Y} w h) θ)
        (trans (∫ᴹ-cong {DD π ν p r fin} (prodPre {D} {D} ν ν)
                  {fixH {Θ} {DD π ν p r fin} θ (mulH {Y} w h)}
                  {mulH {DD π ν p r fin} (_∘H_ S F (fstQ S)) (_∘H_ S G (sndQ S))}
                  (λ _ → solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl _ _ _ _))
          (trans (∫-rect {D} {D} ν ν F G) (sym (*-cong (mean-pt f θ) (mean-pt g θ)))))
        where
        F G : Hom S D WQ
        F = mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ f)
        G = mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ g)

    -- the marginals of one datum
    J2-first : ∀ f → ∫ᴹ {Y} J₂ (_∘H_ S f y₁) ≈ ∫ᴹ {X} J₁ f
    J2-first f = trans (∫ᴹ-cong {Y} J₂ {_∘H_ S f y₁} {mulH {Y} (_∘H_ S f y₁) (_∘H_ S one y₂)}
                          (λ _ → sym (*-identityʳ _)))
      (trans (J2-prod f one) (trans (∫ᴹ-cong {Θ} π {mulH {Θ} (mean f) (mean one)} {mean f}
                                      (λ θ → trans (*-cong refl (mean-one θ)) (*-identityʳ _)))
        (sym (J1-int f))))

    J2-second : ∀ f → ∫ᴹ {Y} J₂ (_∘H_ S f y₂) ≈ ∫ᴹ {X} J₁ f
    J2-second f = trans (∫ᴹ-cong {Y} J₂ {_∘H_ S f y₂} {mulH {Y} (_∘H_ S one y₁) (_∘H_ S f y₂)}
                          (λ _ → sym (*-identityˡ _)))
      (trans (J2-prod one f) (trans (∫ᴹ-cong {Θ} π {mulH {Θ} (mean one) (mean f)} {mean f}
                                      (λ θ → trans (*-cong (mean-one θ) refl) (*-identityˡ _)))
        (sym (J1-int f))))

    -- the parts of r, r² and of the means
    a b Sp Sn : Hom S X WQ
    a = posT r
    b = negT r
    Sp = posT (sqr π ν p r fin)
    Sn = negT (sqr π ν p r fin)

    m : SgT Θ
    m = meanr π ν p r fin

    Mp Mn : Hom S Θ WQ
    Mp = posT (m *T m)
    Mn = negT (m *T m)

    Pp Pn : Hom S Y WQ
    Pp = posT (pairSq π ν p r fin)
    Pn = negT (pairSq π ν p r fin)

    -- cross terms
    K : Hom S X WQ → Hom S X WQ → Hom S Y WQ
    K f g = mulH {Y} (_∘H_ S f y₁) (_∘H_ S g y₂)

    K′ : Hom S X WQ → Hom S X WQ → Hom S Y WQ
    K′ f g = mulH {Y} (_∘H_ S f y₂) (_∘H_ S g y₁)

    K′-int : ∀ f g → ∫ᴹ {Y} J₂ (K′ f g) ≈ ∫ᴹ {Θ} π (mulH {Θ} (mean g) (mean f))
    K′-int f g = trans (∫ᴹ-cong {Y} J₂ {K′ f g} {K g f} (λ _ → *-comm _ _)) (J2-prod g f)

    Cp Cn : Hom S Y WQ
    Cp = addX {Y} (K a a) (K b b)
    Cn = addX {Y} (K a b) (K b a)

    C′p C′n : Hom S Y WQ
    C′p = addX {Y} (K′ a a) (K′ b b)
    C′n = addX {Y} (K′ a b) (K′ b a)

    Pp-split : ∀ y → map Pp ⟨$⟩ y ≈ map (addX {Y} (addX {Y} (_∘H_ S Sp y₁) (_∘H_ S Sp y₂)) (addX {Y} Cp C′p)) ⟨$⟩ y
    Pp-split y = solve 4 (λ a₁ a₂ b₁ b₂ →
        (a₁ :+ a₂) :* (a₁ :+ a₂) :+ (b₁ :+ b₂) :* (b₁ :+ b₂)
        := ((a₁ :* a₁ :+ b₁ :* b₁) :+ (a₂ :* a₂ :+ b₂ :* b₂))
           :+ ((a₁ :* a₂ :+ b₁ :* b₂) :+ (a₂ :* a₁ :+ b₂ :* b₁))) refl
      (map a ⟨$⟩ (map y₁ ⟨$⟩ y)) (map a ⟨$⟩ (map y₂ ⟨$⟩ y))
      (map b ⟨$⟩ (map y₁ ⟨$⟩ y)) (map b ⟨$⟩ (map y₂ ⟨$⟩ y))

    Pn-split : ∀ y → map Pn ⟨$⟩ y ≈ map (addX {Y} (addX {Y} (_∘H_ S Sn y₁) (_∘H_ S Sn y₂)) (addX {Y} Cn C′n)) ⟨$⟩ y
    Pn-split y = solve 4 (λ a₁ a₂ b₁ b₂ →
        (a₁ :+ a₂) :* (b₁ :+ b₂) :+ (b₁ :+ b₂) :* (a₁ :+ a₂)
        := ((a₁ :* b₁ :+ b₁ :* a₁) :+ (a₂ :* b₂ :+ b₂ :* a₂))
           :+ ((a₁ :* b₂ :+ b₁ :* a₂) :+ (a₂ :* b₁ :+ b₂ :* a₁))) refl
      (map a ⟨$⟩ (map y₁ ⟨$⟩ y)) (map a ⟨$⟩ (map y₂ ⟨$⟩ y))
      (map b ⟨$⟩ (map y₁ ⟨$⟩ y)) (map b ⟨$⟩ (map y₂ ⟨$⟩ y))

    -- ∫ (S∘x₁ + S∘x₂) + (C + C′)
    split-int : ∀ (P : Hom S Y WQ) (Sq : Hom S X WQ) (C C′ : Hom S Y WQ) →
      (∀ y → map P ⟨$⟩ y ≈ map (addX {Y} (addX {Y} (_∘H_ S Sq y₁) (_∘H_ S Sq y₂)) (addX {Y} C C′)) ⟨$⟩ y) →
      ∫ᴹ {Y} J₂ P ≈ (∫ᴹ {X} J₁ Sq + ∫ᴹ {X} J₁ Sq) + (∫ᴹ {Y} J₂ C + ∫ᴹ {Y} J₂ C′)
    split-int P Sq C C′ eq = trans (∫ᴹ-cong {Y} J₂ {P} {addX {Y} (addX {Y} (_∘H_ S Sq y₁) (_∘H_ S Sq y₂)) (addX {Y} C C′)} eq)
      (trans (∫ᴹ-addX {Y} J₂ (addX {Y} (_∘H_ S Sq y₁) (_∘H_ S Sq y₂)) (addX {Y} C C′))
        (+-cong (trans (∫ᴹ-addX {Y} J₂ (_∘H_ S Sq y₁) (_∘H_ S Sq y₂)) (+-cong (J2-first Sq) (J2-second Sq)))
                (∫ᴹ-addX {Y} J₂ C C′)))

    -- ∫ C = ∫ (mean)²
    Cp-int : ∫ᴹ {Y} J₂ Cp ≈ ∫ᴹ {Θ} π Mp
    Cp-int = trans (∫ᴹ-addX {Y} J₂ (K a a) (K b b))
      (trans (+-cong (J2-prod a a) (J2-prod b b))
        (sym (∫ᴹ-addX {Θ} π (mulH {Θ} (mean a) (mean a)) (mulH {Θ} (mean b) (mean b)))))

    Cn-int : ∫ᴹ {Y} J₂ Cn ≈ ∫ᴹ {Θ} π Mn
    Cn-int = trans (∫ᴹ-addX {Y} J₂ (K a b) (K b a))
      (trans (+-cong (J2-prod a b) (J2-prod b a))
        (sym (∫ᴹ-addX {Θ} π (mulH {Θ} (mean a) (mean b)) (mulH {Θ} (mean b) (mean a)))))

    C′p-int : ∫ᴹ {Y} J₂ C′p ≈ ∫ᴹ {Θ} π Mp
    C′p-int = trans (∫ᴹ-cong {Y} J₂ {C′p} {Cp} (λ _ → +-cong (*-comm _ _) (*-comm _ _))) Cp-int

    C′n-int : ∫ᴹ {Y} J₂ C′n ≈ ∫ᴹ {Θ} π Mn
    C′n-int = trans (∫ᴹ-cong {Y} J₂ {C′n} {Cn} (λ _ → trans (+-cong (*-comm _ _) (*-comm _ _)) (+-comm _ _))) Cn-int

    Pp-int : ∫ᴹ {Y} J₂ Pp ≈ (∫ᴹ {X} J₁ Sp + ∫ᴹ {X} J₁ Sp) + (∫ᴹ {Θ} π Mp + ∫ᴹ {Θ} π Mp)
    Pp-int = trans (split-int Pp Sp Cp C′p Pp-split) (+-cong refl (+-cong Cp-int C′p-int))

    Pn-int : ∫ᴹ {Y} J₂ Pn ≈ (∫ᴹ {X} J₁ Sn + ∫ᴹ {X} J₁ Sn) + (∫ᴹ {Θ} π Mn + ∫ᴹ {Θ} π Mn)
    Pn-int = trans (split-int Pn Sn Cn C′n Pn-split) (+-cong refl (+-cong Cn-int C′n-int))

    Mn≤Mp : ∫ᴹ {Θ} π Mn ≤ ∫ᴹ {Θ} π Mp
    Mn≤Mp = ∫ᴹ-monoX π {Mn} {Mp} (λ θ → below (map (mean a) ⟨$⟩ θ) (map (mean b) ⟨$⟩ θ))
      where
      below : ∀ u v → u * v + v * u ≤ u * u + v * v
      below u v = ≤-trans (≤-reflexive (+-cong (refl {u * v}) (*-comm v u))) (two-ab u v)

  --------------------------------------------------------------------
  -- step 1

  module _ (i : Int {Y} J₂ (pairSq π ν p r fin)) where

    private
      cross : ∀ u v → u * v + v * u ≤ (u * u + v * v) + (u * u + v * v)
      cross u v = +-mono (ab≤ u v) (≤-trans (≤-reflexive (*-comm v u)) (ab≤ u v))

      -- the sum of the parts is finite
      from-Pp : ∀ {x} → x ≤ ∫ᴹ {Y} J₂ Pp → Bnd x
      from-Pp le = bnd≤ {Y} le (proj₁ i)

      Sp-fin : Bnd (∫ᴹ {X} J₁ Sp)
      Sp-fin = from-Pp (≤-trans ≤-+ʳ (≤-trans ≤-+ʳ (≤-reflexive (sym Pp-int))))

      Mp-fin : Bnd (∫ᴹ {Θ} π Mp)
      Mp-fin = from-Pp (≤-trans ≤-+ʳ (≤-trans (≤-reflexive (+-comm _ _))
                 (≤-trans ≤-+ʳ (≤-reflexive (trans (+-comm _ _) (sym Pp-int))))))

    j : Int {X} J₁ (sqr π ν p r fin)
    j = Sp-fin , bnd≤ {X} (≤-trans (∫ᴹ-monoX J₁ {Sn} {addX {X} Sp Sp} (λ x →
                     cross (map a ⟨$⟩ x) (map b ⟨$⟩ x)))
                   (≤-reflexive (∫ᴹ-addX {X} J₁ Sp Sp)))
                 (Is-+ {_} {_} Sp-fin Sp-fin)

    k : Int {Θ} π (m *T m)
    k = Mp-fin , bnd≤ {Θ} Mn≤Mp Mp-fin

    identity : Ex {Y} J₂ (pairSq π ν p r fin) i ≃
      ((Ex {X} J₁ (sqr π ν p r fin) j +S Ex {X} J₁ (sqr π ν p r fin) j) +S
       (Ex {Θ} π (m *T m) k +S Ex {Θ} π (m *T m) k))
    identity = mk≃ 0# Is-0 (+-cong (+-cong Pp-int (sym Pn-int)) refl)

    half : (Ex {X} J₁ (sqr π ν p r fin) j +S Ex {X} J₁ (sqr π ν p r fin) j) ≤S Ex {Y} J₂ (pairSq π ν p r fin) i
    half = ≤S-intro (≤-trans (+-mono ≤-refl (≤-reflexive Pn-int))
      (≤-trans (+-mono ≤-refl (+-mono ≤-refl (+-mono Mn≤Mp Mn≤Mp)))
        (≤-reflexive (trans
          (solve 3 (λ s n t → (s :+ s) :+ ((n :+ n) :+ (t :+ t)) := ((s :+ s) :+ (t :+ t)) :+ (n :+ n)) refl
             (∫ᴹ {X} J₁ Sp) (∫ᴹ {X} J₁ Sn) (∫ᴹ {Θ} π Mp))
          (+-cong (sym Pp-int) refl)))))

  --------------------------------------------------------------------
  -- step 2

  private
    qfix : ∀ θ → Hom S D WQ
    qfix θ = fixH {Θ} {D} θ qq

    normal₁ : ∫ᴹ {X} J₁ (expWT (-T r)) ≈ 1#
    normal₁ = trans (J1-int (expWT (-T r)))
      (trans (∫ᴹ-cong {Θ} π {mean (expWT (-T r))} {constW {Θ} 1#} (λ θ →
                trans (mean-pt (expWT (-T r)) θ) (trans (∫ᴹ-cong {D} ν
                  {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ (expWT (-T r)))} {qfix θ} (λ _ → refl)) (q-mass θ))))
        π-mass)

  mean-square-KL : (low : LowerBounded π ν p r fin) (j₁ : Int {X} J₁ (sqr π ν p r fin)) →
    Σ[ i ∈ Int {X} J₁ r ] (Ex {X} J₁ r i ≤S Ex {X} J₁ (sqr π ν p r fin) j₁)
  mean-square-KL low j₁ = E.int J₁ r fin mass₁ normal₁ low j₁ , E.bound J₁ r fin mass₁ normal₁ low j₁

  module _ (low : LowerBounded π ν p r fin) (θ : Pt Θ)
           (j₁ : Int {D} (Pθ π ν p r fin θ) (atθ π ν p r fin θ (sqr π ν p r fin))) where

    private
      g : SgT D
      g = atθ π ν p r fin θ r

      fg : FinT g
      fg x = fin (θ , x)

      P Q : C.Pre (XW D)
      P = Pθ π ν p r fin θ
      Q = Qθ π ν p r fin θ

      pθ : Hom S D WQ
      pθ = fixH {Θ} {D} θ p

      ρ : Hom S D WQ
      ρ = expWT g

      massP : ∫ᴹ {D} P (constW {D} 1#) ≈ 1#
      massP = trans (∫-dens {D} ν pθ (constW {D} 1#))
        (trans (∫ᴹ-cong {D} ν {mulH {D} pθ (constW {D} 1#)} {pθ} (λ _ → *-identityʳ _)) (p-mass θ))

      normalP : ∫ᴹ {D} P (expWT (-T g)) ≈ 1#
      normalP = trans (∫-dens {D} ν pθ (expWT (-T g)))
        (trans (∫ᴹ-cong {D} ν {mulH {D} pθ (expWT (-T g))} {qfix θ} (λ _ → refl)) (q-mass θ))

      lowθ : ∀ x → (-S 1S) ≤S atSg g fg x
      lowθ x = low (θ , x)

      -- e^{−t} e^{t} = 1
      cancel : ∀ x → (map (expWT (-T g)) ⟨$⟩ x) * (map ρ ⟨$⟩ x) ≈ 1#
      cancel x = trans (sym (expW-+ (-S t) t))
        (trans (expW-cong { (-S t) +S t} {0S} (Bounded.+S-inverseˡ A t)) expW-0)
        where
        t : Sg
        t = atSg g fg x

      dens : _≈ᴹ_ {D} (densPre {D} Q ρ) P
      dens f = trans (∫-dens {D} Q ρ f) (trans (∫-dens {D} ν (qfix θ) (mulH {D} ρ f))
        (trans (∫ᴹ-cong {D} ν {mulH {D} (qfix θ) (mulH {D} ρ f)} {mulH {D} pθ f} pointwise)
          (sym (∫-dens {D} ν pθ f))))
        where
        pointwise : ∀ x → map (mulH {D} (qfix θ) (mulH {D} ρ f)) ⟨$⟩ x ≈ map (mulH {D} pθ f) ⟨$⟩ x
        pointwise x = trans (solve 4 (λ p e e′ f → (p :* e) :* (e′ :* f) := p :* ((e :* e′) :* f)) refl
                               (map pθ ⟨$⟩ x) (map (expWT (-T g)) ⟨$⟩ x) (map ρ ⟨$⟩ x) (map f ⟨$⟩ x))
          (*-cong refl (trans (*-cong (cancel x) refl) (*-identityˡ _)))

      klint : KLInt {D} Q ρ
      klint = KLInt-fin {D} Q ρ (bnd1 (trans (∫-dens {D} ν (qfix θ) (constW {D} 1#))
        (trans (∫ᴹ-cong {D} ν {mulH {D} (qfix θ) (constW {D} 1#)} {qfix θ} (λ _ → *-identityʳ _)) (q-mass θ))))

      i : Int {D} P g
      i = E.int P g fg massP normalP lowθ j₁

      value : KL {D} Q ρ klint ≃∞ ι∞ (Ex {D} P g i)
      value = mk≃∞ 0# Is-0 (+-cong both refl)
        where
        lP lN : Hom S D WQ
        lP = _∘H_ S logPH ρ
        lN = _∘H_ S logNH ρ

        both : ∫ᴹ {D} (densPre {D} Q ρ) lP + ∫ᴹ {D} P (negT g) ≈ ∫ᴹ {D} P (posT g) + ∫ᴹ {D} (densPre {D} Q ρ) lN
        both = trans (+-cong (dens lP) refl) (trans (sym (∫ᴹ-addX {D} P lP (negT g)))
          (trans (∫ᴹ-cong {D} P {addX {D} lP (negT g)} {addX {D} (posT g) lN} (λ x → log-expW-eq (atSg g fg x)))
            (trans (∫ᴹ-addX {D} P (posT g) lN) (+-cong refl (sym (dens lN))))))

    per-datum :
      Σ[ i ∈ Int {D} P g ] (_≈ᴹ_ {D} (densPre {D} Q ρ) P ×
        Σ[ k ∈ KLInt {D} Q ρ ] ((KL {D} Q ρ k ≃∞ ι∞ (Ex {D} P g i)) ×
          (Ex {D} P g i ≤S Ex {D} P (atθ π ν p r fin θ (sqr π ν p r fin)) j₁)))
    per-datum = i , dens , klint , value , E.bound P g fg massP normalP lowθ j₁

----------------------------------------------------------------------------

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
         (r : SgT (_×Q_ S Θ D)) (fin : FinT r) where

  pair-identity : PairIdentity π ν p r fin
  pair-identity norm i = j π ν p r fin norm i , k π ν p r fin norm i , identity π ν p r fin norm i

  pair-bound : PairBound π ν p r fin
  pair-bound norm κ i le = j π ν p r fin norm i , ≤S-trans (half π ν p r fin norm i) le

  mean-square-kl : MeanSquareKL π ν p r fin
  mean-square-kl norm = mean-square-KL π ν p r fin norm

  per-datum-kl : PerDatumKL π ν p r fin
  per-datum-kl norm = per-datum π ν p r fin norm
