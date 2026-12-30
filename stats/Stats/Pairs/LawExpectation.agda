{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A probability measure has an expectation, and products of square
-- integrable functions are integrable for it (Exists and ProductsOf of
-- Stats.Pairs.QualityStatements).
--
--   Ok g     some finite integrable test of qbs has the values g
--   mean g   its expectation; by monotonicity it does not depend on the test
--   product  the parts of f and g are normalised first (f⁺ ∸ f⁻, f⁻ ∸ f⁺),
--            as those of a test may be large where the value is small;
--            the parts of the product are then at most (f²)⁺ + (g²)⁺
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.LawExpectation (lem₁ : LEM₁) where

open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.InfAlg using (module InfAlg)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  +-identityˡ; +-identityʳ; zeroˡ; zeroʳ; ≤-trans; ≤-reflexive; ≤-+ʳ; +-mono; *-mono; 0-least;
  commutativeSemiring) renaming (Carrier to ∣A∣)
open Bounded A using (Sg; module Sg; _≃_; mk≃; _+S_; _*S_; 0S; Bnd; ≃-refl; ≃-sym; ≃-trans; *S-cong; +S-cong; finite)
open SubSemiring finite using (Is-0; Is-+; Is-*)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; module C)
open FatouAux lem₁ using (addX; monusH)
open InfAlg lem₁ using (cancel-bnd)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open MonusAlg lem₁ using (monus-le; monus-swap; cut-total)
open Monus lem₁ using (monus; monus-zero)
open ExpWeight lem₁ using (atSg)
open ExpFamilyPostAux lem₁ using (atSg-+; atSg-scale; atSg-const)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈; ∫+; Int-+; Int-scale; Int-dom; Ex-+; Ex-scale; Ex-mono)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-antisym; ≃⇒≤S; ≤S-trans; ≤S-stable; ≤S⇒≯S)
open SignedTest lem₁ using (SgT; FinT; posT; negT; at⁺; at⁻; _+T_; _*T_; scaleT; constT; FinT-+T;
  FinT-scaleT; FinT-constT)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)

open import UAT.Pairs.ScalingStatements F L using (Expectation)

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
open import Stats.Pairs.HeadAtNStatements lem₁ using (Mass₁)
open import Stats.Pairs.QualityStatements lem₁ using (Represents; Exists; ProductsOf)
open import Stats.Pairs.GibbsPoint lem₁ using (∫const)

------------------------------------------------------------------------
-- Cuts

private
  cross : ∀ a b → a ≈ 0# ⊎ b ≈ 0# → a * b + b * a ≈ 0#
  cross a b (inj₁ a0) = trans (+-cong (trans (*-cong a0 refl) (zeroˡ b)) (trans (*-cong refl a0) (zeroʳ b)))
    (+-identityˡ 0#)
  cross a b (inj₂ b0) = trans (+-cong (trans (*-cong refl b0) (zeroʳ a)) (trans (*-cong b0 refl) (zeroˡ a)))
    (+-identityˡ 0#)

  square : ∀ a b → a ≈ 0# ⊎ b ≈ 0# → a * a + b * b ≈ (a + b) * (a + b)
  square a b z = sym (trans
    (solve 2 (λ a b → (a :+ b) :* (a :+ b) := (a :* a :+ b :* b) :+ (a :* b :+ b :* a)) refl a b)
    (trans (+-cong refl (cross a b z)) (+-identityʳ _)))

  young : ∀ a b → a * b ≤ a * a + b * b
  young a b = go (cut-total a b)
    where
    go : a ≤ b ⊎ b ≤ a → a * b ≤ a * a + b * b
    go (inj₁ h) = ≤-trans (≤-reflexive (*-comm a b))
      (≤-trans (*-mono b h) (≤-trans (≤-+ʳ {b * b} {a * a}) (≤-reflexive (+-comm _ _))))
    go (inj₂ h) = ≤-trans (*-mono a h) (≤-+ʳ {a * a} {b * b})

------------------------------------------------------------------------

module _ {Y : QBS S} (P : C.Pre (XW Y)) where

  -- monotonicity of the expectation, in the order of signed values
  Ex-≤ : ∀ (f g : SgT Y) (ff : FinT f) (fg : FinT g) (i : Int {Y} P f) (j : Int {Y} P g) →
    (∀ y → atSg f ff y ≤S atSg g fg y) → Ex {Y} P f i ≤S Ex {Y} P g j
  Ex-≤ f g ff fg i j le = ≤S-intro (Ex-mono P f g (λ y → ≤S-cancel (le y)))

  Ex-ext : ∀ (f g : SgT Y) (ff : FinT f) (fg : FinT g) (i : Int {Y} P f) (j : Int {Y} P g) →
    (∀ y → atSg f ff y ≃ atSg g fg y) → Ex {Y} P f i ≃ Ex {Y} P g j
  Ex-ext f g ff fg i j e = ≤S-antisym (Ex-≤ f g ff fg i j (λ y → ≃⇒≤S (e y)))
    (Ex-≤ g f fg ff j i (λ y → ≃⇒≤S (≃-sym (e y))))

  private
    Ok : (Pt Y → Sg) → Set₁
    Ok g = Σ[ f ∈ SgT Y ] Σ[ fin ∈ FinT f ] (Int {Y} P f × (∀ y → atSg f fin y ≃ g y))

    value : ∀ {g} → Ok g → Sg
    value (f , _ , i , _) = Ex {Y} P f i

    same : ∀ {g h} (o : Ok g) (o′ : Ok h) → (∀ y → g y ≃ h y) → value o ≃ value o′
    same (f , ff , i , e) (f′ , ff′ , i′ , e′) gh =
      Ex-ext f f′ ff ff′ i i′ (λ y → ≃-trans (e y) (≃-trans (gh y) (≃-sym (e′ y))))

    choose : ∀ {g} → Ok g ⊎ ¬ Ok g → Sg
    choose (inj₁ o) = value o
    choose (inj₂ _) = 0S

    mean : (Pt Y → Sg) → Sg
    mean g = choose (lem₁ (Ok g))

    mean-is : ∀ g (o : Ok g) → mean g ≃ value o
    mean-is g o = go (lem₁ (Ok g))
      where
      go : (d : Ok g ⊎ ¬ Ok g) → choose d ≃ value o
      go (inj₁ o′) = same o′ o (λ _ → ≃-refl)
      go (inj₂ n)  = ⊥-elim (n o)

    ok-cong : ∀ {f g : Pt Y → Sg} → (∀ y → f y ≃ g y) → Ok f → Ok g
    ok-cong e (t , ft , i , h) = t , ft , i , λ y → ≃-trans (h y) (e y)

    ok-+ : ∀ {f g} → Ok f → Ok g → Ok (λ y → f y +S g y)
    ok-+ (s , fs , i , e) (t , ft , j , e′) = s +T t , FinT-+T fs ft , Int-+ P i j ,
      λ y → ≃-trans (atSg-+ fs ft y) (+S-cong (e y) (e′ y))

    ok-* : ∀ c {f} → Ok f → Ok (λ y → c *S f y)
    ok-* c (s , fs , i , e) = scaleT c s , FinT-scaleT c fs , Int-scale P c i ,
      λ y → ≃-trans (atSg-scale c fs y) (*S-cong ≃-refl (e y))

    mean-mono : ∀ {f g} → Ok f → Ok g → (∀ y → ¬ ¬ (f y ≤S g y)) →
      mean f ≤S mean g
    mean-mono {f} {g} o@(s , fs , i , e) o′@(t , ft , j , e′) le =
      ≤S-trans (≃⇒≤S (mean-is f o)) (≤S-trans
        (Ex-≤ s t fs ft i j (λ y → ≤S-trans (≃⇒≤S (e y))
          (≤S-trans (≤S-stable (le y)) (≃⇒≤S (≃-sym (e′ y))))))
        (≃⇒≤S (≃-sym (mean-is g o′))))

  module _ (m : Mass₁ {Y} P) where

    private
      int-const : ∀ c → Int {Y} P (constT c)
      int-const c = bnd≈ {Y} {∫ᴹ {Y} P (constW {Y} (Sg.pos c))} {Sg.pos c} (∫const {Y} P m (Sg.pos c)) (Sg.pos-fin c) ,
                    bnd≈ {Y} {∫ᴹ {Y} P (constW {Y} (Sg.neg c))} {Sg.neg c} (∫const {Y} P m (Sg.neg c)) (Sg.neg-fin c)

      ex-const : ∀ c → Ex {Y} P (constT c) (int-const c) ≃ c
      ex-const c = mk≃ 0# Is-0 (+-cong (+-cong (∫const {Y} P m (Sg.pos c)) (sym (∫const {Y} P m (Sg.neg c)))) refl)

      ok-const : ∀ c → Ok (λ _ → c)
      ok-const c = constT c , FinT-constT c , int-const c , atSg-const c

    law : Expectation (Pt Y)
    law = record
      { Ok         = Ok
      ; mean       = mean
      ; ok-cong    = ok-cong
      ; ok-const   = ok-const
      ; ok-+       = ok-+
      ; ok-*       = ok-*
      ; mean-const = λ c → ≃-trans (mean-is _ (ok-const c)) (ex-const c)
      ; mean-+     = λ {f} {g} o@(s , _ , i , _) o′@(t , _ , j , _) →
          ≃-trans (mean-is _ (ok-+ o o′)) (≃-trans (Ex-+ P s t i j)
            (+S-cong (≃-sym (mean-is f o)) (≃-sym (mean-is g o′))))
      ; mean-*     = λ c {f} o@(s , _ , i , _) →
          ≃-trans (mean-is _ (ok-* c o)) (≃-trans (Ex-scale P c s i) (*S-cong ≃-refl (≃-sym (mean-is f o))))
      ; mean-mono  = λ o o′ le → ≤S⇒≯S (mean-mono o o′ le)
      }

    represents : Represents {Y} P law
    represents = record
      { into = λ f fin i → let o = (f , fin , i , λ _ → ≃-refl) in o , mean-is (atSg f fin) o
      ; only = λ _ o → o
      }

exists : ∀ {Y : QBS S} → Exists {Y}
exists P m = law P m , represents P m

------------------------------------------------------------------------
-- Products

private
  module _ {Y : QBS S} (f : SgT Y) (fin : FinT f) where

    norm : SgT Y
    norm = monusH (posT f) (negT f) (λ y → bnd-rat _ (proj₂ (fin y))) ,
           monusH (negT f) (posT f) (λ y → bnd-rat _ (proj₁ (fin y)))

    norm-fin : FinT norm
    norm-fin y = bnd≤ {Y} {monus (at⁺ f y) (at⁻ f y)} {at⁺ f y} (monus-le _ _ (proj₂ (fin y))) (proj₁ (fin y)) ,
                 bnd≤ {Y} {monus (at⁻ f y) (at⁺ f y)} {at⁻ f y} (monus-le _ _ (proj₁ (fin y))) (proj₂ (fin y))

    norm-value : ∀ y → atSg norm norm-fin y ≃ atSg f fin y
    norm-value y = mk≃ 0# Is-0 (+-cong (trans (+-comm _ _)
      (trans (sym (monus-swap (at⁺ f y) (at⁻ f y) (proj₁ (fin y)) (proj₂ (fin y)))) refl)) refl)

    norm-zero : ∀ y → at⁺ norm y ≈ 0# ⊎ at⁻ norm y ≈ 0#
    norm-zero y = go (cut-total (at⁺ f y) (at⁻ f y))
      where
      go : at⁺ f y ≤ at⁻ f y ⊎ at⁻ f y ≤ at⁺ f y → at⁺ norm y ≈ 0# ⊎ at⁻ norm y ≈ 0#
      go (inj₁ h) = inj₁ (monus-zero _ _ h)
      go (inj₂ h) = inj₂ (monus-zero _ _ h)

  FinT-*T : ∀ {Y : QBS S} {f g : SgT Y} → FinT f → FinT g → FinT (f *T g)
  FinT-*T ff fg y =
    Is-+ (Is-* (proj₁ (ff y)) (proj₁ (fg y))) (Is-* (proj₂ (ff y)) (proj₂ (fg y))) ,
    Is-+ (Is-* (proj₁ (ff y)) (proj₂ (fg y))) (Is-* (proj₂ (ff y)) (proj₁ (fg y)))

  atSg-*T : ∀ {Y : QBS S} {f g : SgT Y} (ff : FinT f) (fg : FinT g) y →
    atSg (f *T g) (FinT-*T ff fg) y ≃ atSg f ff y *S atSg g fg y
  atSg-*T ff fg y = mk≃ 0# Is-0 refl

  -- a test h of the square of a normalised test f has h⁺ ≥ (f⁺ + f⁻)²
  above : ∀ {Y : QBS S} (f h : SgT Y) (ff : FinT f) (fh : FinT h) y → at⁺ f y ≈ 0# ⊎ at⁻ f y ≈ 0# →
    atSg h fh y ≃ atSg f ff y *S atSg f ff y → (at⁺ f y + at⁻ f y) * (at⁺ f y + at⁻ f y) ≤ at⁺ h y
  above f h ff fh y z (mk≃ k fk e) = ≤-trans (≤-+ʳ {s} {at⁻ h y}) (≤-reflexive (sym eq))
    where
    a b s : ∣A∣
    a = at⁺ f y
    b = at⁻ f y
    s = (a + b) * (a + b)
    eq : at⁺ h y ≈ s + at⁻ h y
    eq = cancel-bnd fk (trans (+-comm k _) (trans (+-cong (sym (trans (+-cong refl (cross a b z)) (+-identityʳ _))) refl)
      (trans e (trans (+-cong (+-cong (square a b z) refl) refl) (+-comm _ k)))))

products-of : ∀ {Y : QBS S} → ProductsOf {Y}
products-of {Y} P m E rep f g (okf , okff) (okg , okgg) = go
  (Represents.only rep f okf) (Represents.only rep g okg)
  (Represents.only rep _ okff) (Represents.only rep _ okgg)
  where
  Test : (Pt Y → Sg) → Set₁
  Test v = Σ[ t ∈ SgT Y ] Σ[ fin ∈ FinT t ] (Int {Y} P t × (∀ y → atSg t fin y ≃ v y))

  go : Test f → Test g → Test (λ y → f y *S f y) → Test (λ y → g y *S g y) →
    Expectation.Ok E (λ y → f y *S g y)
  go (s , fs , _ , es) (t , ft , _ , et) (h , fh , ih , eh) (k , fk , ik , ek) =
    Expectation.ok-cong E value (proj₁ (Represents.into rep u fu iu))
    where
    s′ t′ u : SgT Y
    s′ = norm s fs
    t′ = norm t ft
    u  = s′ *T t′

    fs′ : FinT s′
    fs′ = norm-fin s fs
    ft′ : FinT t′
    ft′ = norm-fin t ft
    fu : FinT u
    fu = FinT-*T fs′ ft′

    es′ : ∀ y → atSg s′ fs′ y ≃ f y
    es′ y = ≃-trans (norm-value s fs y) (es y)
    et′ : ∀ y → atSg t′ ft′ y ≃ g y
    et′ y = ≃-trans (norm-value t ft y) (et y)

    value : ∀ y → atSg u fu y ≃ f y *S g y
    value y = ≃-trans (atSg-*T fs′ ft′ y) (*S-cong (es′ y) (et′ y))

    bound : ∀ y → at⁺ u y + at⁻ u y ≤ at⁺ h y + at⁺ k y
    bound y = ≤-trans (≤-reflexive
        (solve 4 (λ a b c d → (a :* c :+ b :* d) :+ (a :* d :+ b :* c) := (a :+ b) :* (c :+ d))
          refl (at⁺ s′ y) (at⁻ s′ y) (at⁺ t′ y) (at⁻ t′ y)))
      (≤-trans (young (at⁺ s′ y + at⁻ s′ y) (at⁺ t′ y + at⁻ t′ y)) (+-mono
        (above s′ h fs′ fh y (norm-zero s fs y) (≃-trans (eh y) (*S-cong (≃-sym (es′ y)) (≃-sym (es′ y)))))
        (above t′ k ft′ fk y (norm-zero t ft y) (≃-trans (ek y) (*S-cong (≃-sym (et′ y)) (≃-sym (et′ y)))))))

    iu : Int {Y} P u
    iu = Int-dom P u (addX {Y} (posT h) (posT k))
      (bnd≈ {Y} {∫ᴹ {Y} P (addX {Y} (posT h) (posT k))} {∫ᴹ {Y} P (posT h) + ∫ᴹ {Y} P (posT k)}
        (∫+ P (posT h) (posT k)) (Is-+ {∫ᴹ {Y} P (posT h)} {∫ᴹ {Y} P (posT k)} (proj₁ ih) (proj₁ ik))) bound
