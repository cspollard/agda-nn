{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Second moments of signed tests under a measure of mass 1, used by
-- Stats.Pairs.AverageFree.
--
--   E-shift, E-centre, centre-≤   E (g − c)², and recentring at the mean
--   jensen, jensen⁺               (E g)² ≤ E g²
--   E-dot                         E g (v · s) = Σ vᵢ E g sᵢ
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageFreeMoments (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Func; _⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; +-cong; *-cong; *-identityʳ; zeroˡ; zeroʳ; ≤-reflexive; +-mono; ≤-+ʳ) renaming (≤-trans to ≤-transΩ; +-comm to +-commΩ;
  +-identityˡ to +-identityˡΩ; +-identityʳ to +-identityʳΩ; refl to reflΩ; sym to symΩ; trans to transΩ; *-identityˡ to *-identityˡΩ)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; signedRing)
open Sg
open SubSemiring finite using (Is-0; Is-+)
open SgLinAlg signedRing using (Vec; Σ-cong; Σ-+; Σ-scale) renaming (Σ to ΣS; _·_ to _∙_)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (posT; negT)
open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-prod′; ∫-rect)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-stable; ≤S⇒≯S; ≤S-cancel)
open Hom using (map)
open SignedExpect lem₁ using (Int-+; Int-scale; bnd≤; bnd≈)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageFreeBase lem₁
open import Stats.Pairs.AverageFreeStatements lem₁

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (≤-trans; ≤-respˡ-≈; ≤-respʳ-≈; 0<1; <⇒≤; +-identityˡ; +-identityʳ; +-comm;
  -‿inverseʳ; distribʳ; *-identityˡ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; *-mono-<-pos; *-mono-≤-nonneg)

open R using (solve; _:=_; _:+_; _:*_; :-_)

open import Stats.Pairs.AverageFreeOrder lem₁

module Moments {X : QBS S} (M : C.Pre (XW X)) (mass : ∫ᴹ {X} M (constW {X} (OmegaSemiring.1# A)) ≈ OmegaSemiring.1# A) where
  open Expect M mass

  -- E (g − c)² = E g² − 2 c E g + c², as tests
  private
    expand : ∀ g c → FT X
    expand g c = (sqᵗ g ⊕ᵗ κᵗ (-S (c +S c)) ⊗ᵗ g) ⊕ᵗ κᵗ (c *S c)

  shifted : ∀ g c → SqInt g → SqInt (g ⊖ᵗ κᵗ c)
  shifted g c l = sqInt-+ g (negᵗ (κᵗ c)) l (sqInt-neg (κᵗ c) (sqInt-κ c))

  E-shift : ∀ g c (l : SqInt g) (i : Intᵗ g) (i² : Intᵗ (sqᵗ g)) (j : Intᵗ (sqᵗ (g ⊖ᵗ κᵗ c))) →
    E (sqᵗ (g ⊖ᵗ κᵗ c)) j ≃ ((E (sqᵗ g) i² +S (-S (c +S c)) *S E g i) +S c *S c)
  E-shift g c l i i² j =
    trans-S (E-cong (sqᵗ (g ⊖ᵗ κᵗ c)) (expand g c) j ie pointwise)
      (trans-S (E-+ (sqᵗ g ⊕ᵗ κᵗ (-S (c +S c)) ⊗ᵗ g) (κᵗ (c *S c)) i12 (int-κ (c *S c)) ie)
        (+S-cong (trans-S (E-+ (sqᵗ g) (κᵗ (-S (c +S c)) ⊗ᵗ g) i² ic i12)
                    (+S-cong refl-S (E-scale (-S (c +S c)) g i ic)))
           (E-κ (c *S c) (int-κ (c *S c)))))
    where
    ic : Intᵗ (κᵗ (-S (c +S c)) ⊗ᵗ g)
    ic = int-* (κᵗ (-S (c +S c))) g (sqInt-κ (-S (c +S c))) l
    i12 : Intᵗ (sqᵗ g ⊕ᵗ κᵗ (-S (c +S c)) ⊗ᵗ g)
    i12 = Int-+ {X} M {test (sqᵗ g)} {test (κᵗ (-S (c +S c)) ⊗ᵗ g)} i² ic
    ie : Intᵗ (expand g c)
    ie = Int-+ {X} M {test (sqᵗ g ⊕ᵗ κᵗ (-S (c +S c)) ⊗ᵗ g)} {test (κᵗ (c *S c))} i12 (int-κ (c *S c))

    pointwise : ∀ x → val (sqᵗ (g ⊖ᵗ κᵗ c)) x ≃ val (expand g c) x
    pointwise x = solve 2 (λ v c → (v :+ (:- c)) :* (v :+ (:- c)) := (v :* v :+ (:- (c :+ c)) :* v) :+ c :* c)
                    refl-S (val g x) c

  -- recentring at the mean: E (g − E g)² = E g² − (E g)²
  E-centre : ∀ g (l : SqInt g) (i : Intᵗ g) (i² : Intᵗ (sqᵗ g)) (j : Intᵗ (sqᵗ (g ⊖ᵗ κᵗ (E g i)))) →
    E (sqᵗ (g ⊖ᵗ κᵗ (E g i))) j ≃ (E (sqᵗ g) i² +S (-S (E g i *S E g i)))
  E-centre g l i i² j = trans-S (E-shift g (E g i) l i i² j)
    (solve 2 (λ q m → (q :+ (:- (m :+ m)) :* m) :+ m :* m := q :+ (:- (m :* m))) refl-S (E (sqᵗ g) i²) (E g i))

  jensen : ∀ g (l : SqInt g) (i : Intᵗ g) (i² : Intᵗ (sqᵗ g)) → (E g i *S E g i) ≤F E (sqᵗ g) i²
  jensen g l i i² = move (E (sqᵗ g) i²) (E g i *S E g i)
    (≤-respʳ-≈ (E-centre g l i i² j) (to (E-sq (g ⊖ᵗ κᵗ (E g i)) j)))
    where
    j : Intᵗ (sqᵗ (g ⊖ᵗ κᵗ (E g i)))
    j = sq-neg-int (g ⊖ᵗ κᵗ (E g i)) (shifted g (E g i) l)

  0≤square : ∀ m → 0S ≤F (m *S m)
  0≤square m = ≤-respʳ-≈ value (to (E-sq (κᵗ m) i))
    where
    i : Intᵗ (sqᵗ (κᵗ m))
    i = sq-neg-int (κᵗ m) (sqInt-κ m)
    value : E (sqᵗ (κᵗ m)) i ≃ (m *S m)
    value = trans-S (E-cong (sqᵗ (κᵗ m)) (κᵗ (m *S m)) i (int-κ (m *S m))
              (λ x → solve 1 (λ m → m :* m := m :* m) refl-S m)) (E-κ (m *S m) (int-κ (m *S m)))

  centre-≤ : ∀ g (l : SqInt g) (i : Intᵗ g) (i² : Intᵗ (sqᵗ g)) (j : Intᵗ (sqᵗ (g ⊖ᵗ κᵗ (E g i)))) →
    E (sqᵗ (g ⊖ᵗ κᵗ (E g i))) j ≤F E (sqᵗ g) i²
  centre-≤ g l i i² j = ≤-respˡ-≈ (sym-S (E-centre g l i i² j))
    (≤-respʳ-≈ (+-identityʳ (E (sqᵗ g) i²)) (+-mono₂ (IsOrderedHeytingField.≤-refl F)
      (≤-respʳ-≈ (-‿inverseʳ (m *S m)) (≤-respˡ-≈ (+-identityˡ (-S (m *S m))) (+-mono-≤ (-S (m *S m)) (0≤square m))))))
    where
    m : Sg
    m = E g i

  -- E g (v · s) = Σ vᵢ E g sᵢ
  E-dot : ∀ {k} (g : FT X) (lg : SqInt g) (s : Fin k → FT X) (ls : ∀ i → SqInt (s i)) (v : Vec k)
    (ls′ : SqInt (Σᵗ k (λ i → κᵗ (v i) ⊗ᵗ s i))) (j : Intᵗ (g ⊗ᵗ Σᵗ k (λ i → κᵗ (v i) ⊗ᵗ s i))) →
    E (g ⊗ᵗ Σᵗ k (λ i → κᵗ (v i) ⊗ᵗ s i)) j ≃ ΣS k (λ i → v i *S E (g ⊗ᵗ s i) (int-* g (s i) lg (ls i)))
  E-dot {zero} g lg s ls v ls′ j =
    trans-S (E-cong (g ⊗ᵗ κᵗ 0S) (κᵗ 0S) j (int-κ 0S)
               (λ x → solve 1 (λ a → a :* R.con (+ 0) := R.con (+ 0)) refl-S (val g x)))
      (E-κ 0S (int-κ 0S))
  E-dot {suc k} g lg s ls v ls′ j =
    trans-S (E-cong (g ⊗ᵗ (head ⊕ᵗ tail)) ((κᵗ (v zero) ⊗ᵗ (g ⊗ᵗ s zero)) ⊕ᵗ (g ⊗ᵗ tail)) j both
               (λ x → solve 4 (λ a c b t → a :* (c :* b :+ t) := c :* (a :* b) :+ a :* t) refl-S
                        (val g x) (v zero) (val (s zero) x) (val tail x)))
      (trans-S (E-+ (κᵗ (v zero) ⊗ᵗ (g ⊗ᵗ s zero)) (g ⊗ᵗ tail) i₁ i₂ both)
        (+S-cong (E-scale (v zero) (g ⊗ᵗ s zero) i₀ i₁)
                 (E-dot g lg (λ i → s (suc i)) (λ i → ls (suc i)) (λ i → v (suc i)) l-tail i₂)))
    where
    head tail : FT X
    head = κᵗ (v zero) ⊗ᵗ s zero
    tail = Σᵗ k (λ i → κᵗ (v (suc i)) ⊗ᵗ s (suc i))
    l-tail : SqInt tail
    l-tail = sqInt-Σ k (λ i → κᵗ (v (suc i)) ⊗ᵗ s (suc i)) (λ i → sqInt-scale (v (suc i)) (s (suc i)) (ls (suc i)))
    i₀ : Intᵗ (g ⊗ᵗ s zero)
    i₀ = int-* g (s zero) lg (ls zero)
    i₁ : Intᵗ (κᵗ (v zero) ⊗ᵗ (g ⊗ᵗ s zero))
    i₁ = Int-scale {X} M (v zero) {test (g ⊗ᵗ s zero)} i₀
    i₂ : Intᵗ (g ⊗ᵗ tail)
    i₂ = int-* g tail lg l-tail
    both : Intᵗ ((κᵗ (v zero) ⊗ᵗ (g ⊗ᵗ s zero)) ⊕ᵗ (g ⊗ᵗ tail))
    both = Int-+ {X} M {test (κᵗ (v zero) ⊗ᵗ (g ⊗ᵗ s zero))} {test (g ⊗ᵗ tail)} i₁ i₂

  -- (∫ u)² ≤ ∫ u²
  jensen⁺ : ∀ (u : Hom S X WQ) (fu : ∀ x → Bnd (Func.to (map u) x)) →
    Bnd (∫ᴹ {X} M (mulH {X} u u)) → (∫ᴹ {X} M u * ∫ᴹ {X} M u) ≤ ∫ᴹ {X} M (mulH {X} u u)
  jensen⁺ u fu l = ≤-transΩ (≤-reflexive (symΩ lower))
    (≤-transΩ (≤S-cancel {E g i *S E g i} {E (sqᵗ g) i²} (from (jensen g lg i i²)))
      (≤-reflexive value))
    where
    z : Hom S X WQ
    z = constW {X} 0#
    g : FT X
    g = ft (u , z) (λ x → fu x , Is-0)
    ∫z : ∫ᴹ {X} M z ≈ 0#
    ∫z = transΩ (∫ᴹ-cong {X} M {z} {mulH {X} z (constW {X} 1#)} (λ _ → symΩ (zeroˡ _)))
           (transΩ (Product.cmul (lemOf lem₁) M 0# (constW {X} 1#)) (zeroˡ _))
    lg : SqInt g
    lg = bnd≈ {X} (∫ᴹ-cong {X} M {posT (test (sqᵗ g))} {mulH {X} u u}
                    (λ x → transΩ (+-cong reflΩ (zeroˡ _)) (+-identityʳΩ _))) l
    i² : Intᵗ (sqᵗ g)
    i² = sq-neg-int g lg
    i : Intᵗ g
    i = int g lg
    pos² : ∫ᴹ {X} M (posT (test (sqᵗ g))) ≈ ∫ᴹ {X} M (mulH {X} u u)
    pos² = ∫ᴹ-cong {X} M {posT (test (sqᵗ g))} {mulH {X} u u}
             (λ x → transΩ (+-cong reflΩ (zeroˡ _)) (+-identityʳΩ _))
    neg² : ∫ᴹ {X} M (negT (test (sqᵗ g))) ≈ 0#
    neg² = transΩ (∫ᴹ-cong {X} M {negT (test (sqᵗ g))} {z}
                     (λ x → transΩ (+-cong (zeroʳ _) (zeroˡ _)) (+-identityˡΩ _))) ∫z
    lower : pos (E g i *S E g i) + neg (E (sqᵗ g) i²) ≈ ∫ᴹ {X} M u * ∫ᴹ {X} M u
    lower = transΩ (+-cong (transΩ (+-cong reflΩ (transΩ (*-cong ∫z reflΩ) (zeroˡ _))) (+-identityʳΩ _)) neg²)
              (+-identityʳΩ _)
    value : pos (E (sqᵗ g) i²) + neg (E g i *S E g i) ≈ ∫ᴹ {X} M (mulH {X} u u)
    value = transΩ (+-cong pos² (transΩ (+-cong (transΩ (*-cong reflΩ ∫z) (zeroʳ _)) (transΩ (*-cong ∫z reflΩ) (zeroˡ _)))
                      (+-identityˡΩ _))) (+-identityʳΩ _)

  -- the residual f − (t + c), for any tests
  val-res : ∀ (f t : FT X) c x → val (f ⊖ᵗ (t ⊕ᵗ κᵗ c)) x ≃ (val (f ⊖ᵗ t) x +S (-S c))
  val-res f t c x = trans-S (mk≃ 0# (SubSemiring.Is-0 finite) reflΩ) (assoc (val f x) (val t x) c)
    where
    assoc : ∀ φ u c → (φ +S (-S (u +S c))) ≃ ((φ +S (-S u)) +S (-S c))
    assoc = solve 3 (λ φ u c → φ :+ (:- (u :+ c)) := (φ :+ (:- u)) :+ (:- c)) refl-S

  -- the mean is the best constant: if r₀ = g − E g and r₁ = g − c, then E r₀² ≤ E r₁²
  centre-best : ∀ (g r₀ r₁ : FT X) (c : Sg) (lg : SqInt g) (i : Intᵗ g)
    (j₀ : Intᵗ (sqᵗ r₀)) (j₁ : Intᵗ (sqᵗ r₁)) →
    (∀ x → val r₀ x ≃ (val g x +S (-S E g i))) → (∀ x → val r₁ x ≃ (val g x +S (-S c))) →
    E (sqᵗ r₀) j₀ ≤F E (sqᵗ r₁) j₁
  centre-best g r₀ r₁ c lg i j₀ j₁ e₀ e₁ =
    ≤-respˡ-≈ (sym-S same) (≤-respʳ-≈ target (centre-≤ h l-h i-h i-h² j₂))
    where
    h : FT X
    h = g ⊕ᵗ κᵗ (-S c)
    l-h : SqInt h
    l-h = sqInt-+ g (κᵗ (-S c)) lg (sqInt-κ (-S c))
    i-h : Intᵗ h
    i-h = int h l-h
    i-h² : Intᵗ (sqᵗ h)
    i-h² = sq-neg-int h l-h
    j₂ : Intᵗ (sqᵗ (h ⊖ᵗ κᵗ (E h i-h)))
    j₂ = sq-neg-int (h ⊖ᵗ κᵗ (E h i-h)) (shifted h (E h i-h) l-h)

    val-h : ∀ x → val h x ≃ (val g x +S (-S c))
    val-h x = trans-S (val-+ g (κᵗ (-S c)) x) (+S-cong refl-S (val-κ (-S c) x))

    Eh : E h i-h ≃ (E g i +S (-S c))
    Eh = trans-S (E-+ g (κᵗ (-S c)) i (int-κ (-S c)) i-h) (+S-cong refl-S (E-κ (-S c) (int-κ (-S c))))

    shift : ∀ v m c → ((v +S (-S c)) +S (-S (m +S (-S c)))) ≃ (v +S (-S m))
    shift = solve 3 (λ v m c → (v :+ (:- c)) :+ (:- (m :+ (:- c))) := v :+ (:- m)) refl-S

    inner : ∀ x → val r₀ x ≃ val (h ⊖ᵗ κᵗ (E h i-h)) x
    inner x = sym-S (trans-S (mk≃ 0# (SubSemiring.Is-0 finite) reflΩ)
      (trans-S (+S-cong (val-h x) (-S-cong Eh)) (trans-S (shift (val g x) (E g i) c) (sym-S (e₀ x)))))

    same : E (sqᵗ r₀) j₀ ≃ E (sqᵗ (h ⊖ᵗ κᵗ (E h i-h))) j₂
    same = E-cong (sqᵗ r₀) (sqᵗ (h ⊖ᵗ κᵗ (E h i-h))) j₀ j₂ (λ x → *S-cong (inner x) (inner x))

    target : E (sqᵗ h) i-h² ≃ E (sqᵗ r₁) j₁
    target = E-cong (sqᵗ h) (sqᵗ r₁) i-h² j₁ (λ x →
      *S-cong (trans-S (val-h x) (sym-S (e₁ x))) (trans-S (val-h x) (sym-S (e₁ x))))

  -- 0 ≤ E (I e − h)², expanded
  I-square : ∀ (e h : FT X) (I : Sg) (le : SqInt e) (lh : SqInt h)
    (i-e : Intᵗ (sqᵗ e)) (i-eh : Intᵗ (e ⊗ᵗ h)) (i-h : Intᵗ (sqᵗ h)) →
    0S ≤F ((((I *S I) *S E (sqᵗ e) i-e) +S (-S (I +S I)) *S E (e ⊗ᵗ h) i-eh) +S E (sqᵗ h) i-h)
  I-square e h I le lh i-e i-eh i-h = ≤-respʳ-≈ expanded (to (E-sq δ i-δ))
    where
    Ie δ t₁ t₂ parts : FT X
    Ie = κᵗ I ⊗ᵗ e
    δ = Ie ⊖ᵗ h
    t₁ = κᵗ (I *S I) ⊗ᵗ sqᵗ e
    t₂ = κᵗ (-S (I +S I)) ⊗ᵗ (e ⊗ᵗ h)
    parts = (t₁ ⊕ᵗ t₂) ⊕ᵗ sqᵗ h

    i-δ : Intᵗ (sqᵗ δ)
    i-δ = sq-neg-int δ (sqInt-+ Ie (negᵗ h) (sqInt-scale I e le) (sqInt-neg h lh))

    i₁ : Intᵗ t₁
    i₁ = Int-scale {X} M (I *S I) {test (sqᵗ e)} i-e
    i₂ : Intᵗ t₂
    i₂ = Int-scale {X} M (-S (I +S I)) {test (e ⊗ᵗ h)} i-eh
    i₁₂ : Intᵗ (t₁ ⊕ᵗ t₂)
    i₁₂ = Int-+ {X} M {test t₁} {test t₂} i₁ i₂
    i-p : Intᵗ parts
    i-p = Int-+ {X} M {test (t₁ ⊕ᵗ t₂)} {test (sqᵗ h)} i₁₂ i-h

    alg : ∀ i u v → ((i *S u +S (-S v)) *S (i *S u +S (-S v)))
                    ≃ (((i *S i) *S (u *S u) +S (-S (i +S i)) *S (u *S v)) +S v *S v)
    alg = solve 3 (λ i u v → (i :* u :+ (:- v)) :* (i :* u :+ (:- v))
                             := ((i :* i) :* (u :* u) :+ (:- (i :+ i)) :* (u :* v)) :+ v :* v) refl-S

    val-δ : ∀ x → val δ x ≃ (I *S val e x +S (-S val h x))
    val-δ x = trans-S (val-+ Ie (negᵗ h) x) (+S-cong (mk≃ 0# (SubSemiring.Is-0 finite) reflΩ) (val-- h x))

    val-parts : ∀ x → val parts x
      ≃ (((I *S I) *S (val e x *S val e x) +S (-S (I +S I)) *S (val e x *S val h x)) +S val h x *S val h x)
    val-parts x = trans-S (val-+ (t₁ ⊕ᵗ t₂) (sqᵗ h) x) (+S-cong (trans-S (val-+ t₁ t₂ x) (+S-cong v₁ v₂)) (val-* h h x))
      where
      v₁ : val t₁ x ≃ ((I *S I) *S (val e x *S val e x))
      v₁ = trans-S (val-* (κᵗ (I *S I)) (sqᵗ e) x) (*S-cong (val-κ (I *S I) x) (val-* e e x))
      v₂ : val t₂ x ≃ ((-S (I +S I)) *S (val e x *S val h x))
      v₂ = trans-S (val-* (κᵗ (-S (I +S I))) (e ⊗ᵗ h) x) (*S-cong (val-κ (-S (I +S I)) x) (val-* e h x))

    pt : ∀ x → val (sqᵗ δ) x ≃ val parts x
    pt x = trans-S (val-* δ δ x) (trans-S (*S-cong (val-δ x) (val-δ x))
             (trans-S (alg I (val e x) (val h x)) (sym-S (val-parts x))))

    expanded : E (sqᵗ δ) i-δ
      ≃ ((((I *S I) *S E (sqᵗ e) i-e) +S (-S (I +S I)) *S E (e ⊗ᵗ h) i-eh) +S E (sqᵗ h) i-h)
    expanded = trans-S (E-cong (sqᵗ δ) parts i-δ i-p pt)
      (trans-S (E-+ (t₁ ⊕ᵗ t₂) (sqᵗ h) i₁₂ i-h i-p)
        (+S-cong (trans-S (E-+ t₁ t₂ i₁ i₂ i₁₂)
                    (+S-cong (E-scale (I *S I) (sqᵗ e) i-e i₁) (E-scale (-S (I +S I)) (e ⊗ᵗ h) i-eh i₂)))
                 refl-S))
