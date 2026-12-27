{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A small calculus of expectations for signed tests, under a measure of
-- mass 1.  Used by Stats.Pairs.AverageFree*; none of it mentions the
-- model (it belongs in qbs).
--
--   FT X         a signed test with finite parts, val its value
--   SqInt g      ∫ posT (g g) is finite (both parts square-integrable)
--   E g i        its expectation, for i : Int M g
--   E-cong, E-+, E-neg, E-const, E-scale, E-mono, E-sq, E-Σ
--   jensen       (E g)² ≤ E g²
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageFreeBase (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; zeroˡ; ≤-refl; ≤-trans; ≤-reflexive; +-mono; ≤-+ʳ;
  commutativeSemiring)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; signedRing)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
open SgLinAlg signedRing using () renaming (Σ to ΣS)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SFiniteSum (lemOf lem₁) using (∫ᴹ-scale)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; _*T_; constT; _∘T_)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≃⇒≤S; ≤S-stable)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageLemmas lem₁ using (two-ab; ab≤; le-square)

open SignedInstance lem₁ public using () renaming (isOrderedHeytingField to F)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F public using () renaming (refl to refl-S; sym to sym-S; trans to trans-S;
  +-cong to +S-cong; *-cong to *S-cong; -‿cong to -S-cong; isCommutativeRing to isCR; _≤_ to _≤F_)

CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
CR = record { isCommutativeRing = isCR }

module R where
  open import Data.Real.Abstract.Solver.Ring CR public

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

private
  bnd1 : ∀ {m} → m ≈ 1# → Bnd m
  bnd1 e = let n , h = Is-1 in n , ≤-trans (≤-reflexive e) h

----------------------------------------------------------------------------
-- finite signed tests

record FT (X : QBS S) : Set₁ where
  constructor ft
  field
    test : SgT X
    fin  : FinT test

open FT public

module _ {X : QBS S} where

  val : FT X → Pt X → Sg
  val f x = record
    { pos = map (posT (test f)) ⟨$⟩ x
    ; neg = map (negT (test f)) ⟨$⟩ x
    ; pos-fin = proj₁ (fin f x)
    ; neg-fin = proj₂ (fin f x)
    }

  infixl 6 _⊕ᵗ_ _⊖ᵗ_
  infixl 7 _⊗ᵗ_

  _⊕ᵗ_ _⊗ᵗ_ _⊖ᵗ_ : FT X → FT X → FT X
  negᵗ : FT X → FT X
  κᵗ : Sg → FT X

  f ⊕ᵗ g = ft (test f +T test g) (λ x → Is-+ (proj₁ (fin f x)) (proj₁ (fin g x)) ,
                                          Is-+ (proj₂ (fin f x)) (proj₂ (fin g x)))
  f ⊗ᵗ g = ft (test f *T test g) (λ x →
    Is-+ (Is-* (proj₁ (fin f x)) (proj₁ (fin g x))) (Is-* (proj₂ (fin f x)) (proj₂ (fin g x))) ,
    Is-+ (Is-* (proj₁ (fin f x)) (proj₂ (fin g x))) (Is-* (proj₂ (fin f x)) (proj₁ (fin g x))))
  negᵗ f = ft (-T test f) (λ x → proj₂ (fin f x) , proj₁ (fin f x))
  f ⊖ᵗ g = f ⊕ᵗ negᵗ g
  κᵗ c = ft (constT c) (λ _ → pos-fin c , neg-fin c)

  sqᵗ : FT X → FT X
  sqᵗ f = f ⊗ᵗ f

  Σᵗ : ∀ k → (Fin k → FT X) → FT X
  Σᵗ zero    g = κᵗ 0S
  Σᵗ (suc k) g = g zero ⊕ᵗ Σᵗ k (λ i → g (suc i))

  val-+ : ∀ f g x → val (f ⊕ᵗ g) x ≃ (val f x +S val g x)
  val-+ f g x = mk≃ 0# Is-0 refl

  val-* : ∀ f g x → val (f ⊗ᵗ g) x ≃ (val f x *S val g x)
  val-* f g x = mk≃ 0# Is-0 refl

  val-- : ∀ f x → val (negᵗ f) x ≃ (-S val f x)
  val-- f x = mk≃ 0# Is-0 refl

  val-κ : ∀ c x → val (κᵗ c) x ≃ c
  val-κ c x = mk≃ 0# Is-0 refl

  val-Σ : ∀ k (g : Fin k → FT X) x → val (Σᵗ k g) x ≃ ΣS k (λ i → val (g i) x)
  val-Σ zero    g x = val-κ 0S x
  val-Σ (suc k) g x = trans-S (val-+ (g zero) (Σᵗ k (λ i → g (suc i))) x)
                        (+S-cong refl-S (val-Σ k (λ i → g (suc i)) x))

_∘ᵗ_ : ∀ {X Y : QBS S} → FT Y → Hom S X Y → FT X
f ∘ᵗ h = ft (test f ∘T h) (λ x → fin f (map h ⟨$⟩ x))

----------------------------------------------------------------------------
-- expectations

module Expect {X : QBS S} (M : C.Pre (XW X)) (mass : ∫ᴹ {X} M (constW {X} 1#) ≈ 1#) where

  Intᵗ : FT X → Set₁
  Intᵗ g = Int {X} M (test g)

  E : (g : FT X) → Intᵗ g → Sg
  E g i = Ex {X} M (test g) i

  SqInt : FT X → Set₁
  SqInt g = Bnd (∫ᴹ {X} M (posT (test (sqᵗ g))))

  bnd-of : ∀ {m n} → m ≈ n → Bnd n → Bnd m
  bnd-of e b = bnd≈ {X} e b

  -- the same parts, another morphism
  int-ext : ∀ g h → (∀ x → map (posT (test h)) ⟨$⟩ x ≈ map (posT (test g)) ⟨$⟩ x) →
            (∀ x → map (negT (test h)) ⟨$⟩ x ≈ map (negT (test g)) ⟨$⟩ x) → Intᵗ g → Intᵗ h
  int-ext g h p n (i , j) =
    bnd≈ {X} (∫ᴹ-cong {X} M {posT (test h)} {posT (test g)} p) i ,
    bnd≈ {X} (∫ᴹ-cong {X} M {negT (test h)} {negT (test g)} n) j

  sqInt-ext : ∀ g h → (∀ x → map (posT (test h)) ⟨$⟩ x ≈ map (posT (test g)) ⟨$⟩ x) →
              (∀ x → map (negT (test h)) ⟨$⟩ x ≈ map (negT (test g)) ⟨$⟩ x) → SqInt g → SqInt h
  sqInt-ext g h p n l = bnd≈ {X} (∫ᴹ-cong {X} M {posT (test (sqᵗ h))} {posT (test (sqᵗ g))}
    (λ x → +-cong (*-cong (p x) (p x)) (*-cong (n x) (n x)))) l

  private
    one : Hom S X WQ
    one = constW {X} 1#

    ∫const : ∀ c → ∫ᴹ {X} M (constW {X} c) ≈ c
    ∫const c = trans (∫ᴹ-cong {X} M {constW {X} c} {mulH {X} (constW {X} c) one} (λ _ → sym (*-identityʳ _)))
      (trans (Product.cmul M c one) (trans (*-cong refl mass) (*-identityʳ _)))
      where
      import QBS.Continuous.Product as P
      module Product = P.Product (lemOf lem₁)

    fin-const : ∀ c → Bnd c → Bnd (∫ᴹ {X} M (constW {X} c))
    fin-const c b = bnd≈ {X} (∫const c) b

  -- the two parts of a square
  private
    a b : FT X → Hom S X WQ
    a g = posT (test g)
    b g = negT (test g)

    sq⁺ sq⁻ : FT X → Hom S X WQ
    sq⁺ g = posT (test (sqᵗ g))
    sq⁻ g = negT (test (sqᵗ g))

    sq⁻≤ : ∀ g x → map (sq⁻ g) ⟨$⟩ x ≤ map (sq⁺ g) ⟨$⟩ x
    sq⁻≤ g x = ≤-trans (≤-reflexive (+-cong refl (*-comm _ _))) (two-ab _ _)

  -- finiteness
  sq-neg-int : ∀ g → SqInt g → Intᵗ (sqᵗ g)
  sq-neg-int g l = l , bnd≤ {X} (∫ᴹ-monoX M {sq⁻ g} {sq⁺ g} (sq⁻≤ g)) l

  int : ∀ g → SqInt g → Intᵗ g
  int g l = bnd≤ {X} (∫ᴹ-monoX M {a g} {addX {X} (sq⁺ g) one} (λ x → ≤-trans (le-square (map (a g) ⟨$⟩ x))
                        (+-mono ≤-+ʳ ≤-refl))) both ,
            bnd≤ {X} (∫ᴹ-monoX M {b g} {addX {X} (sq⁺ g) one} (λ x → ≤-trans (le-square (map (b g) ⟨$⟩ x))
                        (+-mono (≤-trans ≤-+ʳ (≤-reflexive (+-comm _ _))) ≤-refl))) both
    where
    both : Bnd (∫ᴹ {X} M (addX {X} (sq⁺ g) one))
    both = bnd≤ {X} (≤-reflexive (∫ᴹ-addX {X} M (sq⁺ g) one)) (Is-+ l (bnd1 mass))

  -- products of square-integrable tests are integrable
  int-* : ∀ g h → SqInt g → SqInt h → Intᵗ (g ⊗ᵗ h)
  int-* g h lg lh =
    bnd≤ {X} (∫ᴹ-monoX M {posT (test (g ⊗ᵗ h))} {addX {X} (sq⁺ g) (sq⁺ h)} (λ x →
        ≤-trans (+-mono (ab≤ _ _) (ab≤ _ _))
          (≤-reflexive (solve 4 (λ p q r s → (p :* p :+ q :* q) :+ (r :* r :+ s :* s)
                                            := (p :* p :+ r :* r) :+ (q :* q :+ s :* s)) refl _ _ _ _)))) both ,
    bnd≤ {X} (∫ᴹ-monoX M {negT (test (g ⊗ᵗ h))} {addX {X} (sq⁺ g) (sq⁺ h)} (λ x →
        ≤-trans (+-mono (ab≤ _ _) (ab≤ _ _))
          (≤-reflexive (solve 4 (λ p q r s → (p :* p :+ q :* q) :+ (r :* r :+ s :* s)
                                            := (p :* p :+ r :* r) :+ (s :* s :+ q :* q)) refl _ _ _ _)))) both
    where
    both : Bnd (∫ᴹ {X} M (addX {X} (sq⁺ g) (sq⁺ h)))
    both = bnd≤ {X} (≤-reflexive (∫ᴹ-addX {X} M (sq⁺ g) (sq⁺ h))) (Is-+ lg lh)

  -- square-integrability is closed under the operations
  private
    dominate : ∀ g (h : Hom S X WQ) → (∀ x → map (sq⁺ g) ⟨$⟩ x ≤ map h ⟨$⟩ x) → Bnd (∫ᴹ {X} M h) → SqInt g
    dominate g h le bh = bnd≤ {X} (∫ᴹ-monoX M {sq⁺ g} {h} le) bh

    add-bnd : ∀ (u v : Hom S X WQ) → Bnd (∫ᴹ {X} M u) → Bnd (∫ᴹ {X} M v) → Bnd (∫ᴹ {X} M (addX {X} u v))
    add-bnd u v bu bv = bnd≤ {X} (≤-reflexive (∫ᴹ-addX {X} M u v)) (Is-+ bu bv)

    -- (p + q)² ≤ 2 (p² + q²)
    double : ∀ p q → (p + q) * (p + q) ≤ (p * p + q * q) + (p * p + q * q)
    double p q = ≤-trans (≤-reflexive (solve 2 (λ p q → (p :+ q) :* (p :+ q)
                                              := (p :* p :+ q :* q) :+ (p :* q :+ p :* q)) refl p q))
                   (+-mono ≤-refl (two-ab p q))

  sqInt-+ : ∀ g h → SqInt g → SqInt h → SqInt (g ⊕ᵗ h)
  sqInt-+ g h lg lh = dominate (g ⊕ᵗ h) (addX {X} both both)
      (λ x → ≤-trans (+-mono (double _ _) (double _ _))
         (≤-reflexive (solve 4 (λ p r q s →
              ((p :* p :+ r :* r) :+ (p :* p :+ r :* r)) :+ ((q :* q :+ s :* s) :+ (q :* q :+ s :* s))
              := ((p :* p :+ q :* q) :+ (r :* r :+ s :* s)) :+ ((p :* p :+ q :* q) :+ (r :* r :+ s :* s))) refl
              (map (a g) ⟨$⟩ x) (map (a h) ⟨$⟩ x) (map (b g) ⟨$⟩ x) (map (b h) ⟨$⟩ x))))
      (add-bnd both both bb bb)
    where
    both : Hom S X WQ
    both = addX {X} (sq⁺ g) (sq⁺ h)
    bb : Bnd (∫ᴹ {X} M both)
    bb = add-bnd (sq⁺ g) (sq⁺ h) lg lh

  sqInt-neg : ∀ g → SqInt g → SqInt (negᵗ g)
  sqInt-neg g l = dominate (negᵗ g) (sq⁺ g) (λ x → ≤-reflexive (+-comm _ _)) l

  sqInt-κ : ∀ c → SqInt (κᵗ c)
  sqInt-κ c = bnd≈ {X} (∫ᴹ-cong {X} M {posT (test (sqᵗ (κᵗ c)))} {constW {X} (pos c * pos c + neg c * neg c)} (λ _ → refl))
    (fin-const _ (Is-+ (Is-* (pos-fin c) (pos-fin c)) (Is-* (neg-fin c) (neg-fin c))))

  sqInt-scale : ∀ c g → SqInt g → SqInt (κᵗ c ⊗ᵗ g)
  sqInt-scale c g l = dominate (κᵗ c ⊗ᵗ g) (mulH {X} (constW {X} (s * s)) (sq⁺ g)) pointwise
      (bnd≈ {X} (Product.cmul M (s * s) (sq⁺ g)) (Is-* (Is-* sf sf) l))
    where
    import QBS.Continuous.Product as P
    module Product = P.Product (lemOf lem₁)
    s : _
    s = pos c + neg c
    sf : Bnd s
    sf = Is-+ (pos-fin c) (neg-fin c)

    pointwise : ∀ x → map (sq⁺ (κᵗ c ⊗ᵗ g)) ⟨$⟩ x ≤ (s * s) * (map (sq⁺ g) ⟨$⟩ x)
    pointwise x = ≤-trans (≤-reflexive (solve 4 (λ p m u v →
          (p :* u :+ m :* v) :* (p :* u :+ m :* v) :+ (p :* v :+ m :* u) :* (p :* v :+ m :* u)
          := (p :* p :+ m :* m) :* (u :* u :+ v :* v) :+ (p :* m) :* ((u :* v :+ v :* u) :+ (u :* v :+ v :* u)))
          refl (pos c) (neg c) u v))
      (≤-trans (+-mono ≤-refl (*-mono (pos c * neg c) (+-mono cross cross)))
        (≤-reflexive (solve 3 (λ p m t → (p :* p :+ m :* m) :* t :+ (p :* m) :* (t :+ t)
                                          := ((p :+ m) :* (p :+ m)) :* t) refl
                        (pos c) (neg c) (u * u + v * v))))
      where
      open OmegaSemiring A using (*-mono)
      u v : _
      u = map (a g) ⟨$⟩ x
      v = map (b g) ⟨$⟩ x
      cross : u * v + v * u ≤ u * u + v * v
      cross = ≤-trans (≤-reflexive (+-cong refl (*-comm v u))) (two-ab u v)

  sqInt-Σ : ∀ k (g : Fin k → FT X) → (∀ i → SqInt (g i)) → SqInt (Σᵗ k g)
  sqInt-Σ zero    g l = sqInt-κ 0S
  sqInt-Σ (suc k) g l = sqInt-+ (g zero) (Σᵗ k (λ i → g (suc i))) (l zero)
                          (sqInt-Σ k (λ i → g (suc i)) (λ i → l (suc i)))

  -- linearity and order
  E-cong : ∀ g h (i : Intᵗ g) (j : Intᵗ h) → (∀ x → val g x ≃ val h x) → E g i ≃ E h j
  E-cong g h i j e = SignedExpect.Ex-cong lem₁ {X} M (test g) (test h) i j (λ x →
    ≤-antisym (≤S-cancel {val g x} {val h x} (≃⇒≤S {val g x} {val h x} (e x)))
              (≤S-cancel {val h x} {val g x} (≃⇒≤S {val h x} {val g x} (sym-S (e x)))))
    where open OmegaSemiring A using (≤-antisym)

  E-+ : ∀ g h (i : Intᵗ g) (j : Intᵗ h) (k : Intᵗ (g ⊕ᵗ h)) → E (g ⊕ᵗ h) k ≃ (E g i +S E h j)
  E-+ g h i j k = trans-S
    (SignedExpect.Ex-irr lem₁ {X} M (test (g ⊕ᵗ h)) k (SignedExpect.Int-+ lem₁ {X} M {test g} {test h} i j))
    (SignedExpect.Ex-+ lem₁ {X} M (test g) (test h) i j)

  E-neg : ∀ g (i : Intᵗ g) (j : Intᵗ (negᵗ g)) → E (negᵗ g) j ≃ (-S E g i)
  E-neg g i j = mk≃ 0# Is-0 refl

  int-κ : ∀ c → Intᵗ (κᵗ c)
  int-κ c = fin-const _ (pos-fin c) , fin-const _ (neg-fin c)

  E-κ : ∀ c (i : Intᵗ (κᵗ c)) → E (κᵗ c) i ≃ c
  E-κ c i = mk≃ 0# Is-0 (+-cong (+-cong (∫const (pos c)) (sym (∫const (neg c)))) refl)

  E-scale : ∀ c g (i : Intᵗ g) (j : Intᵗ (κᵗ c ⊗ᵗ g)) → E (κᵗ c ⊗ᵗ g) j ≃ (c *S E g i)
  E-scale c g i j = mk≃ 0# Is-0 (+-cong (+-cong (lin (pos c) (neg c) (a g) (b g)) (sym (lin (pos c) (neg c) (b g) (a g)))) refl)
    where
    import QBS.Continuous.Product as P
    module Product = P.Product (lemOf lem₁)
    lin : ∀ p m (u v : Hom S X WQ) →
      ∫ᴹ {X} M (addX {X} (mulH {X} (constW {X} p) u) (mulH {X} (constW {X} m) v)) ≈ p * ∫ᴹ {X} M u + m * ∫ᴹ {X} M v
    lin p m u v = trans (∫ᴹ-addX {X} M (mulH {X} (constW {X} p) u) (mulH {X} (constW {X} m) v))
                    (+-cong (Product.cmul M p u) (Product.cmul M m v))

  E-mono : ∀ g h (i : Intᵗ g) (j : Intᵗ h) → (∀ x → val g x ≤S val h x) → E g i ≤S E h j
  E-mono g h i j le = ≤S-intro (SignedExpect.Ex-mono lem₁ {X} M (test g) (test h)
    (λ x → ≤S-cancel {val g x} {val h x} (le x)))

  E-sq : ∀ g (i : Intᵗ (sqᵗ g)) → 0S ≤S E (sqᵗ g) i
  E-sq g i = ≤S-intro (≤-trans (≤-reflexive (+-identityˡ _))
    (≤-trans (∫ᴹ-monoX M {sq⁻ g} {sq⁺ g} (sq⁻≤ g)) (≤-reflexive (sym (+-identityʳ _)))))
