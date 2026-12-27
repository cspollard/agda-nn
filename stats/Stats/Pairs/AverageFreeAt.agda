{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- B11b: the facts at one datum x (Stats.Pairs.AverageFree).
--
--   a-val, b-val   a x = E e (x , ·)², b x = E e (x , ·)
--   G-val          G x = f x + E f + b x
--   V-val          V x − w = − v x, for v x = E e (x , ·) s
--   q≤Ia           |v x|² ≤ I a x
--   b²≤a           (b x)² ≤ a x
--
-- They are proved together and sealed (abstract): two forms of the same
-- test must not meet inside E, or the type checker unfolds whole
-- integrals to compare them.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageFreeAt (lem₁ : LEM₁) where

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
open import Stats.Pairs.AverageFreeMoments lem₁
open import Stats.Pairs.AverageFreePair lem₁

private
  -- from 0 ≤ E (I e − v·s)² = (I² a − 2 I q) + h and h ≤ I q: q ≤ I a
  q-step : ∀ I a q h → 0S <S I → 0S ≤F ((((I *S I) *S a) +S (-S (I +S I)) *S q) +S h) → h ≤F (I *S q) →
    q ≤F (I *S a)
  q-step I a q h I>0 nonneg le = cancel I>0
    (≤-respʳ-≈ (solve 2 (λ i a → (i :* i) :* a := i :* (i :* a)) refl-S I a) (move _ _ step))
    where
    step : 0S ≤F (((I *S I) *S a) +S (-S (I *S q)))
    step = ≤-trans nonneg
      (≤-respʳ-≈ (solve 3 (λ i a q → ((i :* i) :* a :+ (:- (i :+ i)) :* q) :+ i :* q
                                      := (i :* i) :* a :+ (:- (i :* q))) refl-S I a q)
        (+-mono₂ (IsOrderedHeytingField.≤-refl F) le))

----------------------------------------------------------------------------
-- the facts at one datum

module At {D : QBS S} (P : C.Pre (XW D)) (mass : ∫ᴹ {D} P (constW {D} 1#) ≈ 1#)
          {k : ℕ} (d : Setting.Data P mass k) where

  open Setting P mass
  open Data d
  open Of d
  open Moments P mass
  open One
  open Pair P mass d

  abstract

    a b : Pt D → Sg
    a x = E (sqᵗ (ex x)) (sq-neg-int (ex x) (sq-ex x))
    b x = E (ex x) (int (ex x) (sq-ex x))

    v : Pt D → Vec k
    v x i = E (ex x ⊗ᵗ s i) (int-* (ex x) (s i) (sq-ex x) (sq-s i))

    -- the two forms of e (x , ·), entry by entry
    pw-a : ∀ (x y : Pt D) → val (slice {D} {D} (sqᵗ err) x) y ≃ val {D} (sqᵗ (ex x)) y
    pw-a x y = mk≃ 0# (SubSemiring.Is-0 finite) reflΩ

    pw-b : ∀ (x y : Pt D) → val (slice {D} {D} err x) y ≃ val {D} (ex x) y
    pw-b x y = mk≃ 0# (SubSemiring.Is-0 finite) reflΩ

    a-val : ∀ x → val ae x ≃ a x
    a-val x = trans-S (PI-val (sqᵗ err) int-err² x)
      (E-cong (slice {D} {D} (sqᵗ err) x) (sqᵗ (ex x)) (int-err² x) (sq-neg-int (ex x) (sq-ex x))
         (pw-a x))

    b-val : ∀ x → val bb x ≃ b x
    b-val x = trans-S (PI-val err int-err x)
      (E-cong (slice {D} {D} err x) (ex x) (int-err x) (int (ex x) (sq-ex x)) (pw-b x))

    -- H (x , y) = (f x + f y) + e (x , y)
    split-pair : ∀ (x y : Pt D) → val (slice {D} {D} H x) y ≃ (val {D} (κᵗ (val f x)) y +S val f y +S val {D} (ex x) y)
    split-pair x y = solve 3 (λ h m n → h := (m :+ n) :+ (h :+ (:- (m :+ n)))) refl-S (val (slice {D} {D} H x) y) (val f x) (val f y)

    G-val : ∀ x → val G x ≃ ((val f x +S Ef) +S b x)
    G-val x = trans-S (PI-val H (λ z → int (slice H z) (sq-Hx z)) x)
      (trans-S (E-cong (slice H x) parts (int (slice H x) (sq-Hx x)) i₂ (split-pair x))
        (trans-S (E-+ (κᵗ m ⊕ᵗ f) (ex x) i₁ (int (ex x) (sq-ex x)) i₂)
          (+S-cong (trans-S (E-+ (κᵗ m) f (int-κ m) int-f i₁) (+S-cong (E-κ m (int-κ m)) refl-S)) refl-S)))
      where
      m : Sg
      m = val f x
      parts : FT D
      parts = (κᵗ m ⊕ᵗ f) ⊕ᵗ ex x
      i₁ : Intᵗ (κᵗ m ⊕ᵗ f)
      i₁ = Int-+ {D} P {test (κᵗ m)} {test f} (int-κ m) int-f
      i₂ : Intᵗ parts
      i₂ = Int-+ {D} P {test (κᵗ m ⊕ᵗ f)} {test (ex x)} i₁ (int (ex x) (sq-ex x))

    -- E H (x , ·) sᵢ = E f sᵢ + E e (x , ·) sᵢ
    V-val : Mean0 → ∀ x i → val (V i ⊖ᵗ κᵗ (w* i)) x ≃ (-S v x i)
    V-val mean0 x i = trans-S (+S-cong (-S-cong value) refl-S)
      (solve 2 (λ φ u → (:- (φ :+ u)) :+ (:- (:- φ)) := :- u) refl-S (E (f ⊗ᵗ s i) (int-fs i)) (v x i))
      where
      m : Sg
      m = val f x
      Hs : FT D²
      Hs = H ⊗ᵗ (s i ∘ᵗ sndQ S)
      i-Hs : ∀ z → Intᵗ (slice Hs z)
      i-Hs z = int-ext (slice H z ⊗ᵗ s i) (slice Hs z) (λ _ → reflΩ) (λ _ → reflΩ)
                 (int-* (slice H z) (s i) (sq-Hx z) (sq-s i))

      const-part : FT D
      const-part = κᵗ m ⊗ᵗ s i
      lc : SqInt const-part
      lc = sqInt-scale m (s i) (sq-s i)
      ic : Intᵗ const-part
      ic = int const-part lc
      ief : Intᵗ (ex x ⊗ᵗ s i)
      ief = int-* (ex x) (s i) (sq-ex x) (sq-s i)
      i₁ : Intᵗ (const-part ⊕ᵗ (f ⊗ᵗ s i))
      i₁ = Int-+ {D} P {test const-part} {test (f ⊗ᵗ s i)} ic (int-fs i)
      parts : FT D
      parts = (const-part ⊕ᵗ (f ⊗ᵗ s i)) ⊕ᵗ (ex x ⊗ᵗ s i)
      i₂ : Intᵗ parts
      i₂ = Int-+ {D} P {test (const-part ⊕ᵗ (f ⊗ᵗ s i))} {test (ex x ⊗ᵗ s i)} i₁ ief

      pointwise : ∀ y → val (slice {D} {D} Hs x) y ≃ val parts y
      pointwise y = trans-S (mk≃ 0# (SubSemiring.Is-0 finite) reflΩ)
        (solve 4 (λ h m n σ → h :* σ := (m :* σ :+ n :* σ) :+ (h :+ (:- (m :+ n))) :* σ) refl-S
           (val (slice {D} {D} H x) y) m (val f y) (val (s i) y))

      zero-const : E const-part ic ≃ 0S
      zero-const = trans-S (E-scale m (s i) (int-s i) ic)
        (trans-S (*S-cong (refl-S {m}) (mean0 i (int-s i)))
          (solve 1 (λ m → m :* R.con (+ 0) := R.con (+ 0)) refl-S m))

      value : val (PI Hs i-Hs) x ≃ (E (f ⊗ᵗ s i) (int-fs i) +S v x i)
      value = trans-S (PI-val Hs i-Hs x)
        (trans-S (E-cong (slice Hs x) parts (i-Hs x) i₂ pointwise)
          (trans-S (E-+ (const-part ⊕ᵗ (f ⊗ᵗ s i)) (ex x ⊗ᵗ s i) i₁ ief i₂)
            (+S-cong (trans-S (E-+ const-part (f ⊗ᵗ s i) ic (int-fs i) i₁)
                        (trans-S (+S-cong zero-const refl-S) (+-identityˡ (E (f ⊗ᵗ s i) (int-fs i))))) refl-S)))

    q : Pt D → Sg
    q x = v x ∙ v x

    q-val : ∀ x → q x ≃ (v x ∙ v x)
    q-val x = refl-S

    -- |v|² ≤ I a
    q≤Ia : ∀ I x → (∀ (j : Intᵗ (sqᵗ (dot (v x) s))) → E (sqᵗ (dot (v x) s)) j ≤S (I *S (v x ∙ v x))) →
      0S <S I → q x ≤F (I *S a x)
    q≤Ia I x info-x I>0 = q-step I (a x) (q x) (E (sqᵗ h) i-h) I>0 nonneg (to (info-x i-h))
      where
      h : FT D
      h = dot (v x) s
      lh : SqInt h
      lh = sqInt-Σ k (λ i → κᵗ (v x i) ⊗ᵗ s i) (λ i → sqInt-scale (v x i) (s i) (sq-s i))
      i-e : Intᵗ (sqᵗ (ex x))
      i-e = sq-neg-int (ex x) (sq-ex x)
      i-h : Intᵗ (sqᵗ h)
      i-h = sq-neg-int h lh
      i-eh : Intᵗ (ex x ⊗ᵗ h)
      i-eh = int-* (ex x) h (sq-ex x) lh

      E-eh : E (ex x ⊗ᵗ h) i-eh ≃ q x
      E-eh = E-dot (ex x) (sq-ex x) s sq-s (v x) lh i-eh

      nonneg : 0S ≤F ((((I *S I) *S a x) +S (-S (I +S I)) *S q x) +S E (sqᵗ h) i-h)
      nonneg = ≤-respʳ-≈ (+S-cong (+S-cong (refl-S {(I *S I) *S a x}) (*S-cong (refl-S { -S (I +S I)}) E-eh))
                                    (refl-S {E (sqᵗ h) i-h}))
                 (I-square (ex x) h I (sq-ex x) lh i-e i-eh i-h)

    b²≤a : ∀ x → (b x *S b x) ≤F a x
    b²≤a x = jensen (ex x) (sq-ex x) (int (ex x) (sq-ex x)) (sq-neg-int (ex x) (sq-ex x))
