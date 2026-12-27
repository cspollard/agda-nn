{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- B11b: free heads on average, one θ (Stats.Pairs.AverageFreeStatements).
--
--   affine-bound   AffineBound, for I > 0 and R ≥ 0
--
-- Route.  With w = − E f s: G x = f x + E f + b x and
-- V x − w = − E e (x , ·) s, where b x = E e (x , ·).  At each x,
-- |V x − w|² ≤ I a x and (b x)² ≤ a x, with a x = E e (x , ·)², and
-- E a = E e² ≤ κ.  Poincaré bounds G − w·T by R I κ around a constant,
-- and f − w·T differs from that by b and a constant.
--
-- Regular (the hypothesis) packs two facts about the head at hand into
-- one: the integration-by-parts identity ∇G = V for the law of T x, and
-- the Poincaré inequality for G − w·T.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageFree (lem₁ : LEM₁) where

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

open import Stats.Pairs.AverageFreeAt lem₁

private
  2S : Sg
  2S = 1S +S 1S

  total : ∀ R I κ → (2S *S (R *S (I *S κ)) +S 2S *S κ) ≃ (2S *S ((1S +S I *S R) *S κ))
  total R I κ = trans-S (solve 4 (λ t r i k → t :* (r :* (i :* k)) :+ t :* k := t :* ((i :* r) :* k :+ k))
                           refl-S 2S R I κ)
    (*S-cong (refl-S {2S}) (sym-S (trans-S (distribʳ κ 1S (I *S R))
      (trans-S (+S-cong (*-identityˡ κ) refl-S) (+-comm κ ((I *S R) *S κ))))))

  0≤two : 0S ≤F 2S
  0≤two = ≤-respˡ-≈ (+-identityˡ 0S) (+-mono₂ (IsOrderedHeytingField.<⇒≤ F (IsOrderedHeytingField.0<1 F))
                                          (IsOrderedHeytingField.<⇒≤ F (IsOrderedHeytingField.0<1 F)))

----------------------------------------------------------------------------
-- the theorem

module Bound {D : QBS S} (P : C.Pre (XW D)) (mass : ∫ᴹ {D} P (constW {D} 1#) ≈ 1#)
             {k : ℕ} (d : Setting.Data P mass k) where

  open Setting P mass
  open Data d
  open Of d
  open Moments P mass
  open One
  open Pair P mass d
  open At P mass d

  sq-G : SqInt G
  sq-G = sq-PI H sq-H sq-Hx (λ z → int (slice H z) (sq-Hx z))

  sq-bb : SqInt bb
  sq-bb = sq-PI err sq-err sq-errx int-err

  i-ae : Intᵗ ae
  i-ae = int-PI (sqᵗ err) int-err² j-err

  i-bb : Intᵗ (sqᵗ bb)
  i-bb = sq-neg-int bb sq-bb

  module Hyps (I R κ : Sg) (I>0 : 0S <S I) (R≥0 : 0S ≤S R) (mean0 : Mean0) (info : Info I) (error : Error κ)
              (regular : Regular R) where

    0≤I : 0S ≤F I
    0≤I = IsOrderedHeytingField.<⇒≤ F I>0

    Ea≤κ : E ae i-ae ≤F κ
    Ea≤κ = ≤-respˡ-≈ (sym-S (fubini (sqᵗ err) int-err² j-err i-ae)) (to (error j-err))

    -- the majorant of |∇G − w|²
    B : FT D
    B = κᵗ I ⊗ᵗ ae
    i-B : Intᵗ B
    i-B = Int-scale {D} P I {test ae} i-ae

    majorant : ∀ x → val (gap² w*) x ≤S val B x
    majorant x = from (≤-respˡ-≈ (sym-S gap) (≤-respʳ-≈ (sym-S (*S-cong (refl-S {I}) (a-val x))) (q≤Ia I x (info (v x)) I>0)))
      where
      gap : val (gap² w*) x ≃ q x
      gap = trans-S (val-Σ k (λ i → sqᵗ (V i ⊖ᵗ κᵗ (w* i))) x) (trans-S (Σ-cong k (λ i →
              trans-S (*S-cong (V-val mean0 x i) (V-val mean0 x i))
                (solve 1 (λ u → (:- u) :* (:- u) := u :* u) refl-S (v x i)))) (sym-S (q-val x)))

    poincare : Σ[ c₀ ∈ Sg ] Σ[ j ∈ Intᵗ (lhs w* c₀) ] (E (lhs w* c₀) j ≤S (R *S E B i-B))
    poincare = regular w* B i-B majorant sq-G

    c₀ c₁ : Sg
    c₀ = proj₁ poincare
    c₁ = c₀ +S (-S Ef)

    A₀ : FT D
    A₀ = G ⊖ᵗ (dot w* T ⊕ᵗ κᵗ c₀)
    l-wTc : SqInt (dot w* T ⊕ᵗ κᵗ c₀)
    l-wTc = sqInt-+ (dot w* T) (κᵗ c₀) sq-wT (sqInt-κ c₀)
    l-A : SqInt A₀
    l-A = sqInt-+ G (negᵗ (dot w* T ⊕ᵗ κᵗ c₀)) sq-G (sqInt-neg (dot w* T ⊕ᵗ κᵗ c₀) l-wTc)

    r₁ : FT D
    r₁ = res w* c₁
    l-r₁ : SqInt r₁
    l-r₁ = sqInt-+ f (negᵗ (dot w* T ⊕ᵗ κᵗ c₁)) sq-f
      (sqInt-neg (dot w* T ⊕ᵗ κᵗ c₁) (sqInt-+ (dot w* T) (κᵗ c₁) sq-wT (sqInt-κ c₁)))

    i-r₁ : Intᵗ (sqᵗ r₁)
    i-r₁ = sq-neg-int r₁ l-r₁
    i-A : Intᵗ (sqᵗ A₀)
    i-A = proj₁ (proj₂ poincare)

    -- f − w·T − c₁ = (G − w·T − c₀) − b
    residual : ∀ x → val r₁ x ≃ (val A₀ x +S (-S val bb x))
    residual x = sym-S (trans-S (+S-cong (+S-cong (trans-S (G-val x) (+S-cong refl-S (sym-S (b-val x)))) refl-S) refl-S)
      (solve 5 (λ φ e β t c → (((φ :+ e) :+ β) :+ (:- (t :+ c))) :+ (:- β) := φ :+ (:- (t :+ (c :+ (:- e)))))
         refl-S (val f x) Ef (val bb x) (val (dot w* T) x) c₀))

    u₁ u₂ : FT D
    u₁ = κᵗ two ⊗ᵗ sqᵗ A₀
    u₂ = κᵗ two ⊗ᵗ sqᵗ bb
    i-u₁ : Intᵗ u₁
    i-u₁ = Int-scale {D} P two {test (sqᵗ A₀)} i-A
    i-u₂ : Intᵗ u₂
    i-u₂ = Int-scale {D} P two {test (sqᵗ bb)} i-bb
    i-u : Intᵗ (u₁ ⊕ᵗ u₂)
    i-u = Int-+ {D} P {test u₁} {test u₂} i-u₁ i-u₂

    split-sq : E (sqᵗ r₁) i-r₁ ≤F (two *S E (sqᵗ A₀) i-A +S two *S E (sqᵗ bb) i-bb)
    split-sq = ≤-respʳ-≈ (trans-S (E-+ u₁ u₂ i-u₁ i-u₂ i-u)
                            (+S-cong (E-scale two (sqᵗ A₀) i-A i-u₁) (E-scale two (sqᵗ bb) i-bb i-u₂)))
      (to (E-mono (sqᵗ r₁) (u₁ ⊕ᵗ u₂) i-r₁ i-u (λ x → from
        (≤-respˡ-≈ (sym-S (*S-cong (residual x) (residual x))) (two-sq (val A₀ x) (val bb x))))))

    bound-A : E (sqᵗ A₀) i-A ≤F (R *S (I *S κ))
    bound-A = ≤-trans (to (proj₂ (proj₂ poincare)))
      (*-monoˡ (to R≥0) (≤-respˡ-≈ (sym-S (E-scale I ae i-ae i-B)) (*-monoˡ 0≤I Ea≤κ)))

    bound-b : E (sqᵗ bb) i-bb ≤F κ
    bound-b = ≤-trans (to (E-mono (sqᵗ bb) ae i-bb i-ae (λ x → from
        (≤-respˡ-≈ (sym-S (*S-cong (b-val x) (b-val x))) (≤-respʳ-≈ (sym-S (a-val x)) (b²≤a x))))))
      Ea≤κ

    bound₁ : E (sqᵗ r₁) i-r₁ ≤F (two *S ((1S +S I *S R) *S κ))
    bound₁ = ≤-trans split-sq (≤-respʳ-≈ (total R I κ) (+-mono₂ (*-monoˡ 0≤two bound-A) (*-monoˡ 0≤two bound-b)))

    -- the mean is the best constant
    g₀ : FT D
    g₀ = f ⊖ᵗ dot w* T
    l-g₀ : SqInt g₀
    l-g₀ = sqInt-+ f (negᵗ (dot w* T)) sq-f (sqInt-neg (dot w* T) sq-wT)

    l-r* : SqInt (res w* c*)
    l-r* = sqInt-+ f (negᵗ (dot w* T ⊕ᵗ κᵗ c*)) sq-f
      (sqInt-neg (dot w* T ⊕ᵗ κᵗ c*) (sqInt-+ (dot w* T) (κᵗ c*) sq-wT (sqInt-κ c*)))

    j* : Intᵗ (sqᵗ (res w* c*))
    j* = sq-neg-int (res w* c*) l-r*

    final-centre : E (sqᵗ (res w* c*)) j* ≤F E (sqᵗ r₁) i-r₁
    final-centre = centre-best g₀ (res w* c*) r₁ c₁ l-g₀ int-base j* i-r₁
      (val-res f (dot w* T) c*) (val-res f (dot w* T) c₁)

    result : Σ[ j ∈ Intᵗ (sqᵗ (res w* c*)) ] (E (sqᵗ (res w* c*)) j ≤S (two *S ((1S +S I *S R) *S κ)))
    result = j* , from (≤-trans final-centre bound₁)

  affine-bound : ∀ I R κ → 0S <S I → 0S ≤S R → AffineBound I R κ
  affine-bound I R κ I>0 R≥0 mean0 info error regular =
    Hyps.result I R κ I>0 R≥0 mean0 info error regular
