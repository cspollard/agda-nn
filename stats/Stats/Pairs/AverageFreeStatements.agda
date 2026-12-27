{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- B11b: free heads on average, one θ.  Statements.
--
-- One datum x has law P on D, T x ∈ ℝ^k is its embedding and s = σ (T x)
-- a score of the law of T x.  f is the log-likelihood ratio of one datum
-- and H (x₁ , x₂) = h (T x₁ + T x₂) the head on a pair, with error
-- e = H − f x₁ − f x₂.  Averaging the head over the second datum,
--
--   G x = E H (x , ·)        V x = − E H (x , ·) s
--
-- V is what integration by parts gives for the gradient of G at T x, so
-- no derivative of h is mentioned.
--
--   Regular      Poincaré with constant R for (G, V): for every w, G − w·T
--                is within R B of a constant in mean square, for every
--                integrable B ≥ |V − w|².  This is where the law of T x
--                is used: it follows from the integration-by-parts
--                identity ∇G = V and the Poincaré inequality.
--   AffineBound  f is within 2 (1 + I R) κ of w·T + c in mean square, with
--                w = − E f s and c = E (f − w·T)
--
-- G and V depend on T only through H, so Regular is a condition on the
-- law of (T x, s x) and on H.  Square-integrability is asked of the
-- positive and negative parts (SqInt, Stats.Pairs.AverageFreeBase).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageFreeStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; 1#; sym; trans)
open Bounded A using (Sg; _≃_; _+S_; _*S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec) renaming (_·_ to _∙_)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-rect)
open SignedOrderTotal lem₁ using (_≤S_)
open Hom using (map)

open import Stats.Pairs.AverageFreeBase lem₁

-- H (x , ·)
slice : ∀ {X Y : QBS S} → FT (_×Q_ S X Y) → QBS.∣_∣ X → FT Y
slice {X} {Y} H x = ft (fixH {X} {Y} x (proj₁ (test H)) , fixH {X} {Y} x (proj₂ (test H)))
                       (λ y → fin H (x , y))

module Setting {D : QBS S} (P : C.Pre (XW D)) (mass : ∫ᴹ {D} P (constW {D} 1#) ≈ 1#) where

  D² : QBS S
  D² = _×Q_ S D D

  P² : C.Pre (XW D²)
  P² = prodPre {D} {D} P P

  mass² : ∫ᴹ {D²} P² (constW {D²} 1#) ≈ 1#
  mass² = trans (∫ᴹ-cong {D²} P² {constW {D²} 1#} {_} (λ _ → sym (OmegaSemiring.*-identityʳ A 1#)))
    (trans (∫-rect {D} {D} P P (constW {D} 1#) (constW {D} 1#))
      (trans (OmegaSemiring.*-cong A mass mass) (OmegaSemiring.*-identityʳ A 1#)))

  module One = Expect {D} P mass
  module Two = Expect {D²} P² mass²

  -- E over the second argument, as a function of the first
  PI : (g : FT D²) → (∀ x → One.Intᵗ (slice g x)) → FT D
  PI g i = ft (intR {D} {D} P (proj₁ (test g)) , intR {D} {D} P (proj₂ (test g))) λ x →
    One.bnd-of (intR-pt {D} {D} P (proj₁ (test g)) x) (proj₁ (i x)) ,
    One.bnd-of (intR-pt {D} {D} P (proj₂ (test g)) x) (proj₂ (i x))

  -- what the statements are about
  record Data (k : ℕ) : Set₁ where
    field
      T s   : Fin k → FT D
      f     : FT D
      H     : FT D²
      sq-s  : ∀ i → One.SqInt (s i)
      sq-T  : ∀ i → One.SqInt (T i)
      sq-f  : One.SqInt f
      sq-H  : Two.SqInt H
      sq-Hx : ∀ x → One.SqInt (slice H x)

  module Of {k : ℕ} (d : Data k) where
    open Data d

    -- w · T and v · s
    dot : Vec k → (Fin k → FT D) → FT D
    dot v g = Σᵗ k (λ i → κᵗ (v i) ⊗ᵗ g i)

    res : Vec k → Sg → FT D
    res w c = f ⊖ᵗ (dot w T ⊕ᵗ κᵗ c)

    err : FT D²
    err = H ⊖ᵗ ((f ∘ᵗ fstQ S) ⊕ᵗ (f ∘ᵗ sndQ S))

    G : FT D
    G = PI H (λ x → One.int (slice H x) (sq-Hx x))

    V : Fin k → FT D
    V i = negᵗ (PI (H ⊗ᵗ (s i ∘ᵗ sndQ S)) (λ x →
      One.int-ext (slice H x ⊗ᵗ s i) (slice (H ⊗ᵗ (s i ∘ᵗ sndQ S)) x) (λ _ → OmegaSemiring.refl A)
        (λ _ → OmegaSemiring.refl A) (One.int-* (slice H x) (s i) (sq-Hx x) (sq-s i))))

    lhs : Vec k → Sg → FT D
    lhs w c = sqᵗ (G ⊖ᵗ (dot w T ⊕ᵗ κᵗ c))

    gap² : Vec k → FT D
    gap² w = Σᵗ k (λ i → sqᵗ (V i ⊖ᵗ κᵗ (w i)))

    Mean0 : Set₁
    Mean0 = ∀ i (j : One.Intᵗ (s i)) → One.E (s i) j ≃ 0S

    -- E (v · s)² ≤ I |v|², implied by E |s|² ≤ I
    Info : Sg → Set₁
    Info I = ∀ (v : Vec k) (j : One.Intᵗ (sqᵗ (dot v s))) → One.E (sqᵗ (dot v s)) j ≤S (I *S (v ∙ v))

    Error : Sg → Set₁
    Error κ = ∀ (j : Two.Intᵗ (sqᵗ err)) → Two.E (sqᵗ err) j ≤S κ

    Regular : Sg → Set₁
    Regular R = ∀ (w : Vec k) (B : FT D) (jB : One.Intᵗ B) → (∀ x → val (gap² w) x ≤S val B x) →
      One.SqInt G →
      Σ[ c ∈ Sg ] Σ[ j ∈ One.Intᵗ (lhs w c) ] (One.E (lhs w c) j ≤S (R *S One.E B jB))

    two : Sg
    two = 1S +S 1S

    -- the affine function: w = − E f s, c = E (f − w·T)
    int-fs : ∀ i → One.Intᵗ (f ⊗ᵗ s i)
    int-fs i = One.int-* f (s i) sq-f (sq-s i)

    w* : Vec k
    w* i = Bounded.-S_ A (One.E (f ⊗ᵗ s i) (int-fs i))

    sq-wT : One.SqInt (dot w* T)
    sq-wT = One.sqInt-Σ k (λ i → κᵗ (w* i) ⊗ᵗ T i) (λ i → One.sqInt-scale (w* i) (T i) (sq-T i))

    int-base : One.Intᵗ (f ⊖ᵗ dot w* T)
    int-base = One.int (f ⊖ᵗ dot w* T) (One.sqInt-+ f (negᵗ (dot w* T)) sq-f (One.sqInt-neg (dot w* T) sq-wT))

    c* : Sg
    c* = One.E (f ⊖ᵗ dot w* T) int-base

    AffineBound : Sg → Sg → Sg → Set₁
    AffineBound I R κ = Mean0 → Info I → Error κ → Regular R →
      Σ[ j ∈ One.Intᵗ (sqᵗ (res w* c*)) ] (One.E (sqᵗ (res w* c*)) j ≤S (two *S ((1S +S I *S R) *S κ)))
