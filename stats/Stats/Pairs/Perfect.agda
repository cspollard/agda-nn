{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A perfect optimum of the training loss gives every size.  Each proof
-- has the type of the same name in Stats.Pairs.PerfectStatements:
--
--   zero-right, right-zero   the divergence is 0 exactly when the head's
--                            posterior is the true one
--   perfect-right            so the head is right wherever the loss is 0
--   perfect-sufficient, perfect-head, perfect-pairs
--
-- Route.  zero-right is equality in Gibbs' inequality
-- (Stats.Pairs.PerfectGibbs), with the head's posterior as the base
-- measure.  A loss of mean 0 is a bad function of the almost-everywhere
-- theorems (Stats.Pairs.AlmostNull), which give the rest.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Perfect (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (finite; signedRing)
open OmegaSemiring A using (_≈_; 0#; 1#; sym; trans; +-cong; *-cong; *-comm; *-identityˡ; *-identityʳ;
  ≤-reflexive) renaming (_*_ to _·_; refl to ≈refl)
open SubSemiring finite using (Is-1)
open SgLinAlg signedRing using (Vec)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ; ∫ᴹ-cong)
open SFiniteNorm (lemOf lem₁) using (massP; ∫-normPre; inv-unique)
open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre)
open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Entropy lem₁ using (densPre; ∫-dens)
open KLDiv lem₁ using (KLInt; KLInt-fin; KL-one)
open SignedInf lem₁ using (mk≃∞)
open HeadsStatements lem₁ using (SamePosterior; Normalisable)

open import Stats.Pairs.PerfectGibbs lem₁ using (kl-zero)
open import Stats.Pairs.PerfectStatements lem₁

------------------------------------------------------------------------
-- Two weights

module _ {Θ : QBS S} (μ : C.Pre (XW Θ)) (v w : Hom S Θ WQ) where

  private
    one : Hom S Θ WQ
    one = constW {Θ} 1#

    -- the posterior for u, normalised by n
    post : Hom S Θ WQ → Cut → C.Pre (XW Θ)
    post u n = scalePre {Θ} n (reweightPre {Θ} u μ)

    ∫post : ∀ u n f → ∫ᴹ {Θ} (post u n) f ≈ n · ∫ᴹ {Θ} (reweightPre {Θ} u μ) f
    ∫post u n f = ∫ᴹ-scale {Θ} n (reweightPre {Θ} u μ) f

    post-mass : ∀ u n → massP {Θ} (reweightPre {Θ} u μ) · n ≈ 1# → ∫ᴹ {Θ} (post u n) one ≈ 1#
    post-mass u n h = trans (∫post u n one) (trans (*-comm _ _) h)

    mulH-one : ∀ (Q : C.Pre (XW Θ)) f → ∫ᴹ {Θ} Q (mulH {Θ} one f) ≈ ∫ᴹ {Θ} Q f
    mulH-one Q f = ∫ᴹ-cong {Θ} Q {mulH {Θ} one f} {f} (λ _ → *-identityˡ _)

    -- the same posterior, however normalised
    normalised : ∀ u n n′ (h : massP {Θ} (reweightPre {Θ} u μ) · n ≈ 1#)
      (h′ : massP {Θ} (reweightPre {Θ} u μ) · n′ ≈ 1#) f →
      n′ · ∫ᴹ {Θ} (reweightPre {Θ} u μ) f ≈ ∫ᴹ {Θ} (post u n) f
    normalised u n n′ h h′ f = trans (*-cong (inv-unique {massP {Θ} (reweightPre {Θ} u μ)} h′ h) ≈refl)
      (sym (∫post u n f))

  zero-same : KLOf {Θ} μ v w 0# → SamePosterior {Θ} μ v w
  zero-same (n , n′ , hv , hw , ρ , dens , i , val) = λ m m′ hm hm′ f →
    trans (∫-normPre {Θ} (reweightPre {Θ} v μ) m hm f)
      (trans (normalised v n m hv hm f)
      (trans (same f)
      (trans (sym (normalised w n′ m′ hw hm′ f))
        (sym (∫-normPre {Θ} (reweightPre {Θ} w μ) m′ hm′ f)))))
    where
    Q = post v n

    ρ-mass : ∫ᴹ {Θ} Q ρ ≈ 1#
    ρ-mass = trans (∫ᴹ-cong {Θ} Q {ρ} {mulH {Θ} ρ one} (λ _ → sym (*-identityʳ _)))
      (trans (sym (∫-dens {Θ} Q ρ one)) (trans (dens one) (post-mass w n′ hw)))

    same : ∀ f → ∫ᴹ {Θ} (post v n) f ≈ ∫ᴹ {Θ} (post w n′) f
    same f = trans (sym (kl-zero Q ρ (post-mass v n hv) ρ-mass i val f)) (dens f)

  same-zero : Normalisable {Θ} (reweightPre {Θ} v μ) → Normalisable {Θ} (reweightPre {Θ} w μ) →
    SamePosterior {Θ} μ v w → KLOf {Θ} μ v w 0#
  same-zero (n , hv) (n′ , hw) same = n , n′ , hv , hw , one , dens , i , KL-one {Θ} (post v n) i
    where
    Q = post v n

    i : KLInt {Θ} Q one
    i = KLInt-fin {Θ} Q one (let b , le = Is-1 in b , OmegaSemiring.≤-trans A (≤-reflexive (post-mass v n hv)) le)

    dens : ∀ f → ∫ᴹ {Θ} (densPre {Θ} Q one) f ≈ ∫ᴹ {Θ} (post w n′) f
    dens f = trans (∫-dens {Θ} Q one f) (trans (mulH-one Q f) (trans (∫post v n f)
      (trans (sym (∫-normPre {Θ} (reweightPre {Θ} v μ) n hv f))
      (trans (same n n′ hv hw f)
      (trans (∫-normPre {Θ} (reweightPre {Θ} w μ) n′ hw f) (sym (∫post w n′ f)))))))

  -- a loss that is 0 at a point
  at-zero : ∀ {ℓ} → ℓ ≈ 0# → KLOf {Θ} μ v w ℓ → KLOf {Θ} μ v w 0#
  at-zero e (n , n′ , hv , hw , ρ , dens , i , mk≃∞ k kf val) =
    n , n′ , hv , hw , ρ , dens , i , mk≃∞ k kf (trans val (+-cong (+-cong e ≈refl) ≈refl))

  normalisable : ∀ {ℓ} → KLOf {Θ} μ v w ℓ → Normalisable {Θ} (reweightPre {Θ} v μ) × Normalisable {Θ} (reweightPre {Θ} w μ)
  normalisable (n , n′ , hv , hw , _) = (n , hv) , (n′ , hw)

------------------------------------------------------------------------
-- The theorems

open import Stats.Pairs.AlmostStatements lem₁
open import Stats.Pairs.AlmostNull lem₁ using (almost-one-prior-sufficient; almost-one-prior-head; almost-one-prior-pairs)

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
         {e} {D : Set e} {m : ℕ} (tstar : D → Vec k) (tω : D → Vec m) (M : ℕ)
         (q : Vec m → SgT Θ) (finq : ∀ z → FinT (q z)) where

  zero-right : ZeroRight {Θ} η A-stat finη finA tstar tω M q finq
  zero-right μ xs = zero-same μ (headWeight {Θ} η A-stat finη finA tstar tω M q finq
      (pool {Θ} η A-stat finη finA tstar tω M q finq xs))
    (trueWeight {Θ} η A-stat finη finA tstar tω M q finq μ xs)

  right-zero : RightZero {Θ} η A-stat finη finA tstar tω M q finq
  right-zero μ xs (hv , hw) = same-zero μ (headWeight {Θ} η A-stat finη finA tstar tω M q finq
      (pool {Θ} η A-stat finη finA tstar tω M q finq xs))
    (trueWeight {Θ} η A-stat finη finA tstar tω M q finq μ xs) hv hw

  module _ (𝒳 : QBS S) (sets : Setoid.Carrier (QBS.Carrier 𝒳) → (Fin M → D)) where

    perfect-right : PerfectRight {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
    perfect-right μ loss isKL x off = zero-right μ (sets x) (at-zero μ _ _ off (isKL x))

    private
      proper : ∀ (loss : Hom S 𝒳 WQ) μ → LossIsKL {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets loss μ →
        SeesOff {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets loss μ →
        OneProper {Θ} η A-stat finη finA tstar tω M q finq
          (GoodOff {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets loss) μ
      proper loss μ isKL sees xs (x , off , refl) = normalisable μ _ _ (isKL x) , sees x off

    perfect-sufficient : PerfectSufficient {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
    perfect-sufficient P loss μ isKL zero support cont sees =
      almost-one-prior-sufficient {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets P loss zero support μ cont
        (proper loss μ isKL sees) (perfect-right μ loss isKL)

    perfect-head : PerfectHead {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
    perfect-head P loss μ isKL zero support cont sees =
      almost-one-prior-head {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets P loss zero support μ cont
        (proper loss μ isKL sees) (perfect-right μ loss isKL)

    perfect-pairs : PerfectPairs {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets
    perfect-pairs P loss μ isKL zero support cont sees =
      almost-one-prior-pairs {Θ} η A-stat finη finA tstar tω M q finq 𝒳 sets P loss zero support μ cont
        (proper loss μ isKL sees) (perfect-right μ loss isKL)
