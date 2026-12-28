{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The head of B22 at size N: the log of a marginal likelihood with a
-- surrogate Ŝ(z), a function of the pooled embedding, in place of the sum
-- of the statistics.  Nothing here is about the simulations.
--
--   logs-close        x between e^{ℓ − a} and e^{ℓ + a}: then log x is
--                     within a of ℓ
--   module Surrogate  for one parameter: Ŝ : 𝒵 → Sgᵏ finite and
--                     measurable, and the weight
--                       m̂(z) = ∫ exp(⟨η ψ , Ŝ(z)⟩ − N A ψ) dρ(ψ),
--                     a measurable function of z
--     within          if at (z , ψ) that exponent is within a of the log
--                     of a likelihood with integral e^{ℓ}, for all ψ, then
--                     e^{ℓ − a} ≤ m̂(z) ≤ e^{ℓ + a}
--     logm            so if this happens at every z, log m̂ is a finite
--                     measurable function on 𝒵
--     logm-close      and within a of ℓ, at a z where it happens
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HiddenMarginal (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _*_; 0#; 1#; refl; sym; trans; *-cong; ≤-trans; ≤-reflexive; *-mono;
  *-identityˡ; *-assoc)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; mk≃; finite)
open SubSemiring finite using (Is-0)
open SgLinAlg signedRing using (_·_; Σ-cong)
open ExpFamAlg signedRing using (scaleA)
open ExpWeight lem₁ using (expW; expWT; expW-+; expW-cong; expW-0; expW-pos; expW-fin; expW-bnd; log-expW)
open ExpSieve lem₁ using (logS-mono; expW-mono)
open Entropy lem₁ using (logT)
open SignedLog lem₁ using (PosQ; logS; logP-fin; logN-fin)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; TQ; ∫ᴹ)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SFiniteStrong (lemOf lem₁) using (fixH)
open Product (lemOf lem₁) using (cmul)
open SignedTest lem₁ using (SgT; FinT; FinTs; _∘T_)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-stable; ≤S⇒≯S; ≤S-resp)
open Nuisance lem₁ using (∫ᴹ-≤; marg-at)
open NuisanceStatements lem₁ using (marginalLik)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open BoolOn S using (constQ)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)
open _⊑_ using (ap)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; ∣∣≤-upper; ∣∣≤-lower)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; :-_; _:=_)

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; ft; test; fin; val; _⊕ᵗ_; _⊗ᵗ_; negᵗ; κᵗ; Σᵗ;
  val-+; val-*; val--; val-κ; val-Σ)

private
  module R = CommutativeRing signedRing

  PosQ-mono : ∀ {x y} → x ≤ y → PosQ x → PosQ y
  PosQ-mono le (r , 0<r , mr) = r , 0<r , ap le r mr

  -- e^{−a + l} = e^{−a} e^{l}, and e^{−a} e^{a} = 1
  shrink : ∀ (a l : Sg) (x : Cut) → expW l ≤ (expW a * x) → expW (-S a +S l) ≤ x
  shrink a l x le = ≤-trans (≤-reflexive (expW-+ (-S a) l))
    (≤-trans (*-mono (expW (-S a)) le)
      (≤-reflexive (trans (sym (*-assoc (expW (-S a)) (expW a) x))
        (trans (*-cong (trans (sym (expW-+ (-S a) a))
                         (trans (expW-cong { -S a +S a} {0S} (R.-‿inverseˡ a)) expW-0))
                       (refl {x}))
               (*-identityˡ x)))))

  -- u ≤ a + v from u − v ≤ a
  shift : ∀ (u v a : Sg) → (u +S -S v) ≤F a → u ≤F (a +S v)
  shift u v a h = ≤F-respˡ (solve 2 (λ u v → v :+ (u :+ (:- v)) := u) R.refl u v)
    (≤F-respʳ (R.+-comm v a) (+-mono-≤ˡ v h))

-- the logarithm of a number between two exponentials
logs-close : ∀ (v ℓ a : Sg) (x : Cut) (px : PosQ x) (bx : BndQ x) → v ≃ logS x px bx →
  expW (-S a +S ℓ) ≤ x → x ≤ expW (a +S ℓ) → ∣ ℓ +S -S v ∣ ≤F a
logs-close v ℓ a x px bx v≃ lower upper = ∣∣≤-intro above below
  where
  u = logS x px bx

  up : u ≤S (a +S ℓ)
  up = ≤S-resp R.refl (log-expW (a +S ℓ)) (logS-mono px bx (expW-pos (a +S ℓ)) (expW-bnd (a +S ℓ)) upper)

  down : (-S a +S ℓ) ≤S u
  down = ≤S-resp (log-expW (-S a +S ℓ)) R.refl
    (logS-mono (expW-pos (-S a +S ℓ)) (expW-bnd (-S a +S ℓ)) px bx lower)

  -- ℓ − v ≤ a
  above : (ℓ +S -S v) ≤F a
  above = ≤F-respˡ (R.+-cong R.refl (R.-‿cong (R.sym v≃)))
    (≤F-respʳ (solve 2 (λ a u → (a :+ (:- u)) :+ u := a) R.refl a u)
      (≤F-respˡ (solve 3 (λ a l u → (a :+ (:- u)) :+ ((:- a) :+ l) := l :+ (:- u)) R.refl a ℓ u)
        (+-mono-≤ˡ (a +S -S u) (≤S⇒≯S down))))

  below : (-S (ℓ +S -S v)) ≤F a
  below = ≤F-respˡ (R.sym (R.trans (R.-‿cong (R.+-cong R.refl (R.-‿cong v≃)))
      (solve 2 (λ l u → :- (l :+ (:- u)) := (:- l) :+ u) R.refl ℓ u)))
    (≤F-respʳ (solve 2 (λ a l → (:- l) :+ (a :+ l) := a) R.refl a ℓ) (+-mono-≤ˡ (-S ℓ) (≤S⇒≯S up)))

module Surrogate {Ψ 𝒵 : QBS S} {k : ℕ} (η : Fin k → SgT Ψ) (A-stat : SgT Ψ) (finη : FinTs η) (finA : FinT A-stat)
                 (ρ : C.Pre (XW Ψ)) (N : ℕ) (Ŝ : Fin k → FT 𝒵) where

  private
    𝒵Ψ : QBS S
    𝒵Ψ = _×Q_ S 𝒵 Ψ

    on-z : FT 𝒵 → FT 𝒵Ψ
    on-z f = ft (test f ∘T fstQ S) (λ p → fin f (proj₁ p))

    on-ψ : (f : SgT Ψ) → FinT f → FT 𝒵Ψ
    on-ψ f finf = ft (f ∘T sndQ S) (λ p → finf (proj₂ p))

  private
    on-z-val : ∀ (f : FT 𝒵) z ψ → val (on-z f) (z , ψ) ≃ val f z
    on-z-val f z ψ = mk≃ 0# Is-0 refl

    on-ψ-val : ∀ (f : SgT Ψ) (finf : FinT f) z ψ → val (on-ψ f finf) (z , ψ) ≃ val {Ψ} (ft f finf) ψ
    on-ψ-val f finf z ψ = mk≃ 0# Is-0 refl

  eta : Pt Ψ → Fin k → Sg
  eta ψ a = val {Ψ} (ft (η a) (finη a)) ψ

  offset : Pt Ψ → Sg
  offset ψ = scaleA N 1S *S val {Ψ} (ft A-stat finA) ψ

  exponentᵗ : FT 𝒵Ψ
  exponentᵗ = Σᵗ k (λ a → on-z (Ŝ a) ⊗ᵗ on-ψ (η a) (finη a)) ⊕ᵗ negᵗ (κᵗ (scaleA N 1S) ⊗ᵗ on-ψ A-stat finA)

  abstract
    exponent-val : ∀ z ψ → val exponentᵗ (z , ψ) ≃ (((λ a → val (Ŝ a) z) · eta ψ) +S -S offset ψ)
    exponent-val z ψ = R.trans (val-+ {𝒵Ψ} (Σᵗ k (λ a → on-z (Ŝ a) ⊗ᵗ on-ψ (η a) (finη a)))
                                  (negᵗ (κᵗ (scaleA N 1S) ⊗ᵗ on-ψ A-stat finA)) (z , ψ))
      (R.+-cong
        (R.trans (val-Σ {𝒵Ψ} k (λ a → on-z (Ŝ a) ⊗ᵗ on-ψ (η a) (finη a)) (z , ψ))
          (Σ-cong k (λ a → R.trans (val-* {𝒵Ψ} (on-z (Ŝ a)) (on-ψ (η a) (finη a)) (z , ψ))
            (R.*-cong (on-z-val (Ŝ a) z ψ) (on-ψ-val (η a) (finη a) z ψ)))))
        (R.trans (val-- {𝒵Ψ} (κᵗ (scaleA N 1S) ⊗ᵗ on-ψ A-stat finA) (z , ψ))
          (R.-‿cong (R.trans (val-* {𝒵Ψ} (κᵗ (scaleA N 1S)) (on-ψ A-stat finA) (z , ψ))
          (R.*-cong (val-κ {𝒵Ψ} (scaleA N 1S) (z , ψ)) (on-ψ-val A-stat finA z ψ))))))

  private
    w : Hom S 𝒵Ψ WQ
    w = expWT (test exponentᵗ)

    w-at : ∀ z ψ → (map w ⟨$⟩ (z , ψ)) ≈ expW (val exponentᵗ (z , ψ))
    w-at z ψ = refl

    ρc : Hom S 𝒵 (TQ Ψ)
    ρc = constQ {𝒵} {TQ Ψ} ρ

  m̂ : Hom S 𝒵 WQ
  m̂ = marginalLik {𝒵} {Ψ} ρc w

  private
    at-z : ∀ z → (map m̂ ⟨$⟩ z) ≈ ∫ᴹ {Ψ} ρ (fixH {𝒵} {Ψ} z w)
    at-z z = marg-at {𝒵} {Ψ} ρc w z

    -- weights within e^{a} have integrals within it
    integrals : ∀ (f g : Hom S Ψ WQ) (F₁ F₂ : Pt Ψ → Sg) (a : Sg) → (∀ ψ → (map f ⟨$⟩ ψ) ≈ expW (F₁ ψ)) →
      (∀ ψ → (map g ⟨$⟩ ψ) ≈ expW (F₂ ψ)) → (∀ ψ → F₁ ψ ≤F (a +S F₂ ψ)) →
      ∫ᴹ {Ψ} ρ f ≤ (expW a * ∫ᴹ {Ψ} ρ g)
    integrals f g F₁ F₂ a f≈ g≈ le = ≤-trans (∫ᴹ-≤ {Ψ} ρ f (mulH {Ψ} (constW {Ψ} (expW a)) g) pointwise)
      (≤-reflexive (cmul {Ψ} ρ (expW a) g))
      where
      pointwise : ∀ ψ → (map f ⟨$⟩ ψ) ≤ (expW a * (map g ⟨$⟩ ψ))
      pointwise ψ = ≤-trans (≤-reflexive (f≈ ψ)) (≤-trans (expW-mono (≤S-stable (le ψ)))
        (≤-reflexive (trans (expW-+ a (F₂ ψ)) (*-cong (refl {expW a}) (sym (g≈ ψ))))))

  Between : Pt 𝒵 → Sg → Sg → Set₁
  Between z a ℓ = (expW (-S a +S ℓ) ≤ (map m̂ ⟨$⟩ z)) × ((map m̂ ⟨$⟩ z) ≤ expW (a +S ℓ))

  abstract
    within : ∀ z (lik : Hom S Ψ WQ) (E₀ : Pt Ψ → Sg) (a ℓ : Sg) → (∀ ψ → (map lik ⟨$⟩ ψ) ≈ expW (E₀ ψ)) →
      ∫ᴹ {Ψ} ρ lik ≈ expW ℓ → (∀ ψ → ∣ val exponentᵗ (z , ψ) +S -S E₀ ψ ∣ ≤F a) → Between z a ℓ
    within z lik E₀ a ℓ lik≈ total near = shrink a ℓ (map m̂ ⟨$⟩ z) lower , upper
      where
      wz : Hom S Ψ WQ
      wz = fixH {𝒵} {Ψ} z w

      E : Pt Ψ → Sg
      E ψ = val exponentᵗ (z , ψ)

      upper : (map m̂ ⟨$⟩ z) ≤ expW (a +S ℓ)
      upper = ≤-trans (≤-reflexive (at-z z))
        (≤-trans (integrals wz lik E E₀ a (λ ψ → w-at z ψ) lik≈
                   (λ ψ → shift (E ψ) (E₀ ψ) a (∣∣≤-lower (near ψ))))
          (≤-reflexive (trans (*-cong (refl {expW a}) total) (sym (expW-+ a ℓ)))))

      lower : expW ℓ ≤ (expW a * (map m̂ ⟨$⟩ z))
      lower = ≤-trans (≤-reflexive (sym total))
        (≤-trans (integrals lik wz E₀ E a lik≈ (λ ψ → w-at z ψ)
            (λ ψ → shift (E₀ ψ) (E ψ) a (≤F-respˡ (solve 2 (λ u v → :- (u :+ (:- v)) := v :+ (:- u)) R.refl
              (E ψ) (E₀ ψ)) (∣∣≤-upper (near ψ)))))
          (≤-reflexive (*-cong (refl {expW a}) (sym (at-z z)))))

  module Log (everywhere : ∀ z → Σ[ a ∈ Sg ] Σ[ ℓ ∈ Sg ] Between z a ℓ) where

    -- abstract: outside, comparing the values of logm with each other would
    -- otherwise unfold the integrals and exhaust the heap
    abstract
      private
        positive : ∀ z → PosQ (map m̂ ⟨$⟩ z)
        positive z = let a , ℓ , lower , _ = everywhere z
                     in PosQ-mono lower (expW-pos (-S a +S ℓ))

        bounded : ∀ z → BndQ (map m̂ ⟨$⟩ z)
        bounded z = let a , ℓ , _ , upper = everywhere z
                        n , le = expW-fin (a +S ℓ)
                    in bnd-rat (map m̂ ⟨$⟩ z) (n , ≤-trans upper le)

      logm : FT 𝒵
      logm = ft (logT m̂) (λ z → logP-fin (map m̂ ⟨$⟩ z) (bounded z) , logN-fin (map m̂ ⟨$⟩ z) (positive z))

      logm-close : ∀ z a ℓ → Between z a ℓ → ∣ ℓ +S -S val logm z ∣ ≤F a
      logm-close z a ℓ (lower , upper) = logs-close (val logm z) ℓ a (map m̂ ⟨$⟩ z) (positive z) (bounded z)
        (mk≃ 0# Is-0 refl) lower upper
