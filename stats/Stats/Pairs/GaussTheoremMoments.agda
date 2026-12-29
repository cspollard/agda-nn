{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- What the moment condition on the precision gives.  Each proof has the
-- type of the same name in Stats.Pairs.GaussTheoremStatements:
--
--   gauss-corner   the corner condition
--   exp-moment     ∫ e^{−M b} dρ < ∞
--   spread-mass    ρ has positive mass
--
-- Route for gauss-corner: at T + (±R , ±R), with T = (Σx , Σx²), the
-- exponent is −τ Σ(x − θ)² − M b ± 2τθR ∓ τR, at most R (1 + 2H) τ − M b
-- if ∣θ∣ ≤ H (UAT.Pairs.GaussCornerArithmetic).  So R = c / (1 + 2H).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussTheoremMoments (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open Bounded A using (Sg; Bnd; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open OmegaSemiring A
  using (_≈_; _*_; 1#; refl; sym; trans; *-cong; *-identityˡ; ≤-reflexive)
  renaming (_≤_ to _≤ᶜ_; ≤-trans to ≤ᶜ-trans; ≤-refl to ≤ᶜ-refl; *-mono to *ᶜ-mono; *-comm to *ᶜ-comm)
open SgLinAlg signedRing using (Vec; _·_)
open ExpFamAlg signedRing using (sumV; scaleA)
open ExpSieve lem₁ using (expW-mono)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-0; expW-+; expW-cong)
open Weights lem using (WQ; constW)
open SFinite lem using (module C; XW; TQ; ∫ᴹ; ∫ᴹ-cong)
open SFiniteStrong lem using (fixH)
open SignedLog lem₁ using (PosQ)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-stable; ≤S-resp; ≤S-refl)
open SignedTest lem₁ using (SgT; FinT; -T_)
open Nuisance lem₁ using (marg-at)
open NuisanceStatements lem₁ using (Pt; pow)
open SignedInstance lem₁ using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; <⇒≤ to <⇒≤F; 0<1 to 0<1F; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; *-pos to *F-pos)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-+)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-lower; ∣∣≤-upper)

open import Stats.Pairs.GaussArithmetic lem₁ hiding (shift)
open import Stats.Pairs.GaussIntegral lem₁ using (∫-mono)
open import Stats.Pairs.GaussNuisanceStatements lem₁
open import Stats.Pairs.GaussTheoremStatements lem₁
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.UnboundedFamily lem₁ using (weight-at)
open import Stats.Pairs.UnboundedStatements lem₁
open import UAT.Pairs.GaussCornerArithmetic F L using (corner-bound)

private
  module R = CommutativeRing signedRing

  Bnd-below : ∀ {x y : Cut} → Bnd y → x ≤ᶜ y → Bnd x
  Bnd-below b le = proj₁ b , ≤ᶜ-trans le (proj₂ b)

  toS : ∀ {x y : Sg} → x ≤F y → x ≤S y
  toS = ≤S-stable

  fromS : ∀ {x y : Sg} → x ≤S y → x ≤F y
  fromS h lt = lt h

  -- corner-bound, for any values of η and A equal to the family's
  corner-exp : ∀ (a q θ t b m s₀ s₁ Rd H c e₀ e₁ z : Sg) → e₀ ≃ ((θ *S t) +S (θ *S t)) → e₁ ≃ (-S t) →
    z ≃ (((θ *S θ) *S t) +S b) → (Rd *S (1S +S (H +S H))) ≃ c → 0S ≤F t → 0S ≤F Rd → θ ≤F H → (-S θ) ≤F H →
    (s₀ ≃ Rd) ⊎ (s₀ ≃ (-S Rd)) → (s₁ ≃ Rd) ⊎ (s₁ ≃ (-S Rd)) →
    0S ≤F ((((m *S θ) *S θ) +S (-S ((a +S a) *S θ))) +S q) →
    ((((a +S s₀) *S e₀) +S (((q +S s₁) *S e₁) +S 0S)) +S (-S (m *S z))) ≤F ((c *S t) +S (-S (m *S b)))
  corner-exp a q θ t b m s₀ s₁ Rd H c e₀ e₁ z h₀ h₁ hz Rf 0≤t 0≤R θ≤H -θ≤H side₀ side₁ quad≥0 =
    ≤F-respˡ (R.sym (R.+-cong (R.+-cong (R.*-cong R.refl h₀) (R.+-cong (R.*-cong R.refl h₁) R.refl))
        (R.-‿cong (R.*-cong R.refl hz))))
      (≤F-respʳ (R.+-cong (R.*-cong Rf R.refl) R.refl)
        (corner-bound a q θ t b m s₀ s₁ Rd H 0≤t 0≤R θ≤H -θ≤H side₀ side₁ quad≥0))

module _ {Ψ : QBS S} (rate base : SgT Ψ) (finrate : FinT rate) (finbase : FinT base) where

  private
    T B : _ → Sg
    T ψ = atSg rate finrate ψ
    B ψ = atSg base finbase ψ

  abstract
    pow-at : ∀ k ψ → map (pow {Ψ} k (expWT (-T base))) ⟨$⟩ ψ ≈ expW (-S (scaleA k 1S *S B ψ))
    pow-at zero    ψ = sym (trans (expW-cong {t = 0S} (neg-none (B ψ))) expW-0)
    pow-at (suc k) ψ = trans (*-cong (refl {expW (-S (B ψ))}) (pow-at k ψ))
      (trans (sym (expW-+ (-S (B ψ)) (-S (scaleA k 1S *S B ψ))))
             (sym (expW-cong (neg-more (scaleA k 1S) (B ψ)))))

    integrand-at : ∀ c M ψ → map (expIntegrand {Ψ} rate base c M) ⟨$⟩ ψ
      ≈ expW ((c *S T ψ) +S (-S (scaleA M 1S *S B ψ)))
    integrand-at c M ψ = trans (*-cong (refl {expW (c *S T ψ)}) (pow-at M ψ))
      (sym (expW-+ (c *S T ψ) (-S (scaleA M 1S *S B ψ))))

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) (ρ : Prior Ψ) where

  private
    module G = Family {Θ} {Ψ} loc rate base

    fη = G.finη finloc finrate finbase
    fA = G.finA finloc finrate finbase

    κ : Hom S Θ (TQ Ψ)
    κ = kernel {Θ} {Ψ} ρ

    T B : _ → Sg
    T ψ = atSg rate finrate ψ
    B ψ = atSg base finbase ψ

    θv : _ → Sg
    θv θ = atSg loc finloc θ

  abstract
    spread-mass : GaussSpreadMass {Θ} {Ψ} loc rate base finloc finrate finbase ρ
    spread-mass spread θ =
      let q , 0<q , m = pos in q , 0<q , _⊑_.ap below q m
      where
      U : Hom S Ψ WQ
      U = proj₁ (proj₁ (proj₂ (proj₂ (proj₂ spread))))
      pos : PosQ (∫ᴹ {Ψ} ρ U)
      pos = proj₂ (proj₂ (proj₂ (proj₁ (proj₂ (proj₂ (proj₂ spread))))))
      below : ∫ᴹ {Ψ} ρ U ≤ᶜ ∫ᴹ {Ψ} ρ (constW {Ψ} 1#)
      below = ∫-mono ρ {U} {constW {Ψ} 1#} (proj₁ (proj₂ (proj₁ (proj₂ (proj₂ (proj₂ spread))))))

    exp-moment : ∀ M → GaussExpMoment {Θ} {Ψ} loc rate base finloc finrate finbase ρ M
    exp-moment M nonneg (c , 0<c , fin) =
      Bnd-below fin (∫-mono ρ {pow {Ψ} M (expWT (-T base))} {expIntegrand {Ψ} rate base c M} above)
      where
      above : ∀ ψ → map (pow {Ψ} M (expWT (-T base))) ⟨$⟩ ψ ≤ᶜ map (expIntegrand {Ψ} rate base c M) ⟨$⟩ ψ
      above ψ = ≤ᶜ-trans (≤-reflexive (sym (*-identityˡ _)))
        (≤ᶜ-trans (≤ᶜ-trans (≤-reflexive (*ᶜ-comm _ _)) (≤ᶜ-trans (*ᶜ-mono _ one≤) (≤-reflexive (*ᶜ-comm _ _))))
          ≤ᶜ-refl)
        where
        0≤cτ : 0S ≤S (c *S T ψ)
        0≤cτ = toS (≤F-respˡ (R.zeroʳ c)
          (*-mono-≤-nonneg′ (<⇒≤F 0<c) (toF (nonneg ψ))))
          where
          toF : 0S ≤S T ψ → 0S ≤F T ψ
          toF h lt = lt h
          *-mono-≤-nonneg′ : 0S ≤F c → 0S ≤F T ψ → (c *S 0S) ≤F (c *S T ψ)
          *-mono-≤-nonneg′ 0≤c le = ≤F-respˡ (R.*-comm _ c) (≤F-respʳ (R.*-comm _ c) (*-mono-≤-nonneg 0≤c le))

        one≤ : 1# ≤ᶜ expW (c *S T ψ)
        one≤ = ≤ᶜ-trans (≤-reflexive (sym expW-0)) (expW-mono 0≤cτ)

  ----------------------------------------------------------------------
  -- the corner condition

  module _ {e} {D : Set e} (value : D → Sg) (M : ℕ) where

    private
      stat : D → Vec 2
      stat x = powers (value x)

      n : ℕ → Sg
      n N = scaleA N 1S

      a q : ∀ {N} → (Fin N → D) → Sg
      a xs = sumV (λ i → stat (xs i)) zero
      q xs = sumV (λ i → stat (xs i)) (suc zero)

    abstract
      -- Σ (x − θ)² ≥ 0
      sq-nonneg : ∀ N (xs : Fin N → D) t → 0S ≤S quad (n N) (a xs) (q xs) t
      sq-nonneg zero    xs t = ≤S-resp ≃-refl (≃-sym (quad-zero t)) ≤S-refl
      sq-nonneg (suc N) xs t = quad-step (n N) (a (λ i → xs (suc i))) (q (λ i → xs (suc i))) (value (xs zero)) t
        (sq-nonneg N (λ i → xs (suc i)) t)

    abstract
      gauss-corner : GaussCorner {Θ} {Ψ} loc rate base finloc finrate finbase ρ value M
      gauss-corner nonneg (c , 0<c , fin) θ xs = Rad , 0<R , corner
        where
        bound : Σ[ H ∈ ℕ ] (∣ θv θ ∣ <S fromℕ H)
        bound = IsArchimedean.archimedean isArchimedean ∣ θv θ ∣

        H : ℕ
        H = proj₁ bound

        d f Rad : Sg
        d = 1/[1+ H +ℕ H ]
        f = 1S +S (fromℕ H +S fromℕ H)
        Rad = c *S d

        0<R : 0S <S Rad
        0<R = *F-pos 0<c (0<1/[1+] (H +ℕ H))

        Rf : (Rad *S f) ≃ c
        Rf = ≃-trans (R.*-assoc c d f) (≃-trans (R.*-cong (R.refl {c})
          (≃-trans (R.*-comm d f) (≃-trans (R.*-cong (R.+-cong R.refl (R.sym (fromℕ-+ H H))) R.refl)
            (1/[1+]-inverse (H +ℕ H))))) (R.*-identityʳ c))

        side : ∀ b → (sign b Rad ≃ Rad) ⊎ (sign b Rad ≃ (-S Rad))
        side true  = inj₁ ≃-refl
        side false = inj₂ ≃-refl

        abs≤ : ∣ θv θ ∣ ≤F fromℕ H
        abs≤ = <⇒≤F (proj₂ bound)

        T′ : Vec 2
        T′ = sumV (λ i → stat (xs i))

        corner : CornerFinite {Θ} {Ψ} G.η G.A-stat fη fA κ M θ T′ Rad
        corner σ = Bnd-below fin (≤ᶜ-trans (≤-reflexive (marg-at {Θ} {Ψ} κ (w′ (shift T′ Rad σ)) θ))
          (∫-mono ρ {fixH {Θ} {Ψ} θ (w′ (shift T′ Rad σ))} {expIntegrand {Ψ} rate base c M} pointwise))
          where
          w′ : Vec 2 → Hom S (_×Q_ S Θ Ψ) WQ
          w′ U = weight {Θ} {Ψ} G.η G.A-stat fη fA κ M U

          pointwise : ∀ ψ → (map (w′ (shift T′ Rad σ)) ⟨$⟩ (θ , ψ)) ≤ᶜ (map (expIntegrand {Ψ} rate base c M) ⟨$⟩ ψ)
          pointwise ψ = ≤ᶜ-trans (≤-reflexive (weight-at G.η G.A-stat fη fA κ M (shift T′ Rad σ) (θ , ψ)))
            (≤ᶜ-trans (expW-mono (toS exponents))
              (≤-reflexive (sym (integrand-at rate base finrate finbase c M ψ))))
            where
            e₀ e₁ z : Sg
            e₀ = atSg (G.η zero) (fη zero) (θ , ψ)
            e₁ = atSg (G.η (suc zero)) (fη (suc zero)) (θ , ψ)
            z = atSg G.A-stat fA (θ , ψ)

            h₀ : e₀ ≃ ((θv θ *S T ψ) +S (θv θ *S T ψ))
            h₀ = ≃-refl
            h₁ : e₁ ≃ (-S (T ψ))
            h₁ = ≃-refl
            hz : z ≃ (((θv θ *S θv θ) *S T ψ) +S B ψ)
            hz = ≃-refl

            exponents : ((((a xs +S sign (σ zero) Rad) *S e₀) +S (((q xs +S sign (σ (suc zero)) Rad) *S e₁) +S 0S))
                          +S -S (n M *S z))
                        ≤F ((c *S T ψ) +S (-S (n M *S B ψ)))
            exponents = corner-exp (a xs) (q xs) (θv θ) (T ψ) (B ψ) (n M) (sign (σ zero) Rad)
              (sign (σ (suc zero)) Rad) Rad (fromℕ H) c e₀ e₁ z h₀ h₁ hz Rf (fromS (nonneg ψ)) (<⇒≤F 0<R)
              (∣∣≤-lower abs≤) (∣∣≤-upper abs≤) (side (σ zero)) (side (σ (suc zero))) (fromS (sq-nonneg M xs (θv θ)))
