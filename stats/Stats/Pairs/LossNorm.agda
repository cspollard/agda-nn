{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Step 5 of B9a (Stats.Pairs.LossStatements), the normaliser: for
-- |rt| ≤ 1 and p θ of mass 1,
--
--   z, log-normaliser   z θ = log E_{p θ} e^{−rt}, so LogNormaliser
--   z-parts             the parts of z are at most 1
--
-- Route.  e^{−1} ≤ E e^{−rt} ≤ e, and the logarithm is monotone.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.LossNorm (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  *-assoc; *-identityˡ; *-identityʳ; +-identityʳ; zeroˡ; ≤-refl; ≤-trans; ≤-reflexive; +-mono; *-mono; commutativeSemiring)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; signedRing; mk≃; ≃-sym; ≃-trans)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
open SgLinAlg signedRing using (Vec; _≈V_) renaming (_·_ to _∙_)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-prod′; cmul)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; _*T_; _∘T_)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong; expW-fin; expW-pos; expW-bnd; log-expW)
open ExpFamilyKL lem₁ using (expW-logS)
open SignedLog lem₁ using (PosQ; logS; logP-mono; logN-anti)
open Entropy lem₁ using (densPre; logT; ∫-dens)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-stable; ≤S⇒≯S; ≤S-refl)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageData lem₁ using (pool-posterior)
open import Stats.Pairs.AverageFreeKL lem₁ using (renormalised-bound)
open import Stats.Pairs.AverageFreeBase lem₁ renaming (val-+ to valᵗ-+; val-* to valᵗ-*)
open import Stats.Pairs.LossStatements lem₁ hiding (R; finR)
open import Stats.Pairs.LossBase lem₁
import Stats.Pairs.LossAlg

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (≤-respˡ-≈; ≤-respʳ-≈; -‿cong; -‿inverseʳ)
  renaming (≤-trans to ≤F-trans; *-comm to *S-comm)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; +-mono-≤; +-mono-≤-≤; -‿anti-≤; -‿involutive)

private
  module R′ = Stats.Pairs.LossAlg.Ring CR

  parts≃ : ∀ {s t : Sg} → pos s ≈ pos t → neg s ≈ neg t → s ≃ t
  parts≃ a b = mk≃ 0# Is-0 (+-cong (+-cong a (sym b)) refl)

  -- e^{s} ≤ e^{t} if s ≤ t
  expW-mono : ∀ s t → s ≤S t → expW s ≤ expW t
  expW-mono s t le = ≤-trans (≤-reflexive (trans (expW-cong {s} {t +S (s +S (-S t))} (R′.one-shift s t))
                                              (expW-+ t (s +S (-S t)))))
      (≤-trans (*-mono (expW t) (exp≤1 (s +S (-S t)) below)) (≤-reflexive (*-identityʳ _)))
    where
    below : (s +S (-S t)) ≤S 0S
    below = ≤S-stable (≤-respʳ-≈ (-‿inverseʳ t) (+-mono-≤ (-S t) (≤S⇒≯S le)))

  -- signed numbers are ordered as their values are
  val-≤S : ∀ {s t x y} → Val s x → Val t y → x ≤ y → s ≤S t
  val-≤S {s} {t} {x} {y} vs vt le = ≤S-intro
    (≤-trans (≤-reflexive (+-cong vs refl))
      (≤-trans (+-mono (+-mono le ≤-refl) ≤-refl)
        (≤-reflexive (trans (solve 3 (λ a b c → (a :+ b) :+ c := (a :+ c) :+ b) refl y (neg s) (neg t))
                            (+-cong (sym vt) refl)))))
    where open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

  scale-mono : ∀ N x y → x ≤S y → scaleA N x ≤S scaleA N y
  scale-mono zero x y le = ≤S-refl {0S}
  scale-mono (suc N) x y le =
    ≤S-stable (+-mono-≤-≤ (≤S⇒≯S le) (≤S⇒≯S (scale-mono N x y le)))

module Norm {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
              (p-mass : ∀ θ → ∫ᴹ {D} ν (fixH {Θ} {D} θ p) ≈ 1#)
              (rt : SgT (_×Q_ S Θ D)) (finrt : FinT rt)
              (bounds : ∀ θ x → ((-S 1S) ≤S atSg rt finrt (θ , x)) × (atSg rt finrt (θ , x) ≤S 1S)) where

  private
    X : QBS S
    X = _×Q_ S Θ D

    u : Pt X → Sg
    u y = atSg rt finrt y

    fin⁻ : FinT (-T rt)
    fin⁻ y = proj₂ (finrt y) , proj₁ (finrt y)

    m⁻ : Pt X → Sg
    m⁻ y = atSg (-T rt) fin⁻ y

    E⁻ : Hom S X WQ
    E⁻ = expWT (-T rt)

    I : Hom S Θ WQ
    I = intR {Θ} {D} ν (mulH {X} p E⁻)

    I-pt : ∀ θ → map I ⟨$⟩ θ ≈ ∫ᴹ {D} ν (mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E⁻))
    I-pt θ = trans (intR-pt {Θ} {D} ν (mulH {X} p E⁻) θ)
      (∫ᴹ-cong {D} ν {fixH {Θ} {D} θ (mulH {X} p E⁻)} {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E⁻)}
         (λ _ → refl))

    m⁻-bounds : ∀ y → ((-S 1S) ≤S m⁻ y) × (m⁻ y ≤S 1S)
    m⁻-bounds y@(θ , x) =
      ≤S-stable (≤-respʳ-≈ (sym-S flip) (-‿anti-≤ (≤S⇒≯S (proj₂ (bounds θ x))))) ,
      ≤S-stable (≤-respˡ-≈ (sym-S flip) (≤-respʳ-≈ (-‿involutive 1S) (-‿anti-≤ (≤S⇒≯S (proj₁ (bounds θ x))))))
      where
      flip : m⁻ y ≃ (-S u y)
      flip = parts≃ refl refl

    -- ∫ p_θ e^{−rt} between e^{−1} and e
    between : ∀ (θ : Pt Θ) (c : Cut) →
      ∫ᴹ {D} ν (mulH {D} (fixH {Θ} {D} θ p) (constW {D} c)) ≈ c
    between θ c = trans (∫ᴹ-cong {D} ν {mulH {D} (fixH {Θ} {D} θ p) (constW {D} c)}
                           {mulH {D} (constW {D} c) (fixH {Θ} {D} θ p)} (λ _ → *-comm-Ω _ _))
        (trans (cmul ν c (fixH {Θ} {D} θ p)) (trans (*-cong refl (p-mass θ)) (*-identityʳ _)))
      where open OmegaSemiring A using () renaming (*-comm to *-comm-Ω)

    I-high : ∀ θ → map I ⟨$⟩ θ ≤ expW 1S
    I-high θ = ≤-trans (≤-reflexive (I-pt θ))
      (≤-trans (∫ᴹ-monoX ν {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E⁻)}
                  {mulH {D} (fixH {Θ} {D} θ p) (constW {D} (expW 1S))}
                  (λ x → *-mono (map p ⟨$⟩ (θ , x)) (expW-mono (m⁻ (θ , x)) 1S (proj₂ (m⁻-bounds (θ , x))))))
        (≤-reflexive (between θ (expW 1S))))

    I-low : ∀ θ → expW (-S 1S) ≤ map I ⟨$⟩ θ
    I-low θ = ≤-trans (≤-reflexive (sym (between θ (expW (-S 1S)))))
      (≤-trans (∫ᴹ-monoX ν {mulH {D} (fixH {Θ} {D} θ p) (constW {D} (expW (-S 1S)))}
                  {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E⁻)}
                  (λ x → *-mono (map p ⟨$⟩ (θ , x)) (expW-mono (-S 1S) (m⁻ (θ , x)) (proj₁ (m⁻-bounds (θ , x))))))
        (≤-reflexive (sym (I-pt θ))))

    open import QBS.Analysis.LowerReals using (module _⊑_)

    I-pos : ∀ θ → PosQ (map I ⟨$⟩ θ)
    I-pos θ = let q , 0<q , m = expW-pos (-S 1S) in q , 0<q , _⊑_.ap (I-low θ) q m

    I-bnd : ∀ θ → BndQ (map I ⟨$⟩ θ)
    I-bnd θ = let q , h = expW-bnd 1S in q , λ s m → h s (_⊑_.ap (I-high θ) s m)

    -- log I, and −1 ≤ log I ≤ 1
    ℓ : Pt Θ → Sg
    ℓ θ = logS (map I ⟨$⟩ θ) (I-pos θ) (I-bnd θ)

    ℓ-exp : ∀ θ → expW (ℓ θ) ≈ map I ⟨$⟩ θ
    ℓ-exp θ = expW-logS _ (I-pos θ) (I-bnd θ)

    ℓ-high : ∀ θ → ℓ θ ≤S 1S
    ℓ-high θ = ≤S-stable (≤-respʳ-≈ (log-expW 1S) (≤S⇒≯S {ℓ θ} {e1} (≤S-intro
        (+-mono (logP-mono (I-high θ)) (logN-anti (I-high θ))))))
      where
      e1 : Sg
      e1 = logS (expW 1S) (expW-pos 1S) (expW-bnd 1S)

    ℓ-low : ∀ θ → (-S 1S) ≤S ℓ θ
    ℓ-low θ = ≤S-stable (≤-respˡ-≈ (log-expW (-S 1S)) (≤S⇒≯S {e1} {ℓ θ} (≤S-intro
        (+-mono (logP-mono (I-low θ)) (logN-anti (I-low θ))))))
      where
      e1 : Sg
      e1 = logS (expW (-S 1S)) (expW-pos (-S 1S)) (expW-bnd (-S 1S))

  --------------------------------------------------------------------
  -- z

  z : SgT Θ
  z = logT (expWT (logT I))

  private
    finI : FinT (logT I)
    finI θ = proj₁ parts , proj₂ parts
      where
      parts : Bnd (pos (ℓ θ)) × Bnd (neg (ℓ θ))
      parts = pos-fin (ℓ θ) , neg-fin (ℓ θ)

  finz : FinT z
  finz θ = canon⁺-fin (atSg (logT I) finI θ) , canon⁻-fin (atSg (logT I) finI θ)

  private
    z≃ : ∀ θ → atSg z finz θ ≃ ℓ θ
    z≃ θ = trans-S (trans-S (parts≃ {atSg z finz θ} {canonS (atSg (logT I) finI θ)} refl refl)
                     (canon-val (atSg (logT I) finI θ)))
             (parts≃ {atSg (logT I) finI θ} {ℓ θ} refl refl)

  log-normaliser : ∀ θ → expW (atSg z finz θ) ≈ ∫ᴹ {D} ν (fixH {Θ} {D} θ (mulH {X} p E⁻))
  log-normaliser θ = trans (expW-cong {atSg z finz θ} {ℓ θ} (z≃ θ))
    (trans (ℓ-exp θ) (intR-pt {Θ} {D} ν (mulH {X} p E⁻) θ))

  z-parts : ∀ θ → (map (posT z) ⟨$⟩ θ ≤ 1#) × (map (negT z) ⟨$⟩ θ ≤ 1#)
  z-parts θ =
    canon⁺≤1 (atSg (logT I) finI θ) (≤S-stable (≤-respˡ-≈ (sym-S e) (≤S⇒≯S (ℓ-high θ)))) ,
    canon⁻≤1 (atSg (logT I) finI θ) (≤S-stable (≤-respʳ-≈ (sym-S e) (≤S⇒≯S (ℓ-low θ))))
    where
    e : atSg (logT I) finI θ ≃ ℓ θ
    e = parts≃ refl refl
