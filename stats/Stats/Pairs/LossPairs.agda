{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Steps 1 and 2 of B9a (Stats.Pairs.LossStatements): from the training
-- loss on pairs to the square of λ.
--
--   norm₀, step₀   the exact head (r = 0) is normalised; step three of
--                  B11a applies to it, and gives the joint law J of
--                  (θ , x₁ , x₂) and the law of the pair
--   canonical      Canonical: λc is λ, with parts at most 1
--   exp-mass       E_J e^{−λ} = 1, as e^{g} m_p = m_q at every pair
--   c-bounds       −1 ≤ λc ≤ 1, and E_J e^{−λc} = 1: what Stats.Pairs.LossSquare asks
--   klC-int        LossFinite, and E klC = E_J λc
--
-- Route.  e^{−λ} p (x₁) p (x₂) = e^{−g} q (x₁) q (x₂), so its integral
-- over θ is e^{−g} m_q = m_p.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.LossPairs (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  +-assoc; *-assoc; *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ; ≤-trans; ≤-reflexive;
  ≤-+ʳ; commutativeSemiring)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; ≃-sym; ≃-trans)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul; prodPre)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; _*T_; _∘T_; constT; fromW)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong; expW-fin)
open Entropy lem₁ using (densPre; logT; ∫-dens)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-stable; ≤S⇒≯S; ≃⇒≤S)
open EmbeddingSizeReals lem₁ using (expS)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageData lem₁ using (joint-mass)
open import Stats.Pairs.AverageAE lem₁ using (sum-finT; module Marginal)
open import Stats.Pairs.AverageKL lem₁ using (module Step)
open import Stats.Pairs.LossStatements lem₁
open import Stats.Pairs.LossBase lem₁
open import Stats.Pairs.AverageFreeBase lem₁ using (F; FT; ft; module Expect)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (≤-respˡ-≈; ≤-respʳ-≈) renaming (≤-trans to ≤F-trans)

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

private
  bnd1 : ∀ {m} → m ≈ 1# → Bnd m
  bnd1 e = let n , h = Is-1 in n , ≤-trans-Ω (≤-reflexive e) h
    where
    open OmegaSemiring A using () renaming (≤-trans to ≤-trans-Ω)

  bnd0 : ∀ {m} → m ≈ 0# → Bnd m
  bnd0 e = let n , h = Is-0 in n , ≤-trans-Ω (≤-reflexive e) h
    where
    open OmegaSemiring A using () renaming (≤-trans to ≤-trans-Ω)

-- signed numbers with equal parts
parts≃ : ∀ {s t : Sg} → pos s ≈ pos t → neg s ≈ neg t → s ≃ t
parts≃ a b = mk≃ 0# Is-0 (+-cong (+-cong a (sym b)) refl)

module Model {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
             (r : SgT (_×Q_ S Θ D)) (fin : FinT r)
             (g : SgT (DN {Θ} {D} 2)) (fing : FinT g) {C : Cut} (loss : Loss π ν p r fin g fing C) where

  open Loss loss

  XD XN X : QBS S
  XD = DN {Θ} {D} 2
  XN = _×Q_ S Θ XD
  X  = _×Q_ S Θ D

  --------------------------------------------------------------------
  -- the exact head

  r₀ : SgT X
  r₀ = constT 0S

  fin₀ : FinT r₀
  fin₀ _ = Is-0 , Is-0

  private
    one₀ : ∀ y → map (q π ν p r₀ fin₀) ⟨$⟩ y ≈ map p ⟨$⟩ y
    one₀ y = trans (*-cong refl (trans (expW-cong {atSg (-T r₀) (λ _ → Is-0 , Is-0) y} {0S} (parts≃ refl refl)) expW-0))
                   (*-identityʳ _)

  norm₀ : Normalised π ν p r₀ fin₀
  norm₀ = record
    { π-mass = π-mass
    ; p-mass = p-mass
    ; q-mass = λ θ → trans (∫ᴹ-cong {D} ν {fixθ θ (q π ν p r₀ fin₀)} {fixθ θ p} (λ x → one₀ (θ , x))) (p-mass θ)
    }
    where
    open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
    open SFiniteStrong (lemOf lem₁) using (fixH)
    fixθ : Pt Θ → Hom S X WQ → Hom S D WQ
    fixθ θ f = fixH {Θ} {D} θ f

  open Marginal π ν p r₀ fin₀ norm₀ 2 public using (V; base; pN; J; Mp; m; Mp-pt; Mp-mass; Fx; w; w-pt; ∫J)
  open Step π ν p r₀ fin₀ norm₀ 2 public using (K; K-pt; ∫L-K)

  L : C.Pre (XW XD)
  L = lawp π ν p r fin 2

  private
    r₀-int : Int {X} (J1 π ν p r₀ fin₀) r₀
    r₀-int = zero-int , zero-int
      where
      M₁ : C.Pre (XW X)
      M₁ = J1 π ν p r₀ fin₀
      zero-int : Bnd (∫ᴹ {X} M₁ (constW {X} 0#))
      zero-int = bnd0 (trans (∫ᴹ-cong {X} M₁ {constW {X} 0#} {mulH {X} (constW {X} 0#) (constW {X} 0#)}
                               (λ _ → sym (zeroˡ _)))
                        (trans (cmul M₁ 0# (constW {X} 0#)) (zeroˡ _)))

  step₀ : StepThree π ν p r₀ fin₀ 2
  step₀ = Step.step π ν p r₀ fin₀ norm₀ 2 r₀-int

  J-mass : ∫ᴹ {XN} J (constW {XN} 1#) ≈ 1#
  J-mass = joint-mass π ν p 2 p-mass π-mass

  --------------------------------------------------------------------
  -- λ

  lamT′ lamC′ : SgT XN
  lamT′ = lamT π ν p r fin g fing
  lamC′ = lamC π ν p r fin g fing

  finT : FinT lamT′
  finT z = Is-+ (proj₁ (sum-finT r fin 2 z)) (proj₁ (fing (proj₂ z))) ,
           Is-+ (proj₂ (sum-finT r fin 2 z)) (proj₂ (fing (proj₂ z)))

  t : Pt XN → Sg
  t z = atSg lamT′ finT z

  t-pt : ∀ θ x₁ x₂ → t (θ , pairOf x₁ x₂) ≃ lam₂ π ν p r fin g fing θ x₁ x₂
  t-pt θ x₁ x₂ = parts≃ (+-cong (+-cong refl (+-identityʳ _)) refl) (+-cong (+-cong refl (+-identityʳ _)) refl)

  t-bounds : ∀ z → ((-S 1S) ≤S t z) × (t z ≤S 1S)
  t-bounds (θ , x₁ , x₂ , _) =
    ≤S-stable (≤-respʳ-≈ (≃-sym {t z} {l} (t-pt θ x₁ x₂)) (≤S⇒≯S (proj₁ (small θ x₁ x₂)))) ,
    ≤S-stable (≤-respˡ-≈ (≃-sym {t z} {l} (t-pt θ x₁ x₂)) (≤S⇒≯S (proj₂ (small θ x₁ x₂))))
    where
    z : Pt XN
    z = θ , pairOf x₁ x₂
    l : Sg
    l = lam₂ π ν p r fin g fing θ x₁ x₂

  finc : FinT lamC′
  finc z = canon⁺-fin (t z) , canon⁻-fin (t z)

  c : Pt XN → Sg
  c z = atSg lamC′ finc z

  c≃t : ∀ z → c z ≃ t z
  c≃t z = ≃-trans {c z} {canonS (t z)} {t z} (parts≃ refl refl) (canon-val (t z))

  c-bound : ∀ z → (map (posT lamC′) ⟨$⟩ z ≤ 1#) × (map (negT lamC′) ⟨$⟩ z ≤ 1#)
  c-bound z = canon⁺≤1 (t z) (proj₂ (t-bounds z)) , canon⁻≤1 (t z) (proj₁ (t-bounds z))

  canonical : Canonical π ν p r fin g fing
  canonical = finc , λ θ x₁ x₂ → ≃-trans {c (θ , pairOf x₁ x₂)} {t (θ , pairOf x₁ x₂)}
      {lam₂ π ν p r fin g fing θ x₁ x₂} (c≃t (θ , pairOf x₁ x₂)) (t-pt θ x₁ x₂)

  --------------------------------------------------------------------
  -- E e^{−λ} = 1

  e⁻ : Hom S XN WQ
  e⁻ = expWT (-T lamT′)

  private
    G : Pt XD → Sg
    G xs = atSg g fing xs

    qq : Hom S X WQ
    qq = q π ν p r fin

    -- e^{−λ} p (x₁) p (x₂) = e^{−g} q (x₁) q (x₂)
    cancel-pt : ∀ θ x₁ x₂ → let z : Pt XN
                                z = θ , pairOf x₁ x₂
                            in (map (tens p 2) ⟨$⟩ z) * (map e⁻ ⟨$⟩ z)
                               ≈ expW (-S G (pairOf x₁ x₂)) * (map (tens qq 2) ⟨$⟩ z)
    cancel-pt θ x₁ x₂ = trans (*-cong refl split)
      (solve 5 (λ a b e₁ e₂ h → (a :* (b :* con 1)) :* ((e₁ :* e₂) :* h) := h :* ((a :* e₁) :* ((b :* e₂) :* con 1)))
         refl (map p ⟨$⟩ (θ , x₁)) (map p ⟨$⟩ (θ , x₂)) (expW (-S a₁)) (expW (-S a₂)) (expW (-S h)))
      where
      z : Pt XN
      z = θ , pairOf x₁ x₂
      a₁ a₂ h : Sg
      a₁ = atSg r fin (θ , x₁)
      a₂ = atSg r fin (θ , x₂)
      h  = G (pairOf x₁ x₂)

      split : map e⁻ ⟨$⟩ z ≈ (expW (-S a₁) * expW (-S a₂)) * expW (-S h)
      split = trans (expW-cong {atSg (-T lamT′) (λ y → proj₂ (finT y) , proj₁ (finT y)) z}
                       {((-S a₁) +S (-S a₂)) +S (-S h)}
                       (parts≃ (+-cong (+-cong refl (+-identityʳ _)) refl) (+-cong (+-cong refl (+-identityʳ _)) refl)))
        (trans (expW-+ ((-S a₁) +S (-S a₂)) (-S h)) (*-cong (expW-+ (-S a₁) (-S a₂)) refl))

    w-exp : ∀ xs → map (w e⁻) ⟨$⟩ xs ≈ m xs
    w-exp (x₁ , x₂ , _) = trans (w-pt e⁻ xs)
      (trans (∫ᴹ-cong {Θ} π {mulH {Θ} (Fx pN xs) (Fx e⁻ xs)} {mulH {Θ} (constW {Θ} (expW (-S G xs))) (Fx (tens qq 2) xs)}
                (λ θ → cancel-pt θ x₁ x₂))
        (trans (cmul π (expW (-S G xs)) (Fx (tens qq 2) xs))
          (trans (*-cong refl (sym (Marginal-mq xs)))
            (trans (*-cong refl (sym (evidence xs)))
              (trans (sym (*-assoc _ _ _)) (trans (*-cong inverse refl) (*-identityˡ _)))))))
      where
      xs : Pt XD
      xs = pairOf x₁ x₂

      Marginal-mq : ∀ ys → map (mq π ν p r fin 2) ⟨$⟩ ys ≈ ∫ᴹ {Θ} π (Fx (tens qq 2) ys)
      Marginal-mq ys = intL-pt {Θ} {XD} π (tens qq 2) ys
        where open Product (lemOf lem₁) using (intL-pt)

      inverse : expW (-S G xs) * expW (G xs) ≈ 1#
      inverse = trans (sym (expW-+ (-S G xs) (G xs)))
        (trans (expW-cong {(-S G xs) +S G xs} {0S} (Bounded.+S-inverseˡ A (G xs))) expW-0)

  exp-mass : ∫ᴹ {XN} J e⁻ ≈ 1#
  exp-mass = trans (∫J e⁻) (trans (∫ᴹ-cong {XD} V {w e⁻} {Mp} w-exp) Mp-mass)

  --------------------------------------------------------------------
  -- expectations of λ: the parts of λc, under J and under the law of the pair

  private
    normalC : ∫ᴹ {XN} J (expWT (-T lamC′)) ≈ 1#
    normalC = trans (∫ᴹ-cong {XN} J {expWT (-T lamC′)} {e⁻} same) exp-mass
      where
      fc : FinT (-T lamC′)
      fc z = proj₂ (finc z) , proj₁ (finc z)
      ft′ : FinT (-T lamT′)
      ft′ z = proj₂ (finT z) , proj₁ (finT z)

      same : ∀ z → map (expWT (-T lamC′)) ⟨$⟩ z ≈ map e⁻ ⟨$⟩ z
      same z = expW-cong {atSg (-T lamC′) fc z} {atSg (-T lamT′) ft′ z}
        (≃-trans {atSg (-T lamC′) fc z} { -S c z} {atSg (-T lamT′) ft′ z} (parts≃ refl refl)
          (≃-trans { -S c z} { -S t z} {atSg (-T lamT′) ft′ z} (-S-cong {c z} {t z} (c≃t z)) (parts≃ refl refl)))
        where open IsOrderedHeytingField F using () renaming (-‿cong to -S-cong)

  λ-normal : ∫ᴹ {XN} J (expWT (-T lamC′)) ≈ 1#
  λ-normal = normalC

  c-bounds : ∀ z → ((-S 1S) ≤S c z) × (c z ≤S 1S)
  c-bounds z =
    ≤S-stable (≤-respʳ-≈ (≃-sym {c z} {t z} (c≃t z)) (≤S⇒≯S (proj₁ (t-bounds z)))) ,
    ≤S-stable (≤-respˡ-≈ (≃-sym {c z} {t z} (c≃t z)) (≤S⇒≯S (proj₂ (t-bounds z))))

  --------------------------------------------------------------------
  -- E klC under the law of the pair is E λ under J

  open Expect J J-mass

  Λ : FT XN
  Λ = ft lamC′ finc

  Λ-int : Intᵗ Λ
  Λ-int = int Λ (bounded J J-mass Λ 1# Is-1 c-bound)

  klC′ : SgT XD
  klC′ = klC π ν p r fin g fing

  klC-int : Int {XD} L klC′
  klC-int = bnd≈ {XD} (∫L-K (posT lamC′)) (proj₁ Λ-int) , bnd≈ {XD} (∫L-K (negT lamC′)) (proj₂ Λ-int)

  klC-E : ∀ i → Ex {XD} L klC′ i ≃ E Λ Λ-int
  klC-E i = parts≃ (∫L-K (posT lamC′)) (∫L-K (negT lamC′))
