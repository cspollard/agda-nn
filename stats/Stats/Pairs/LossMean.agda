{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Steps 2 and 3 of B9a (Stats.Pairs.LossStatements): a second parameter,
-- and from pairs to one datum.
--
--   mean-square    E_{θ , x} rt² ≤ (1 + C²) E_J λ²
--
-- Route.  At each pair, λ (θ′) = λ (θ) − (rt x₁ + rt x₂) (θ) + the same
-- at θ′, and E_θ′ of the last term is 0.  So by Jensen
--   (rt x₁ + rt x₂)² (θ) ≤ 2 λ_θ² + 2 E_θ′ λ_θ′².
-- Given θ the data are independent, so the left side has at least twice
-- the integral of rt² (pair-sq).  In the last term
-- p_θ (x₁) p_θ (x₂) ≤ C² p_θ′ (x₁) p_θ′ (x₂), after which nothing but
-- the law J of (θ′ , x₁ , x₂) is left.  No Fubini over (θ , θ′) is needed.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.LossMean (lem₁ : LEM₁) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  +-assoc; *-assoc; *-identityˡ; *-identityʳ; +-identityʳ; ≤-refl; ≤-trans; ≤-reflexive; +-mono; *-mono; ≤-+ʳ;
  0-least; commutativeSemiring)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; ≃-sym; ≃-trans)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-prod′; cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open FinProd lem₁ using (prodⁿ)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _*T_)
open ExpWeight lem₁ using (expWT; atSg)
open Entropy lem₁ using (densPre; logT; ∫-dens)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-stable; ≤S⇒≯S)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageData lem₁ using (iid-law)
open import Stats.Pairs.AverageAE lem₁ using (sum-finT)
open import Stats.Pairs.AverageFreeBase lem₁ renaming (val-+ to valᵗ-+; val-* to valᵗ-*)
open import Stats.Pairs.LossStatements lem₁ hiding (R)
open import Stats.Pairs.LossBase lem₁
open import Stats.Pairs.LossSquare lem₁ using (value-bound; F²; split-λ)
open import Stats.Pairs.LossPairs lem₁
import Stats.Pairs.LossAlg

private
  module Ri = Stats.Pairs.LossAlg.Ring CR

module Mean {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
            (r : SgT (_×Q_ S Θ D)) (fin : FinT r)
            (g : SgT (DN {Θ} {D} 2)) (fing : FinT g) {C : Cut} (loss : Loss π ν p r fin g fing C)
            -- the centred error, as Stats.Pairs.LossCentre gives it
            (rt : SgT (_×Q_ S Θ D)) (finrt : FinT rt) (shift : Pt D → Sg)
            (rt-val : ∀ θ x → atSg rt finrt (θ , x) ≃ (atSg r fin (θ , x) +S (-S shift x)))
            (rt-parts : ∀ y → (map (posT rt) ⟨$⟩ y ≤ 1# + 1#) × (map (negT rt) ⟨$⟩ y ≤ 1# + 1#))
            (mean-zero : ∀ x → Σ[ i ∈ Int {Θ} π (fibT {Θ} {D} x rt) ] Ex {Θ} π (fibT {Θ} {D} x rt) i ≃ 0S) where

  open Loss loss
  open Model π ν p r fin g fing loss
  open Expect π π-mass

  -- rt² and λ²
  sqrt : Hom S X WQ
  sqrt = posT (logT (expWT (rt *T rt)))

  sqλ : Hom S XN WQ
  sqλ = posT (logT (expWT (lamC′ *T lamC′)))

  M : Cut
  M = ∫ᴹ {XN} J sqλ

  private
    DD′ : QBS S
    DD′ = XD

    pairT : SgT XN
    pairT = sumr rt 2

    sqpair : Hom S XN WQ
    sqpair = posT (logT (expWT (pairT *T pairT)))

    u : Pt Θ → Pt D → Sg
    u θ x = atSg rt finrt (θ , x)

    sqrt-val : ∀ θ x → Val (u θ x *S u θ x) (map sqrt ⟨$⟩ (θ , x))
    sqrt-val θ x = nn-val (u θ x *S u θ x) (square-nonneg (u θ x))

    sqλ-val : ∀ z → Val (c z *S c z) (map sqλ ⟨$⟩ z)
    sqλ-val z = nn-val (c z *S c z) (square-nonneg (c z))

    B : Cut
    B = (1# + 1#) + (1# + 1#)

    B-fin : Bnd B
    B-fin = Is-+ (Is-+ Is-1 Is-1) (Is-+ Is-1 Is-1)

    -- rt (· , x) as a test on Θ
    U : Pt D → FT Θ
    U x = ft (fibT {Θ} {D} x rt) (λ θ → finrt (θ , x))

    U-int : ∀ x → Intᵗ (U x)
    U-int x = proj₁ (mean-zero x)

    U-E : ∀ x → E (U x) (U-int x) ≃ 0S
    U-E x = proj₂ (mean-zero x)

    U-val : ∀ x θ → val (U x) θ ≃ u θ x
    U-val x θ = parts≃ refl refl

    -- at one pair
    module At (θ : Pt Θ) (x₁ x₂ : Pt D) where

      xs : Pt XD
      xs = pairOf x₁ x₂

      Λθ e : FT Θ
      Λθ = ft (fibT {Θ} {XD} xs lamC′) (λ θ′ → finc (θ′ , xs))
      e = U x₁ ⊕ᵗ U x₂

      s a : Sg
      s = u θ x₁ +S u θ x₂
      a = c (θ , xs)

      Λ-parts : ∀ θ′ → (map (posT (test Λθ)) ⟨$⟩ θ′ ≤ B) × (map (negT (test Λθ)) ⟨$⟩ θ′ ≤ B)
      Λ-parts θ′ = ≤-trans (proj₁ (c-bound (θ′ , xs))) 1≤B , ≤-trans (proj₂ (c-bound (θ′ , xs))) 1≤B
        where
        1≤B : 1# ≤ B
        1≤B = ≤-trans ≤-+ʳ ≤-+ʳ

      e-parts : ∀ θ′ → (map (posT (test e)) ⟨$⟩ θ′ ≤ B) × (map (negT (test e)) ⟨$⟩ θ′ ≤ B)
      e-parts θ′ = +-mono (proj₁ (rt-parts (θ′ , x₁))) (proj₁ (rt-parts (θ′ , x₂))) ,
                   +-mono (proj₂ (rt-parts (θ′ , x₁))) (proj₂ (rt-parts (θ′ , x₂)))

      e-int : Intᵗ e
      e-int = SignedExpect.Int-+ lem₁ {Θ} π {test (U x₁)} {test (U x₂)} (U-int x₁) (U-int x₂)

      e-E : E e e-int ≃ 0S
      e-E = trans-S (E-+ (U x₁) (U x₂) (U-int x₁) (U-int x₂) e-int)
              (trans-S (+S-cong (U-E x₁) (U-E x₂)) (+-identityˡ-S 0S))
        where
        open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
        open IsOrderedHeytingField F using () renaming (+-identityˡ to +-identityˡ-S)

      abstract
        split : ∀ θ′ → val Λθ θ′ ≃ ((a +S (-S s)) +S val e θ′)
        split θ′ = split-λ (val Λθ θ′) a s (val e θ′)
          (atSg r fin (θ , x₁)) (atSg r fin (θ , x₂)) (atSg r fin (θ′ , x₁)) (atSg r fin (θ′ , x₂))
          (shift x₁) (shift x₂) (atSg g fing xs) (u θ x₁) (u θ x₂) (val (U x₁) θ′) (val (U x₂) θ′)
          (trans-S {val Λθ θ′} {c (θ′ , xs)} left (trans-S (c≃t (θ′ , xs)) (t-pt θ′ x₁ x₂)))
          (trans-S (c≃t (θ , xs)) (t-pt θ x₁ x₂))
          refl-S
          (valᵗ-+ (U x₁) (U x₂) θ′)
          (rt-val θ x₁) (rt-val θ x₂)
          (trans-S {val (U x₁) θ′} {u θ′ x₁} (U-val x₁ θ′) (rt-val θ′ x₁))
          (trans-S {val (U x₂) θ′} {u θ′ x₂} (U-val x₂ θ′) (rt-val θ′ x₂))
          where
          left : val Λθ θ′ ≃ c (θ′ , xs)
          left = parts≃ refl refl

      Σsq : Hom S Θ WQ
      Σsq = fixH₂ {Θ} {XD} xs sqλ

      Λ² : Sg
      Λ² = F² π π-mass Λθ e B B-fin Λ-parts e-parts

      Λ²-val : Val Λ² (∫ᴹ {Θ} π Σsq)
      Λ²-val = trans (∫ᴹ-cong {Θ} π {posT (test (sqᵗ Λθ))} {addX {Θ} Σsq (negT (test (sqᵗ Λθ)))}
                        (λ θ′ → sqλ-val (θ′ , xs)))
                     (∫ᴹ-addX {Θ} π Σsq (negT (test (sqᵗ Λθ))))

      -- the same in [0, ∞]
      fp : FinT pairT
      fp = sum-finT rt finrt 2

      ws : Sg
      ws = atSg pairT fp (θ , xs)

      pair≃ : ws ≃ s
      pair≃ = parts≃ (+-cong refl (+-identityʳ _)) (+-cong refl (+-identityʳ _))

      left : Val (s *S s) (map sqpair ⟨$⟩ (θ , xs))
      left = val-≃ {s = ws *S ws} {t = s *S s} (*S-cong {ws} {s} {ws} {s} pair≃ pair≃)
               (nn-val (ws *S ws) (square-nonneg ws))

      S≤ : map sqpair ⟨$⟩ (θ , xs) ≤
             ((map sqλ ⟨$⟩ (θ , xs)) + (map sqλ ⟨$⟩ (θ , xs))) + (∫ᴹ {Θ} π Σsq + ∫ᴹ {Θ} π Σsq)
      S≤ = value-bound π π-mass Λθ e B B-fin Λ-parts e-parts a s e-int e-E split left (sqλ-val (θ , xs)) Λ²-val

  --------------------------------------------------------------------
  -- integrate

  private
    pp : Hom S XN WQ
    pp = tens p 2

    C² : Cut
    C² = C * C

    mono² : ∀ {a a′ b b′} → a ≤ a′ → b ≤ b′ → a * b ≤ a′ * b′
    mono² {a} {a′} {b} {b′} h k = ≤-trans (*-mono a k)
      (≤-trans (≤-reflexive (*-comm a b′)) (≤-trans (*-mono b′ h) (≤-reflexive (*-comm b′ a′))))

    Σ′ : Pt XD → Hom S Θ WQ
    Σ′ xs = fixH₂ {Θ} {XD} xs sqλ

    ΣT : Hom S XD WQ
    ΣT = w sqλ

    -- U θ = ∫ p_θ rt², L θ = ∫ p_θ^2 λ²
    Uθ Lθ : Hom S Θ WQ
    Uθ = intR {Θ} {D} ν (mulH {X} p sqrt)
    Lθ = intR {Θ} {XD} V (mulH {XN} pp sqλ)

    ∫V∫π : ∫ᴹ {XN} J sqλ ≈ ∫ᴹ {Θ} π Lθ
    ∫V∫π = trans (∫-dens {XN} (prodPre {Θ} {XD} π V) pp sqλ) (∫-prod′ {Θ} {XD} π V (mulH {XN} pp sqλ))

    ∫J1 : ∫ᴹ {X} (J1 π ν p r fin) sqrt ≈ ∫ᴹ {Θ} π Uθ
    ∫J1 = trans (∫-dens {X} (prodPre {Θ} {D} π ν) p sqrt) (∫-prod′ {Θ} {D} π ν (mulH {X} p sqrt))

    -- ∫ w sqλ = ∫J λ² = M
    ∫VΣ : ∫ᴹ {XD} V ΣT ≈ M
    ∫VΣ = sym (∫J sqλ)

    dom : ∀ θ θ′ xs → map pp ⟨$⟩ (θ , xs) ≤ C² * (map pp ⟨$⟩ (θ′ , xs))
    dom θ θ′ (x₁ , x₂ , _) = ≤-trans (mono² (dominated θ θ′ x₁) (mono² (dominated θ θ′ x₂) ≤-refl))
      (≤-reflexive (solve 4 (λ c a b o → (c :* a) :* ((c :* b) :* o) := (c :* c) :* (a :* (b :* o))) refl
         C (map p ⟨$⟩ (θ′ , x₁)) (map p ⟨$⟩ (θ′ , x₂)) 1#))
      where
      open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

    -- p_θ (xs) ∫ λ_θ′² (xs) dθ′ ≤ C² ∫ p_θ′ (xs) λ_θ′² (xs) dθ′
    cross : ∀ θ xs → (map pp ⟨$⟩ (θ , xs)) * (∫ᴹ {Θ} π (Σ′ xs)) ≤ C² * (map ΣT ⟨$⟩ xs)
    cross θ xs = ≤-trans (≤-reflexive (sym (cmul π (map pp ⟨$⟩ (θ , xs)) (Σ′ xs))))
      (≤-trans (∫ᴹ-monoX π {mulH {Θ} (constW {Θ} (map pp ⟨$⟩ (θ , xs))) (Σ′ xs)}
                  {mulH {Θ} (constW {Θ} C²) (mulH {Θ} (Fx pp xs) (Σ′ xs))}
                  (λ θ′ → ≤-trans (mono² (dom θ θ′ xs) ≤-refl) (≤-reflexive (*-assoc _ _ _))))
        (≤-reflexive (trans (cmul π C² (mulH {Θ} (Fx pp xs) (Σ′ xs))) (*-cong refl (sym (w-pt sqλ xs))))))

    module At1 (θ : Pt Θ) where

      P sq Pλ PΣ : Hom S XD WQ
      P  = fixH {Θ} {XD} θ pp
      sq = fixH {Θ} {XD} θ sqpair
      Pλ = mulH {XD} P (fixH {Θ} {XD} θ sqλ)
      PΣ = mulH {XD} (constW {XD} C²) ΣT

      P1 : C.Pre (XW D)
      P1 = Pθ π ν p r fin θ

      U≈ : map Uθ ⟨$⟩ θ ≈ ∫ᴹ {D} P1 (fixH {Θ} {D} θ sqrt)
      U≈ = trans (intR-pt {Θ} {D} ν (mulH {X} p sqrt) θ)
             (trans (∫ᴹ-cong {D} ν {fixH {Θ} {D} θ (mulH {X} p sqrt)}
                       {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ sqrt)} (λ _ → refl))
               (sym (∫-dens {D} ν (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ sqrt))))

      L≈ : ∫ᴹ {XD} V Pλ ≈ map Lθ ⟨$⟩ θ
      L≈ = sym (trans (intR-pt {Θ} {XD} V (mulH {XN} pp sqλ) θ)
             (∫ᴹ-cong {XD} V {fixH {Θ} {XD} θ (mulH {XN} pp sqλ)} {Pλ} (λ _ → refl)))

      last : ∫ᴹ {XD} V PΣ ≤ C² * M
      last = ≤-reflexive (trans (cmul V C² ΣT) (*-cong refl ∫VΣ))

      P1-mass : ∫ᴹ {D} P1 (constW {D} 1#) ≈ 1#
      P1-mass = trans (∫-dens {D} ν (fixH {Θ} {D} θ p) (constW {D} 1#))
        (trans (∫ᴹ-cong {D} ν {mulH {D} (fixH {Θ} {D} θ p) (constW {D} 1#)} {fixH {Θ} {D} θ p} (λ _ → *-identityʳ _))
          (p-mass θ))

      a b : Hom S D WQ
      a = fixH {Θ} {D} θ (posT rt)
      b = fixH {Θ} {D} θ (negT rt)

      two : Cut
      two = 1# + 1#

      a-fin : Bnd (∫ᴹ {D} P1 a)
      a-fin = bnd≤ {D} (∫ᴹ-monoX P1 {a} {constW {D} two} (λ x → proj₁ (rt-parts (θ , x))))
        (bnd≈ {D} (∫const₁ P1 P1-mass two) (Is-+ Is-1 Is-1))
      b-fin : Bnd (∫ᴹ {D} P1 b)
      b-fin = bnd≤ {D} (∫ᴹ-monoX P1 {b} {constW {D} two} (λ x → proj₂ (rt-parts (θ , x))))
        (bnd≈ {D} (∫const₁ P1 P1-mass two) (Is-+ Is-1 Is-1))

      square² : ∀ y → let α = (map a ⟨$⟩ (proj₁ y)) + (map a ⟨$⟩ (proj₁ (proj₂ y)))
                          β = (map b ⟨$⟩ (proj₁ y)) + (map b ⟨$⟩ (proj₁ (proj₂ y)))
                      in α * α + β * β ≈ (map sq ⟨$⟩ y) + (α * β + β * α)
      square² (x₁ , x₂ , _) = At.left θ x₁ x₂

      pairs : ∫ᴹ {D} P1 (fixH {Θ} {D} θ sqrt) + ∫ᴹ {D} P1 (fixH {Θ} {D} θ sqrt)
                ≤ ∫ᴹ {XD} (P² P1 P1-mass) sq
      pairs = pair-sq P1 P1-mass a b (fixH {Θ} {D} θ sqrt) sq a-fin b-fin
        (λ x → finrt (θ , x)) (λ x → sqrt-val θ x) square²

      pointwise : ∀ xs → (map P ⟨$⟩ xs) * (map sq ⟨$⟩ xs) ≤
        ((map Pλ ⟨$⟩ xs) + (map Pλ ⟨$⟩ xs)) + ((map PΣ ⟨$⟩ xs) + (map PΣ ⟨$⟩ xs))
      pointwise xs@(x₁ , x₂ , _) = ≤-trans (*-mono (map P ⟨$⟩ xs) (At.S≤ θ x₁ x₂))
        (≤-trans (≤-reflexive (trans (distribˡ _ _ _) (+-cong (distribˡ _ _ _) (distribˡ _ _ _))))
          (+-mono ≤-refl (+-mono (cross θ xs) (cross θ xs))))
        where open OmegaSemiring A using (distribˡ)

      -- this θ
      one : (map Uθ ⟨$⟩ θ) + (map Uθ ⟨$⟩ θ) ≤
                    ((map Lθ ⟨$⟩ θ) + (map Lθ ⟨$⟩ θ)) + (C² * M + C² * M)
      one = ≤-trans (≤-reflexive (+-cong U≈ U≈))
        (≤-trans pairs
          (≤-trans (≤-reflexive (trans (iid-law π ν p r fin 2 θ (fixH {Θ} {XD} θ sqpair))
                                   (∫-dens {XD} V (fixH {Θ} {XD} θ pp) (fixH {Θ} {XD} θ sqpair))))
            (≤-trans (∫ᴹ-monoX V {mulH {XD} P sq} {addX {XD} (addX {XD} Pλ Pλ) (addX {XD} PΣ PΣ)} pointwise)
              (≤-trans (≤-reflexive (trans (∫ᴹ-addX {XD} V (addX {XD} Pλ Pλ) (addX {XD} PΣ PΣ))
                                       (+-cong (∫ᴹ-addX {XD} V Pλ Pλ) (∫ᴹ-addX {XD} V PΣ PΣ))))
                (+-mono (≤-reflexive (+-cong L≈ L≈)) (+-mono last last))))))

  -- E_{θ , x} rt² ≤ (1 + C²) E λ²
  mean-square : ∫ᴹ {X} (J1 π ν p r fin) sqrt ≤ M + C² * M
  mean-square = half (≤-trans (≤-reflexive (+-cong ∫J1 ∫J1))
    (≤-trans (≤-reflexive (sym (∫ᴹ-addX {Θ} π Uθ Uθ)))
      (≤-trans (∫ᴹ-monoX π {addX {Θ} Uθ Uθ} {addX {Θ} (addX {Θ} Lθ Lθ) (constW {Θ} (Ks + Ks))} (λ θ → At1.one θ))
        (≤-reflexive (trans (∫ᴹ-addX {Θ} π (addX {Θ} Lθ Lθ) (constW {Θ} (Ks + Ks)))
          (trans (+-cong (trans (∫ᴹ-addX {Θ} π Lθ Lθ) (+-cong (sym ∫V∫π) (sym ∫V∫π)))
                         (∫const₁ π π-mass (Ks + Ks)))
            (solve 2 (λ m k → (m :+ m) :+ (k :+ k) := (m :+ k) :+ (m :+ k)) refl M Ks)))))))
    where
    open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
    Ks : Cut
    Ks = C² * M
