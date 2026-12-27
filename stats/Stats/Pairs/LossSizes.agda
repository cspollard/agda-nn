{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Step 5 of B9a (Stats.Pairs.LossStatements): from the centred error to
-- every size.  Given rt = r − b (x) with |rt| ≤ 1, z θ = log E_{p θ}
-- e^{−rt}, and a bound (1 + C²) β on E rt²:
--
--   normalised   the surrogate p e^{−rt−z} is normalised
--   sizes        Sizes: E KL ≤ N K (1 + C²) κ if β ≤ K κ
--   linear       LinearForm
--
-- Route.  renormalised-bound (Stats.Pairs.AverageFreeKL) and
-- pool-posterior (Stats.Pairs.AverageData).  rt and z are variables here,
-- so that their definitions are never unfolded; they are built in
-- Stats.Pairs.LossCentre and LossNorm.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.LossSizes (lem₁ : LEM₁) where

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

  -- a factor e^{δ}, over variables
  reweigh : ∀ (P : Cut) (a⁻ a₀ E₀ δ G : Sg) → P * expW a₀ ≈ expW E₀ → a⁻ ≃ (a₀ +S δ) → (E₀ +S δ) ≃ G →
    P * expW a⁻ ≈ expW G
  reweigh P a⁻ a₀ E₀ δ G h k l = trans (*-cong refl (trans (expW-cong {a⁻} {a₀ +S δ} k) (expW-+ a₀ δ)))
    (trans (sym (*-assoc _ _ _)) (trans (*-cong h refl) (trans (sym (expW-+ E₀ δ)) (expW-cong {E₀ +S δ} {G} l))))

  -- −(u + z) = −r + (s − z) if u = r − s
  exponent : ∀ (a⁻ a₀ u z r s : Sg) → a⁻ ≃ (-S (u +S z)) → u ≃ (r +S (-S s)) → a₀ ≃ (-S r) →
    a⁻ ≃ (a₀ +S (s +S (-S z)))
  exponent a⁻ a₀ u z r s h k l = trans-S h (R′.neg-shift u z r s a₀ k l)

module Sizes′ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
              (r : SgT (_×Q_ S Θ D)) (fin : FinT r)
              (π-mass : ∫ᴹ {Θ} π (constW {Θ} 1#) ≈ 1#) (p-mass : ∀ θ → ∫ᴹ {D} ν (fixH {Θ} {D} θ p) ≈ 1#)
              (rt : SgT (_×Q_ S Θ D)) (finrt : FinT rt) (shift : Pt D → Sg)
              (rt-val : ∀ θ x → atSg rt finrt (θ , x) ≃ (atSg r fin (θ , x) +S (-S shift x)))
              (rt-parts : ∀ y → (map (posT rt) ⟨$⟩ y ≤ 1# + 1#) × (map (negT rt) ⟨$⟩ y ≤ 1# + 1#))
              (bounds : ∀ θ x → ((-S 1S) ≤S atSg rt finrt (θ , x)) × (atSg rt finrt (θ , x) ≤S 1S))
              -- z θ = log E_{p θ} e^{−rt}, as Stats.Pairs.LossNorm gives it
              (z : SgT Θ) (finz : FinT z)
              (normaliser : ∀ θ → expW (atSg z finz θ) ≈ ∫ᴹ {D} ν (fixH {Θ} {D} θ (mulH {_×Q_ S Θ D} p (expWT (-T rt)))))
              (z-parts : ∀ θ → (map (posT z) ⟨$⟩ θ ≤ 1#) × (map (negT z) ⟨$⟩ θ ≤ 1#)) where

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

    between : ∀ (θ : Pt Θ) (c : Cut) →
      ∫ᴹ {D} ν (mulH {D} (fixH {Θ} {D} θ p) (constW {D} c)) ≈ c
    between θ c = trans (∫ᴹ-cong {D} ν {mulH {D} (fixH {Θ} {D} θ p) (constW {D} c)}
                           {mulH {D} (constW {D} c) (fixH {Θ} {D} θ p)} (λ _ → *-comm _ _))
        (trans (cmul ν c (fixH {Θ} {D} θ p)) (trans (*-cong refl (p-mass θ)) (*-identityʳ _)))

  private
    Rt : SgT X
    Rt = shiftT rt z

    finRt : FinT Rt
    finRt = shift-fin rt z finrt finz

    qR : Hom S X WQ
    qR = q π ν p Rt finRt

    -- e^{−R} = e^{−rt} e^{−z}
    qR-pt : ∀ θ x → map qR ⟨$⟩ (θ , x)
                      ≈ expW (-S atSg z finz θ) * ((map p ⟨$⟩ (θ , x)) * (map E⁻ ⟨$⟩ (θ , x)))
    qR-pt θ x = trans (*-cong refl split)
      (solve 3 (λ a e f → a :* (e :* f) := f :* (a :* e)) refl
         (map p ⟨$⟩ (θ , x)) (map E⁻ ⟨$⟩ (θ , x)) (expW (-S atSg z finz θ)))
      where
      open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
      a⁻ : Sg
      a⁻ = atSg (-T Rt) (λ y → proj₂ (finRt y) , proj₁ (finRt y)) (θ , x)
      split : expW a⁻ ≈ (map E⁻ ⟨$⟩ (θ , x)) * expW (-S atSg z finz θ)
      split = trans (expW-cong {a⁻} {m⁻ (θ , x) +S (-S atSg z finz θ)}
                       (trans-S (parts≃ {a⁻} { -S (u (θ , x) +S atSg z finz θ)} refl refl)
                          (R′.neg-sum (u (θ , x)) (atSg z finz θ) (m⁻ (θ , x)) (parts≃ refl refl))))
        (expW-+ (m⁻ (θ , x)) (-S atSg z finz θ))

  normalised : Normalised π ν p Rt finRt
  normalised = record { π-mass = π-mass ; p-mass = p-mass ; q-mass = one }
    where
    one : ∀ θ → ∫ᴹ {D} ν (fixH {Θ} {D} θ qR) ≈ 1#
    one θ = trans (∫ᴹ-cong {D} ν {fixH {Θ} {D} θ qR}
                     {mulH {D} (constW {D} c) (mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E⁻))} (λ x → qR-pt θ x))
      (trans (cmul ν c (mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E⁻)))
        (trans (*-cong refl (trans (∫ᴹ-cong {D} ν {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E⁻)}
                  {fixH {Θ} {D} θ (mulH {X} p E⁻)} (λ _ → refl)) (sym (normaliser θ))))
          (trans (sym (expW-+ (-S atSg z finz θ) (atSg z finz θ)))
            (trans (expW-cong {(-S atSg z finz θ) +S atSg z finz θ} {0S} (Bounded.+S-inverseˡ A (atSg z finz θ)))
                   expW-0))))
      where
      c : Cut
      c = expW (-S atSg z finz θ)

  --------------------------------------------------------------------
  -- every size

  private
    low : LowerBounded π ν p rt finrt
    low (θ , x) = proj₁ (bounds θ x)

    π≤ : ∀ (f : Hom S Θ WQ) → (∀ θ → map f ⟨$⟩ θ ≤ 1#) → Bnd (∫ᴹ {Θ} π f)
    π≤ f le = bnd≤ {Θ} (∫ᴹ-monoX π {f} {constW {Θ} 1#} le) (bnd≈ {Θ} π-mass Is-1)

    zint : Int {Θ} π z
    zint = π≤ (posT z) (λ θ → proj₁ (z-parts θ)) , π≤ (negT z) (λ θ → proj₂ (z-parts θ))

    J₁ : C.Pre (XW X)
    J₁ = J1 π ν p rt finrt

    J₁-mass : ∫ᴹ {X} J₁ (constW {X} 1#) ≈ 1#
    J₁-mass = trans (∫-dens {X} (prodPre {Θ} {D} π ν) p (constW {X} 1#))
      (trans (∫-prod′ {Θ} {D} π ν (mulH {X} p (constW {X} 1#)))
        (trans (∫ᴹ-cong {Θ} π {intR {Θ} {D} ν (mulH {X} p (constW {X} 1#))} {constW {Θ} 1#} each) π-mass))
      where
      each : ∀ θ → map (intR {Θ} {D} ν (mulH {X} p (constW {X} 1#))) ⟨$⟩ θ ≈ 1#
      each θ = trans (intR-pt {Θ} {D} ν (mulH {X} p (constW {X} 1#)) θ)
        (trans (∫ᴹ-cong {D} ν {fixH {Θ} {D} θ (mulH {X} p (constW {X} 1#))}
                  {mulH {D} (fixH {Θ} {D} θ p) (constW {D} 1#)} (λ _ → refl)) (between θ 1#))

  open Expect J₁ J₁-mass

  private
    U : FT X
    U = ft rt finrt

    U-sq : SqInt U
    U-sq = bounded J₁ J₁-mass U (1# + 1#) (Is-+ Is-1 Is-1) rt-parts

    j : Int {X} J₁ (sqr π ν p rt finrt)
    j = sq-neg-int U U-sq

  sqrt : Hom S X WQ
  sqrt = posT (logT (expWT (rt *T rt)))

  private
    sqrt-val : ∀ y → Val (u y *S u y) (map sqrt ⟨$⟩ y)
    sqrt-val y = nn-val (u y *S u y) (square-nonneg (u y))

    sq-pointwise : ∀ y → map (posT (sqr π ν p rt finrt)) ⟨$⟩ y
                           ≈ (map sqrt ⟨$⟩ y) + (map (negT (sqr π ν p rt finrt)) ⟨$⟩ y)
    sq-pointwise y = sqrt-val y

  module _ (β : Cut) (β-fin : Bnd β) (C : Cut) (C-fin : Bnd C)
           (mean : ∫ᴹ {X} J₁ sqrt ≤ β + (C * C) * β)
           (K κ : Sg) (expsq : ExpSquare K) (le : ι β β-fin ≤S (K *S κ)) where

    private
      CS : Sg
      CS = ⟪ C , C-fin ⟫

      split : ∫ᴹ {X} J₁ (posT (sqr π ν p rt finrt))
                ≈ ∫ᴹ {X} J₁ sqrt + ∫ᴹ {X} J₁ (negT (sqr π ν p rt finrt))
      split = trans (∫ᴹ-cong {X} J₁ {posT (sqr π ν p rt finrt)} {addX {X} sqrt (negT (sqr π ν p rt finrt))}
                       sq-pointwise)
                    (∫ᴹ-addX {X} J₁ sqrt (negT (sqr π ν p rt finrt)))
        where open import QBS.Continuous.FatouAux using (module FatouAux)
              open FatouAux lem₁ using (addX; ∫ᴹ-addX)

      I-fin : Bnd (∫ᴹ {X} J₁ sqrt)
      I-fin = bnd≤ {X} (≤-trans ≤-+ʳ (≤-reflexive (sym split))) (proj₁ j)
        where open OmegaSemiring A using (≤-+ʳ)

      A² : Sg
      A² = 1S +S (CS *S CS)

      -- E rt² ≤ K (1 + C²) κ
      sq-bound : Ex {X} J₁ (sqr π ν p rt finrt) j ≤S (K *S (A² *S κ))
      sq-bound = ≤S-stable (≤F-trans (≤S⇒≯S sq-mid) (≤-respˡ-≈ refl-S (≤-respʳ-≈ (ring A² K κ)
                 (≤-respˡ-≈ (sym-S (*S-comm A² (ι β β-fin))) (≤-respʳ-≈ (sym-S (*S-comm A² (K *S κ)))
                   (*-mono-≤-nonneg nonneg (≤S⇒≯S le)))))))
        where
        sq-mid : Ex {X} J₁ (sqr π ν p rt finrt) j ≤S (A² *S ι β β-fin)
        sq-mid = val-≤S {Ex {X} J₁ (sqr π ν p rt finrt) j} {A² *S ι β β-fin}
          (val-≃ {s = ι (∫ᴹ {X} J₁ sqrt) I-fin} {t = Ex {X} J₁ (sqr π ν p rt finrt) j}
             (val-ι≃ {s = Ex {X} J₁ (sqr π ν p rt finrt) j} {c = ∫ᴹ {X} J₁ sqrt} split I-fin)
             (val-ι (∫ᴹ {X} J₁ sqrt) I-fin))
          (val-* {s = A²} {t = ι β β-fin}
             (val-+ {s = 1S} {t = CS *S CS} (val-ι 1# Is-1)
                (val-* {s = CS} {t = CS} (val-ι C C-fin) (val-ι C C-fin)))
             (val-ι β β-fin))
          (≤-trans mean (≤-reflexive (solve 2 (λ b c → b :+ (c :* c) :* b := (con 1 :+ c :* c) :* b) refl β C)))
          where open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

        nonneg : 0S ≤F A²
        nonneg = ≤S⇒≯S (val-≤S {0S} {A²} {0#} {1# + C * C} (sym (+-identityʳ 0#))
          (val-+ {s = 1S} {t = CS *S CS} (val-ι 1# Is-1) (val-* {s = CS} {t = CS} (val-ι C C-fin) (val-ι C C-fin)))
          0-least)
          where open OmegaSemiring A using (0-least)

        ring : ∀ a k c → (a *S (k *S c)) ≃ (k *S (a *S c))
        ring = solveS 3 (λ a k c → a :*S (k :*S c) :=S k :*S (a :*S c)) refl-S
          where open R using () renaming (solve to solveS; _:=_ to _:=S_; _:*_ to _:*S_)

    sizes : ∀ N →
      Σ[ s ∈ StepThree π ν p Rt finRt N ]
        meanKL π ν p Rt finRt N s ≤S scaleA N (K *S (A² *S κ))
    sizes N = let s , bound = renormalised-bound π ν p rt finrt z finz normalised low zint j N
              in s , ≤S-stable (≤F-trans (≤S⇒≯S bound)
                       (≤S⇒≯S (scale-mono N (Ex {X} J₁ (sqr π ν p rt finrt) j) (K *S (A² *S κ)) sq-bound)))

  --------------------------------------------------------------------
  -- the form of a linear head

  linear : ∀ {k} (a : Pt Θ → Sg) (b : Pt D → Sg) (w : Pt Θ → Vec k) (T : Pt D → Vec k) →
    (∀ θ x → map (q π ν p r fin) ⟨$⟩ (θ , x) ≈ expW ((a θ +S b x) +S (w θ ∙ T x))) →
    Σ[ b′ ∈ (Pt D → Sg) ]
      ((∀ θ x → map qR ⟨$⟩ (θ , x) ≈ expW (((a θ +S (-S atSg z finz θ)) +S b′ x) +S (w θ ∙ T x))) ×
       (∀ N (xs ys : Pt (DN {Θ} {D} N)) → poolN π ν p Rt finRt T N xs ≈V poolN π ν p Rt finRt T N ys →
          ∀ n n′ → Normaliser π ν p Rt finRt qR N xs n → Normaliser π ν p Rt finRt qR N ys n′ →
          _≈ᴹ_ {Θ} (post π ν p Rt finRt qR N xs n) (post π ν p Rt finRt qR N ys n′)))
  linear a b w T lin = b′ , form ,
    pool-posterior π ν p Rt finRt (λ θ → a θ +S (-S atSg z finz θ)) b′ w T form
    where
    b′ : Pt D → Sg
    b′ x = b x +S shift x

    form : ∀ θ x → map qR ⟨$⟩ (θ , x) ≈ expW (((a θ +S (-S atSg z finz θ)) +S b′ x) +S (w θ ∙ T x))
    form θ x = reweigh (map p ⟨$⟩ (θ , x)) a⁻ a₀ E₀ δ (((a θ +S (-S Z)) +S b′ x) +S (w θ ∙ T x)) (lin θ x)
      (exponent a⁻ a₀ (u (θ , x)) Z (atSg r fin (θ , x)) (shift x) (parts≃ refl refl) (rt-val θ x) (parts≃ refl refl))
      (R′.regroup-linear (a θ) (b x) (w θ ∙ T x) (shift x) Z)
      where
      Z E₀ δ a₀ a⁻ : Sg
      Z = atSg z finz θ
      E₀ = (a θ +S b x) +S (w θ ∙ T x)
      δ = shift x +S (-S Z)
      a₀ = atSg (-T r) (λ y → proj₂ (fin y) , proj₁ (fin y)) (θ , x)
      a⁻ = atSg (-T Rt) (λ y → proj₂ (finRt y) , proj₁ (finRt y)) (θ , x)
