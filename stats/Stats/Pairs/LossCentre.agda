{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Step 4 of B9a (Stats.Pairs.LossStatements): the choice of b, the
-- centred error rt = r − b (x).
--
--   rt, finrt      r (θ , x) − r (θ₀ , x), less its mean over π
--   bounds         |rt| ≤ 1
--   rt-val, shift  rt = r − b (x)
--   mean-zero      E_π rt = 0
--   rt-parts       the parts of rt are at most 2
--
-- Route.  θ₀ is any point of Θ, and only serves to write rt with bounded
-- parts.  Step 2, E_{θ , x} rt² ≤ (1 + C²) E λ², is Stats.Pairs.LossMean.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.LossCentre (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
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
  +-assoc; *-assoc; *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ; ≤-refl; ≤-trans;
  ≤-reflexive; +-mono; *-mono; ≤-+ʳ; 0-least; commutativeSemiring)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; ≃-sym; ≃-trans)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (prodPre; intL; intL-pt; intR; intR-pt; ∫-prod′; cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; _*T_; _∘T_)
open ExpWeight lem₁ using (expWT; atSg)
open Entropy lem₁ using (densPre; logT; ∫-dens)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-stable; ≤S⇒≯S; ≤S-total; ≃⇒≤S)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageData lem₁ using (iid-law; ∫-joint-θ)
open import Stats.Pairs.AverageFreeBase lem₁ renaming (val-+ to valᵗ-+; val-* to valᵗ-*)
open import Stats.Pairs.AverageFreeMoments lem₁ using (module Moments)
open import Stats.Pairs.LossStatements lem₁ hiding (R)
open import Stats.Pairs.LossBase lem₁
open import Stats.Pairs.LossPairs lem₁
open import Stats.Pairs.AverageAE lem₁ using (sum-finT)
import Stats.Pairs.LossAlg

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (≤-respˡ-≈; ≤-respʳ-≈; -‿cong) renaming (≤-trans to ≤F-trans)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤-≤)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open EmbeddingSizeReals lem₁ using (isNaturalExp)

private
  module Ri = Stats.Pairs.LossAlg.Ring CR
  module Sq = Stats.Pairs.LossAlg.Square F isNaturalExp

  -- the constant morphism
  constH : ∀ {X Y : QBS S} → Pt Y → Hom S X Y
  constH {X} {Y} y = record { map = constₛ y ; map-random = λ _ → QBS.const-random Y y }

module Centre {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
              (r : SgT (_×Q_ S Θ D)) (fin : FinT r)
              (g : SgT (DN {Θ} {D} 2)) (fing : FinT g) {C : Cut} (loss : Loss π ν p r fin g fing C) where

  open Loss loss
  open Model π ν p r fin g fing loss

  --------------------------------------------------------------------
  -- a point of Θ, which is not empty as π has mass 1

  θ₀ : Pt Θ
  θ₀ = [ (λ θ → θ) , (λ none → ⊥-elim (empty none)) ]′ (lem₁ (Pt Θ))
    where
    empty : (Pt Θ → ⊥) → ⊥
    empty none = one≰zero (≤-trans (≤-reflexive (sym π-mass)) (≤-reflexive
        (trans (∫ᴹ-cong {Θ} π {constW {Θ} 1#} {mulH {Θ} (constW {Θ} 0#) (constW {Θ} 1#)} (λ θ → ⊥-elim (none θ)))
          (trans (cmul π 0# (constW {Θ} 1#)) (zeroˡ _)))))
      where
      open import QBS.Analysis.RationalLemmas using (0ℚᵘ; 0<1; <-irrefl) renaming (≃-refl to ≃ℚ-refl)
      open import QBS.Analysis.LowerReals using (module _⊑_)
      one≰zero : 1# ≤ 0# → ⊥
      one≰zero le = <-irrefl ≃ℚ-refl (_⊑_.ap le 0ℚᵘ 0<1)

  --------------------------------------------------------------------
  -- h (θ , x) = r (θ , x) − r (θ₀ , x), with parts at most 1

  private
    at₀ : Hom S X X
    at₀ = pairQ S (constH {X} {Θ} θ₀) (sndQ S)

    dT : SgT X
    dT = r +T (-T (r ∘T at₀))

    findT : FinT dT
    findT y = Is-+ (proj₁ (fin y)) (proj₂ (fin (map at₀ ⟨$⟩ y))) , Is-+ (proj₂ (fin y)) (proj₁ (fin (map at₀ ⟨$⟩ y)))

    rr : Pt Θ → Pt D → Sg
    rr θ x = atSg r fin (θ , x)

    -- |r (θ , x) − r (θ′ , x)| ≤ 1, from λ at x₁ = x₂ = x
    near : ∀ θ θ′ x → (rr θ x +S (-S rr θ′ x)) ≤S 1S
    near θ θ′ x = ≤S-stable (Sq.close (rr θ x) (rr θ′ x) (atSg g fing (pairOf x x))
      (≤S⇒≯S (proj₂ (small θ x x))) (≤S⇒≯S (proj₁ (small θ′ x x))))

    far : ∀ θ θ′ x → (-S 1S) ≤S (rr θ x +S (-S rr θ′ x))
    far θ θ′ x = ≤S-stable (≤-respʳ-≈ flip (-‿anti-≤ (≤S⇒≯S (near θ′ θ x))))
      where
      open import Data.Real.Abstract.Field.Properties F using (-‿anti-≤)
      flip : (-S (rr θ′ x +S (-S rr θ x))) ≃ (rr θ x +S (-S rr θ′ x))
      flip = R.solve 2 (λ a b → R.:- (b R.:+ (R.:- a)) R.:= a R.:+ (R.:- b)) refl-S (rr θ x) (rr θ′ x)

    d-val : Pt X → Sg
    d-val y = atSg dT findT y

    d≃ : ∀ θ x → d-val (θ , x) ≃ (rr θ x +S (-S rr θ₀ x))
    d≃ θ x = parts≃ refl refl

  hc : SgT X
  hc = logT (expWT dT)

  finh : FinT hc
  finh y = canon⁺-fin (d-val y) , canon⁻-fin (d-val y)

  private
    h-val : Pt Θ → Pt D → Sg
    h-val θ x = atSg hc finh (θ , x)

    h≃ : ∀ θ x → h-val θ x ≃ (rr θ x +S (-S rr θ₀ x))
    h≃ θ x = trans-S (trans-S (parts≃ {h-val θ x} {canonS (d-val (θ , x))} refl refl) (canon-val (d-val (θ , x)))) (d≃ θ x)

    h-parts : ∀ y → (map (posT hc) ⟨$⟩ y ≤ 1#) × (map (negT hc) ⟨$⟩ y ≤ 1#)
    h-parts (θ , x) =
      canon⁺≤1 (d-val (θ , x)) (≤S-stable (≤-respˡ-≈ (sym-S (d≃ θ x)) (≤S⇒≯S (near θ θ₀ x)))) ,
      canon⁻≤1 (d-val (θ , x)) (≤S-stable (≤-respʳ-≈ (sym-S (d≃ θ x)) (≤S⇒≯S (far θ θ₀ x))))

  --------------------------------------------------------------------
  -- its mean over π

  mT : SgT D
  mT = intL {Θ} {D} π (posT hc) , intL {Θ} {D} π (negT hc)

  private
    ∫π≤1 : ∀ (f : Hom S Θ WQ) → (∀ θ → map f ⟨$⟩ θ ≤ 1#) → ∫ᴹ {Θ} π f ≤ 1#
    ∫π≤1 f le = ≤-trans (∫ᴹ-monoX π {f} {constW {Θ} 1#} le) (≤-reflexive π-mass)

    m-parts : ∀ x → (map (posT mT) ⟨$⟩ x ≤ 1#) × (map (negT mT) ⟨$⟩ x ≤ 1#)
    m-parts x =
      ≤-trans (≤-reflexive (intL-pt {Θ} {D} π (posT hc) x))
        (∫π≤1 (fixH₂ {Θ} {D} x (posT hc)) (λ θ → proj₁ (h-parts (θ , x)))) ,
      ≤-trans (≤-reflexive (intL-pt {Θ} {D} π (negT hc) x))
        (∫π≤1 (fixH₂ {Θ} {D} x (negT hc)) (λ θ → proj₂ (h-parts (θ , x))))

    bnd-≤1 : ∀ {a} → a ≤ 1# → Bnd a
    bnd-≤1 le = let n , h = Is-1 in n , ≤-trans le h

  finm : FinT mT
  finm x = bnd-≤1 (proj₁ (m-parts x)) , bnd-≤1 (proj₂ (m-parts x))

  --------------------------------------------------------------------
  -- rt

  rt : SgT X
  rt = hc +T (-T (mT ∘T sndQ S))

  finrt : FinT rt
  finrt y = Is-+ (proj₁ (finh y)) (proj₂ (finm (proj₂ y))) , Is-+ (proj₂ (finh y)) (proj₁ (finm (proj₂ y)))

  -- r − rt
  shift : Pt D → Sg
  shift x = rr θ₀ x +S atSg mT finm x

  private
    u : Pt Θ → Pt D → Sg
    u θ x = atSg rt finrt (θ , x)

    u≃ : ∀ θ x → u θ x ≃ (h-val θ x +S (-S atSg mT finm x))
    u≃ θ x = parts≃ refl refl

  rt-val : ∀ θ x → atSg rt finrt (θ , x) ≃ (atSg r fin (θ , x) +S (-S shift x))
  rt-val θ x = trans-S (u≃ θ x) (trans-S (+S-cong (h≃ θ x) refl-S)
    (Ri.shift-centre (rr θ x) (rr θ₀ x) (atSg mT finm x)))

  -- expectations over π
  private
    open Expect π π-mass
    open Moments π π-mass

    H : Pt D → FT Θ
    H x = ft (fibT {Θ} {D} x hc) (λ θ → finh (θ , x))

    H-val : ∀ x θ → val (H x) θ ≃ h-val θ x
    H-val x θ = parts≃ refl refl

    H-sq : ∀ x → SqInt (H x)
    H-sq x = bounded π π-mass (H x) 1# Is-1 (λ θ → h-parts (θ , x))

    H-int : ∀ x → Intᵗ (H x)
    H-int x = int (H x) (H-sq x)

    H-E : ∀ x → E (H x) (H-int x) ≃ atSg mT finm x
    H-E x = parts≃ (sym (intL-pt {Θ} {D} π (posT hc) x)) (sym (intL-pt {Θ} {D} π (negT hc) x))

    -- the mean of a constant less a test
    module _ (a : Sg) (f : FT Θ) (f-sq : SqInt f) (f-int : Intᵗ f) where

      less : FT Θ
      less = κᵗ a ⊕ᵗ negᵗ f

      less-sq : SqInt less
      less-sq = sqInt-+ (κᵗ a) (negᵗ f) (sqInt-κ a) (sqInt-neg f f-sq)

      less-int : Intᵗ less
      less-int = int less less-sq

      less-val : ∀ θ → val less θ ≃ (a +S (-S val f θ))
      less-val θ = trans-S (valᵗ-+ (κᵗ a) (negᵗ f) θ) (+S-cong (val-κ a θ) (val-- f θ))

      less-E : E less less-int ≃ (a +S (-S E f f-int))
      less-E = trans-S (E-+ (κᵗ a) (negᵗ f) (int-κ a) neg-int less-int)
                 (+S-cong (E-κ a (int-κ a)) (E-neg f f-int neg-int))
        where
        neg-int : Intᵗ (negᵗ f)
        neg-int = int (negᵗ f) (sqInt-neg f f-sq)

    κ-E : ∀ c → E (κᵗ c) (int-κ c) ≃ c
    κ-E c = E-κ c (int-κ c)

  bounds : ∀ θ x → ((-S 1S) ≤S atSg rt finrt (θ , x)) × (atSg rt finrt (θ , x) ≤S 1S)
  bounds θ x = ≤S-stable (≤-respʳ-≈ (sym-S mean) (≤-respˡ-≈ (κ-E (-S 1S)) (≤S⇒≯S lower))) ,
               ≤S-stable (≤-respˡ-≈ (sym-S mean) (≤-respʳ-≈ (κ-E 1S) (≤S⇒≯S upper)))
    where
    a : Sg
    a = h-val θ x
    f : FT Θ
    f = less a (H x) (H-sq x) (H-int x)
    f-int : Intᵗ f
    f-int = less-int a (H x) (H-sq x) (H-int x)

    mean : u θ x ≃ E f f-int
    mean = sym-S (trans-S (less-E a (H x) (H-sq x) (H-int x)) (trans-S (+S-cong refl-S (-‿cong (H-E x))) (sym-S (u≃ θ x))))

    step : ∀ θ′ → val f θ′ ≃ (rr θ x +S (-S rr θ′ x))
    step θ′ = trans-S (less-val a (H x) (H-sq x) (H-int x) θ′)
      (trans-S (+S-cong (h≃ θ x) (-‿cong (trans-S (H-val x θ′) (h≃ θ′ x))))
        (R.solve 3 (λ a b z → (a R.:+ (R.:- z)) R.:+ (R.:- (b R.:+ (R.:- z))) R.:= a R.:+ (R.:- b)) refl-S
           (rr θ x) (rr θ′ x) (rr θ₀ x)))

    upper : E f f-int ≤S E (κᵗ 1S) (int-κ 1S)
    upper = E-mono f (κᵗ 1S) f-int (int-κ 1S) (λ θ′ → ≤S-stable
      (≤-respˡ-≈ (sym-S (step θ′)) (≤-respʳ-≈ (sym-S (val-κ 1S θ′)) (≤S⇒≯S (near θ θ′ x)))))

    lower : E (κᵗ (-S 1S)) (int-κ (-S 1S)) ≤S E f f-int
    lower = E-mono (κᵗ (-S 1S)) f (int-κ (-S 1S)) f-int (λ θ′ → ≤S-stable
      (≤-respˡ-≈ (sym-S (val-κ (-S 1S) θ′)) (≤-respʳ-≈ (sym-S (step θ′)) (≤S⇒≯S (far θ θ′ x)))))

  rt-parts : ∀ y → (map (posT rt) ⟨$⟩ y ≤ 1# + 1#) × (map (negT rt) ⟨$⟩ y ≤ 1# + 1#)
  rt-parts y = +-mono (proj₁ (h-parts y)) (proj₂ (m-parts (proj₂ y))) ,
               +-mono (proj₂ (h-parts y)) (proj₁ (m-parts (proj₂ y)))

  mean-zero : ∀ x → Σ[ i ∈ Int {Θ} π (fibT {Θ} {D} x rt) ] Ex {Θ} π (fibT {Θ} {D} x rt) i ≃ 0S
  mean-zero x = (bnd≈ {Θ} ∫pos (Is-+ fp fm) , bnd≈ {Θ} ∫neg (Is-+ fm fp)) ,
                mk≃ 0# Is-0 (+-cong (trans (+-identityʳ _) (trans ∫pos (trans (+-comm _ _) (trans (sym ∫neg) (sym (+-identityˡ _)))))) refl)
    where
    mp₀ mn₀ : Cut
    mp₀ = map (posT mT) ⟨$⟩ x
    mn₀ = map (negT mT) ⟨$⟩ x
    fp : Bnd mp₀
    fp = proj₁ (finm x)
    fm : Bnd mn₀
    fm = proj₂ (finm x)

    ∫const : ∀ c → ∫ᴹ {Θ} π (constW {Θ} c) ≈ c
    ∫const = ∫const₁ π π-mass

    ∫pos : ∫ᴹ {Θ} π (posT (fibT {Θ} {D} x rt)) ≈ mp₀ + mn₀
    ∫pos = trans (∫ᴹ-cong {Θ} π {posT (fibT {Θ} {D} x rt)} {addX {Θ} (fixH₂ {Θ} {D} x (posT hc)) (constW {Θ} mn₀)}
                    (λ _ → refl))
      (trans (∫ᴹ-addX {Θ} π (fixH₂ {Θ} {D} x (posT hc)) (constW {Θ} mn₀))
        (+-cong (sym (intL-pt {Θ} {D} π (posT hc) x)) (∫const mn₀)))

    ∫neg : ∫ᴹ {Θ} π (negT (fibT {Θ} {D} x rt)) ≈ mn₀ + mp₀
    ∫neg = trans (∫ᴹ-cong {Θ} π {negT (fibT {Θ} {D} x rt)} {addX {Θ} (fixH₂ {Θ} {D} x (negT hc)) (constW {Θ} mp₀)}
                    (λ _ → refl))
      (trans (∫ᴹ-addX {Θ} π (fixH₂ {Θ} {D} x (negT hc)) (constW {Θ} mp₀))
        (+-cong (sym (intL-pt {Θ} {D} π (negT hc) x)) (∫const mp₀)))
