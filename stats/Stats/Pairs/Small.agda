{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A small training loss on pairs gives every size (B9).  Each proof has
-- the type of the same name in Stats.Pairs.SmallStatements:
--
--   small-loss        a mean KL ≤ κ on pairs with 64 κ < c η² m makes the
--                     head TrainedHead η
--   small-loss-pairs  hence trained-pairs' KL bound at every size
--   modulus-balls     the balls, from a modulus for the error
--
-- Route.  At a pair where the hypotheses hold, ratio-square gives
-- c error² ≤ 16 KL: the two evidences cancel in the difference of the
-- log-odds at θ and θ₀.  Then mean-to-uniform (step 3) with G = 16 kl and
-- K = 16 κ.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Small (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base as ℕ using (suc)
open import Relation.Binary.Bundles using (module Setoid)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_; Func)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _*_; 0#; refl; sym; trans; +-cong; *-cong; *-mono; ≤-trans; ≤-reflexive)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; signedRing)
open SubSemiring finite using (Is-0)
open SgLinAlg signedRing using (Vec)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open SignedTest lem₁ using (SgT; posT; negT; FinT)
open ExpWeight lem₁ using (atSg)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-stable; ≃⇒≤S)
open EmbeddingSizeStatements lem₁ using (at)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_) renaming (_≤_ to _≤F_; refl to refl-S; sym to sym-S; trans to trans-S;
  +-cong to +S-cong; -‿cong to -S-cong; *-assoc to *S-assoc; <⇒≤ to <S⇒≤S; 0<1 to 0<1F;
  ≤-respˡ-≈ to ≤F-respˡ; <-respˡ-≈ to <S-respˡ)
open import Data.Real.Abstract.Field.Properties F using (0≤+0≤)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; 0≤*0≤; ∣∣≤-resp-≈)

open import UAT.Pairs.SmallStatements F L isNaturalExp
  using (four; sixteen; posterior; logodds; ExpSquare)
open import UAT.Pairs.SmallSquare F L isNaturalExp using (ratio-square; posteriors; cancel)
open import UAT.Pairs.SmallArithmetic F L isNaturalExp using (regroup)

open import Stats.Pairs.LossBase lem₁ using (Val; val-*; val-le; nn; nn-val; exp-square-F)
open import Stats.Pairs.TrainedPairs lem₁ using (trained-pairs)
open import Stats.Pairs.SmallStatements lem₁
open import Stats.Pairs.SmallUniform lem₁ using (mean-to-uniform)
open import Stats.Pairs.SmallPosterior lem₁ using (evidence)

private
  expsq : ExpSquare
  expsq t high = exp-square-F t (≤S-stable high)

  0≤two : 0S ≤F (1S +S 1S)
  0≤two = 0≤+0≤ (<S⇒≤S 0<1F) (<S⇒≤S 0<1F)

  0≤sixteen : 0S ≤F sixteen
  0≤sixteen = 0≤*0≤ (0≤+0≤ 0≤two 0≤two) (0≤+0≤ 0≤two 0≤two)

  atSg-cong : ∀ {X : QBS S} (f : SgT X) (finf : FinT f) {x y} → Setoid._≈_ (QBS.Carrier X) x y →
    atSg f finf x ≃ atSg f finf y
  atSg-cong f finf e = mk≃ 0# Is-0 (+-cong (+-cong (Func.cong (map (posT f)) e) (sym (Func.cong (map (negT f)) e))) refl)

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         (d′ : ℕ.ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
         {n : ℕ.ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
         (𝒳 : QBS S) (x₁ x₂ : Pt 𝒳 → D)
         (Aᵗ Bᵗ : Fin n → SgT 𝒳) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i))
         (P : C.Pre (XW 𝒳)) where

  small-loss : SmallLoss s fin d′ tω θ₀ h hfin θs α 𝒳 x₁ x₂ Aᵗ Bᵗ finA finB P
  small-loss cover hresp _ c η m κ 0≤c 0≤m (bad , null , good) kl kl-is (0≤κ , mean-loss) balls strict =
    record { head = h ; head-fin = hfin ; head-resp = hresp ; head-close = close }
    where
    err : Pt Θ → D → D → Sg
    err = error s fin d′ tω θ₀ h hfin

    at-cong : ∀ x {θ θ′} → Setoid._≈_ (QBS.Carrier Θ) θ θ′ → at s fin x θ ≃ at s fin x θ′
    at-cong x e = atSg-cong (s x) (fin x) e

    head-cong : ∀ y₁ y₂ {θ θ′} → Setoid._≈_ (QBS.Carrier Θ) θ θ′ →
      headAt s fin d′ tω θ₀ h hfin y₁ y₂ θ ≃ headAt s fin d′ tω θ₀ h hfin y₁ y₂ θ′
    head-cong y₁ y₂ e = atSg-cong (h _) (hfin _) e

    -- at one of the finitely many parameters
    at-point : ∀ i y₁ y₂ → ∣ err (θs i) y₁ y₂ ∣ ≤F η
    at-point i y₁ y₂ =
      mean-to-uniform P (errorAt s fin d′ tω θ₀ h hfin θs α 𝒳 x₁ x₂ Aᵗ Bᵗ finA finB P i)
        (err (θs i) y₁ y₂) c η m (sixteen *S κ) 0≤c 0≤m (0≤*0≤ 0≤sixteen 0≤κ)
        bad G (proj₁ (balls i y₁ y₂)) null dominated integral (proj₂ (balls i y₁ y₂))
        (<S-respˡ (*S-assoc four sixteen κ) strict)
      where
      j : Fin n
      j = proj₁ (cover θ₀)

      θ₀≈ : Setoid._≈_ (QBS.Carrier Θ) θ₀ (θs j)
      θ₀≈ = proj₂ (cover θ₀)

      sixteen-val : Val sixteen (nn sixteen)
      sixteen-val = nn-val sixteen (≤S-stable 0≤sixteen)

      G : Hom S 𝒳 WQ
      G = mulH {𝒳} (constW {𝒳} (nn sixteen)) kl

      integral : ∫ᴹ {𝒳} P G ≤ nn (sixteen *S κ)
      integral = ≤-trans (≤-reflexive (cmul P (nn sixteen) kl))
        (≤-trans (*-mono (nn sixteen) mean-loss)
          (val-le {sixteen *S κ} {sixteen *S κ} (val-* {sixteen} {κ} sixteen-val (nn-val κ (≤S-stable 0≤κ)))
            (nn-val (sixteen *S κ) (≤S-stable (0≤*0≤ 0≤sixteen 0≤κ))) (≃⇒≤S {sixteen *S κ} {sixteen *S κ} refl-S)))

      dominated : Dominated P (errorAt s fin d′ tω θ₀ h hfin θs α 𝒳 x₁ x₂ Aᵗ Bᵗ finA finB P i) c bad G
      dominated x zero-bad =
        sixteen *S klOf s fin d′ tω θ₀ h hfin θs α y y′ u v ,
        val-* {sixteen} {klOf s fin d′ tω θ₀ h hfin θs α y y′ u v} sixteen-val (kl-is x u v hu hv) ,
        ≤F-respˡ (*S-cong-c (*S-cong′ (sym-S same) (sym-S same)))
          (ratio-square expsq p l (posteriors a b u v hu hv) (λ k → proj₂ (good x zero-bad u v hu hv k))
             c 0≤c (λ k → proj₁ (good x zero-bad u v hu hv k)) i j)
        where
        open IsOrderedHeytingField F using () renaming (*-cong to *S-cong′)

        y y′ : D
        y = x₁ x
        y′ = x₂ x

        a b : Fin n → Sg
        a = truth s fin d′ tω θ₀ h hfin θs α y y′
        b = guess s fin d′ tω θ₀ h hfin θs α y y′

        u v : Sg
        u = proj₁ (evidence s fin d′ tω θ₀ h hfin θs α a i)
        v = proj₁ (evidence s fin d′ tω θ₀ h hfin θs α b i)

        hu = proj₂ (evidence s fin d′ tω θ₀ h hfin θs α a i)
        hv = proj₂ (evidence s fin d′ tω θ₀ h hfin θs α b i)

        p l : Fin n → Sg
        p = posterior a u
        l = logodds a u b v

        *S-cong-c : ∀ {e e′ : Sg} → e ≃ e′ → (c *S e) ≃ (c *S e′)
        *S-cong-c = IsOrderedHeytingField.*-cong F refl-S

        -- the error at x is the difference of the log-odds
        same : err (θs i) y y′ ≃ (l i - l j)
        same = trans-S (+S-cong (+S-cong (+S-cong refl-S (-S-cong (at-cong y θ₀≈))) (-S-cong (at-cong y′ θ₀≈)))
                          (-S-cong (+S-cong refl-S (-S-cong (head-cong y y′ θ₀≈)))))
          (trans-S (regroup (α i) (α j) (at s fin y (θs i)) (at s fin y′ (θs i)) (at s fin y (θs j))
                      (at s fin y′ (θs j)) (headAt s fin d′ tω θ₀ h hfin y y′ (θs i))
                      (headAt s fin d′ tω θ₀ h hfin y y′ (θs j)))
            (sym-S (cancel a b u v i j)))

    close : ∀ y₁ y₂ θ → ∣ err θ y₁ y₂ ∣ ≤F η
    close y₁ y₂ θ =
      let i , θ≈ = cover θ
      in ∣∣≤-resp-≈ (sym-S (+S-cong (+S-cong (+S-cong (+S-cong (at-cong y₁ θ≈) (at-cong y₂ θ≈)) refl-S) refl-S)
                      (-S-cong (+S-cong (head-cong y₁ y₂ θ≈) refl-S))))
           (at-point i y₁ y₂)

  small-loss-pairs : SmallLossPairs s fin d′ tω θ₀ h hfin θs α 𝒳 x₁ x₂ Aᵗ Bᵗ finA finB P
  small-loss-pairs l u box cover hresp measurable c η m κ 0≤c 0≤m good kl kl-is mean-loss balls strict joined J short =
    trained-pairs s fin d′ tω θ₀ l u box η
      (small-loss cover hresp measurable c η m κ 0≤c 0≤m good kl kl-is mean-loss balls strict) joined J short

  modulus-balls : ∀ (Near : D → D → Set δ) (η m : Sg) →
    ModulusBalls s fin d′ tω θ₀ h hfin θs α 𝒳 x₁ x₂ Aᵗ Bᵗ finA finB P Near η m
  modulus-balls Near η m near modulus i y₁ y₂ =
    let U , U≤1 , mass , inside = near y₁ y₂
    in U , U≤1 , mass , λ x pos →
         modulus y₁ y₂ (x₁ x) (x₂ x) (proj₁ (inside x pos)) (proj₂ (inside x pos)) i
