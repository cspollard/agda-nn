{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bounds at size N for random training (UAT.md, B14): the step from a
-- run-by-run bound to the two statements of
-- Stats.Pairs.RandomFinalStatements, for any Hyps, pre, excess and loss:
-- where Hyps ω and pre ω ≤ κ, excess ω ≤ x gives loss ω ≤ β + x.
--
--   shape-high-probability   W = W₀ + W₁ + r₂ · excess, W₁ = r₁ · pre the
--                            weight of threshold
--   shape-mean               mean-bound
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.RandomFinal (lem₁ : LEM₁) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≤_; _+_; _*_; 1#; refl; sym; trans; +-cong; +-comm; ≤-refl; ≤-trans; ≤-reflexive; +-mono; ≤-+ʳ)
open Bounded A using (Sg; _+S_; _*S_; 0S)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-stable)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)
open import Data.Real.Abstract.Field.Properties F using (0≤+0≤)

open import Stats.Pairs.LossBase lem₁ using (Val; nn; nn-val)
  renaming (val-* to Val-*)
open import Stats.Pairs.RandomStatements lem₁
open import Stats.Pairs.Random lem₁ using (threshold; high-probability; mean-bound; val-nonneg; nn-+)
open import Stats.Pairs.RandomFinalStatements lem₁

-- a product of two nonnegative numbers
0≤*S : ∀ a b → 0S ≤F a → 0S ≤F b → 0S ≤F (a *S b)
0≤*S a b 0≤a 0≤b = λ k → k (val-nonneg {a *S b} {nn a * nn b}
    (Val-* {a} {b} {nn a} {nn b} (nn-val a (≤S-stable 0≤a)) (nn-val b (≤S-stable 0≤b))))

module _ {Ω : QBS S} (R : C.Pre (XW Ω)) {g} (Hyps : Pt Ω → Set g) (pre excess loss : Weight {Ω} R)
         (κ β : Sg) (0≤β : 0S ≤F β) (0≤κ : 0S ≤F κ)
         (step : ∀ ω → Hyps ω → (map pre ⟨$⟩ ω) ≤ nn κ → ∀ x → 0S ≤F x → (map excess ⟨$⟩ ω) ≤ nn x →
            (map loss ⟨$⟩ ω) ≤ (nn β + nn x)) where

  private
    Good : Pt Ω → Set (g ⊔ˡ lsuc 0ℓ)
    Good ω = Hyps ω × ((map pre ⟨$⟩ ω) ≤ nn κ)

    bound : RunBound {Ω} R loss excess β Good
    bound ω good = step ω (proj₁ good) (proj₂ good)

  private
    -- the runs off both weights are those with Hyps and pre ≤ κ
    both : ∀ (W₀ W₁ : Weight {Ω} R) → Off {Ω} R W₀ Hyps →
      Off {Ω} R W₁ (λ ω → (map pre ⟨$⟩ ω) ≤ nn κ) → Off {Ω} R (addX {Ω} W₀ W₁) Good
    both W₀ W₁ off₀ off₁ ω = join (off₀ ω) (off₁ ω)
      where
      a b : Cut
      a = map W₀ ⟨$⟩ ω
      b = map W₁ ⟨$⟩ ω
      join : Hyps ω ⊎ (1# ≤ a) → ((map pre ⟨$⟩ ω) ≤ nn κ) ⊎ (1# ≤ b) → Good ω ⊎ (1# ≤ (a + b))
      join (inj₂ x) _ = inj₂ (≤-trans {1#} {a} {a + b} x (≤-+ʳ {a} {b}))
      join (inj₁ h) (inj₁ le) = inj₁ (h , le)
      join (inj₁ h) (inj₂ y) = inj₂ (≤-trans {1#} {b} {a + b} y
        (≤-trans {b} {b + a} {a + b} (≤-+ʳ {b} {a}) (≤-reflexive {b + a} {a + b} (+-comm b a))))

    both-rare : ∀ (W₀ W₁ : Weight {Ω} R) v u → 0S ≤F v → 0S ≤F u →
      Rare {Ω} R W₀ v → Rare {Ω} R W₁ u → Rare {Ω} R (addX {Ω} W₀ W₁) (v +S u)
    both-rare W₀ W₁ v u 0≤v 0≤u p q =
      ≤-trans {∫ᴹ {Ω} R (addX {Ω} W₀ W₁)} {∫ᴹ {Ω} R W₀ + ∫ᴹ {Ω} R W₁} {nn (v +S u)}
        (≤-reflexive {∫ᴹ {Ω} R (addX {Ω} W₀ W₁)} {∫ᴹ {Ω} R W₀ + ∫ᴹ {Ω} R W₁} (∫ᴹ-addX {Ω} R W₀ W₁))
        (≤-trans {∫ᴹ {Ω} R W₀ + ∫ᴹ {Ω} R W₁} {nn v + nn u} {nn (v +S u)}
          (+-mono {∫ᴹ {Ω} R W₀} {nn v} {∫ᴹ {Ω} R W₁} {nn u} p q)
          (≤-reflexive {nn v + nn u} {nn (v +S u)} (sym {nn (v +S u)} {nn v + nn u} (nn-+ v u 0≤v 0≤u))))

  shape-high-probability : Shape.HighProbability {Ω} R Hyps pre excess loss κ β
  shape-high-probability v r₁ K₁ r₂ K₂ τ 0≤v 0≤r₁ 0≤K₁ 0≤r₂ 0≤K₂ 0≤τ one₁ one₂ W₀ rare₀ off₀ rare-pre rare-excess =
    finish (threshold {Ω} R (λ ω → (map pre ⟨$⟩ ω) ≤ nn κ) pre κ r₁ K₁ 0≤κ 0≤r₁ 0≤K₁ one₁ (λ _ le → le) rare-pre)
    where
    u : Sg
    u = r₁ *S K₁
    0≤u : 0S ≤F u
    0≤u = 0≤*S r₁ K₁ 0≤r₁ 0≤K₁

    Result : Set₁
    Result = Σ[ W ∈ Weight {Ω} R ] ((∫ᴹ {Ω} R W ≤ ((nn v + nn u) + nn (r₂ *S K₂))) ×
      Off {Ω} R W (Within {Ω} R loss excess β τ))

    close : Σ[ W ∈ Weight {Ω} R ] ((∫ᴹ {Ω} R W ≤ (nn (v +S u) + nn (r₂ *S K₂))) ×
      Off {Ω} R W (Within {Ω} R loss excess β τ)) → Result
    close (W , ∫W , off) = W ,
      ≤-trans {∫ᴹ {Ω} R W} {nn (v +S u) + nn (r₂ *S K₂)} {(nn v + nn u) + nn (r₂ *S K₂)} ∫W
        (+-mono {nn (v +S u)} {nn v + nn u} {nn (r₂ *S K₂)} {nn (r₂ *S K₂)}
          (≤-reflexive {nn (v +S u)} {nn v + nn u} (nn-+ v u 0≤v 0≤u))
          (≤-refl {nn (r₂ *S K₂)})) ,
      off

    finish : Σ[ W₁ ∈ Weight {Ω} R ] (Rare {Ω} R W₁ u × Off {Ω} R W₁ (λ ω → (map pre ⟨$⟩ ω) ≤ nn κ)) → Result
    finish (W₁ , rare₁ , off₁) = close
      (high-probability {Ω} R loss excess Good β (v +S u) K₂ r₂ τ (0≤+0≤ 0≤v 0≤u) 0≤K₂ 0≤r₂ 0≤τ one₂ bound
        (addX {Ω} W₀ W₁) (both-rare W₀ W₁ v u 0≤v 0≤u rare₀ rare₁) (both W₀ W₁ off₀ off₁) rare-excess)

  shape-mean : Shape.Mean {Ω} R Hyps pre excess loss κ β
  shape-mean K₂ 0≤K₂ total almost rare =
    mean-bound {Ω} R loss excess Good β K₂ 0≤β 0≤K₂ total bound almost rare
