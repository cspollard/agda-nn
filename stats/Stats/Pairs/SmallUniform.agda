{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Step 3 of B9: from a mean square to a uniform bound.  mean-to-uniform
-- has the type MeanToUniform of Stats.Pairs.SmallStatements.  Nothing
-- here is about posteriors.
--
-- Route.  Suppose η < ∣v∣.  Where U > 0, f is within η/2 of v, so
-- η² ≤ 4 f², and w η² ≤ 4 G.  Hence off the bad set
-- w η² U ≤ 4 G everywhere.  Integrating, w η² m ≤ 4 K.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.SmallUniform (lem₁ : LEM₁) where

open import Data.Empty using (⊥)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; infC)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.XLog using (module XLog)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; refl; sym; trans; +-cong; *-cong; *-comm; *-identityʳ;
  +-identityʳ; zeroʳ; *-mono; +-mono; 0-least; ≤-trans; ≤-reflexive; ≤-antisym; ≤-+ʳ; +-comm)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S)
open Sg
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedLog lem₁ using (PosQ)
open XLog lem₁ using (nonpos)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-intro; ≤S-stable; ≤S⇒≯S)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ;
  <-respʳ-≈ to <S-respʳ; trans to trans-S; sym to sym-S; *-assoc to *S-assoc; *-comm to *S-comm;
  *-cong to *S-cong; refl to refl-S)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; square-nonneg; 0≤+0≤)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; 0≤*0≤)

open import UAT.Pairs.SmallStatements F L isNaturalExp using (four)
open import UAT.Pairs.SmallSquare F L isNaturalExp using (far)

open import Stats.Pairs.LossBase lem₁ using (Val; val-*; val-le; nn; nn-val)
open import Stats.Pairs.PerfectGibbs lem₁ using (below-infinity-if)
open import Stats.Pairs.SmallStatements lem₁

abstract
  val-reflect : ∀ {s t x y} → Val s x → Val t y → x ≤ y → s ≤S t
  val-reflect {s} {t} {x} {y} e f le = ≤S-intro (≤-trans (≤-reflexive (+-cong e refl))
    (≤-trans (+-mono (+-mono le (≤-reflexive refl)) (≤-reflexive refl))
      (≤-reflexive (trans (swap y (neg s) (neg t)) (sym (+-cong f refl))))))
    where
    open OmegaSemiring A using (+-assoc)
    swap : ∀ a b c → (a + b) + c ≈ (a + c) + b
    swap a b c = trans (+-assoc a b c) (trans (+-cong refl (+-comm b c)) (sym (+-assoc a c b)))

  0≤four : 0S ≤F four
  0≤four = 0≤+0≤ two two
    where
    open IsOrderedHeytingField F using (<⇒≤; 0<1)
    two : 0S ≤F (1S +S 1S)
    two = 0≤+0≤ (<⇒≤ 0<1) (<⇒≤ 0<1)

module _ {𝒳 : QBS S} (P : C.Pre (XW 𝒳)) (f : Pt 𝒳 → Sg) where

  mean-to-uniform : MeanToUniform P f
  mean-to-uniform v w η m K 0≤w 0≤m 0≤K bad G U null dom mean (U≤1 , mass , close) strict η<v =
    ≤S⇒≯S {(w *S (η *S η)) *S m} {four *S K} (val-reflect big-val small-val bound)
      (<S-respʳ (sym-S (*S-assoc w (η *S η) m)) strict)
    where
    W : Sg
    W = w *S (η *S η)

    0≤W : 0S ≤S W
    0≤W = ≤S-stable (0≤*0≤ 0≤w (square-nonneg η))

    W-val : Val W (nn W)
    W-val = nn-val W 0≤W

    four-val : Val four (nn four)
    four-val = nn-val four (≤S-stable 0≤four)

    lhs rhs : Hom S 𝒳 WQ
    lhs = mulH {𝒳} (constW {𝒳} (nn W)) U
    rhs = addX {𝒳} (mulH {𝒳} (constW {𝒳} (nn four)) G) (mulH {𝒳} (constW {𝒳} infC) bad)

    pointwise : ∀ x → (map lhs ⟨$⟩ x) ≤ (map rhs ⟨$⟩ x)
    pointwise x = on-bad (lemOf lem₁ (PosQ (map bad ⟨$⟩ x)))
      where
      u b g : Cut
      u = map U ⟨$⟩ x
      b = map bad ⟨$⟩ x
      g = map G ⟨$⟩ x

      on-bad : PosQ b ⊎ (PosQ b → ⊥) → (nn W * u) ≤ ((nn four * g) + (infC * b))
      on-bad (inj₁ pos-b) = ≤-trans (below-infinity-if (nn W * u) b (λ _ → pos-b))
        (≤-trans (≤-+ʳ {infC * b} {nn four * g}) (≤-reflexive (+-comm _ _)))
      on-bad (inj₂ not-b) = on-U (lemOf lem₁ (PosQ u))
        where
        zero-b : b ≈ 0#
        zero-b = ≤-antisym (nonpos b not-b) 0-least

        on-U : PosQ u ⊎ (PosQ u → ⊥) → (nn W * u) ≤ ((nn four * g) + (infC * b))
        on-U (inj₂ not-u) = ≤-trans (*-mono (nn W) (nonpos u not-u))
          (≤-trans (≤-reflexive (zeroʳ (nn W))) 0-least)
        on-U (inj₁ pos-u) =
          let g′ , g-val , below = dom x zero-b
              η² = far (f x) v η (close x pos-u) η<v
              W≤ : W ≤F (four *S g′)
              W≤ = IsOrderedHeytingField.≤-trans F
                     (≤F-respˡ (*S-comm (η *S η) w) (≤F-respʳ
                        (trans-S (*S-assoc four (f x *S f x) w) (*S-cong refl-S (*S-comm (f x *S f x) w)))
                        (*-mono-≤-nonneg 0≤w η²)))
                     (≤F-respˡ (*S-comm (w *S (f x *S f x)) four) (≤F-respʳ (*S-comm g′ four)
                        (*-mono-≤-nonneg 0≤four below)))
              W≤g : nn W ≤ (nn four * g)
              W≤g = val-le {W} {four *S g′} W-val (val-* {four} {g′} four-val g-val) (≤S-stable W≤)
          in ≤-trans (*-mono (nn W) (U≤1 x)) (≤-trans (≤-reflexive (*-identityʳ (nn W)))
               (≤-trans W≤g (≤-+ʳ {nn four * g} {infC * b})))

    ∫lhs : ∫ᴹ {𝒳} P lhs ≈ (nn W * ∫ᴹ {𝒳} P U)
    ∫lhs = cmul P (nn W) U

    ∫rhs : ∫ᴹ {𝒳} P rhs ≈ (nn four * ∫ᴹ {𝒳} P G)
    ∫rhs = trans (∫ᴹ-addX {𝒳} P (mulH {𝒳} (constW {𝒳} (nn four)) G) (mulH {𝒳} (constW {𝒳} infC) bad))
      (trans (+-cong (cmul P (nn four) G) (trans (cmul P infC bad) (trans (*-cong refl null) (zeroʳ infC))))
        (+-identityʳ _))

    bound : (nn W * nn m) ≤ (nn four * nn K)
    bound = ≤-trans (*-mono (nn W) mass)
      (≤-trans (≤-reflexive (sym ∫lhs))
        (≤-trans (∫ᴹ-monoX P {lhs} {rhs} pointwise)
          (≤-trans (≤-reflexive ∫rhs) (*-mono (nn four) mean))))

    big-val : Val (W *S m) (nn W * nn m)
    big-val = val-* {W} {m} W-val (nn-val m (≤S-stable 0≤m))

    small-val : Val (four *S K) (nn four * nn K)
    small-val = val-* {four} {K} four-val (nn-val K (≤S-stable 0≤K))
