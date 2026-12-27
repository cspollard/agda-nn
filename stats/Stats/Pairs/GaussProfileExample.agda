{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- All the hypotheses of Stats.Pairs.GaussProfile can be met at once:
--
--   gauss-profile-example   has the type GaussProfileExample of
--                           Stats.Pairs.GaussProfileStatements
--   parabola-profile        the embedder (x , x²) on [ −2 , 2 ] of
--                           Stats.Pairs.Parabola is profile sufficient at
--                           every size
--   parabola-joint          so gauss-profile-joint applies to it, with m = 2
--                           and sets of 4
--   parabola-example        and gauss-profile-sums, with these means and
--                           variances
--
-- The means are those of Stats.Pairs.GaussExample.  The nuisances are the
-- pairs of finite numbers (b⁺ , b⁻), a subspace of the pairs, with
-- b = b⁺ − b⁻, so b takes every value, and τ = e^{−2b}.
--
-- The conclusion is no news for this embedder, whose sums are Σx and Σx²;
-- the point is that the hypotheses do not exclude each other.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussProfileExample (lem₁ : LEM₁) where

import Relation.Binary.Construct.On as On
open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base using (s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Func)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A using (0#; refl)
open Bounded A using (Sg; Bnd; finite; mk≃)
open SubSemiring finite using (Is-0)
open ExpWeight lem₁ using (expWT; expW-fin)
open SignedTest lem₁ using (SgT; FinT; _+T_; -T_; fromW; at⁺; at⁻; FinT-+T; FinT-negT)
open Weights lem using (WQ)
open Hom

open import Stats.Pairs.Example lem₁ using (sums-sufficient)
open import Stats.Pairs.GaussExample lem₁ using (gauss-example)
open import Stats.Pairs.GaussNuisanceStatements lem₁
open import Stats.Pairs.GaussProfile lem₁ using (gauss-profile-sums; gauss-profile-joint)
open import Stats.Pairs.GaussProfileStatements lem₁
open import Stats.Pairs.MarginalStatements lem₁ using (SumsDetermine)
open import Stats.Pairs.Parabola lem₁ using (Interval; parabola; parabola-box; parabola-connected)
open import Stats.Pairs.Profile lem₁ using (joint-profiles)
open import Stats.Pairs.CorollaryStatements lem₁ using (EverySize)
open import Stats.Pairs.ProfileStatements lem₁ using (ProfileSufficientAt)

----------------------------------------------------------------------
-- The nuisance

private
  Pairs : QBS S
  Pairs = _×Q_ S WQ WQ

  Finite : Setoid.Carrier (QBS.Carrier Pairs) → Set _
  Finite p = Bnd (proj₁ p) × Bnd (proj₂ p)

  carrier : Setoid _ _
  carrier = On.setoid (QBS.Carrier Pairs) (proj₁ {B = Finite})

  forget : Func carrier (QBS.Carrier Pairs)
  forget = record { to = proj₁ ; cong = λ eq → eq }

  FinQ : QBS S
  FinQ = record
    { Carrier = carrier
    ; probes = record
        { Random = λ α → Probes.Random (QBS.probes Pairs) (forget ∘ₛ α)
        ; random-resp = λ eq → Probes.random-resp (QBS.probes Pairs) eq
        ; const-random = λ (x , _) → Probes.const-random (QBS.probes Pairs) x
        ; pre-random = Probes.pre-random (QBS.probes Pairs)
        }
    ; glue-random = λ i α p → Probes.random-glue-∘ (QBS.probes Pairs) forget α
        (QBS.glue-random Pairs i (λ k → forget ∘ₛ α k) p)
    }

  incl : Hom S FinQ Pairs
  incl = record { map = forget ; map-random = λ p → p }

  base : SgT FinQ
  base = _∘H_ S (fstQ S {WQ} {WQ}) incl , _∘H_ S (sndQ S {WQ} {WQ}) incl

  finbase : FinT {FinQ} base
  finbase ψ = proj₂ ψ

  scales : AllScales {FinQ} base finbase
  scales s = ((Sg.pos s , Sg.neg s) , (Sg.pos-fin s , Sg.neg-fin s)) , mk≃ 0# Is-0 refl

  twice : SgT FinQ
  twice = -T (base +T base)

  fintwice : FinT {FinQ} twice
  fintwice = FinT-negT {f = base +T base} (FinT-+T {f = base} {base} finbase finbase)

  rate : SgT FinQ
  rate = fromW (expWT {FinQ} twice)

  -- the exponent −2b of τ
  exponent : Setoid.Carrier (QBS.Carrier FinQ) → Sg
  exponent ψ = record
    { pos = at⁺ {FinQ} twice ψ
    ; neg = at⁻ {FinQ} twice ψ
    ; pos-fin = proj₁ (fintwice ψ)
    ; neg-fin = proj₂ (fintwice ψ)
    }

  finrate : FinT {FinQ} rate
  finrate ψ = expW-fin (exponent ψ) , Is-0

  tied : Tied {FinQ} rate base
  tied ψ = refl , refl

gauss-profile-example : GaussProfileExample
gauss-profile-example =
  proj₁ gauss-example , (FinQ , rate , finrate , base , finbase , tied , scales)

----------------------------------------------------------------------
-- The embedder

value : Interval → Sg
value d = proj₁ d zero

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate′ base′ : SgT Ψ)
  (finloc : FinT loc) (finrate′ : FinT rate′) (finbase′ : FinT base′) where

  private
    module G = Family {Θ} {Ψ} loc rate′ base′

    fη = G.finη finloc finrate′ finbase′
    fA = G.finA finloc finrate′ finbase′

  parabola-profile : ∀ N →
    ProfileSufficientAt {Θ} {Ψ} G.η G.A-stat fη fA (λ d → powers (value d)) parabola N
  parabola-profile = joint-profiles {Θ} {Ψ} G.η G.A-stat fη fA (λ d → powers (value d)) parabola
    (λ N xs ys equal → sums-sufficient {_×Q_ S Θ Ψ} G.η G.A-stat fη fA
      (λ i → powers (value (xs i))) (λ i → powers (value (ys i)))
      (λ { zero → equal zero ; (suc zero) → equal (suc zero) }))

  parabola-joint : Unbounded {Θ} loc finloc → Tied {Ψ} rate′ base′ → AllScales {Ψ} base′ finbase′ →
    EverySize {_×Q_ S Θ Ψ} G.η G.A-stat fη fA (λ d → powers (value d)) parabola
  parabola-joint unbounded tied′ scales′ =
    gauss-profile-joint {Θ} {Ψ} loc rate′ base′ finloc finrate′ finbase′ value 2 parabola unbounded tied′ scales′
      (s≤s z≤n) parabola-box parabola-connected {4} ℕP.≤-refl (parabola-profile 4)

  parabola-gauss : Unbounded {Θ} loc finloc → Tied {Ψ} rate′ base′ → AllScales {Ψ} base′ finbase′ →
    SumsDetermine parabola (λ d → powers (value d))
  parabola-gauss unbounded tied′ scales′ =
    gauss-profile-sums {Θ} {Ψ} loc rate′ base′ finloc finrate′ finbase′ value 2 parabola unbounded tied′ scales′
      (s≤s z≤n) parabola-box parabola-connected {4} ℕP.≤-refl (parabola-profile 4)

parabola-example : SumsDetermine parabola (λ d → powers (value d))
parabola-example =
  let (Θ , loc , finloc , unbounded) , (Ψ , rate′ , finrate′ , base′ , finbase′ , tied′ , scales′) = gauss-profile-example
  in parabola-gauss {Θ} {Ψ} loc rate′ base′ finloc finrate′ finbase′ unbounded tied′ scales′
