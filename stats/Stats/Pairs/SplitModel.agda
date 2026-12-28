{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The best head is the posterior given the pool, for the posterior of N
-- data: head-split, the statement HeadSplit of
-- Stats.Pairs.SplitStatements, for every N.
--
-- Route: a direct combination of Stats.Pairs.Split.  The head's posterior
-- q is its log-weights normalised (normal-exists), the three divergences
-- exist (kl-exists), and split-law and best-head compare their means.
-- Nothing is used of the model: the posterior p may be any density, and
-- the statement covers the true one.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.SplitModel (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)

open Lebesgue (lemOf lem₁) using (A)
open Bounded A using (Sg)
open SFinite (lemOf lem₁) using (module C; XW)
open SignedTest lem₁ using (SgT; FinT)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.SplitStatements lem₁
open import Stats.Pairs.Split lem₁ using (normal-exists; kl-exists; split-law; best-head)

head-split : ∀ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (finite : ∀ x → FinT (s x))
  {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
  {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳)) →
  HeadSplit s finite θs α sets T P
head-split s finite {n} θs α {N} {𝒳} {𝒵} sets T P finite-P i₀ J J-is p Dp p-is r Dr post b =
  q , Dq , q-is , proj₁ kpq , proj₁ kpr , proj₁ krq , proj₂ kpq , proj₂ kpr , proj₂ krq ,
  split-law {n} T P finite-P p q r Dp Dq Dr post (proj₁ kpq) (proj₁ kpr) (proj₁ krq) (proj₂ kpq) (proj₂ kpr) (proj₂ krq) ,
  best-head {n} T P finite-P p r Dp Dr post (proj₁ kpr) (proj₂ kpr) q Dq (proj₁ kpq) (proj₂ kpq)
  where
  head = normal-exists {n} 𝒵 i₀ b
  q = proj₁ head
  Dq = proj₁ (proj₂ head)
  q-is = proj₂ (proj₂ head)

  Dpull : ∀ (a : Logs {n} 𝒵) → Density {n} {𝒵} a → Density {n} {𝒳} (pull {n} T a)
  Dpull a Da x = Da (map T ⟨$⟩ x)

  kpq = kl-exists {n} 𝒳 p (pull {n} T q) Dp (Dpull q Dq)
  kpr = kl-exists {n} 𝒳 p (pull {n} T r) Dp (Dpull r Dr)
  krq = kl-exists {n} 𝒳 (pull {n} T r) (pull {n} T q) (Dpull r Dr) (Dpull q Dq)
