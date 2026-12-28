{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- One bound at size N for networks with a given number of outputs.  Each
-- proof has the type of the same name in
-- Stats.Pairs.NetworkFinalStatements:
--
--   grid-net-final   k = (1 + m)ᵈ, any depth ≥ 1, ε = L h
--   hat-net-final    ReLU, k = (2 + m)ᵖ, depth 1 + p, ε = L h
--
-- Route.  A network with Separated outputs has, with a head linear in the
-- pool, KL at most (2ε)² on every pair (least-loss of
-- Stats.Pairs.FinalRates, whose embedder is the one given to it).  So a
-- loss within κ of the least of networks is at most (2ε)² + κ, and
-- loss-final of Stats.Pairs.Final applies.  The grid network has error
-- L h + 1/(1 + n) only; the inequality 64 ((2 L h)² + κ) < c η² m is
-- strict, so some n keeps it (square-room).
--
-- NOT proved: that training comes within κ, a hypothesis; any bound on
-- the width.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NetworkFinal (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _+S_; _*S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec)
open SFinite (lemOf lem₁) using (module C; XW)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_; <⇒≤; 0<1)
open import Data.Real.Abstract.Field.Properties F using (0≤+0≤; square-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (0≤*0≤)
open import Data.Real.Abstract.Complete F using (1/[1+_])

open import UAT.Net.Shallow F L using (relu)
open import UAT.Pairs.SmallStatements F L isNaturalExp using (four; sixtyfour)
open import UAT.Pairs.NetworkAlgebra F L using (square-room)

open import Stats.Pairs.Inputs lem₁ using (Input)
open import Stats.Pairs.NetworkRatesStatements lem₁ using (outputs; NetSeparated)
open import Stats.Pairs.NetworkFinalStatements lem₁
open import Stats.Pairs.NetworkGrid lem₁ using (grid-network)
open import Stats.Pairs.NetworkHats lem₁ using (hat-network)
open import Stats.Pairs.FinalStatements lem₁ using (PairKL)
open import Stats.Pairs.Final lem₁ using (loss-final)
open import Stats.Pairs.FinalRates lem₁ using (least-loss)

private
  0≤four : 0S ≤ four
  0≤four = 0≤+0≤ (0≤+0≤ (<⇒≤ 0<1) (<⇒≤ 0<1)) (0≤+0≤ (<⇒≤ 0<1) (<⇒≤ 0<1))

  0≤sixtyfour : 0S ≤ sixtyfour
  0≤sixtyfour = 0≤*0≤ 0≤four (0≤*0≤ 0≤four 0≤four)

module _ {p : ℕ} {a b : Vec p} {Θ : QBS S} (s : Input a b → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg) (σ : Sg → Sg)
         {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → Input a b) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳))
         (d′ : ℕ) (tω : Input a b → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
         (𝒫 : QBS S) (x₁ x₂ : Pt 𝒫 → Input a b)
         (Aᵗ Bᵗ : Fin n → SgT 𝒫) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i))
         (Q : C.Pre (XW 𝒫)) where

  joined-net : ∀ {D k ε} → NetSeparated s fin σ D k ε →
               JoinedNetAt s fin θs α σ sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q D k ε
  joined-net {k = k} {ε} (net , w , fw , c′ , fc , sep) c η m κ kl training 0≤κ near strict =
    loss-final s fin θs α sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q c η m
      (((ε +S ε) *S (ε +S ε)) +S κ) kl training
      (0≤+0≤ (square-nonneg (ε +S ε)) 0≤κ , near _ (net , proj₂ best))
      strict
    where
    best = least-loss s fin θs α k ε (outputs σ net , w , fw , c′ , fc , sep)

  -- errors ε + 1/(1 + n), for every n, do for ε.  Over a variable ε: at the
  -- terms of the grid the comparison of the two inequalities is slow
  joined-limit : ∀ {D k ε} → (∀ j → NetSeparated s fin σ D k (ε +S 1/[1+ j ])) →
                 JoinedNetAt s fin θs α σ sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q D k ε
  joined-limit {ε = ε} nets c η m κ kl training 0≤κ near strict =
    joined-net (nets (proj₁ room)) c η m κ kl training 0≤κ near (proj₂ room)
    where
    room : Σ[ j ∈ ℕ ] ((sixtyfour *S ((((ε +S 1/[1+ j ]) +S (ε +S 1/[1+ j ])) *S
              ((ε +S 1/[1+ j ]) +S (ε +S 1/[1+ j ]))) +S κ)) <S (c *S ((η *S η) *S m)))
    room = square-room isArchimedean {c = ε} {κ = κ} 0≤sixtyfour strict

  grid-net-final : GridNetFinal s fin θs α σ sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q
  grid-net-final loc np cont cᵗ fc cube L′ lip m mesh is-mesh D =
    joined-limit (grid-network s fin σ loc np cont θ₀ cᵗ fc cube L′ lip m mesh is-mesh D)

module _ {p : ℕ} {Θ : QBS S} (s : Input {p} (λ _ → 0S) (λ _ → 1S) → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
         {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → Input {p} (λ _ → 0S) (λ _ → 1S)) (T : Hom S 𝒳 𝒵)
         (P : C.Pre (XW 𝒳)) (d′ : ℕ) (tω : Input {p} (λ _ → 0S) (λ _ → 1S) → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
         (𝒫 : QBS S) (x₁ x₂ : Pt 𝒫 → Input {p} (λ _ → 0S) (λ _ → 1S))
         (Aᵗ Bᵗ : Fin n → SgT 𝒫) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i))
         (Q : C.Pre (XW 𝒫)) where

  hat-net-final : HatNetFinal s fin θs α sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q
  hat-net-final L′ lip m mesh is-mesh =
    joined-net s fin θs α relu sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q
      (hat-network s fin L′ lip m mesh is-mesh)
