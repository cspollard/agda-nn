{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The quality of PAIRS, for real likelihoods with a hidden nuisance: the goal of
-- UAT.md, B31, in terms of the KL divergence of qbs.  Statements only; the
-- main theorem is Stats.Pairs.QualityKL.
--
-- As in Stats.Pairs.HeadAtNStatements, everything is about joint laws of (θ , data),
-- with ψ integrated out, so a mean over data sets is one KL divergence.
--
--   Loss P H k   KL (P ‖ H) ≤ k
--   ExcessKL     e is what a head loses above every head of a class
--   Represents   E is the expectation of the measure P: what connects this file to
--                UAT.Pairs.FeatureStatements, which knows no measures
--   Exists, ProductsOf, KLWithin, WithinKL
--                there is one; products of square integrable functions are integrable;
--                and Loss is the same as Within (the Gibbs variational inequality)
--   Head n e H   H is the law of a head at size n on the embedder e: its density by the
--                prior is a function of θ and of the pool of e's outputs only
--   Iid          each block of M data, with θ, has the law of size M
--   Floor        an embedder within ε per datum has a head with a loss of at most n ε²
--   Quality      k outputs, trained at M, the embedder frozen, a new head at N = B · M:
--                KL (truth ‖ H) ≤ S + ½ (√mismatch + √(2λ (M ε² + e_φ)) + √gap)² + e_N
--                (p, q, r bound the roots; the terms are defined in FeatureStatements)
--
-- NOT claimed: that mismatch, gap, S or an error of training is small.  A head that
-- does not dominate the truth has an infinite loss, and is left out of the classes.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.QualityStatements (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_)
open Bounded A using (Sg; _≃_; _+S_; _*S_; 0S; 1S; signedRing)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ)
open SFinite (lemOf lem₁) using (XW; TQ; _≈ᴹ_; module C)
open Entropy lem₁ using (densPre)
open FinProd lem₁ using (ΠQ)
open KLDiv lem₁ using (KLInt; KL)
open SignedExpect lem₁ using (Int; Ex)
open SignedInf lem₁ using (_≤∞_; ι∞)
open SignedOrderTotal lem₁ using (_≤S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open ExpWeight lem₁ using (atSg)
open CondIID lem₁ using (jointM)
open EmbeddingSizeReals lem₁ using (expS)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)

open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.FeatureStatements F L using (Within; Products; Copies; Setting; sq; ½)

open import Stats.Pairs.AverageStatements lem₁ using (poolN)
open import Stats.Pairs.HeadAtNStatements lem₁ using (IsDensity; Mass₁; Xs; truth; apart)
open import Stats.Pairs.NearCases lem₁ using (Near)
open import Stats.Pairs.NearLinearStatements lem₁ using (values; p; Proper)

------------------------------------------------------------------------
-- Losses, and expectations of measures

module _ {Y : QBS S} where

  Dominated : C.Pre (XW Y) → C.Pre (XW Y) → Set₁
  Dominated P H = Σ[ t ∈ Hom S Y WQ ] (IsDensity {Y} P H t × KLInt {Y} H t)

  Loss : C.Pre (XW Y) → C.Pre (XW Y) → Sg → Set₁
  Loss P H k = Σ[ t ∈ Hom S Y WQ ] (IsDensity {Y} P H t × (Σ[ i ∈ KLInt {Y} H t ] (KL {Y} H t i ≤∞ ι∞ k)))

  ExcessKL : C.Pre (XW Y) → (C.Pre (XW Y) → Set₁) → C.Pre (XW Y) → Sg → Set₁
  ExcessKL P Heads H e = ∀ U → Heads U → ∀ k → Loss P U k → Loss P H (k +S e)

  record Represents (P : C.Pre (XW Y)) (E : Expectation (Pt Y)) : Set₁ where
    field
      into : ∀ (f : SgT Y) (fin : FinT f) (i : Int {Y} P f) →
        Expectation.Ok E (atSg f fin) × (Expectation.mean E (atSg f fin) ≃ Ex {Y} P f i)
      only : ∀ g → Expectation.Ok E g →
        Σ[ f ∈ SgT Y ] Σ[ fin ∈ FinT f ] (Int {Y} P f × (∀ y → atSg f fin y ≃ g y))

  Exists ProductsOf KLWithin WithinKL : Set _
  Exists     = ∀ P → Mass₁ {Y} P → Σ[ E ∈ Expectation (Pt Y) ] Represents P E
  ProductsOf = ∀ P → Mass₁ {Y} P → ∀ E → Represents P E → Products E
  KLWithin   = ∀ P Q → Mass₁ {Y} P → Mass₁ {Y} Q → ∀ E E′ → Represents P E → Represents Q E′ →
    ∀ k → Loss P Q k → Within expS E E′ k
  WithinKL   = ∀ P Q → Mass₁ {Y} P → Mass₁ {Y} Q → ∀ E E′ → Represents P E → Represents Q E′ →
    Dominated P Q → ∀ k → Within expS E E′ k → Loss P Q k

------------------------------------------------------------------------
-- The blocks of a data set

module _ {D : QBS S} where

  private
    Data : ℕ → Set₁
    Data n = Pt (ΠQ n (λ _ → D))

  take : ∀ m n → Data (m +ℕ n) → Data m
  take zero    n _        = tt
  take (suc m) n (x , xs) = x , take m n xs

  drop : ∀ m n → Data (m +ℕ n) → Data n
  drop zero    n xs       = xs
  drop (suc m) n (_ , xs) = drop m n xs

  block : ∀ B M → Fin B → Data (B *ℕ M) → Data M
  block (suc B) M zero    xs = take M (B *ℕ M) xs
  block (suc B) M (suc b) xs = block B M b (drop M (B *ℕ M) xs)

------------------------------------------------------------------------
-- PAIRS.  π is the prior of θ, ρ that of ψ given θ, s the log-likelihood of a datum

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    Φ : QBS S
    Φ = _×Q_ S Θ Ψ

    prior : C.Pre (XW Φ)
    prior = jointM {Θ} {Ψ} π ρ

  Good : Set₁
  Good = Proper {Φ} {D} prior ν s fin

  -- (θ , n data), and the law of the truth
  At : ℕ → QBS S
  At n = _×Q_ S Θ (Xs {Θ} {Ψ} {D} π ρ ν s fin n)

  law : ∀ n → C.Pre (XW (At n))
  law = truth {Θ} {Ψ} {D} π ρ ν s fin

  record Embedder (k : ℕ) : Set₁ where
    field
      φ      : Fin k → SgT D
      finite : FinTs φ

  pool : ∀ {k} → Embedder k → ∀ n → Pt (Xs {Θ} {Ψ} {D} π ρ ν s fin n) → Fin k → Sg
  pool e n = poolN {Φ} {D} prior ν (p {Φ} {D} prior ν s fin) s fin (values {D} (Embedder.φ e) (Embedder.finite e)) n

  Head : ∀ {k} n → Embedder k → C.Pre (XW (At n)) → Set₁
  Head n e H = Σ[ h ∈ Hom S (At n) WQ ] (
    _≈ᴹ_ {At n} H (densPre {At n} (apart {Θ} {Ψ} {D} π ρ ν s fin n) h) ×
    (∀ θ xs ys → (∀ j → pool e n xs j ≃ pool e n ys j) → (map h ⟨$⟩ (θ , xs)) ≈ (map h ⟨$⟩ (θ , ys))) ×
    Mass₁ {At n} H × Dominated {At n} (law n) H)

  -- on any embedder with k outputs
  AnyHead : ℕ → ∀ n → C.Pre (XW (At n)) → Set₁
  AnyHead k n H = Σ[ e ∈ Embedder k ] Head n e H

  LawMass : Set₁
  LawMass = Good → ∀ n → Mass₁ {At n} (law n)

  Iid : Set _
  Iid = Good → ∀ B M E₁ Eᴮ → Represents {At M} (law M) E₁ → Represents {At (B *ℕ M)} (law (B *ℕ M)) Eᴮ →
    Copies E₁ Eᴮ (block {D} B M)

  Floor : Set _
  Floor = Good → ∀ {k} (e : Embedder k) ε → (ε +S ε) ≤S 1S →
    Near {Φ} {D} prior ν s fin (Embedder.φ e) (Embedder.finite e) ε →
    ∀ n → Σ[ Q ∈ C.Pre (XW (At n)) ] (Head n e Q × Loss {At n} (law n) Q (scaleA n (ε *S ε)))

  Quality : Set _
  Quality = Good → ∀ {k} B M t → (t *S fromℕ B) ≃ 1S → let N = B *ℕ M in
    -- what k outputs can do
    ∀ (e₀ : Embedder k) ε → (ε +S ε) ≤S 1S → Near {Φ} {D} prior ν s fin (Embedder.φ e₀) (Embedder.finite e₀) ε →
    -- the trained embedder e with its best head Q at M; the head H trained on it at N
    ∀ (e : Embedder k) Q → Head M e Q → ∀ eφ → ExcessKL {At M} (law M) (AnyHead k M) Q eφ →
    ∀ H → Head N e H → ∀ eN → ExcessKL {At N} (law N) (Head N e) H eN →
    -- a head R at N that uses the estimate s, such as a normal one
    ∀ R → Head N e R → ∀ E₁ Eᴮ Eq Er → Represents {At M} (law M) E₁ → Represents {At N} (law N) Eᴮ →
    Represents {At M} Q Eq → Represents {At N} R Er →
    ∀ {m} S₀ λ′ (X : Setting E₁ Eᴮ (block {D} B M) {m} t expS Eq Er S₀ λ′) →
    ∀ p q r → 0S ≤ p → 0S ≤ q → 0S ≤ r → let floor = scaleA M (ε *S ε) in
    Setting.mismatch X ≤ sq p → (λ′ *S ((floor +S eφ) +S (floor +S eφ))) ≤ sq q → Setting.gap X ≤ sq r →
    Loss {At N} (law N) H ((S₀ +S (½ *S sq ((p +S q) +S r))) +S eN)
