{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hypotheses of HatNetwork (Stats.Pairs.NetworkRatesStatements) can
-- be met, by a log-likelihood that depends on the datum and on the
-- parameter.
--
-- Data x in [0, 1] (p = 1), two parameters, and s x true = 0,
-- s x false = x.  So s is 1-Lipschitz in the datum.
--
--   at-true, at-false   the two values of s
--   lipschitz           LipschitzD with L = 1
--   posteriors          for every m, a ReLU network of depth 2 with
--                       (2 + m)¹ outputs, and one head of its pools, with
--                       KL at most (N / (1 + m))² for every number N of
--                       data and every prior with positive, bounded
--                       evidence
--
-- What it does not show.  s is not a normalised log-likelihood: no law on
-- the data is given, and the posteriors are those of the weights e^{Σ s}.
-- It is linear in x, so the hats are not needed for it: the pool Σ x is
-- already sufficient, with one output and no error.  Nothing is said about
-- GridNetwork, nor about HatNetRates and HatNetFinal, whose further
-- hypotheses on the embedder tω and its training are not met here.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NetworkRatesExample (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.GridStatements using (module GridStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (0#) renaming (refl to ≈refl)
open Bounded A using (Sg; _≃_; _+S_; _*S_; 0S; 1S; finite; mk≃; signedRing)
open Sg
open SubSemiring finite using (Is-0)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ)
open SignedTest lem₁ using (SgT; FinT)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-resp; ≤S-stable; ≤S⇒≯S)
open EmbeddingSizeStatements lem₁ using (at)
open GridStatements lem₁ using (Mesh; LipschitzD)
open BoolOn S using (BoolQ; trueQ; falseQ; ifQ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; <⇒≤; 0<1; ≤-refl; ≤-respˡ-≈; +-identityˡ; +-identityʳ; *-identityˡ)
  renaming (refl to refl-S; sym to sym-S; trans to trans-S; +-cong to +S-cong)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ)
open import Data.Real.Abstract.Field.Abs F L using (0≤*0≤)

open import UAT.Net.Shallow F L using (relu)
open import UAT.Pairs.NetworkAlgebra F L using (Σ-const)

open import Stats.Pairs.Coordinates lem₁ using (Σ-fin)
open import Stats.Pairs.Inputs lem₁ using (Input)
open import Stats.Pairs.NetworkRatesStatements lem₁
open import Stats.Pairs.NetworkGrid lem₁ using (separated-posteriors)
open import Stats.Pairs.NetworkHats lem₁ using (hat-network)

Datum : Set₁
Datum = Input {1} (λ _ → 0S) (λ _ → 1S)

s : Datum → SgT BoolQ
s x = ifQ {WQ} 0# (pos (proj₁ x zero)) , ifQ {WQ} 0# (neg (proj₁ x zero))

fin : ∀ x → FinT (s x)
fin x (inj₁ _) = Is-0 , Is-0
fin x (inj₂ _) = pos-fin (proj₁ x zero) , neg-fin (proj₁ x zero)

at-true : ∀ x → at s fin x trueQ ≃ 0S
at-true x = mk≃ 0# Is-0 ≈refl

at-false : ∀ x → at s fin x falseQ ≃ proj₁ x zero
at-false x = mk≃ 0# Is-0 ≈refl

private
  0≤1 : 0S ≤ 1S
  0≤1 = <⇒≤ 0<1

lipschitz : LipschitzD {Θ = BoolQ} s fin proj₁ 1S
lipschitz x y e 0≤e close (inj₁ _) = le , le
  where
  0≤Le : 0S ≤ (1S *S e)
  0≤Le = 0≤*0≤ 0≤1 (≤S⇒≯S 0≤e)

  le : 0S ≤S 0S +S (1S *S e)
  le = ≤S-stable (≤-respˡ-≈ (+-identityʳ 0S) (+-mono-≤ˡ 0S 0≤Le))
lipschitz x y e 0≤e close (inj₂ _) =
  ≤S-resp (sym-S (at-false x)) (sym-S (+S-cong (at-false y) (*-identityˡ e))) (proj₁ (close zero)) ,
  ≤S-resp (sym-S (at-false y)) (sym-S (+S-cong (at-false x) (*-identityˡ e))) (proj₂ (close zero))

mesh : ∀ m → Mesh m 1/[1+ m ]
mesh m = trans-S (sym-S (Σ-fin (suc m) (λ _ → 1/[1+ m ]))) (trans-S (Σ-const (suc m) 1/[1+ m ]) (1/[1+]-inverse m))

posteriors : ∀ m → NetPosteriors {Θ = BoolQ} s fin relu 2 (suc (suc m) ^ 1) (1S *S 1/[1+ m ])
posteriors m = separated-posteriors s fin relu 2 (suc (suc m) ^ 1) (1S *S 1/[1+ m ])
  (hat-network s fin 1S lipschitz m 1/[1+ m ] (mesh m))
