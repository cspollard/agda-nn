{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The inputs of a network as data: a box [ a , b ] of Sgᵖ, and a function
-- on points as an embedder of them.  The same as Input and embed of
-- Stats.Pairs.Network, word for word, in a module of their own because
-- that one brings in the exact PAIRS theorem and its heap.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Inputs (lem₁ : LEM₁) where

open import Data.Fin.Base using (toℕ)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; proj₁)

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; signedRing)
open SgLinAlg signedRing using (Vec)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])
open import Stats.Pairs.Coordinates lem₁ using (ext)

InBox : ∀ {k} → Vec k → Vec k → Vec k → Set₁
InBox l u z = ∀ j → z j ∈[ l j , u j ]

Input : ∀ {p} → Vec p → Vec p → Set₁
Input {p} a b = Σ[ v ∈ Vec p ] InBox a b v

embed : ∀ {p} {a b : Vec p} {d} → ((ℕ → Sg) → ℕ → Sg) → Input a b → Vec d
embed φ x j = φ (ext (proj₁ x)) (toℕ j)
