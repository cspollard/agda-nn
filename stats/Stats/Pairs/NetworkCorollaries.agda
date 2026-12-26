{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The corollaries of Stats.Pairs.Corollaries for deep networks.  Each
-- proof has the type of the same name in Stats.Pairs.CorollaryStatements:
--
--   network-regular   a network with a PairsBox, as jacobian-pairs,
--                     regular-pairs, nonconstant-pairs, continuous-pairs,
--                     logistic-pairs and relu-pairs give, is Regular
--   network-one-size-one-prior   so if it is sufficient at one size M ≥ 2
--                     under one proper prior, it is sufficient at every size
--                     under every prior, and for a minimal family the
--                     statistic is affine in its output
--
-- Route: a network is uniformly continuous on the box of inputs, so any two
-- inputs are joined by small steps (from-box⇒connected).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NetworkCorollaries (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; signedRing)
open SgLinAlg signedRing using (Vec)

open import QBS.Reals.SignedInstance using (module SignedInstance)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Continuity F L using (network-uc)
open import UAT.Net.Deep F L using (Deep)

open import Stats.Pairs.Affine lem₁ using (connected⇒joined; from-box⇒connected)
open import Stats.Pairs.CorollaryStatements lem₁
open import Stats.Pairs.Corollaries lem₁ using (one-size-one-prior)
open import Stats.Pairs.Coordinates lem₁ using (ext)
open import Stats.Pairs.Network lem₁ using (Input; embed; inputs-from-box; inputs-continuous)

module _ {p D d : ℕ} (N : Deep p D d) {a b : Vec p} (σ : Sg → Sg) where

  network-regular : NetworkRegular N {a} {b} σ
  network-regular uc (l , u , l<u , contains , _) tstar {ω} cont =
    l , u , l<u , contains , connected⇒joined net l<u contains connected , ω , cont
    where
    net : Input a b → Vec d
    net = embed ⟦ N ⟧ᵈ⟨ σ ⟩

    net-uc = network-uc isArchimedean uc N (ext a) (ext b)

    connected = from-box⇒connected net (inputs-from-box net-uc) (inputs-continuous net-uc)

  network-one-size-one-prior : NetworkOneSizeOnePrior N {a} {b} σ
  network-one-size-one-prior uc box {Θ} η A-stat finη finA tstar cont 2≤M μ proper suff =
    one-size-one-prior {Θ} η A-stat finη finA tstar (embed ⟦ N ⟧ᵈ⟨ σ ⟩)
      (network-regular uc box tstar cont) 2≤M μ proper suff
