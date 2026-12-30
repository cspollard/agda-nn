{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- When does training end to end beat PAIRS?  Goal 3 (the statements are in
-- Stats.Pairs.RivalsStatements).
--
--   rivals   star ≤ best r as a head on the embedder of run r is a head on some
--            embedder; then remains, end-to-end, mean-order and chance of
--            UAT.Pairs.Rivals
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Rivals (lem₁ : LEM₁) where

open import Data.Product.Base using (_,_; proj₁; proj₂)
open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open SFinite (lemOf lem₁) using (XW; TQ; module C)
open SignedTest lem₁ using (SgT; FinT)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import UAT.Pairs.Rivals F L using (remains; end-to-end; mean-order; chance)
open import Stats.Pairs.RivalsStatements lem₁ using (Rivals)

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  rivals : Rivals {Θ} {Ψ} {D} π ρ ν s fin
  rivals k N E prods e loss best eN is-best split star is-star H head-H loss₂ eE is-loss₂ split₂ sq-loss sq-eN sq-loss₂ sq-eE =
    star≤ ,
    (λ r → remains (loss₂ r) star (eE r) (proj₁ is-star (H r) (head-H r) (loss₂ r) (proj₁ (is-loss₂ r))) (split₂ r)) ,
    (λ r → end-to-end (loss r) (best r) (eN r) (loss₂ r) star (eE r) (split r) (split₂ r)) ,
    (λ budget → mean-order E loss best eN loss₂ star eE budget (proj₁ sq-loss) (proj₁ sq-eN) (proj₁ sq-eE) split split₂ star≤) ,
    chance E prods loss loss₂ sq-loss sq-loss₂
    where
    -- a head on the embedder of run r is a head on some embedder
    star≤ = λ r → proj₂ (is-best r) star (λ U head-U → proj₁ is-star U (e r , head-U))
