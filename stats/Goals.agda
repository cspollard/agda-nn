{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The goals: the ONE module that is not --safe (docs/STYLE.md, "Goals").
--
-- Postulates here are what is not proved yet; nothing else is assumed.  Each main goal
-- is PROVED here from them, so Agda checks that the plan is complete.  When a part is
-- proved in the safe library, its postulate becomes an import.  When a part is split, its
-- postulate becomes a proof from smaller ones.  No safe module can import this one.
-- Check it with `make goals`.  UAT.md, "Goals 2 and 3", has the hand proofs of the parts.
-- No goal is open at present.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Goals (lem₁ : LEM₁) where

------------------------------------------------------------------------
-- Goal 1, quality, for real likelihoods: reached, with no postulate left

open import Stats.Pairs.QualityKL lem₁ public using (quality-kl)

------------------------------------------------------------------------
-- Goal 2: the mean and the variance of the loss over training runs: reached

open import Stats.Pairs.QualityRuns lem₁ public using (quality-runs)

------------------------------------------------------------------------
-- Goal 3: when is training end to end better than PAIRS?  Reached; the parts about costs
-- are in UAT.Pairs.Rivals.

open import Stats.Pairs.Rivals lem₁ public using (rivals)
