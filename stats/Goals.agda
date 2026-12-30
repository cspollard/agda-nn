{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The goals: the ONE module that is not --safe (docs/STYLE.md, "Goals").
--
-- Postulates here are what is not proved yet; nothing else is assumed.  Each main goal
-- is PROVED here from them, so Agda checks that the plan is complete.  When a part is
-- proved in the safe library, its postulate becomes an import.  When a part is split, its
-- postulate becomes a proof from smaller ones.  No safe module can import this one.
-- Check it with `make goals`.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁)

module Goals (lem₁ : LEM₁) where

------------------------------------------------------------------------
-- Goal 1, quality, for real likelihoods: reached, with no postulate left

open import Stats.Pairs.QualityKL lem₁ public using (quality-kl)

------------------------------------------------------------------------
-- Goal 2, the mean and the variance of the loss over training runs (UAT.md, B31e and f),
-- and goal 3, when the rivals of PAIRS are better (B32), are not stated in Agda yet.
