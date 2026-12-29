{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The atoms of UAT.Pairs.AtomField at qbs's signed values, as one
-- abstract record, so that no check unfolds the fractions: 0, 1/4, 3/4 and
-- points over 3ⁿ⁺¹, in [0, 1] and dense there, with sums of two that
-- determine the pair.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.MeasurableFailAtoms (lem₁ : LEM₁) where

open import QBS.Reals.SignedInstance using (module SignedInstance)

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
import UAT.Pairs.AtomField F L as Field

abstract
  atoms : Field.Atoms
  atoms = Field.atoms

open Field.Atoms atoms public
  renaming (point to atom; point-bounds to atom-bounds; point-sums to atom-sums; point-inj to atom-inj;
            point-dense to atom-dense; point-thirds to thirds; point-thirds-squares to thirds-squares)
