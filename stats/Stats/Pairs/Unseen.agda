{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An example of the PAIRS theorem whose statistic is not continuous in
-- the embedding.  The data are the pairs (x₁, x₂) in the square
-- [ −1 , 1 ]², the statistic is the datum itself and the embedder keeps
-- x₁ only.  The family has the natural parameter (θ, 0), so no
-- posterior sees x₂, and the embedder is sufficient.  This is so for
-- every parameter space Θ, finite θ and finite log-partition.
--
--   unseen-sufficient      sufficient on sets of size 2, directly
--   unseen-theorem         so at every size, by pairs-theorem
--   unseen-discontinuous   the statistic is not uniformly continuous in
--                          the embedding on any box with l < u that the
--                          embeddings contain, with any modulus: two data
--                          have equal x₁, and x₂ = 0 and 1
--
-- So a hypothesis of continuity of the statistic in the embedding
-- excludes this example.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Unseen (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Core using (Op₁; Op₂)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary.Negation.Core using (¬_)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

------------------------------------------------------------------------
-- The arithmetic, over an abstract field (at the signed values the ring
-- solver would compare cuts)

private
  module Arithmetic
    {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
    {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
    (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
    (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

    open IsOrderedHeytingField F
    open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
    open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
    open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-upper)
    open import Data.Real.Abstract.Field.Properties F using (-‿anti-<; +-mono-≤-≤; +-mono-≤)

    private
      CR : CommutativeRing a ℓ
      CR = record { isCommutativeRing = isCommutativeRing }

    open import Data.Real.Abstract.Solver.Ring CR

    -1<0 : (- 1#) < 0#
    -1<0 = <-respʳ-≈ (solve 0 (:- con (+ 0) := con (+ 0)) refl) (-‿anti-< 0<1)

    -1<1 : (- 1#) < 1#
    -1<1 = <-trans -1<0 0<1

    0∈ : 0# ∈[ - 1# , 1# ]
    0∈ = mk∈ (<⇒≤ -1<0) (<⇒≤ 0<1)

    1∈ : 1# ∈[ - 1# , 1# ]
    1∈ = mk∈ (<⇒≤ -1<1) ≤-refl

    -- 0 and 1 are further apart than 1/2.
    apart : ∣ 0# + (- 1#) ∣ ≤ 1/[1+ 1 ] → ⊥
    apart close = one≤0 0<1
      where
      ½ : A
      ½ = 1/[1+ 1 ]

      1≤½ : 1# ≤ ½
      1≤½ = ≤-respˡ-≈ (solve 1 (λ e → :- (con (+ 0) :+ (:- e)) := e) refl 1#) (∣∣≤-upper close)

      two≤one : (1# + 1#) ≤ 1#
      two≤one = ≤-respʳ-≈ (trans (solve 1 (λ t → t :+ t := (con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* t) refl ½)
                                 (1/[1+]-inverse 1))
                          (+-mono-≤-≤ 1≤½ 1≤½)

      one≤0 : 1# ≤ 0#
      one≤0 = ≤-respˡ-≈ (solve 1 (λ e → (e :+ e) :+ (:- e) := e) refl 1#)
                (≤-respʳ-≈ (-‿inverseʳ 1#) (+-mono-≤ (- 1#) two≤one))

------------------------------------------------------------------------
-- The example

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁))
  using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong; *S-cong)
open CommutativeRing signedRing using (zeroˡ; -‿inverseʳ)
open SgLinAlg signedRing using (Vec; _·_)
open ExpFamAlg signedRing using (sumV)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs; constT; FinT-constT)
open PosteriorContrast lem₁ using (Δη; ηAt; Δη⇒same; contrast⇒posterior)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to Fˢ; isPseudoOrderedLattice to Lˢ)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField Fˢ using (<⇒≤; ≤-respˡ-≈; ≤-respʳ-≈; ≤-refl)
open import Data.Real.Abstract.Derivative.Base Fˢ Lˢ using (_∈[_,_]; mk∈; module _∈[_,_])
open import Data.Real.Abstract.Field.Abs Fˢ Lˢ using (≈0⇒∣∣≤)
open import Data.Real.Abstract.Field.Modulus Fˢ using (0≤1/[1+])

open import Stats.Pairs.Affine lem₁ using (InBox; ContainsBox; FillsBox; ContinuousOn; _≤1/_)
open import Stats.Pairs.Example lem₁ using (clamp; clamp-in; clamp-fixes)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt; pairs-theorem)

private
  module Ar = Arithmetic Fˢ Lˢ

-- The square [ −1 , 1 ]² of data and the interval [ −1 , 1 ] of
-- embeddings.
lo₂ hi₂ : Vec 2
lo₂ _ = -S 1S
hi₂ _ = 1S

lo₁ hi₁ : Vec 1
lo₁ _ = -S 1S
hi₁ _ = 1S

Square : Set (lsuc 0ℓ)
Square = Σ[ v ∈ Vec 2 ] InBox lo₂ hi₂ v

-- The statistic is the datum, the embedder its first coordinate.
both : Square → Vec 2
both (v , _) = v

first : Square → Vec 1
first (v , _) _ = v zero

module _ {Θ : QBS S} (θ : SgT Θ) (finθ : FinT θ) (A-stat : SgT Θ) (finA : FinT A-stat) where

  -- The natural parameter (θ, 0).
  η : Fin 2 → SgT Θ
  η zero    = θ
  η (suc _) = constT 0S

  finη : FinTs η
  finη zero    = finθ
  finη (suc _) = FinT-constT 0S

  ----------------------------------------------------------------------
  -- Statements

  UnseenSufficient : Set (lsuc 0ℓ)
  UnseenSufficient = SufficientAt {Θ} η A-stat finη finA both first 2

  UnseenTheorem : Set (lsuc 0ℓ)
  UnseenTheorem = ∀ N → SufficientAt {Θ} η A-stat finη finA both first N

  -- It does not mention the family.
  UnseenDiscontinuous : Set (lsuc 0ℓ)
  UnseenDiscontinuous = ∀ (l u : Vec 1) → (∀ i → l i <S u i) → ContainsBox first l u →
    ∀ ω → ¬ ContinuousOn first l u both ω

  ----------------------------------------------------------------------
  -- Proofs

  -- The contrast of two parameters does not see the second coordinate.
  unseen-sufficient : UnseenSufficient
  unseen-sufficient xs ys equal = contrast⇒posterior {Θ} η A-stat finη finA t t′
    (Δη⇒same {Θ} η A-stat finη finA t t′ contrast)
    where
    t t′ : Fin 2 → Vec 2
    t i = both (xs i)
    t′ i = both (ys i)

    contrast : ∀ θ₀ θ₁ → Δη {Θ} η A-stat finη finA θ₀ θ₁ · sumV t ≃ Δη {Θ} η A-stat finη finA θ₀ θ₁ · sumV t′
    contrast θ₀ θ₁ = +S-cong (*S-cong (≃-refl {Δ zero}) (equal zero))
                             (+S-cong (≃-trans (vanishes (sumV t (suc zero))) (≃-sym (vanishes (sumV t′ (suc zero)))))
                                      (≃-refl {0S}))
      where
      Δ = Δη {Θ} η A-stat finη finA θ₀ θ₁

      -- η₂ is constant.
      vanishes : ∀ x → Δ (suc zero) *S x ≃ 0S
      vanishes x = ≃-trans (*S-cong (-‿inverseʳ (ηAt {Θ} η A-stat finη finA θ₀ (suc zero))) (≃-refl {x})) (zeroˡ x)

  private
    -- The image of first is [ −1 , 1 ].  Off it the section must still
    -- give a datum, hence the clamp.
    fills : FillsBox first lo₁ hi₁
    fills = record { in-box = λ x _ → proj₂ x zero ; section = section ; attains = attains }
      where
      1< = λ (_ : Fin 2) → Ar.-1<1

      section : Vec 1 → Square
      section y = clamp lo₂ hi₂ 1< (λ _ → y zero) , clamp-in lo₂ hi₂ 1< (λ _ → y zero)

      attains : ∀ y → InBox lo₁ hi₁ y → ∀ i → first (section y) i ≃ y i
      attains y y∈ zero = clamp-fixes lo₂ hi₂ 1< (λ _ → y zero) (λ _ → y∈ zero) zero

  unseen-theorem : UnseenTheorem
  unseen-theorem = pairs-theorem {Θ} η A-stat finη finA both first {lo₁} {hi₁} (λ _ → Ar.-1<1) fills unseen-sufficient

  unseen-discontinuous : UnseenDiscontinuous
  unseen-discontinuous l u l<u box ω cont =
    Ar.apart (cont 1 zeroth oneth (embedded 0S Ar.0∈) (embedded 1S Ar.1∈) close (suc zero))
    where
    open ContainsBox box

    corner : InBox l u l
    corner i = mk∈ ≤-refl (<⇒≤ (l<u i))

    -- The datum whose embedding is the corner l gives x₁.
    t : Sg
    t = proj₁ (section l) zero

    values : Sg → Vec 2
    values x₂ zero    = t
    values x₂ (suc _) = x₂

    values-in : ∀ x₂ → x₂ ∈[ -S 1S , 1S ] → InBox lo₂ hi₂ (values x₂)
    values-in x₂ x₂∈ zero    = proj₂ (section l) zero
    values-in x₂ x₂∈ (suc _) = x₂∈

    zeroth oneth : Square
    zeroth = values 0S , values-in 0S Ar.0∈
    oneth  = values 1S , values-in 1S Ar.1∈

    -- Its embedding is t, whatever x₂ is.
    embedded : ∀ x₂ x₂∈ → InBox l u (first (values x₂ , values-in x₂ x₂∈))
    embedded x₂ x₂∈ zero = mk∈ (≤-respʳ-≈ (≃-sym (attains l corner zero)) ≤-refl)
                               (≤-respˡ-≈ (≃-sym (attains l corner zero)) (<⇒≤ (l<u zero)))

    close : ∀ i → (first zeroth i +S -S first oneth i) ≤1/ ω 1
    close _ = ≈0⇒∣∣≤ (-‿inverseʳ t) (0≤1/[1+] (ω 1))
