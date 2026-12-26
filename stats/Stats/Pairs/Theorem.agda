{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem (Wehenkel, Kagan, Heinrich and Pollard, 2026): an
-- embedder that is sufficient on sets of size 2 is sufficient on sets
-- of every size.
--
-- The model is an exponential family over a parameter space Θ, with
-- natural parameter η : Θ → Sgᵏ and log-partition A (qbs's
-- ExpFamilyPost); D is a type of data, tstar : D → Sgᵏ the statistic and
-- tω : D → Sgᵐ the embedder.  A prior is any s-finite measure on Θ.
-- The data are independent given θ, and θ is the whole parameter: a
-- nuisance is a part of it, and is not integrated out here.
--
--   SufficientAt N   data sets of size N with equal sums of embeddings
--                    have the same (normalised) posterior, under every
--                    prior
--   pairs-theorem    SufficientAt 2 → ∀ N → SufficientAt N, if
--                      the embeddings are a box with l i < u i,
--                      tstar is uniformly continuous in tω, and Θ, η, A
--                      are finite at every parameter
--   pairs-theorem₂   the same from sufficiency at size 2 under the
--                    priors δ_θ₀ + δ_θ₁ only
--   statistic-affine if moreover η separates vectors (Separates: the
--                    family is minimal), then tstar ≃ M · tω + b
--   embedder-posteriors  and so qbs's PairsTheorem applies: equal
--                    unnormalised posteriors under conjugate priors
--
-- The image of a trained network is in general no box.  But the
-- embeddings need only contain a box, if the data are connected:
--
--   joined-pairs-theorem   the conclusion of pairs-theorem, if
--                      the embeddings contain a box with l i < u i,
--                      tstar is uniformly continuous in tω on the data sent
--                      into the box, and every datum is joined to one of
--                      those by finitely many steps, each moving the
--                      embedding by at most the widths of the box
--   connected-pairs-theorem   the same if any two data are joined by
--                      steps of at most 1/(n+1), for every n
--   box-data-pairs-theorem    the same for data parametrised by a box, on
--                      which the embedder is uniformly continuous, such as
--                      a network on a box of inputs
--   joined-pairs-theorem₂, joined-statistic-affine,
--   joined-embedder-posteriors   as above; pairs-theorem and the others
--                      for a filled box are special cases (no steps needed)
--
-- Excluded middle (lem₁) comes from qbs; the embedder half
-- (UAT.Pairs) is constructive.
--
-- Route.  For two parameters let c = η(θ₀) − η(θ₁).  Equal posteriors
-- say that ⟨c, Σ tstar⟩ agrees (qbs's PosteriorContrast), so sums of two
-- embeddings determine sums of two values of ⟨c, tstar⟩, and by the
-- embedder half (Stats.Pairs.Affine) ⟨c, tstar⟩ is affine in tω.  So
-- equal sums of N embeddings give equal ⟨c, Σ tstar⟩, for all θ₀, θ₁,
-- and that gives equal posteriors under every prior.  Working with one
-- c at a time, Separates is not needed for this, and without it tstar
-- itself need not be affine in tω.  But the continuity hypothesis is on
-- all of tstar: it makes tω determine every coordinate of tstar on the
-- box, also one that no ⟨c, tstar⟩ sees.  So a tω that drops such a
-- coordinate is not covered, though it is sufficient.  By
-- UAT.Exchange.Box the hypothesis can go, except where the conclusion
-- is that tstar is affine (UAT.md, "Next steps", 0 (e)).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Theorem (lem₁ : LEM₁) where

open import Algebra.Bundles using (module CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.PairsTheorem using (module PairsTheorem)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

open Bounded (Lebesgue.A (lemOf lem₁))
  using (Sg; _≃_; _+S_; 0S; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong)
open CommutativeRing signedRing using () renaming (+-identityʳ to +S-identityʳ)
open SgLinAlg signedRing using (Vec; Mat; _≈V_; _·_)
open ExpFamAlg signedRing using (Param; sumV; ·-sumV)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SFinite (lemOf lem₁) using (module C; XW; _≈ᴹ_)
open PairsTheorem lem₁ using (Affine; sum-sufficient; posterior; embedder-sufficient)
open PosteriorContrast lem₁
  using (SamePosterior; Δη; same⇒Δη; Δη⇒same; pairPrior; contrast⇒posterior; posterior⇒contrast)

open import Stats.Pairs.Affine lem₁
  using (FillsBox; ContainsBox; JoinedToBox; ChainConnected; FromBox; DatumContinuous; ContinuousIn; ContinuousOn;
         PairSums; dot-continuous-on; contains⇒affine; fills⇒contains; fills⇒joined; connected⇒joined; from-box⇒connected)

-- A data set of size 2.
two : ∀ {a} {X : Set a} → X → X → Fin 2 → X
two x y zero    = x
two x y (suc _) = y

module _
    {Θ : QBS S} {k : ℕ}
    (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
    {e} {D : Set e} {m : ℕ} (tstar : D → Vec k) (tω : D → Vec m) where

  ----------------------------------------------------------------------
  -- Statements

  private
    CarrierΘ = Setoid.Carrier (QBS.Carrier Θ)

    Prior : Set₁
    Prior = C.Pre (XW Θ)

    Same : ∀ {N} → Prior → (Fin N → D) → (Fin N → D) → Set₁
    Same μ xs ys = SamePosterior {Θ} η A-stat finη finA μ (λ i → tstar (xs i)) (λ i → tstar (ys i))

    EqualSums : ∀ {N} → (Fin N → D) → (Fin N → D) → Set₁
    EqualSums xs ys = sumV (λ i → tω (xs i)) ≈V sumV (λ i → tω (ys i))

    Δ : CarrierΘ → CarrierΘ → Vec k
    Δ = Δη {Θ} η A-stat finη finA

  SufficientAt : ℕ → Set (lsuc 0ℓ ⊔ˡ e)
  SufficientAt N = ∀ (xs ys : Fin N → D) → EqualSums xs ys → ∀ μ → Same μ xs ys

  -- Size 2, and only the priors with two atoms.
  SufficientAt₂ : Set (lsuc 0ℓ ⊔ˡ e)
  SufficientAt₂ = ∀ (xs ys : Fin 2 → D) → EqualSums xs ys → ∀ θ₀ θ₁ → Same (pairPrior {Θ} θ₀ θ₁) xs ys

  -- The differences η(θ₀) − η(θ₁) separate vectors.
  Separates : Set₁
  Separates = ∀ (v w : Vec k) → (∀ θ₀ θ₁ → Δ θ₀ θ₁ · v ≃ Δ θ₀ θ₁ · w) → v ≈V w

  ----------------------------------------------------------------------
  -- Proofs

  private
    sum-two : ∀ {n} (t : D → Vec n) x y j → sumV (λ i → t (two x y i)) j ≃ t x j +S t y j
    sum-two t x y j = +S-cong (≃-refl {t x j}) (+S-identityʳ (t y j))

    -- Sums of two embeddings determine ⟨c, tstar x + tstar y⟩.
    pair-contrast : SufficientAt₂ → ∀ x₁ x₂ x₁′ x₂′ → (∀ i → tω x₁ i +S tω x₂ i ≃ tω x₁′ i +S tω x₂′ i) →
      ∀ θ₀ θ₁ → Δ θ₀ θ₁ · sumV (λ i → tstar (two x₁ x₂ i)) ≃ Δ θ₀ θ₁ · sumV (λ i → tstar (two x₁′ x₂′ i))
    pair-contrast suff x₁ x₂ x₁′ x₂′ same = same⇒Δη {Θ} η A-stat finη finA t t′
      (posterior⇒contrast {Θ} η A-stat finη finA t t′ (suff (two x₁ x₂) (two x₁′ x₂′) equal))
      where
      t t′ : Fin 2 → Vec k
      t i = tstar (two x₁ x₂ i)
      t′ i = tstar (two x₁′ x₂′ i)

      equal : EqualSums (two x₁ x₂) (two x₁′ x₂′)
      equal j = ≃-trans (sum-two tω x₁ x₂ j) (≃-trans (same j) (≃-sym (sum-two tω x₁′ x₂′ j)))

    -- The values of ⟨c, tstar⟩, as vectors of length 1.
    along : Vec k → D → Vec 1
    along c x _ = c · tstar x

    along-sum : ∀ c {N} (xs : Fin N → D) j → c · sumV (λ i → tstar (xs i)) ≃ sumV (λ i → along c (xs i)) j
    along-sum c xs j = ·-sumV c (λ i → tstar (xs i))

    along-pairs : SufficientAt₂ → ∀ θ₀ θ₁ → PairSums tω (along (Δ θ₀ θ₁))
    along-pairs suff θ₀ θ₁ x₁ x₂ x₁′ x₂′ same j =
      ≃-trans (≃-sym (sum-two (along c) x₁ x₂ j))
      (≃-trans (≃-sym (along-sum c (two x₁ x₂) j))
      (≃-trans (pair-contrast suff x₁ x₂ x₁′ x₂′ same θ₀ θ₁)
      (≃-trans (along-sum c (two x₁′ x₂′) j) (sum-two (along c) x₁′ x₂′ j))))
      where c = Δ θ₀ θ₁

  -- The embeddings contain a box, and every datum is joined to it.
  module _ {l u : Vec m} (l<u : ∀ i → l i <S u i) (box : ContainsBox tω l u) (joined : JoinedToBox tω l u)
           {ω : ℕ → ℕ} (cont : ContinuousOn tω l u tstar ω) where

    joined-pairs-theorem₂ : SufficientAt₂ → ∀ N → SufficientAt N
    joined-pairs-theorem₂ suff N xs ys equal = contrast⇒posterior {Θ} η A-stat finη finA t t′
      (Δη⇒same {Θ} η A-stat finη finA t t′ contrast)
      where
      t t′ : Fin N → Vec k
      t i = tstar (xs i)
      t′ i = tstar (ys i)

      contrast : ∀ θ₀ θ₁ → Δ θ₀ θ₁ · sumV t ≃ Δ θ₀ θ₁ · sumV t′
      contrast θ₀ θ₁ = ≃-trans (along-sum c xs zero) (≃-trans
        (sum-sufficient (along c) tω (proj₁ aff) (proj₁ (proj₂ aff)) (proj₂ (proj₂ aff)) xs ys equal zero)
        (≃-sym (along-sum c ys zero)))
        where
        c = Δ θ₀ θ₁
        aff = contains⇒affine tω l<u box joined (along c) (proj₂ (dot-continuous-on tω tstar cont c)) (along-pairs suff θ₀ θ₁)

    joined-pairs-theorem : SufficientAt 2 → ∀ N → SufficientAt N
    joined-pairs-theorem suff = joined-pairs-theorem₂ (λ xs ys equal θ₀ θ₁ → suff xs ys equal (pairPrior {Θ} θ₀ θ₁))

    -- For a minimal family the statistic itself is affine in the embedding.
    joined-statistic-affine : Separates → SufficientAt₂ → Σ[ M ∈ Mat k m ] Σ[ b ∈ Vec k ] Affine tstar tω M b
    joined-statistic-affine sep suff = contains⇒affine tω l<u box joined tstar cont (λ x₁ x₂ x₁′ x₂′ same j →
      ≃-trans (≃-sym (sum-two tstar x₁ x₂ j)) (≃-trans
        (sep _ _ (pair-contrast suff x₁ x₂ x₁′ x₂′ same) j)
        (sum-two tstar x₁′ x₂′ j)))

    -- Then the unnormalised posteriors agree too, here for conjugate priors.
    joined-embedder-posteriors : Separates → SufficientAt₂ → ∀ (μ : C.Pre (XW Θ)) {N} (p : Param k) (xs ys : Fin N → D) →
      sumV (λ i → tω (xs i)) ≈V sumV (λ i → tω (ys i)) →
      _≈ᴹ_ {Θ} (posterior {Θ} μ η A-stat finη finA p (λ i → tstar (xs i)))
               (posterior {Θ} μ η A-stat finη finA p (λ i → tstar (ys i)))
    joined-embedder-posteriors sep suff μ = embedder-sufficient {Θ} μ η A-stat finη finA tstar tω
      (proj₁ aff) (proj₁ (proj₂ aff)) (proj₂ (proj₂ aff))
      where aff = joined-statistic-affine sep suff

  -- Any two data are joined by small steps.
  connected-pairs-theorem : ∀ {l u : Vec m} → (∀ i → l i <S u i) → ContainsBox tω l u → ChainConnected tω →
    ∀ {ω} → ContinuousOn tω l u tstar ω → SufficientAt 2 → ∀ N → SufficientAt N
  connected-pairs-theorem l<u box conn = joined-pairs-theorem l<u box (connected⇒joined tω l<u box conn)

  -- The data are parametrised by a box, on which the embedder is
  -- uniformly continuous.
  box-data-pairs-theorem : ∀ {l u : Vec m} → (∀ i → l i <S u i) → ContainsBox tω l u →
    ∀ {p} {a b : Vec p} (data-box : FromBox tω a b) {ω′} → DatumContinuous tω data-box ω′ →
    ∀ {ω} → ContinuousOn tω l u tstar ω → SufficientAt 2 → ∀ N → SufficientAt N
  box-data-pairs-theorem l<u box data-box est =
    connected-pairs-theorem l<u box (from-box⇒connected tω data-box est)

  -- The embeddings are a box.
  module _ {l u : Vec m} (l<u : ∀ i → l i <S u i) (box : FillsBox tω l u)
           {ω : ℕ → ℕ} (cont : ContinuousIn tω tstar ω) where

    private
      contained : ContainsBox tω l u
      contained = fills⇒contains tω box

      joined : JoinedToBox tω l u
      joined = fills⇒joined tω box

      cont-on : ContinuousOn tω l u tstar ω
      cont-on n x x′ _ _ = cont n x x′

    pairs-theorem₂ : SufficientAt₂ → ∀ N → SufficientAt N
    pairs-theorem₂ = joined-pairs-theorem₂ l<u contained joined cont-on

    pairs-theorem : SufficientAt 2 → ∀ N → SufficientAt N
    pairs-theorem = joined-pairs-theorem l<u contained joined cont-on

    statistic-affine : Separates → SufficientAt₂ → Σ[ M ∈ Mat k m ] Σ[ b ∈ Vec k ] Affine tstar tω M b
    statistic-affine = joined-statistic-affine l<u contained joined cont-on

    embedder-posteriors : Separates → SufficientAt₂ → ∀ (μ : C.Pre (XW Θ)) {N} (p : Param k) (xs ys : Fin N → D) →
      sumV (λ i → tω (xs i)) ≈V sumV (λ i → tω (ys i)) →
      _≈ᴹ_ {Θ} (posterior {Θ} μ η A-stat finη finA p (λ i → tstar (xs i)))
               (posterior {Θ} μ η A-stat finη finA p (λ i → tstar (ys i)))
    embedder-posteriors = joined-embedder-posteriors l<u contained joined cont-on
