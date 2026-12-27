{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Approximate PAIRS for likelihood ratios from training sets of size
-- M ≥ 2m (UAT.md, step B6).  The form of UAT.Pairs.RatioStable for an
-- embedder whose embeddings contain no box but whose sums of m do.
--
-- D is a type of data, Θ of parameters, s θ x the log-likelihood,
-- tω : D → Aᵏ the embedder with k = 1 + d′, θ₀ a reference parameter,
-- ratio θ x = s θ x − s θ₀ x, and m = 1 + m′.
--
--   DefectAt M η    data sets of size M with equal pools have sums of
--                   each ratio within η
--   TrainedAt M η   a head h θ z of the pool z that is within η of the
--                   log-ratio to θ₀ of every data set of size M
--   TupleBox l u    l < u, the sums of m embeddings fill the box, and for
--                   each θ the sums of the ratio are bounded on the tuples
--                   sent into it (the bound may depend on θ)
--
--   head-defects        TrainedAt M η gives DefectAt M (2η)
--   approximate-tuples  DefectAt M η, M ≥ 2m, the box, every tuple joined
--                       to it and the constant tuples in at most J steps:
--                       Conclusions (C_J η / m),
--                       C_J = (2k − 1) + J (4k − 1)
--   trained-tuples      the same from a head within η: C_J (2η) / m
--
-- Conclusions ε is that of UAT.Pairs.RatioStatements: at every size N,
-- equal pools give log-ratios to θ₀ within 2Nε, and one head affine in
-- the pool is within Nε of the true ones.
--
-- Route.  UAT.Pairs.TuplesStable bounds the residual of each ratio; the
-- rest is as in UAT.Pairs.RatioStable.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.TuplesRatio
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec) renaming (replicate to constant)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣-∣≤)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-+; Σ--; Σ-*ˡ; Σ-swap; Σ-const; Σ-bound-const)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.StableStatements F L
  using (steps; Defect; Filled; InBox; residual)
open import UAT.Pairs.StableDefect F L using (affine-defect)
open import UAT.Pairs.RatioStatements F L using (ratio; logRatio; NearTo; NearBetween; AffineHead; Conclusions; Covers; EqualPools)
open import UAT.Pairs.Tuples F L using (tuple-sum)
open import UAT.Pairs.TuplesStable F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

module _ {e t} {D : Set e} {Θ : Set t} (s : Θ → D → A) (d′ : ℕ) (tω : D → Point) (θ₀ : Θ) (m′ : ℕ) where

  private
    d m : ℕ
    d = suc d′
    m = suc m′

    r : Θ → D → A
    r = ratio s d′ tω θ₀

    tsum : Vec D m → Point
    tsum = tuple-sum d tω m

  ----------------------------------------------------------------------
  -- Statements

  DefectAt : ℕ → A → Set (ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
  DefectAt M η = ∀ θ → Defect d tω (r θ) M η

  record TrainedAt (M : ℕ) (η : A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t) where
    field
      head       : Θ → Point → A
      head-resp  : ∀ θ z z′ → (∀ i → i <ℕ d → z i ≈ z′ i) → head θ z ≈ head θ z′
      head-close : ∀ (xs : ℕ → D) θ →
        ∣ (Σ[< M ] (λ n → r θ (xs n))) - head θ (λ i → Σ[< M ] (λ n → tω (xs n) i)) ∣ ≤ η

  record TupleBox (l u : Point) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t) where
    field
      l<u     : ∀ i → i <ℕ d → l i < u i
      covers  : Covers d tsum l u
      bounded : ∀ θ → Σ[ B ∈ A ] (∀ v → _∈ᴮ[_,_] {d} (tsum v) l u → ∣ tuple-value (r θ) v ∣ ≤ B)

  -- The constant tuples are joined to the box in at most J steps.
  ShortAt : ∀ {l u} → JoinedToBox d tsum l u → ℕ → Set e
  ShortAt joined J = ∀ x → steps (proj₂ (proj₂ (joined (constant m x)))) ≤ℕ J

  HeadDefects : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
  HeadDefects = ∀ M η → TrainedAt M η → DefectAt M (η + η)

  ApproximateTuples : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
  ApproximateTuples = IsArchimedean → ∀ l u → TupleBox l u → ∀ M η → (m ℕ.+ m) ≤ℕ M → DefectAt M η →
    (joined : JoinedToBox d tsum l u) → ∀ J → ShortAt joined J →
    Conclusions s d′ tω θ₀ (tupleEps d′ m′ J η)

  TrainedTuples : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ t)
  TrainedTuples = IsArchimedean → ∀ l u → TupleBox l u → ∀ M η → (m ℕ.+ m) ≤ℕ M → TrainedAt M η →
    (joined : JoinedToBox d tsum l u) → ∀ J → ShortAt joined J →
    Conclusions s d′ tω θ₀ (tupleEps d′ m′ J (η + η))

  ----------------------------------------------------------------------
  -- Proofs

  head-defects : HeadDefects
  head-defects M η trained θ = head-defect-at d′ tω (r θ) m′ M η (record
    { head       = head θ
    ; head-resp  = head-resp θ
    ; head-close = λ xs → head-close xs θ
    })
    where open TrainedAt trained

  -- Everything follows from a uniform bound on the residuals of the
  -- ratios after some affine functions of the embedding (restated from
  -- UAT.Pairs.RatioStable, where it is private).
  private
    module _ (ε : A) (c : Θ → A) (w : Θ → Point)
             (close : ∀ θ x → ∣ residual d tω (r θ) (c θ) (w θ) x ∣ ≤ ε) where

      ratios : ∀ N (xs : ℕ → D) θ → logRatio s N xs θ θ₀ ≈ (Σ[< N ] (λ n → r θ (xs n)))
      ratios N xs θ = sym (Σ-- (λ n → s θ (xs n)) (λ n → s θ₀ (xs n)) N)

      near-to : ∀ N → NearTo s d′ tω θ₀ N (fromℕ N * (ε + ε))
      near-to N xs ys equal θ =
        ∣∣≤-resp-≈ (+-cong (sym (ratios N xs θ)) (-‿cong (sym (ratios N ys θ))))
          (affine-defect d tω (r θ) ε (c θ , w θ , close θ) N xs ys equal)

      near-between : ∀ N → NearBetween s d′ tω θ₀ N ((fromℕ N * (ε + ε)) + (fromℕ N * (ε + ε)))
      near-between N xs ys equal θ₁ θ₂ =
        ∣∣≤-resp-≈ (sym shift) (∣-∣≤ (near-to N xs ys equal θ₁) (near-to N xs ys equal θ₂))
        where
        shift : (logRatio s N xs θ₁ θ₂ - logRatio s N ys θ₁ θ₂) ≈
                ((logRatio s N xs θ₁ θ₀ - logRatio s N ys θ₁ θ₀) - (logRatio s N xs θ₂ θ₀ - logRatio s N ys θ₂ θ₀))
        shift = solve 6 (λ p q o u v o′ →
                  (p :- q) :- (u :- v) := ((p :- o) :- (u :- o′)) :- ((q :- o) :- (v :- o′)))
                  refl (Σ[< N ] (λ n → s θ₁ (xs n))) (Σ[< N ] (λ n → s θ₂ (xs n))) (Σ[< N ] (λ n → s θ₀ (xs n)))
                       (Σ[< N ] (λ n → s θ₁ (ys n))) (Σ[< N ] (λ n → s θ₂ (ys n))) (Σ[< N ] (λ n → s θ₀ (ys n)))

      affine-head : AffineHead s d′ tω θ₀ c w ε
      affine-head N xs θ = ∣∣≤-resp-≈ parts (Σ-bound-const N (λ n _ → close θ (xs n)))
        where
        aff : D → A
        aff x = c θ + (Σ[< d ] (λ i → w θ i * tω x i))

        expand : (Σ[< N ] (λ n → aff (xs n))) ≈
                 ((fromℕ N * c θ) + (Σ[< d ] (λ i → w θ i * (Σ[< N ] (λ n → tω (xs n) i)))))
        expand =
          trans (Σ-+ (λ _ → c θ) (λ n → Σ[< d ] (λ i → w θ i * tω (xs n) i)) N)
                (+-cong (Σ-const N (c θ))
                  (trans (Σ-swap (λ n i → w θ i * tω (xs n) i) N d)
                         (Σ-cong d (λ i → Σ-*ˡ (w θ i) (λ n → tω (xs n) i) N))))

        parts : (Σ[< N ] (λ n → residual d tω (r θ) (c θ) (w θ) (xs n))) ≈
                (logRatio s N xs θ θ₀ -
                  ((fromℕ N * c θ) + (Σ[< d ] (λ i → w θ i * (Σ[< N ] (λ n → tω (xs n) i))))))
        parts = trans (Σ-- (λ n → r θ (xs n)) (λ n → aff (xs n)) N)
                      (+-cong (sym (ratios N xs θ)) (-‿cong expand))

      conclude : Conclusions s d′ tω θ₀ ε
      conclude = record
        { near-to      = near-to
        ; near-between = near-between
        ; intercept    = c
        ; slope        = w
        ; affine-head  = affine-head
        }

  approximate-tuples : ApproximateTuples
  approximate-tuples arch l u box M η large defect joined J short =
    conclude _ (λ θ → single-intercept d′ tω (r θ) m′ l u l<u (fill θ))
               (λ θ → single-slope d′ tω (r θ) m′ l u l<u (fill θ))
      (λ θ → tuple-stable d′ tω (r θ) m′ l u l<u (fill θ) arch M η (hypotheses θ) J short)
    where
    open TupleBox box

    fill : ∀ θ → Filled d′ tsum (tuple-value (r θ)) l u
    fill θ = record { section = Covers.section covers ; attains = Covers.attains covers }

    hypotheses : ∀ θ → Hypotheses d′ tω (r θ) m′ l u l<u (fill θ) M η
    hypotheses θ = record
      { large   = large
      ; defect  = defect θ
      ; bounded = proj₁ (bounded θ)
      ; bound   = proj₂ (bounded θ)
      ; joined  = joined
      }

  trained-tuples : TrainedTuples
  trained-tuples arch l u box M η large trained =
    approximate-tuples arch l u box M (η + η) large (head-defects M η trained)
