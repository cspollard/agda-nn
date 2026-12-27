{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- PAIRS for likelihood ratios, the approximate statements
-- (UAT.Pairs.RatioStatements).
--
--   head-defect        a head within η on pairs gives defect 2η
--   approximate-pairs  defect η on pairs: Conclusions (C_J η)
--   trained-pairs      a head within η on pairs: Conclusions (C_J (2η))
--   in-box-pairs       all embeddings in the box: Conclusions ((2k − 1) η)
--   separated-pairs    T* separating s within ε has defect 8ε on pairs
--   near-optimal       Conclusions (C_J (8ε + η))
--
-- Route.  UAT.Pairs.StableChain (or StableBox) bounds, for each θ, the
-- residual of ratio θ after the affine function of tω that is read off
-- the box.  affine-defect (UAT.Pairs.StableDefect) gives the bounds at
-- every size, and summing the residual gives the head.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.RatioStable
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-zero)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-resp-≈; ∣∣-cong; ∣-∣≤; ∣-∣-tri; ∣x-y∣≈∣y-x∣)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-+; Σ--; Σ-*ˡ; Σ-swap; Σ-const; Σ-bound-const)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.StableStatements F L using (Defect; Filled; intercept; slope; residual)
open import UAT.Pairs.StableBox F L using (box-stable)
open import UAT.Pairs.StableChain F L using (uniform-stable)
open import UAT.Pairs.StableDefect F L using (affine-defect)
open import UAT.Pairs.RatioStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  Σ2 : (g : ℕ → A) → (Σ[< 2 ] g) ≈ (g 0 + g 1)
  Σ2 g = +-cong (+-identityˡ (g 0)) refl

  fromℕ-suc : ∀ N e → (fromℕ (suc N) * e) ≈ (e + (fromℕ N * e))
  fromℕ-suc N e = trans (distribʳ e _ (fromℕ N)) (+-cong (*-identityˡ e) refl)

  -- The solver's numerals are not fromℕ on the nose.
  eight : ∀ e → (fromℕ 2 * ((e + e) + (e + e))) ≈ (fromℕ 8 * e)
  eight e = trans (scale 2 ((e + e) + (e + e)))
    (trans (solve 1 (λ e → let y = (e :+ e) :+ (e :+ e) in
                       y :+ (y :+ con (+ 0))
                       := e :+ (e :+ (e :+ (e :+ (e :+ (e :+ (e :+ (e :+ con (+ 0)))))))))
                    refl e)
           (sym (scale 8 e)))
    where
    times : ℕ → A → A
    times zero    y = 0#
    times (suc n) y = y + times n y

    scale : ∀ N y → (fromℕ N * y) ≈ times N y
    scale zero    y = trans (*-cong (fromℕ-zero) refl) (zeroˡ y)
    scale (suc N) y = trans (fromℕ-suc N y) (+-cong refl (scale N y))

module _ {e t} {D : Set e} {Θ : Set t} (s : Θ → D → A) (d′ : ℕ) (tω : D → Point) (θ₀ : Θ) where

  private
    d : ℕ
    d = suc d′

    r : Θ → D → A
    r = ratio s d′ tω θ₀

  head-defect : HeadDefect s d′ tω θ₀
  head-defect η trained θ xs ys equal =
    ∣∣≤-resp-≈ (sym (+-cong (Σ2 (λ n → r θ (xs n))) (-‿cong (Σ2 (λ n → r θ (ys n))))))
      (∣-∣-tri close-x close-y)
    where
    open TrainedHead trained

    z : (ℕ → D) → Point
    z w i = tω (w 0) i + tω (w 1) i

    pools : ∀ i → i <ℕ d → z xs i ≈ z ys i
    pools i i<d = trans (sym (Σ2 (λ n → tω (xs n) i))) (trans (equal i i<d) (Σ2 (λ n → tω (ys n) i)))

    close-x : ∣ (r θ (xs 0) + r θ (xs 1)) - head θ (z xs) ∣ ≤ η
    close-x = head-close (xs 0) (xs 1) θ

    close-y : ∣ head θ (z xs) - (r θ (ys 0) + r θ (ys 1)) ∣ ≤ η
    close-y = ∣∣≤-resp-≈ (+-cong (head-resp θ (z ys) (z xs) (λ i i<d → sym (pools i i<d))) refl)
      (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (r θ (ys 0) + r θ (ys 1)) (head θ (z ys))) (head-close (ys 0) (ys 1) θ))

  -- Everything follows from a uniform bound on the residuals of the
  -- ratios after some affine functions of the embedding.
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

  module _ (l u : Point) (box : Box s d′ tω θ₀ l u) where

    open Box box

    private
      filled : ∀ θ → Filled d′ tω (r θ) l u
      filled θ = record { section = Covers.section covers ; attains = Covers.attains covers }

      c : Θ → A
      c θ = intercept d′ tω (r θ) l u l<u (filled θ)

      w : Θ → Point
      w θ = slope d′ tω (r θ) l u l<u (filled θ)

    from-chains : IsArchimedean → ∀ η → PairsDefect s d′ tω θ₀ η →
      (joined : JoinedToBox d tω l u) → ∀ J → Short s d′ tω θ₀ joined J →
      Conclusions s d′ tω θ₀ (chainEps s d′ tω θ₀ J η)
    from-chains arch η defect joined J short = conclude _ c w (λ θ x →
      uniform-stable d′ tω (r θ) l u l<u (filled θ) arch η (defect θ) (proj₁ (bounded θ)) (proj₂ (bounded θ))
        joined J short x)

    from-box : IsArchimedean → ∀ η → PairsDefect s d′ tω θ₀ η →
      (∀ x → _∈ᴮ[_,_] {d} (tω x) l u) → Conclusions s d′ tω θ₀ (boxEps s d′ tω θ₀ η)
    from-box arch η defect inside = conclude _ c w (λ θ x →
      box-stable d′ tω (r θ) l u l<u (filled θ) arch η (defect θ) (proj₁ (bounded θ)) (proj₂ (bounded θ))
        x (inside x))

  approximate-pairs : ApproximatePairs s d′ tω θ₀
  approximate-pairs arch l u box η defect joined J short = from-chains l u box arch η defect joined J short

  trained-pairs : TrainedPairs s d′ tω θ₀
  trained-pairs arch l u box η trained joined J short =
    from-chains l u box arch (η + η) (head-defect η trained) joined J short

  in-box-pairs : InBoxPairs s d′ tω θ₀
  in-box-pairs arch l u box η defect inside = from-box l u box arch η defect inside

  separated-pairs : SeparatedPairs s d′ tω θ₀
  separated-pairs k T* a₀ w b ε sep θ xs ys same =
    ≤-respʳ-≈ (eight ε) (affine-defect k T* (r θ) (ε + ε) (c , w̄ , near) 2 xs ys same)
    where
    c : A
    c = a₀ θ - a₀ θ₀

    w̄ : Point
    w̄ i = w θ i - w θ₀ i

    M : Θ → D → A
    M θ′ x = Σ[< k ] (λ i → w θ′ i * T* x i)

    res : Θ → D → A
    res θ′ x = s θ′ x - ((a₀ θ′ + b x) + M θ′ x)

    paired : ∀ x → (Σ[< k ] (λ i → w̄ i * T* x i)) ≈ (M θ x - M θ₀ x)
    paired x =
      trans (Σ-cong k (λ i → solve 3 (λ p q t → (p :- q) :* t := p :* t :- q :* t) refl
                                (w θ i) (w θ₀ i) (T* x i)))
            (Σ-- (λ i → w θ i * T* x i) (λ i → w θ₀ i * T* x i) k)

    near : ∀ x → ∣ r θ x - (c + (Σ[< k ] (λ i → w̄ i * T* x i))) ∣ ≤ (ε + ε)
    near x = ≤-respˡ-≈ (∣∣-cong (sym split)) (∣-∣≤ (sep θ x) (sep θ₀ x))
      where
      split : (r θ x - (c + (Σ[< k ] (λ i → w̄ i * T* x i)))) ≈ (res θ x - res θ₀ x)
      split = trans (+-cong refl (-‿cong (+-cong refl (paired x))))
        (solve 7 (λ p p₀ a a₀ b m m₀ →
             (p :- p₀) :- ((a :- a₀) :+ (m :- m₀)) := (p :- ((a :+ b) :+ m)) :- (p₀ :- ((a₀ :+ b) :+ m₀)))
           refl (s θ x) (s θ₀ x) (a₀ θ) (a₀ θ₀) (b x) (M θ x) (M θ₀ x))

  near-optimal : NearOptimal s d′ tω θ₀
  near-optimal arch k T* a₀ w b ε sep η whenever l u box joined J short =
    from-chains l u box arch _ (whenever (fromℕ 8 * ε) (separated-pairs k T* a₀ w b ε sep)) joined J short
