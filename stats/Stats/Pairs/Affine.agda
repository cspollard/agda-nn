{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The embedder half of PAIRS (UAT.Pairs.Embedder) at qbs's signed
-- values, for embedders and statistics with values in vectors
-- Fin m → Sg.  D is a type of data.
--
--   FillsBox tω l u   the embeddings are the box Πᵢ [ l i , u i ]
--   ContinuousIn      s is uniformly continuous in tω, with a modulus
--   PairSums tω s     sums of two embeddings determine sums of two s
--   fills⇒affine      the three together: s x ≃ M · tω x + b, which is
--                     the hypothesis (Affine) of qbs's
--                     Inference.PairsTheorem
--   dot-continuous    ⟨c, s x⟩ is uniformly continuous if s is
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Affine (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Nat.Base using (ℕ; suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Relation.Binary.PropositionalEquality.Core using (sym; subst; subst₂)

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Inference.PairsTheorem using (module PairsTheorem)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁))
  using (Sg; _≃_; _+S_; _*S_; -S_; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong; -S-cong; +S-comm; *S-cong)
open SgLinAlg signedRing using (Vec; Mat; _·_)
open SignedOrderTotal lem₁ using (_<S_)
open PairsTheorem lem₁ using (Affine)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_; ≤-respˡ-≈)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣-cong)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)
open import UAT.Pairs.Embedder F L using (embedder-affine; linear-continuous)

open import Stats.Pairs.Coordinates lem₁ using (ext; res; ext-toℕ; ≡⇒≃; all-fin; Σ-ext)

------------------------------------------------------------------------
-- Statements

module _ {e} {D : Set e} {m : ℕ} (tω : D → Vec m) where

  infix 4 _≤1/_
  _≤1/_ : Sg → ℕ → Set (lsuc 0ℓ)
  x ≤1/ n = ∣ x ∣ ≤ 1/[1+ n ]

  InBox : Vec m → Vec m → Vec m → Set (lsuc 0ℓ)
  InBox l u y = ∀ i → y i ∈[ l i , u i ]

  -- Every embedding lies in the box, and every point of the box is one.
  -- What the section does off the box does not matter.
  record FillsBox (l u : Vec m) : Set (lsuc 0ℓ ⊔ˡ e) where
    field
      in-box  : ∀ x → InBox l u (tω x)
      section : Vec m → D
      attains : ∀ y → InBox l u y → ∀ i → tω (section y) i ≃ y i

  ContinuousIn : ∀ {k} → (D → Vec k) → (ℕ → ℕ) → Set (lsuc 0ℓ ⊔ˡ e)
  ContinuousIn s ω = ∀ n x x′ → (∀ i → (tω x i +S -S tω x′ i) ≤1/ ω n) → ∀ j → (s x j +S -S s x′ j) ≤1/ n

  PairSums : ∀ {k} → (D → Vec k) → Set (lsuc 0ℓ ⊔ˡ e)
  PairSums s = ∀ x₁ x₂ x₁′ x₂′ → (∀ i → tω x₁ i +S tω x₂ i ≃ tω x₁′ i +S tω x₂′ i) →
    ∀ j → s x₁ j +S s x₂ j ≃ s x₁′ j +S s x₂′ j

------------------------------------------------------------------------
-- Proofs

  private
    -- At the index of i : Fin n an extended vector is the vector.
    at : ∀ {n} (v : Vec n) i → ext v (toℕ i) ≃ v i
    at v i = ≡⇒≃ (ext-toℕ v i)

    to-diff : ∀ {n} (v w : Vec n) i q → ∣ ext v (toℕ i) +S -S ext w (toℕ i) ∣ ≤ q → ∣ v i +S -S w i ∣ ≤ q
    to-diff v w i q = ≤-respˡ-≈ (∣∣-cong (+S-cong (at v i) (-S-cong (at w i))))

    from-diff : ∀ {n} (v w : Vec n) i q → ∣ v i +S -S w i ∣ ≤ q → ∣ ext v (toℕ i) +S -S ext w (toℕ i) ∣ ≤ q
    from-diff v w i q = ≤-respˡ-≈ (∣∣-cong (+S-cong (≃-sym (at v i)) (-S-cong (≃-sym (at w i)))))

    ext-continuous : ∀ {k} (s : D → Vec k) {ω} → ContinuousIn s ω → ∀ n x x′ →
      (∀ i → i <ℕ m → ∣ ext (tω x) i +S -S ext (tω x′) i ∣ ≤ 1/[1+ ω n ]) →
      ∀ j → j <ℕ k → ∣ ext (s x) j +S -S ext (s x′) j ∣ ≤ 1/[1+ n ]
    ext-continuous s {ω} cont n x x′ close = all-fin _ (λ j → from-diff (s x) (s x′) j 1/[1+ n ]
      (cont n x x′ (λ i → to-diff (tω x) (tω x′) i 1/[1+ ω n ] (close (toℕ i) (toℕ<n i))) j))

  dot-continuous : ∀ {k} (s : D → Vec k) {ω} → ContinuousIn s ω → (c : Vec k) →
    Σ[ ω′ ∈ (ℕ → ℕ) ] ContinuousIn (λ x (_ : Fin 1) → c · s x) ω′
  dot-continuous {k} s {ω} cont c = proj₁ lin , λ n x x′ close _ →
    ≤-respˡ-≈ (∣∣-cong (+S-cong (dot x) (-S-cong (dot x′))))
      (proj₂ lin n x x′ (all-fin _ (λ i → from-diff (tω x) (tω x′) i 1/[1+ proj₁ lin n ] (close i))))
    where
    lin = linear-continuous m k (λ x → ext (tω x)) (λ x → ext (s x)) isArchimedean (ext-continuous s cont) (ext c)

    dot : ∀ x → (Σ[< k ] (λ j → ext c j *S ext (s x) j)) ≃ c · s x
    dot x = ≃-trans (Σ-ext (ext c) (s x)) (SgLinAlg.Σ-cong signedRing k (λ j → *S-cong (at c j) ≃-refl))

  fills⇒affine : ∀ {l u} → (∀ i → l i <S u i) → FillsBox l u → ∀ {k} (s : D → Vec k) {ω} → ContinuousIn s ω →
    PairSums s → Σ[ M ∈ Mat k m ] Σ[ b ∈ Vec k ] Affine s tω M b
  fills⇒affine {l} {u} l<u box {k} s {ω} cont pairs = (λ j i → proj₁ aff (toℕ j) (toℕ i)) , (λ j → β (toℕ j)) , λ x j →
    ≃-trans (≃-sym (at (s x) j)) (≃-trans (proj₂ (proj₂ aff) x (toℕ j) (toℕ<n j))
      (≃-trans (+S-cong ≃-refl (Σ-ext (proj₁ aff (toℕ j)) (tω x))) (+S-comm (β (toℕ j)) _)))
    where
    open FillsBox box

    res-in : ∀ y → (∀ i → i <ℕ m → y i ∈[ ext l i , ext u i ]) → InBox l u (res y)
    res-in y y∈ i = subst₂ (λ a b → y (toℕ i) ∈[ a , b ]) (ext-toℕ l i) (ext-toℕ u i) (y∈ (toℕ i) (toℕ<n i))

    aff = embedder-affine m k (λ x → ext (tω x)) (λ x → ext (s x)) isArchimedean (ext l) (ext u)
      (all-fin _ (λ i → subst₂ _<S_ (sym (ext-toℕ l i)) (sym (ext-toℕ u i)) (l<u i)))
      (record
        { covers = record
          { section    = λ y → section (res y)
          ; attains    = λ y y∈ → all-fin _ (λ i → ≃-trans (at (tω (section (res y))) i) (attains (res y) (res-in y y∈) i))
          ; modulus    = ω
          ; continuous = ext-continuous s cont
          ; sufficient = λ x₁ x₂ x₁′ x₂′ same → all-fin _ (λ j →
              ≃-trans (+S-cong (at (s x₁) j) (at (s x₂) j))
              (≃-trans (pairs x₁ x₂ x₁′ x₂′ (λ i →
                  ≃-trans (≃-sym (+S-cong (at (tω x₁) i) (at (tω x₂) i)))
                  (≃-trans (same (toℕ i) (toℕ<n i)) (+S-cong (at (tω x₁′) i) (at (tω x₂′) i)))) j)
                (≃-sym (+S-cong (at (s x₁′) j) (at (s x₂′) j)))))
          }
        ; in-box = λ x → all-fin _ (λ i → subst₂ (λ a b → ext (tω x) (toℕ i) ∈[ a , b ])
            (sym (ext-toℕ l i)) (sym (ext-toℕ u i)) (subst (λ v → v ∈[ l i , u i ]) (sym (ext-toℕ (tω x) i)) (in-box x i)))
        })

    β : ℕ → Sg
    β = proj₁ (proj₂ aff)
