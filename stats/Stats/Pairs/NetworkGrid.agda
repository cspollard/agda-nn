{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Networks with (1 + m)ᵈ outputs, for parameters in the cube
-- (Stats.Pairs.NetworkRatesStatements).
--
--   separated-posteriors  SeparatedPosteriors: the head linear in the pool
--                         (linear-head of Stats.Pairs.TrainedHead)
--   grid-network          GridNetwork: error L h + 1/(1 + n)
--
-- Route.  qbs's GridMeasurable gives cells of Θ and their indicators, and
-- has-points one parameter θⱼ in each cell.  The k = (1 + m)ᵈ targets
-- x ↦ s x θⱼ are uniformly continuous on the box, so continuous-uat gives
-- a network within 1/(1 + n) of all of them.  The weights are the
-- indicators: Σⱼ wⱼ(θ) net(x)ⱼ is the one output of the cell of θ, and
-- the k errors are not added.
--
-- The targets must be functions of every point, so a point is first
-- clamped into the box.  That needs a datum in the box; if there is none
-- there is nothing to prove, and excluded middle (lem₁) says which.
--
-- NOT proved: any bound on the width of the network.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NetworkGrid (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≢_; sym; subst; subst₂)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeAux using (module EmbeddingSizeAux)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.GridCells using (module GridCells)
open import QBS.Inference.GridMeasurable using (module GridMeasurable)
open import QBS.Inference.GridStatements using (module GridStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open SgLinAlg signedRing using (Vec; _·_)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-stable; ≤S⇒≯S)
open SignedTest lem₁ using (SgT; FinT; FinTs; constT; FinT-constT)
open ExpFamilyPostAux lem₁ using (atSg-const)
open ExpWeight lem₁ using (atSg)
open EmbeddingSizeAux lem₁ using (Σ-single)
open EmbeddingSizeStatements lem₁ using (at; weightsAt; Separated)
open GridCells lem₁ using (has-points; mesh-nonneg)
open GridMeasurable lem₁ using (grid-measurable)
open GridStatements lem₁ using (coords)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; _-_; ≤-refl; ≤-respˡ-≈; ≤-respʳ-≈; +-cong; -‿cong; +-identityʳ; zeroʳ; zeroˡ; *-cong; *-identityˡ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣-∣-tri; ∣∣-cong; x≤∣x∣; ∣x-y∣≈∣y-x∣)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ)
open import Upstream.Complete F using (Within-all⇒≈)

open import UAT.Act.Vector F L using (continuous-uat)
open import UAT.Base F L using (Point; _∈ᴮ[_,_]; IsUniformlyContinuousᴮ)
open import UAT.Net.Deep F L using (Deep)
open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩; NonPoly)
open import UAT.Act.Continuity F L using (LocallyUC)
open import UAT.Pairs.NetworkAlgebra F L using (clamp; clamp-lo; clamp-hi; clamp-id; to-∣∣; from-∣∣ˡ; from-∣∣ʳ)

open import Stats.Complete lem₁ using (signed-complete)
open import Stats.Pairs.Coordinates lem₁ using (ext; res; ≡⇒≃; ext-toℕ; all-fin)
open import Stats.Pairs.Inputs lem₁ using (Input)
open import Stats.Pairs.NetworkRatesStatements lem₁
open import Stats.Pairs.TrainedHead lem₁ using (linear-head)

-- a vector in the box, as a point in the box
box-point : ∀ {p} {a b : Vec p} (x : Input a b) → _∈ᴮ[_,_] {p} (ext (proj₁ x)) (ext a) (ext b)
box-point {a = a} {b} (v , v∈) = all-fin _ (λ i → subst₂ (λ l u → ext v (toℕ i) ∈[ l , u ])
  (sym (ext-toℕ a i)) (sym (ext-toℕ b i)) (subst (λ t → t ∈[ a i , b i ]) (sym (ext-toℕ v i)) (v∈ i)))

-- ≤ δ, for equal values
equal-close : ∀ {x y δ : Sg} → x ≃ y → 0S ≤ δ → ∣ x - y ∣ ≤ δ
equal-close {x} {y} {δ} e 0≤δ = to-∣∣ (≤-respˡ-≈ (≃-sym e) (above y)) (≤-respˡ-≈ e (above x))
  where
  above : ∀ z → z ≤ (z +S δ)
  above z = ≤-respˡ-≈ (+-identityʳ z) (+-mono-≤ˡ z 0≤δ)

module _ {p : ℕ} {a b : Vec p} {Θ : QBS S} (s : Input a b → SgT Θ) (fin : ∀ x → FinT (s x)) where

  separated-posteriors : ∀ σ → SeparatedPosteriors s fin σ
  separated-posteriors σ D k ε (net , w , fw , c , fc , sep) =
    let G , finG , _ , kl = linear-head s fin w c fw fc
    in net , G , finG , λ xs μ → kl (outputs σ net) (λ _ → 0S) ε sep xs μ

  -- data with the same coordinates have the same log-likelihoods
  data-cong : ContinuousData s fin → ∀ x y → (∀ i → proj₁ x i ≃ proj₁ y i) → ∀ θ → at s fin x θ ≃ at s fin y θ
  data-cong cont x y e θ = Within-all⇒≈ isArchimedean (λ n →
    let ω , est = cont θ n
        close = est x y (λ i → equal-close (e i) (0≤1/[1+] ω))
    in record { upper = IsOrderedHeytingField.≤-trans F (x≤∣x∣ _) close
              ; lower = IsOrderedHeytingField.≤-trans F (x≤∣x∣ _)
                          (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (at s fin x θ) (at s fin y θ)) close) })

  module _ (cont : ContinuousData s fin) (x₀ : Input a b) where

    private
      a≤b : ∀ i → a i ≤ b i
      a≤b i = IsOrderedHeytingField.≤-trans F (_∈[_,_].lo (proj₂ x₀ i)) (_∈[_,_].hi (proj₂ x₀ i))

      -- any point, clamped into the box
      into : Point → Input a b
      into z = (λ i → clamp (a i) (b i) (res z i)) ,
               (λ i → mk∈ (clamp-lo (res z i) (a≤b i)) (clamp-hi (a i) (b i) (res z i)))

      into-id : ∀ x θ → at s fin (into (ext (proj₁ x))) θ ≃ at s fin x θ
      into-id x θ = data-cong cont (into (ext (proj₁ x))) x (λ i →
        ≃-trans (clamp-id (≤-respʳ-≈ (≃-sym (≡⇒≃ (ext-toℕ (proj₁ x) i))) (_∈[_,_].lo (proj₂ x i)))
                          (≤-respˡ-≈ (≃-sym (≡⇒≃ (ext-toℕ (proj₁ x) i))) (_∈[_,_].hi (proj₂ x i))))
                (≡⇒≃ (ext-toℕ (proj₁ x) i))) θ

    -- one network within 1/(1 + n) of x ↦ s x θⱼ, for all j
    approximate : ∀ σ → LocallyUC σ → NonPoly σ → ∀ {k} (θ : Fin k → QBS.∣_∣ Θ) D n →
      Σ[ net ∈ Deep p (suc D) k ] (∀ x j → ∣ at s fin x (θ j) - outputs σ net x j ∣ ≤ 1/[1+ n ])
    approximate σ loc np {k} θ D n = net , within
      where
      target : Point → Vec k
      target z j = at s fin (into z) (θ j)

      uc : ∀ (j : Fin k) → IsUniformlyContinuousᴮ p (ext a) (ext b) (λ z → ext (target z) (toℕ j))
      uc j = record
        { ω   = λ m → proj₁ (cont (θ j) m)
        ; est = λ m y z y∈ z∈ close →
            subst₂ (λ u v → ∣ u - v ∣ ≤ 1/[1+ m ]) (sym (ext-toℕ (target y) j)) (sym (ext-toℕ (target z) j))
              (proj₂ (cont (θ j) m) (into y) (into z) (λ i →
                IsOrderedHeytingField.≤-respˡ-≈ F (abs-cong (back y y∈ i) (back z z∈ i)) (close (toℕ i) (toℕ<n i))))
        }
        where
        back : ∀ y → _∈ᴮ[_,_] {p} y (ext a) (ext b) → ∀ i → y (toℕ i) ≃ clamp (a i) (b i) (res y i)
        back y y∈ i = ≃-sym (clamp-id
          (≤-respˡ-≈ (≡⇒≃ (ext-toℕ a i)) (_∈[_,_].lo (y∈ (toℕ i) (toℕ<n i))))
          (≤-respʳ-≈ (≡⇒≃ (ext-toℕ b i)) (_∈[_,_].hi (y∈ (toℕ i) (toℕ<n i)))))

        abs-cong : ∀ {u u′ v v′ : Sg} → u ≃ u′ → v ≃ v′ → ∣ u - v ∣ ≃ ∣ u′ - v′ ∣
        abs-cong e e′ = ∣∣-cong (+-cong e (-‿cong e′))

      found = continuous-uat isArchimedean signed-complete loc np p D k (ext a) (ext b)
                (λ z → ext (target z)) (all-fin _ uc) n

      net : Deep p (suc D) k
      net = proj₁ found

      within : ∀ x j → ∣ at s fin x (θ j) - outputs σ net x j ∣ ≤ 1/[1+ n ]
      within x j = IsOrderedHeytingField.≤-respˡ-≈ F
        (∣∣-cong (+-cong (≃-trans (≡⇒≃ (ext-toℕ (target (ext (proj₁ x))) j)) (into-id x (θ j))) (-‿cong ≃-refl)))
        (proj₂ found (ext (proj₁ x)) (box-point x) (toℕ j) (toℕ<n j))

  grid-network : ∀ σ → GridNetwork s fin σ
  grid-network σ loc np cont θ₀ {d} cᵗ fc cube L′ lip m h mesh D n = by (lem₁ (Input a b))
    where
    k : ℕ
    k = suc m ^ d

    ε : Sg
    ε = (L′ *S h) +S 1/[1+ n ]

    G = grid-measurable {Θ} cᵗ fc cube m h mesh
    cell = proj₁ G
    fine = proj₁ (proj₂ G)
    w = proj₁ (proj₂ (proj₂ G))
    fw = proj₁ (proj₂ (proj₂ (proj₂ G)))
    ind = proj₂ (proj₂ (proj₂ (proj₂ G)))

    point = has-points cell θ₀
    pt = proj₁ point
    rep = proj₂ point

    zero-at : ∀ θ → atSg (constT {Θ} 0S) (FinT-constT 0S) θ ≃ 0S
    zero-at θ = atSg-const {Θ} 0S θ

    with-net : (net : Deep p (suc D) k) →
      (∀ x θ → ∣ at s fin x θ - outputs σ net x (cell θ) ∣ ≤ ε) → NetSeparated s fin σ (suc D) k ε
    with-net net close = net , w , fw , constT 0S , FinT-constT 0S , sep
      where
      sep : Separated s fin w (constT 0S) fw (FinT-constT 0S) (outputs σ net) (λ _ → 0S) ε
      sep x θ = ≤S-stable (IsOrderedHeytingField.≤-respʳ-≈ F (+-cong (≃-sym value) ≃-refl) (from-∣∣ˡ (close x θ))) ,
                ≤S-stable (IsOrderedHeytingField.≤-respˡ-≈ F (≃-sym value) (from-∣∣ʳ (close x θ)))
        where
        T = outputs σ net x
        W : Vec k
        W = weightsAt s fin w (constT 0S) fw (FinT-constT 0S) θ
        j = cell θ

        dot : (W · T) ≃ T j
        dot = ≃-trans (Σ-single k (λ i → W i *S T i) j
                (λ i ne → ≃-trans (*-cong (proj₂ (ind θ) i ne) (≃-refl {T i})) (zeroˡ (T i))))
              (≃-trans (*-cong (proj₁ (ind θ)) (≃-refl {T j})) (*-identityˡ (T j)))

        value : ((atSg (constT {Θ} 0S) (FinT-constT 0S) θ +S 0S) +S (W · T)) ≃ T j
        value = ≃-trans (+-cong (≃-trans (+-identityʳ _) (zero-at θ)) dot) (IsOrderedHeytingField.+-identityˡ F (T j))

    by : Input a b ⊎ (Input a b → ⊥) → NetSeparated s fin σ (suc D) k ε
    by (inj₁ x₀) = with-net (proj₁ net) close
      where
      net = approximate cont x₀ σ loc np pt D n

      close : ∀ x θ → ∣ at s fin x θ - outputs σ (proj₁ net) x (cell θ) ∣ ≤ ε
      close x θ = ∣-∣-tri (to-∣∣ (≤S⇒≯S (proj₁ near)) (≤S⇒≯S (proj₂ near))) (proj₂ net x (cell θ))
        where
        near = lip θ (pt (cell θ)) h (mesh-nonneg m h mesh) (fine θ (pt (cell θ)) (sym (rep θ))) x
    by (inj₂ none) = with-net (proj₁ blank) (λ x θ → ⊥-elim (none x))
      where
      -- no data: any network will do, here one for the zero target
      blank = continuous-uat isArchimedean signed-complete loc np p D k (ext a) (ext b) (λ _ _ → 0S)
        (λ _ _ → record { ω = λ m′ → m′ ; est = λ m′ _ _ _ _ _ → equal-close ≃-refl (0≤1/[1+] m′) }) n
