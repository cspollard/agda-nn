{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The Jacobian of a network has a right inverse if every weight matrix has
-- one and every slope is apart from 0.  For an activation whose derivative
-- vanishes nowhere (logistic, tanh, softplus, exp) this holds at every input
-- and for all biases.
--
--   LayersInvertible τ N   the hypotheses, layer by layer
--   layers⇒inverse     the right inverse of jacobian τ N
--   WeightsInvertible N   every weight matrix has a right inverse
--   weights⇒layers     which is enough if σ′ t # 0 for every t
--   identity-network, identity-invertible   an example, of any depth and width
--
-- UAT.Pairs.Bias asks only that the product of the weights has a right
-- inverse, but chooses the biases.  Here the slopes may differ between
-- units, so the layers have to be inverted one at a time.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Layers
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level as Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F using (_⁻¹[_]; ⁻¹-inverse)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ-cong<; Σ-*ˡ; δ; Σ-δ)

open import UAT.Act.Transfer F L using (idAff)
open import UAT.Base F L using (Point)
open import UAT.Net.Deep F L using (Affine; Deep; out; hid)
open import UAT.Pairs.Jacobian F L using (jacobian; later; slopes)
open import UAT.Pairs.Newton F L using (RightInverse)
open import UAT.Pairs.Strict F L using (Matrix; product; product-apply)
open import Upstream.Series.Base F L using (choose<)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

LayersInvertible : (ℕ → Point) → ∀ {m D n} → Deep m D n → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₂)
LayersInvertible τ {m} {n = n} (out B) = Σ[ R ∈ Matrix ] Level.Lift (a ⊔ˡ ℓ ⊔ˡ ℓ₂) (RightInverse m n (Affine.W B) R)
LayersInvertible τ {m} (hid {k} B N) =
  (∀ j → j <ℕ k → τ 0 j # 0#) × Σ[ R ∈ Matrix ] RightInverse m k (Affine.W B) R × LayersInvertible (later τ) N

private
  -- (J′ · diag s · W) · (R · diag e · R′) = J′ · R′, if W · R = 1 and s · e = 1.
  module Step {m k n : ℕ} {W R J′ R′ : Matrix} {s e : Point}
    (WR : RightInverse m k W R) (se : ∀ j → j <ℕ k → (s j * e j) ≈ 1#) (JR : RightInverse k n J′ R′) where

    J S : Matrix
    J = product k J′ (λ l i → s l * W l i)
    S = product k (λ i l → R i l * e l) R′

    -- One entry of diag s · W · R · diag e.
    entry : ∀ l l′ → l <ℕ k → l′ <ℕ k → product m (λ l i → s l * W l i) (λ i l → R i l * e l) l l′ ≈ (s l * (δ l l′ * e l′))
    entry l l′ l<k l′<k =
      trans (Σ-cong m (λ i → solve 4 (λ s w r e → (s :* w) :* (r :* e) := (s :* e) :* (w :* r)) refl
                               (s l) (W l i) (R i l′) (e l′)))
      (trans (Σ-*ˡ (s l * e l′) (λ i → W l i * R i l′) m)
      (trans (*-cong refl (WR l l′ l<k l′<k))
             (solve 3 (λ s e d → (s :* e) :* d := s :* (d :* e)) refl (s l) (e l′) (δ l l′))))

    inner : ∀ l q → l <ℕ k → (Σ[< m ] (λ i → (s l * W l i) * S i q)) ≈ R′ l q
    inner l q l<k =
      trans (product-apply m k (λ l i → s l * W l i) (λ i l → R i l * e l) (λ l′ → R′ l′ q) l)
      (trans (Σ-cong< k (λ l′ l′<k → trans (*-cong (entry l l′ l<k l′<k) refl)
        (solve 4 (λ s d e r → (s :* (d :* e)) :* r := d :* ((s :* e) :* r)) refl (s l) (δ l l′) (e l′) (R′ l′ q))))
      (trans (Σ-δ k l (λ l′ → (s l * e l′) * R′ l′ q) l<k)
      (trans (*-cong (se l l<k) refl) (*-identityˡ _))))

    inverse : RightInverse m n J S
    inverse j q j<n q<n =
      trans (sym (product-apply k m J′ (λ l i → s l * W l i) (λ i → S i q) j))
      (trans (Σ-cong< k (λ l l<k → *-cong refl (inner l q l<k))) (JR j q j<n q<n))

layers⇒inverse : ∀ τ {m D n} (N : Deep m D n) → LayersInvertible τ N → Σ[ R ∈ Matrix ] RightInverse m n (jacobian τ N) R
layers⇒inverse τ (out B) (R , inv) = R , Level.lower inv
layers⇒inverse τ {m} {n = n} (hid {k} B N) (τ#0 , R , inv , rest) =
  _ , Step.inverse {m} {k} {n} {Affine.W B} {R} {jacobian (later τ) N} {proj₁ tail} {τ 0} {proj₁ inverses}
                   inv (proj₂ inverses) (proj₂ tail)
  where
  inverses = choose< k {λ j e → (τ 0 j * e) ≈ 1#} (λ j j<k → (τ 0 j ⁻¹[ τ#0 j j<k ]) , ⁻¹-inverse (τ#0 j j<k))
  tail = layers⇒inverse (later τ) N rest

------------------------------------------------------------------------
-- A derivative that vanishes nowhere

-- Every weight matrix has a right inverse; nothing about the biases.
WeightsInvertible : ∀ {m D n} → Deep m D n → Set (a ⊔ˡ ℓ)
WeightsInvertible {m} {n = n} (out B) = Σ[ R ∈ Matrix ] Level.Lift (a ⊔ˡ ℓ) (RightInverse m n (Affine.W B) R)
WeightsInvertible {m} (hid {k} B N) = Σ[ R ∈ Matrix ] RightInverse m k (Affine.W B) R × WeightsInvertible N

weights⇒layers : ∀ {σ σ′} → (∀ t → σ′ t # 0#) → ∀ {m D n} (N : Deep m D n) → WeightsInvertible N →
                 ∀ x → LayersInvertible (slopes σ σ′ N x) N
weights⇒layers σ′#0 (out B)   (R , inv)        x = R , Level.lift (Level.lower inv)
weights⇒layers σ′#0 (hid B N) (R , inv , rest) x = (λ j _ → σ′#0 _) , R , inv , weights⇒layers σ′#0 N rest _

-- The hypothesis holds, for example, for identity matrices.
identity-network : ∀ D d → Deep d D d
identity-network zero    d = out (idAff d)
identity-network (suc D) d = hid {k = d} (idAff d) (identity-network D d)

identity-invertible : ∀ D d → WeightsInvertible (identity-network D d)
identity-invertible zero    d = δ , Level.lift (λ j k j<d _ → Σ-δ d j (λ l → δ l k) j<d)
identity-invertible (suc D) d = δ , (λ j k j<d _ → Σ-δ d j (λ l → δ l k) j<d) , identity-invertible D d
