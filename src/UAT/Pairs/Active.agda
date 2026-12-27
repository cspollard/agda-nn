{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- ReLU networks with every unit active.  The biases of the hidden layers
-- can be chosen so that on a given box of inputs no pre-activation is
-- negative; there the network is affine, with the product of its
-- weights.  So if that product has a right inverse, the image of the box
-- contains a box.  No total order, no completeness and no derivative:
-- only the Archimedean property.  (UAT.Pairs.Onto has the case of any
-- continuous activation, with a total order.)
--
--   active          for every network N and bound c on the inputs, biases
--                   N′ with N′ x ≈ weight-product N · x + β for ∣ x ∣ ≤ c
--   active-image    so ImageBox p l₀ u₀ d ⟦ N′ ⟧ᵈ⟨ relu ⟩
--   active-affine   and the statement about statistics (PairsAffine)
--   active-sizes    and sufficiency of likelihood ratios on pairs gives it
--                   at every size (UAT.Pairs.RatioStatements)
--   identity-inverse  identity weights meet the hypothesis
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Active
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; ⊓-glb; y≤x⇒x⊔y≈x; y≤x⇒x⊓y≈y; x≤y⇒x⊔y≈y)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+])
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-resp-≈; ∣∣≤-intro; ∣∣≤-upper; ∣∣≤-lower; x≤∣x∣; 0≤∣x∣; ∣-x∣≈∣x∣; ∣*∣≤)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; bound-ℕ; 0≤1/[1+])
open import Data.Real.Abstract.Field.Properties F
  using (x≤x+y; +-mono-≤; +-mono-≤-≤; -‿anti-≤; 0<⇒-<0; +-mono-<ˡ; *-mono-≤-nonneg)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-+; Σ-∣∣≤; Σ-mono<; Σ-single≤; Σ-*ʳ; δ; Σ-δ)

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Continuity F L using (LocallyUC; network-uc)
open import UAT.Act.Transfer F L using (relu-lip)
open import UAT.Base F L using (Point; _∈ᴮ[_,_]; Close)
open import UAT.Net.Deep F L using (Affine; aff; Deep; out; hid)
open import UAT.Net.Shallow F L using (relu)
open import UAT.Pairs.Bias F L using (weight-product; SameWeights; out; hid)
open import UAT.Pairs.Connected F L using (Inputs; inputs-from-box)
open import UAT.Pairs.Layers F L using (identity-network)
open import UAT.Pairs.Network F L using (ImageBox; Interior; interior-radius; image⇒affine; PairsAffine)
open import UAT.Pairs.Newton F L using (RightInverse)
open import UAT.Pairs.Strict F L using (Matrix; product; product-apply)
open import UAT.Pairs.RatioStatements F L using (Sufficient; Covers)
open import UAT.Pairs.Ratio F L using (box-data-sizes)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

relu-uc′ : LocallyUC relu
relu-uc′ _ = record { ω = λ n → n ; est = λ n x y _ _ close → relu-lip close }

------------------------------------------------------------------------
-- Every unit active

-- ∣ x ∣ ≤ c below m
Bounded : ℕ → Point → Point → Set ℓ₃
Bounded m c x = ∀ i → i <ℕ m → ∣ x i ∣ ≤ c i

Affine-on : ∀ {m D n} → Deep m D n → Point → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
Affine-on {m} {D} {n} N c =
  Σ[ N′ ∈ Deep m D n ] (SameWeights N N′ × Σ[ β ∈ Point ] (∀ x → Bounded m c x → ∀ j →
    ⟦ N′ ⟧ᵈ⟨ relu ⟩ x j ≈ ((Σ[< m ] (λ i → weight-product N j i * x i)) + β j)))

active : ∀ {m D n} (N : Deep m D n) c → Affine-on N c
active (out B) c = out B , out , Affine.b B , λ _ _ _ → refl
active {m} (hid {k} B N) c = hid B′ (proj₁ rest) , hid (proj₁ (proj₂ rest)) , β , affine
  where
  open Affine B

  size : Point
  size l = Σ[< m ] (λ i → ∣ W l i ∣ * c i)

  B′ : Affine m k
  B′ = record { W = W ; b = size }

  rest : Affine-on N (λ l → size l + size l)
  rest = active N (λ l → size l + size l)

  V : Matrix
  V = weight-product N

  β′ β : Point
  β′ = proj₁ (proj₂ (proj₂ rest))
  β j = (Σ[< k ] (λ l → V j l * size l)) + β′ j

  affine : ∀ x → Bounded m c x → ∀ j →
    ⟦ hid B′ (proj₁ rest) ⟧ᵈ⟨ relu ⟩ x j ≈ ((Σ[< m ] (λ i → product k V W j i * x i)) + β j)
  affine x bounded j =
    trans (proj₂ (proj₂ (proj₂ rest)) z z-bounded j)
    (trans (+-cong (Σ-cong k (λ l → trans (*-cong refl (z≈ l)) (distribˡ (V j l) (lin l) (size l)))) refl)
    (trans (+-cong (Σ-+ (λ l → V j l * lin l) (λ l → V j l * size l) k) refl)
    (trans (+-assoc _ _ _)
           (+-cong (product-apply k m V W x j) refl))))
    where
    lin z : Point
    lin l = Σ[< m ] (λ i → W l i * x i)
    z l = relu (aff B′ x l)

    small : ∀ l → ∣ lin l ∣ ≤ size l
    small l = ≤-trans (Σ-∣∣≤ (λ i → W l i * x i) m)
      (Σ-mono< m (λ i i<m → ∣*∣≤ (≤-refl {∣ W l i ∣}) (bounded i i<m)))

    nonneg : ∀ l → 0# ≤ (lin l + size l)
    nonneg l = ≤-respˡ-≈ (-‿inverseʳ (lin l)) (+-mono-≤-≤ ≤-refl (∣∣≤-upper (small l)))

    z≈ : ∀ l → z l ≈ (lin l + size l)
    z≈ l = y≤x⇒x⊔y≈x (nonneg l)

    0≤size : ∀ l → 0# ≤ size l
    0≤size l = ≤-trans (0≤∣x∣ _) (small l)

    z-bounded : Bounded k (λ l → size l + size l) z
    z-bounded l _ = ∣∣≤-resp-≈ (sym (z≈ l)) (∣∣≤-intro
      (+-mono-≤-≤ (∣∣≤-lower (small l)) ≤-refl)
      (≤-trans minus (≤-trans (0≤size l) (x≤x+y (0≤size l)))))
      where
      minus : (- (lin l + size l)) ≤ 0#
      minus = ≤-respʳ-≈ (solve 0 (:- con (+ 0) := con (+ 0)) refl) (-‿anti-≤ (nonneg l))

------------------------------------------------------------------------
-- The box in the image

module _ (arch : IsArchimedean) {p D d : ℕ} (N : Deep p D d)
         {l₀ u₀ x₀ : Point} (inside : Interior p l₀ u₀ x₀)
         {R : Matrix} (inverse : RightInverse p d (weight-product N) R) where

  private
    c : Point
    c i = ∣ l₀ i ∣ + ∣ u₀ i ∣

    in-bounds : ∀ x → _∈ᴮ[_,_] {p} x l₀ u₀ → Bounded p c x
    in-bounds x x∈ i i<p = ∣∣≤-intro
      (≤-trans (_∈[_,_].hi (x∈ i i<p)) (≤-trans (x≤∣x∣ _) (≤-respʳ-≈ (+-comm _ _) (x≤x+y (0≤∣x∣ _)))))
      (≤-trans (-‿anti-≤ (_∈[_,_].lo (x∈ i i<p)))
        (≤-trans (x≤∣x∣ _) (≤-respˡ-≈ refl (≤-trans (≤-reflexive (∣-x∣≈∣x∣ (l₀ i))) (x≤x+y (0≤∣x∣ _))))))

    found = active N c

    N′ : Deep p D d
    N′ = proj₁ found

    β : Point
    β = proj₁ (proj₂ (proj₂ found))

    V : Matrix
    V = weight-product N

    lin : Point → Point
    lin x j = (Σ[< p ] (λ i → V j i * x i)) + β j

    radius = interior-radius arch inside

    ρ : ℕ
    ρ = proj₁ radius

    C : A
    C = Σ[< p ] (λ i → Σ[< d ] (λ q → ∣ R i q ∣))

    bound = bound-ℕ arch C

    ε : A
    ε = 1/[1+ ρ ⊗ proj₁ bound ]

    y₀ l u : Point
    y₀ j = lin x₀ j
    l j = y₀ j - ε
    u j = y₀ j + ε

    0≤ε : 0# ≤ ε
    0≤ε = 0≤1/[1+] (ρ ⊗ proj₁ bound)

    -ε≤ε : (- ε) ≤ ε
    -ε≤ε = ≤-trans (<⇒≤ (0<⇒-<0 (0<1/[1+] (ρ ⊗ proj₁ bound)))) 0≤ε

    -- y − y₀, cut off at ± ε
    clip : Point → Point
    clip y q = ((y q - y₀ q) ⊔ (- ε)) ⊓ ε

    ∣clip∣ : ∀ y q → ∣ clip y q ∣ ≤ ε
    ∣clip∣ y q = ∣∣≤-intro (x⊓y≤y _ _)
      (≤-respʳ-≈ (-‿involutive ε) (-‿anti-≤ (⊓-glb (y≤x⊔y _ _) -ε≤ε)))
      where open import Algebra.Properties.Ring (CommutativeRing.ring CR) using (-‿involutive)

    step : Point → Point
    step y i = Σ[< d ] (λ q → R i q * clip y q)

    at : Point → Point
    at y i = x₀ i + step y i

    close : ∀ y → Close p 1/[1+ ρ ] x₀ (at y)
    close y i i<p = ∣∣≤-resp-≈ (sym (solve 2 (λ x s → x :- (x :+ s) := :- s) refl (x₀ i) (step y i)))
      (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ (step y i)))
      (≤-trans (Σ-∣∣≤ (λ q → R i q * clip y q) d)
      (≤-trans (Σ-mono< d (λ q _ → ∣*∣≤ (≤-refl {∣ R i q ∣}) (∣clip∣ y q)))
      (≤-respˡ-≈ (sym (Σ-*ʳ ε (λ q → ∣ R i q ∣) d))
      (≤-trans (*-mono-≤-nonneg 0≤ε (Σ-single≤ p i (λ i′ _ → nonneg-row i′) i<p))
               (*1/[1+]-⊗≤ (proj₁ bound) ρ (proj₂ bound)))))))
      where
      open import Data.Real.Abstract.Series.Base F L using (Σ-nonneg)
      nonneg-row : ∀ i′ → 0# ≤ (Σ[< d ] (λ q → ∣ R i′ q ∣))
      nonneg-row i′ = Σ-nonneg d (λ q → 0≤∣x∣ _)

    at-in : ∀ y → _∈ᴮ[_,_] {p} (at y) l₀ u₀
    at-in y = proj₂ radius (at y) (close y)

    value : ∀ y → _∈ᴮ[_,_] {d} y l u → ∀ j → j <ℕ d → ⟦ N′ ⟧ᵈ⟨ relu ⟩ (at y) j ≈ y j
    value y y∈ j j<d =
      trans (proj₂ (proj₂ (proj₂ found)) (at y) (in-bounds (at y) (at-in y)) j)
      (trans (+-cong (trans (Σ-cong p (λ i → distribˡ (V j i) (x₀ i) (step y i)))
                            (Σ-+ (λ i → V j i * x₀ i) (λ i → V j i * step y i) p)) refl)
      (trans (solve 3 (λ s t b → (s :+ t) :+ b := (s :+ b) :+ t) refl
                (Σ[< p ] (λ i → V j i * x₀ i)) (Σ[< p ] (λ i → V j i * step y i)) (β j))
      (trans (+-cong refl back)
             (solve 2 (λ z y → z :+ (y :- z) := y) refl (y₀ j) (y j)))))
      where
      clipped : ∀ q → q <ℕ d → clip y q ≈ (y q - y₀ q)
      clipped q q<d = trans (y≤x⇒x⊓y≈y′ upper) (x≤y⇒x⊔y≈y′ lower)
        where
        lower : (- ε) ≤ (y q - y₀ q)
        lower = ≤-respˡ-≈ (solve 2 (λ z e → (z :- e) :- z := :- e) refl (y₀ q) ε)
                  (+-mono-≤ (- y₀ q) (_∈[_,_].lo (y∈ q q<d)))

        upper : (y q - y₀ q) ≤ ε
        upper = ≤-respʳ-≈ (solve 2 (λ z e → (z :+ e) :- z := e) refl (y₀ q) ε)
                  (+-mono-≤ (- y₀ q) (_∈[_,_].hi (y∈ q q<d)))

        x≤y⇒x⊔y≈y′ : (- ε) ≤ (y q - y₀ q) → ((y q - y₀ q) ⊔ (- ε)) ≈ (y q - y₀ q)
        x≤y⇒x⊔y≈y′ h = y≤x⇒x⊔y≈x h

        y≤x⇒x⊓y≈y′ : (y q - y₀ q) ≤ ε → (((y q - y₀ q) ⊔ (- ε)) ⊓ ε) ≈ ((y q - y₀ q) ⊔ (- ε))
        y≤x⇒x⊓y≈y′ h = x≤y⇒x⊓y≈x (⊔-lub h -ε≤ε)
          where open import Data.Real.Abstract.Lattice.Properties L using (x≤y⇒x⊓y≈x)

      back : (Σ[< p ] (λ i → V j i * step y i)) ≈ (y j - y₀ j)
      back = trans (product-apply p d V R (clip y) j)
        (trans (Σ-cong< d (λ q q<d → *-cong (inverse j q j<d q<d) refl))
        (trans (Σ-δ d j (clip y) j<d) (clipped j j<d)))

    l<u : ∀ j → j <ℕ d → l j < u j
    l<u j _ = +-mono-<ˡ (y₀ j) (<-trans (0<⇒-<0 (0<1/[1+] (ρ ⊗ proj₁ bound))) (0<1/[1+] (ρ ⊗ proj₁ bound)))

    box : ImageBox p l₀ u₀ d ⟦ N′ ⟧ᵈ⟨ relu ⟩
    box = record { l = l ; u = u ; l<u = l<u ; section = λ y → at y , at-in y ; attains = value }

  active-image : Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ × ImageBox p l₀ u₀ d ⟦ N′ ⟧ᵈ⟨ relu ⟩)
  active-image = N′ , proj₁ (proj₂ found) , box

  active-affine : Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ ×
    Σ[ box ∈ ImageBox p l₀ u₀ d ⟦ N′ ⟧ᵈ⟨ relu ⟩ ] PairsAffine box)
  active-affine = N′ , proj₁ (proj₂ found) , box ,
    image⇒affine arch (network-uc arch relu-uc′ N′ l₀ u₀) box

  -- For likelihood ratios, with inputs from the box as data.
  active-sizes : ∀ t → Σ[ N′ ∈ Deep p D d ] (SameWeights N N′ ×
    (∀ {Θ : Set t} (s : Θ → Inputs p l₀ u₀ → A) →
      Sufficient s d (λ x → ⟦ N′ ⟧ᵈ⟨ relu ⟩ (proj₁ x)) 2 →
      ∀ n → Sufficient s d (λ x → ⟦ N′ ⟧ᵈ⟨ relu ⟩ (proj₁ x)) n))
  active-sizes t = N′ , proj₁ (proj₂ found) , λ s suff →
    box-data-sizes s d (λ x → ⟦ N′ ⟧ᵈ⟨ relu ⟩ (proj₁ x)) arch l u l<u
      (record { section = λ y → at y , at-in y ; attains = value })
      (inputs-from-box p l₀ u₀ d ⟦ N′ ⟧ᵈ⟨ relu ⟩ (network-uc arch relu-uc′ N′ l₀ u₀)) suff

------------------------------------------------------------------------
-- The hypothesis on the weights can be met: identity matrices, at any
-- depth and width.

identity-inverse : ∀ D d → RightInverse d d (weight-product (identity-network D d)) δ
identity-inverse D d j k j<d _ = trans (Σ-cong< d (λ l _ → *-cong (entry D j l j<d) refl)) (Σ-δ d j (λ l → δ l k) j<d)
  where
  entry : ∀ D j k → j <ℕ d → weight-product (identity-network D d) j k ≈ δ j k
  entry ℕ.zero    j k _   = refl
  entry (ℕ.suc D) j k j<d =
    trans (Σ-cong d (λ l → *-cong (entry D j l j<d) refl)) (Σ-δ d j (λ l → δ l k) j<d)
