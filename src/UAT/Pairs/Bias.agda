{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- For an activation that is not constant, and has a derivative on every
-- interval, any weights whose product has a right inverse become a network
-- whose image contains a box, by a choice of the biases.
--
--   NonConstant σ      σ (x + h) # σ x for some x and h
--   nonpoly⇒nonconstant   the case k = 1 of NonPoly
--   slope-point        then σ′ s # 0 for some s
--   slope⇒nonconstant  conversely, a slope apart from 0 at one point suffices
--                      (so sin, exp, logistic qualify)
--   weight-product N   W_D ⋯ W₀
--   SameWeights N N′   the two networks differ only in the biases
--   rebias σ s N x     N with the biases that put every pre-activation of
--                      the input x at s
--   nonconstant-biases for every input x these biases have a Jacobian with
--                      a right inverse, if weight-product N has one
--   nonconstant-box, nonpoly-box   so the image contains a box
--
-- Of "σ is not a polynomial" only "σ is not constant" is used: a polynomial
-- of degree at least 1 serves as well.  (That the network is not itself
-- affine plays no role for the image.)  Without a hypothesis on the
-- weights the statement is false for every σ: with weights 0 a network is
-- constant.
--
-- The Jacobian is (σ′ s)ᴰ · W_D ⋯ W₀, since all slopes are σ′ s.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Bias
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Function.Bundles using (module Equivalence)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; small-modulus; IsCauchyComplete)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣-cong; ∣∣≤-resp-≈; ∣+∣≤; ∣-x∣≈∣x∣; ∣x*y∣≈∣x∣*∣y∣; ∣x-y∣≈∣y-x∣; ∣∣≤-nonneg; ≈0⇒∣∣≤; 0≤⇒∣x∣≈x;
         #0⇒0<∣x∣; 0<∣x∣⇒#0)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Field.Properties F
  using (0<⇒-<0; +-mono-<ˡ; _⁻¹[_]; ⁻¹-inverse; +-reflects-<; *-mono-<-pos; x≤x+y)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ-*ˡ)

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩; NonPoly)
open import UAT.Act.Continuity F L using (Differentiable)
open import UAT.Base F L using (Point)
open import UAT.Net.Deep F L using (Affine; aff; Deep; out; hid)
open import UAT.Pairs.Jacobian F L using (SlopesAt; jacobian; differentiable⇒strict; network-box)
open import UAT.Pairs.Newton F L using (RightInverse; BoxNear)
open import UAT.Pairs.Strict F L using (Matrix; StrictAt; StrictAt-resp; product)
open import Upstream.Derivative.Slope F L using (nonzero-slope)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- A point of nonzero slope

NonConstant : Op₁ A → Set (a ⊔ˡ ℓ₂)
NonConstant σ = Σ[ x ∈ A ] Σ[ h ∈ A ] (σ (x + h) # σ x)

nonpoly⇒nonconstant : ∀ {σ} → NonPoly σ → NonConstant σ
nonpoly⇒nonconstant np = proj₁ (np 1) , proj₁ (proj₂ (np 1)) , Equivalence.from #⇔-#0 (proj₂ (proj₂ (np 1)))

slope-point : IsArchimedean → ∀ {σ σ′} → Differentiable σ σ′ → NonConstant σ → Σ[ s ∈ A ] (σ′ s # 0#)
slope-point arch {σ} {σ′} D (x , h , apart) = proj₁ found , proj₂ (proj₂ found)
  where
  y l u : A
  y = x + h
  l = (x ⊓ y) - 1#
  u = (x ⊔ y) + 1#

  l<⊓ : l < (x ⊓ y)
  l<⊓ = <-respʳ-≈ (+-identityʳ _) (+-mono-<ˡ (x ⊓ y) (0<⇒-<0 0<1))

  ⊔<u : (x ⊔ y) < u
  ⊔<u = <-respˡ-≈ (+-identityʳ _) (+-mono-<ˡ (x ⊔ y) 0<1)

  x∈ : x ∈[ l , u ]
  x∈ = mk∈ (≤-trans (<⇒≤ l<⊓) (x⊓y≤x x y)) (≤-trans (x≤x⊔y x y) (<⇒≤ ⊔<u))

  y∈ : y ∈[ l , u ]
  y∈ = mk∈ (≤-trans (<⇒≤ l<⊓) (x⊓y≤y x y)) (≤-trans (y≤x⊔y x y) (<⇒≤ ⊔<u))

  l<u : l < u
  l<u = <-≤-trans l<⊓ (≤-trans (x⊓y≤x x y) (_∈[_,_].hi x∈))

  found = nonzero-slope arch (D l<u) y∈ x∈ apart

-- Conversely one nonzero slope makes σ not constant: σ (t + h) − σ t is
-- s h up to ε h, for some ε < ∣ s ∣ and h = 1/[1+ ω ].
slope⇒nonconstant : IsArchimedean → ∀ {σ s t} → StrictAt σ s t → s # 0# → NonConstant σ
slope⇒nonconstant arch {σ} {s} {t} S s#0 = t , h , Equivalence.from #⇔-#0 (0<∣x∣⇒#0 rise)
  where
  open StrictAt S

  small = small-modulus arch (#0⇒0<∣x∣ s#0)

  n : ℕ
  n = proj₁ small

  h ε Δσ : A
  h  = 1/[1+ ω n ]
  ε  = 1/[1+ n ]
  Δσ = σ (t + h) - σ t

  h≈ : ((t + h) - t) ≈ h
  h≈ = solve 2 (λ t h → (t :+ h) :- t := h) refl t h

  error : ∣ Δσ - (s * h) ∣ ≤ (ε * h)
  error = ≤-respʳ-≈ (*-cong refl (trans (∣∣-cong h≈) (0≤⇒∣x∣≈x (0≤1/[1+] (ω n)))))
    (∣∣≤-resp-≈ (+-cong refl (-‿cong (*-cong refl h≈)))
      (est n (t + h) t
        (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (t + h) t) (∣∣≤-resp-≈ (sym h≈) (∣∣≤-nonneg (0≤1/[1+] (ω n)))))
        (≈0⇒∣∣≤ (-‿inverseʳ t) (0≤1/[1+] (ω n)))))

  linear : (∣ s ∣ * h) ≤ (∣ Δσ ∣ + (ε * h))
  linear = ≤-respˡ-≈ (trans (∣x*y∣≈∣x∣*∣y∣ s h) (*-cong refl (0≤⇒∣x∣≈x (0≤1/[1+] (ω n)))))
    (∣∣≤-resp-≈ (solve 2 (λ d l → d :+ (:- (d :- l)) := l) refl Δσ (s * h))
      (∣+∣≤ (≤-refl {∣ Δσ ∣}) (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ _)) error)))

  rise : 0# < ∣ Δσ ∣
  rise = +-reflects-< (ε * h) (<-respˡ-≈ (sym (+-identityˡ _))
    (<-≤-trans (*-mono-<-pos (0<1/[1+] (ω n)) (≤-<-trans (x≤x+y (0≤1/[1+] n)) (proj₂ small))) linear))

------------------------------------------------------------------------
-- Weights and biases

weight-product : ∀ {m D n} → Deep m D n → Matrix
weight-product (out B)         = Affine.W B
weight-product (hid {k} B N) = product k (weight-product N) (Affine.W B)

data SameWeights : ∀ {m D n} → Deep m D n → Deep m D n → Set a where
  out : ∀ {m n W b b′} → SameWeights (out {m} {n} (record { W = W ; b = b })) (out (record { W = W ; b = b′ }))
  hid : ∀ {m k D n W b b′} {N N′ : Deep k D n} → SameWeights N N′ →
        SameWeights (hid {m} (record { W = W ; b = b }) N) (hid (record { W = W ; b = b′ }) N′)

-- The biases bⱼ = s − Σᵢ Wⱼᵢ xᵢ; the output layer keeps its own.
shifted : ∀ {m n} → A → Affine m n → Point → Affine m n
shifted {m} s B x = record { W = W ; b = λ j → s - (Σ[< m ] (λ i → W j i * x i)) }
  where open Affine B

rebias : (σ : Op₁ A) (s : A) → ∀ {m D n} → Deep m D n → Point → Deep m D n
rebias σ s (out B)   x = out B
rebias σ s (hid B N) x = hid (shifted s B x) (rebias σ s N (λ j → σ (aff (shifted s B x) x j)))

rebias-weights : ∀ σ s {m D n} (N : Deep m D n) x → SameWeights N (rebias σ s N x)
rebias-weights σ s (out B)   x = out
rebias-weights σ s (hid B N) x = hid (rebias-weights σ s N _)

-- Every pre-activation is s.
shifted-at : ∀ {m n} s (B : Affine m n) x j → s ≈ aff (shifted s B x) x j
shifted-at s B x j = solve 2 (λ s w → s := w :+ (s :- w)) refl s _

rebias-slopes : ∀ {σ s c} → StrictAt σ c s → ∀ {m D n} (N : Deep m D n) x →
                SlopesAt σ (λ _ _ → c) (rebias σ s N x) x
rebias-slopes S (out B)   x = tt
rebias-slopes S (hid B N) x = (λ j _ → StrictAt-resp refl (shifted-at _ B x j) S) , rebias-slopes S N _

------------------------------------------------------------------------
-- The Jacobian

power : A → ℕ → A
power c zero    = 1#
power c (suc n) = c * power c n

product-scale : ∀ k c c′ (J′ J : Matrix) j i →
  product k (λ j l → c * J′ j l) (λ l i → c′ * J l i) j i ≈ ((c * c′) * product k J′ J j i)
product-scale k c c′ J′ J j i =
  trans (Σ-cong k (λ l → solve 4 (λ c x c′ y → (c :* x) :* (c′ :* y) := (c :* c′) :* (x :* y)) refl c (J′ j l) c′ (J l i)))
        (Σ-*ˡ (c * c′) (λ l → J′ j l * J l i) k)

rebias-jacobian : ∀ σ s c {m D n} (N : Deep m D n) x j i →
  jacobian (λ _ _ → c) (rebias σ s N x) j i ≈ (power c D * weight-product N j i)
rebias-jacobian σ s c (out B)         x j i = sym (*-identityˡ _)
rebias-jacobian σ s c {D = suc D} (hid {k} B N) x j i =
  trans (Σ-cong k (λ l → *-cong (rebias-jacobian σ s c N _ j l) refl))
  (trans (product-scale k (power c D) c (weight-product N) (Affine.W B) j i)
         (*-cong (*-comm (power c D) c) refl))

power-inverse : ∀ {c e} → (c * e) ≈ 1# → ∀ n → (power c n * power e n) ≈ 1#
power-inverse ce≈1 zero    = *-identityˡ 1#
power-inverse {c} {e} ce≈1 (suc n) =
  trans (solve 4 (λ c p e q → (c :* p) :* (e :* q) := (c :* e) :* (p :* q)) refl c (power c n) e (power e n))
  (trans (*-cong ce≈1 (power-inverse ce≈1 n)) (*-identityˡ 1#))

module _ {σ : Op₁ A} {s c : A} (S : StrictAt σ c s) (c#0 : c # 0#) where

  private
    e : A
    e = c ⁻¹[ c#0 ]

  slope-biases : ∀ {m D n} (N : Deep m D n) {R} → RightInverse m n (weight-product N) R → ∀ x →
    SlopesAt σ (λ _ _ → c) (rebias σ s N x) x ×
    RightInverse m n (jacobian (λ _ _ → c) (rebias σ s N x)) (λ i k → power e D * R i k)
  slope-biases {m} {D} N {R} inverse x = rebias-slopes S N x , λ j k j<n k<n →
    trans (Σ-cong m (λ i → *-cong (rebias-jacobian σ s c N x j i) refl))
    (trans (product-scale m (power c D) (power e D) (weight-product N) R j k)
    (trans (*-cong (power-inverse (⁻¹-inverse c#0) D) (inverse j k j<n k<n)) (*-identityˡ _)))

------------------------------------------------------------------------
-- The theorems

module _ (arch : IsArchimedean) {σ σ′ : Op₁ A} (diff : Differentiable σ σ′) (nc : NonConstant σ) where

  nonconstant-biases : ∀ {m D n} (N : Deep m D n) {R} → RightInverse m n (weight-product N) R → ∀ x →
    Σ[ N′ ∈ Deep m D n ] (SameWeights N N′ ×
      Σ[ τ ∈ (ℕ → Point) ] Σ[ R′ ∈ Matrix ] (SlopesAt σ τ N′ x × RightInverse m n (jacobian τ N′) R′))
  nonconstant-biases N inverse x =
    rebias σ s N x , rebias-weights σ s N x , (λ _ _ → σ′ s) , _ ,
    slope-biases (differentiable⇒strict arch diff s) (proj₂ point) N inverse x
    where
    point = slope-point arch diff nc

    s : A
    s = proj₁ point

  nonconstant-box : IsCauchyComplete → ∀ {m D n} (N : Deep m D n) {R} → RightInverse m n (weight-product N) R →
    ∀ x ρ → Σ[ N′ ∈ Deep m D n ] (SameWeights N N′ × BoxNear m n ⟦ N′ ⟧ᵈ⟨ σ ⟩ x 1/[1+ ρ ])
  nonconstant-box CC N inverse x ρ =
    proj₁ biased , proj₁ (proj₂ biased) , network-box arch CC _ (proj₁ biased) x (proj₁ good) (proj₂ good) ρ
    where
    biased = nonconstant-biases N inverse x
    good = proj₂ (proj₂ (proj₂ (proj₂ biased)))

nonpoly-box : IsArchimedean → IsCauchyComplete → ∀ {σ σ′} → Differentiable σ σ′ → NonPoly σ →
  ∀ {m D n} (N : Deep m D n) {R} → RightInverse m n (weight-product N) R →
  ∀ x ρ → Σ[ N′ ∈ Deep m D n ] (SameWeights N N′ × BoxNear m n ⟦ N′ ⟧ᵈ⟨ σ ⟩ x 1/[1+ ρ ])
nonpoly-box arch CC diff np = nonconstant-box arch diff (nonpoly⇒nonconstant np) CC
