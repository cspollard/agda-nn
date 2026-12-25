{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Universality at every depth, for vector-valued targets, for an
-- activation σ that is uniformly continuous on every interval and not a
-- polynomial.
--
--   VectorUAT σ p D k l u   σ-networks of depth D with p inputs and k
--                           outputs approximate every f whose k
--                           coordinates are uniformly continuous on the
--                           box [ l , u ] of Aᵖ
--   relu-nonpoly            relu is not a polynomial
--   relu-deep-uat           ReLU networks of every depth D ≥ 1 are
--                           universal, in every dimension
--   continuous-deep-uat     so are σ-networks
--   continuous-uat          and for vector targets
--
-- over an Archimedean, Cauchy-complete field.  Neither excluded middle
-- nor a total order is used.
--
-- Route.  Shallow σ-networks are universal in every dimension
-- (leshno-⇒).  So are shallow ReLU networks (leshno-⇒ for relu, which is
-- no polynomial by leshno-⇐ and the one-dimensional relu-uat); padding
-- with identity layers gives ReLU networks of any depth, and
-- deep-transfer turns them into σ-networks of the same depth.  A vector
-- target is the k scalar networks side by side (UAT.Act.Stack).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Vector
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.Empty using (⊥-elim)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; IsCauchyComplete)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈)
open import Data.Real.Abstract.Field.Properties F using (0<⇒-<0; +-mono-<ˡ)

open import UAT.Base F L using (Point; _∈ᴮ[_,_]; IsUniformlyContinuousᴮ)
open import UAT.Net.Shallow F L using (relu)
open import UAT.Net.Deep F L using (Deep; ⟦_⟧ᵈ; DeepReLU-UAT; relu-cong; padᵈ; ⟦padᵈ⟧; zeroᵈ)
open import UAT.Poly.Bernstein F L using (0ᵖ; 1ᵖ)
open import UAT.Act.Base F L
  using (⟦_⟧ᵈ⟨_⟩; NonPoly; Cong; DeepUAT; Shallow-UAT; Shallow-UAT⇒DeepUAT; DeepUAT⇒DeepReLU)
open import UAT.Act.Continuity F L using (LocallyUC)
open import UAT.Act.Leshno F L using (leshno-⇐; leshno-⇒)
open import UAT.Act.Stack F L using (stackₖ; ⟦stackₖ⟧⟨⟩)
open import UAT.Act.Transfer F L using (relu-lip; deep-transfer; approxReLU)
open import UAT.ReLU.Interval F L using (relu-uat)
open import UAT.Pairs.Onto F L using (locally-cong)
open import Upstream.Continuity.IntermediateValue F L using (uc-restrict)

------------------------------------------------------------------------
-- Statements

VectorUAT : (σ : Op₁ A) (p D k : ℕ) (l u : Point) → Set (a ⊔ˡ ℓ₃)
VectorUAT σ p D k l u =
  ∀ (f : Point → Point) → (∀ j → j <ℕ k → IsUniformlyContinuousᴮ p l u (λ x → f x j)) →
  ∀ n → Σ[ N ∈ Deep p D k ]
    (∀ x → _∈ᴮ[_,_] {p} x l u → ∀ j → j <ℕ k → ∣ f x j - ⟦ N ⟧ᵈ⟨ σ ⟩ x j ∣ ≤ 1/[1+ n ])

------------------------------------------------------------------------
-- ReLU

private
  relu-ucσ : ∀ l u → IsUniformlyContinuous l u relu
  relu-ucσ l u = record { ω = λ n → n ; est = λ n x y _ _ close → relu-lip close }

relu-nonpoly : IsArchimedean → NonPoly relu
relu-nonpoly arch = leshno-⇐ relu relu-cong arch (relu-uat arch 0ᵖ 1ᵖ)

private
  -- One hidden layer, then identity layers.
  pad-to : ∀ {m} D → Deep m 1 1 → Deep m (suc D) 1
  pad-to zero    N = N
  pad-to (suc D) N = padᵈ (pad-to D N)

  ⟦pad-to⟧ : ∀ {m} D (N : Deep m 1 1) x → ⟦ pad-to D N ⟧ᵈ x 0 ≈ ⟦ N ⟧ᵈ x 0
  ⟦pad-to⟧ zero    N x = refl
  ⟦pad-to⟧ (suc D) N x = trans (⟦padᵈ⟧ (pad-to D N) x) (⟦pad-to⟧ D N x)

module _ (arch : IsArchimedean) (CC : IsCauchyComplete) where

  relu-deep-uat : ∀ p D l u → DeepReLU-UAT p (suc D) l u
  relu-deep-uat p D l u f uc n = pad-to D (proj₁ (shallow f uc n)) , λ x x∈ →
    ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (⟦pad-to⟧ D (proj₁ (shallow f uc n)) x))))
               (proj₂ (shallow f uc n) x x∈)
    where
    shallow : DeepReLU-UAT p 1 l u
    shallow = DeepUAT⇒DeepReLU (Shallow-UAT⇒DeepUAT
      (leshno-⇒ arch CC relu relu-cong relu-ucσ (relu-nonpoly arch) p l u))

  --------------------------------------------------------------------
  -- A general activation

  module _ {σ : Op₁ A} (loc : LocallyUC σ) (np : NonPoly σ) where

    private
      cσ : Cong σ
      cσ = locally-cong arch loc

      -- LocallyUC asks for l < u: restrict from a larger interval.
      ucσ : ∀ l u → IsUniformlyContinuous l u σ
      ucσ l u = uc-restrict low high (loc wide)
        where
        lo hi : A
        lo = (l ⊓ u) - 1#
        hi = (l ⊔ u) + 1#

        below : ∀ x → (x - 1#) < x
        below x = <-respʳ-≈ (+-identityʳ x) (+-mono-<ˡ x (0<⇒-<0 0<1))

        above : ∀ x → x < (x + 1#)
        above x = <-respˡ-≈ (+-identityʳ x) (+-mono-<ˡ x 0<1)

        low : lo ≤ l
        low = ≤-trans (<⇒≤ (below (l ⊓ u))) (x⊓y≤x l u)

        high : u ≤ hi
        high = ≤-trans (y≤x⊔y l u) (<⇒≤ (above (l ⊔ u)))

        wide : lo < hi
        wide = <-≤-trans (below (l ⊓ u)) (≤-trans (≤-trans (x⊓y≤x l u) (x≤x⊔y l u)) (<⇒≤ (above (l ⊔ u))))

      shallowσ : ∀ d l u → Shallow-UAT σ d l u
      shallowσ = leshno-⇒ arch CC σ cσ ucσ np

    continuous-deep-uat : ∀ p D l u → DeepUAT σ p (suc D) l u
    continuous-deep-uat p D l u =
      deep-transfer σ cσ arch (approxReLU σ (shallowσ 1)) p (suc D) l u (relu-deep-uat p D l u)

    continuous-uat : ∀ p D k l u → VectorUAT σ p (suc D) k l u
    continuous-uat p D k l u f uc n = stackₖ k g , within
      where
      scalar : ∀ j → j <ℕ k → Σ[ N ∈ Deep p (suc D) 1 ]
               (∀ x → _∈ᴮ[_,_] {p} x l u → ∣ f x j - ⟦ N ⟧ᵈ⟨ σ ⟩ x 0 ∣ ≤ 1/[1+ n ])
      scalar j j<k = continuous-deep-uat p D l u (λ x → f x j) (uc j j<k) n

      pick′ : ∀ j → Dec (j <ℕ k) → Deep p (suc D) 1
      pick′ j (yes j<k) = proj₁ (scalar j j<k)
      pick′ j (no _)    = zeroᵈ

      g : ℕ → Deep p (suc D) 1
      g j = pick′ j (j ℕP.<? k)

      good : ∀ j → (d : Dec (j <ℕ k)) → j <ℕ k → ∀ x → _∈ᴮ[_,_] {p} x l u →
             ∣ f x j - ⟦ pick′ j d ⟧ᵈ⟨ σ ⟩ x 0 ∣ ≤ 1/[1+ n ]
      good j (yes j<k′) _   = proj₂ (scalar j j<k′)
      good j (no j≮k)   j<k = ⊥-elim (j≮k j<k)

      within : ∀ x → _∈ᴮ[_,_] {p} x l u → ∀ j → j <ℕ k →
               ∣ f x j - ⟦ stackₖ k g ⟧ᵈ⟨ σ ⟩ x j ∣ ≤ 1/[1+ n ]
      within x x∈ j j<k =
        ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (⟦stackₖ⟧⟨⟩ cσ k g x j j<k))))
                   (good j (j ℕP.<? k) j<k x x∈)
