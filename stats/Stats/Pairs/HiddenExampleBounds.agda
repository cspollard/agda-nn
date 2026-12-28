{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- For Stats.Pairs.HiddenExample: the head h of the pairs is the log
-- marginal likelihood at the pool, and the posteriors of a pair have
-- masses at least c > 0, the same for all pairs.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HiddenExampleBounds (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using ([]; _∷_) renaming (Vec to Tuple)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; sym; trans; +-identityʳ; zeroˡ; ≤-trans; ≤-reflexive; 0-least)
  renaming (_*_ to _·ᶜ_)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_) renaming (Σ to ΣS)
open ExpFamAlg signedRing using (sumV)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open ExpWeight lem₁ using (atSg)
open SignedOrderTotal lem₁ using (≤S-stable) renaming (_<S_ to _<F_)
open EmbeddingSizeReals lem₁ using (isNaturalExp) renaming (expS to exp)
open BoolOn S using (BoolQ; trueQ; falseQ)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; 0<1; <⇒≤; *-pos; ≤-antisym; +-mono-<) renaming (_≤_ to _≤F_; ≤-refl to ≤F-refl;
  ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; <-respˡ-≈ to <-respˡ; <-respʳ-≈ to <-respʳ;
  ≤-<-trans to ≤<-trans)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; +-mono-<-≤; +-mono-<ˡ; -‿anti-<; 0≤+0≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; 0≤∣x∣; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (isExp; exp-mono-<) renaming (exp-cong to exp-congˢ)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-mono-≤)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_)

open import UAT.Base F L using (Point)
open import UAT.Pairs.SmallStatements F L isNaturalExp using (Normalises; sixtyfour; mean; sumᶠ)
open import UAT.Pairs.StableStatements F L using (Filled)
open import UAT.Pairs.TuplesStable F L using (tupleEps)

open import Stats.Pairs.Affine lem₁ using (module ContainsBox; ext-<; res-in)
open import Stats.Pairs.Coordinates lem₁ using (ext; res)
open import Stats.Pairs.LossBase lem₁ using (Val; val-≃; nn; nn-val)
open import Stats.Pairs.SmallStatements lem₁ using (Ball)
import Stats.Pairs.PerfectExample lem₁ as PE
open import Stats.Pairs.HiddenStatements lem₁
open import Stats.Pairs.SmallExampleModel lem₁ using (Datum; tv; tv≥0; tv≤1)
open import Stats.Pairs.SmallExampleLoss lem₁ using (normaliser)
open import Stats.Pairs.HiddenExampleModel lem₁
open import Stats.Pairs.HiddenExampleMinimal lem₁ using (ℓ; marginals; minimal)

private
  module R = CommutativeRing signedRing

------------------------------------------------------------------------
-- normalisers grow with the log-weights

private
  abstract
    normaliser-mono : ∀ (a b : Fin 2 → Sg) u v → (∀ i → a i ≤F b i) → Normalises a u → Normalises b v → u ≤F v
    normaliser-mono a b u v le nu nv v<u = ≤F-refl {1S} (<-respʳ nv (<-respˡ nu sum<))
      where
      term : ∀ i → exp (a i - u) <F exp (b i - v)
      term i = exp-mono-< (≤<-trans (+-mono-≤ (-S u) (le i)) (+-mono-<ˡ (b i) (-‿anti-< v<u)))

      sum< : (exp (a zero - u) +S (exp (a (suc zero) - u) +S 0S)) <F (exp (b zero - v) +S (exp (b (suc zero) - v) +S 0S))
      sum< = +-mono-<-≤ (term zero) (+-mono-≤ 0S (<⇒≤ (term (suc zero))))

    normaliser-unique : ∀ (a : Fin 2 → Sg) u v → Normalises a u → Normalises a v → u ≃ v
    normaliser-unique a u v nu nv = ≤-antisym (normaliser-mono a a u v (λ _ → ≤F-refl) nu nv)
      (normaliser-mono a a v u (λ _ → ≤F-refl) nv nu)

    term≤1 : ∀ (a : Fin 2 → Sg) u → Normalises a u → ∀ i → exp (a i - u) ≤F 1S
    term≤1 a u nu zero = ≤F-respʳ nu (≤F-respˡ (R.+-identityʳ _)
      (+-mono-≤ˡ (exp (a zero - u)) (0≤+0≤ (<⇒≤ (exp-pos _)) ≤F-refl)))
    term≤1 a u nu (suc zero) = ≤F-respʳ nu (≤F-respˡ (R.trans (R.+-identityˡ _) (R.+-identityʳ _))
      (+-mono-≤ (exp (a (suc zero) - u) +S 0S) (<⇒≤ (exp-pos (a zero - u)))))

------------------------------------------------------------------------
-- the head, on the pools of pairs

h : Vec 1 → Fin 2 → Sg
h z i = ℓᶻ 2 z i

private
  abstract
    -- the exponent grows with the sum
    E-mono : ∀ (z z′ : Vec 1) i ψ → z zero ≤F z′ zero → E 2 z i ψ ≤F (0S +S E 2 z′ i ψ)
    E-mono z z′ i ψ le = ≤F-respˡ (R.sym (E-is 2 z i ψ))
      (≤F-respʳ (R.sym (R.trans (R.+-identityˡ _) (E-is 2 z′ i ψ)))
        (+-mono-≤ _ (+-mono-≤ 0S (*-mono-≤-nonneg (0≤η i ψ) le))))

    h-mono : ∀ (z z′ : Vec 1) i → z zero ≤F z′ zero → h z i ≤F h z′ i
    h-mono z z′ i le = ≤F-respˡ (solve 2 (λ x y → (x :+ (:- y)) :+ y := x) R.refl (h z i) (h z′ i))
      (≤F-respʳ (R.+-identityˡ _) (+-mono-≤ (h z′ i) (ℓᶻ-close 2 2 z z′ i 0S (λ ψ → E-mono z z′ i ψ le))))

abstract
  respects : Respects η A-stat finη finA ρ α PE.t 0 PE.t (ℓ PE.t {2}) h
  respects z z′ same i = ≤-antisym (h-mono z z′ i (≤F-respʳ (same zero) ≤F-refl))
    (h-mono z′ z i (≤F-respˡ (same zero) ≤F-refl))

private
  sum : (Fin 2 → Datum) → Vec 1
  sum xs = sumV (λ m → PE.t (xs m))

  z₀ z₂ : Vec 1
  z₀ _ = 0S
  z₂ _ = 1S +S 1S

  abstract
    sum-range : ∀ xs → (z₀ zero ≤F sum xs zero) × (sum xs zero ≤F z₂ zero)
    sum-range xs =
      0≤+0≤ (tv≥0 (xs zero)) (0≤+0≤ (tv≥0 (xs (suc zero))) ≤F-refl) ,
      +-mono-≤-≤ (tv≤1 (xs zero)) (≤F-respˡ (R.sym (R.+-identityʳ _)) (tv≤1 (xs (suc zero))))

-- the log-weights at the pairs
weights : (Fin 2 → Datum) → Fin 2 → Sg
weights xs i = α i +S ℓ PE.t xs i

private
  lo hi : Fin 2 → Sg
  lo i = α i +S h z₀ i
  hi i = α i +S h z₂ i

-- abstract: comparing terms with the normaliser or c in them must not
-- unfold them
abstract
  U : Sg
  U = proj₁ (normaliser hi)

  U-normalises : Normalises hi U
  U-normalises = proj₂ (normaliser hi)

private
  low : Fin 2 → Sg
  low i = exp (lo i - U)

abstract
  c : Sg
  c = low zero *S low (suc zero)

  c-is : c ≃ (low zero *S low (suc zero))
  c-is = R.refl

private
  abstract
    low≤1 : ∀ i → low i ≤F 1S
    low≤1 i = ≤F-trans (exp-mono-≤ (+-mono-≤ (-S U) (+-mono-≤ˡ (α i) (h-mono z₀ z₂ i z₀≤z₂))))
      (term≤1 hi U U-normalises i)
      where
      z₀≤z₂ : z₀ zero ≤F z₂ zero
      z₀≤z₂ = 0≤+0≤ (<⇒≤ 0<1) (<⇒≤ 0<1)

    c≤low : ∀ i → c ≤F low i
    c≤low zero = ≤F-respˡ (R.sym c-is) (≤F-respʳ (R.*-identityˡ (low zero)) (≤F-respˡ (R.*-comm (low (suc zero)) (low zero))
      (*-mono-≤-nonneg (<⇒≤ (exp-pos (lo zero - U))) (low≤1 (suc zero)))))
    c≤low (suc zero) = ≤F-respˡ (R.sym c-is) (≤F-respʳ (R.*-identityˡ (low (suc zero)))
      (*-mono-≤-nonneg (<⇒≤ (exp-pos (lo (suc zero) - U))) (low≤1 zero)))

abstract
  0<c : 0S <F c
  0<c = <-respʳ (R.sym c-is) (*-pos (exp-pos (lo zero - U)) (exp-pos (lo (suc zero) - U)))

  -- the masses of the posterior of a pair
  mass≥c : ∀ xs u → Normalises (weights xs) u → ∀ i → c ≤F exp (weights xs i - u)
  mass≥c xs u nu i = ≤F-trans (c≤low i) (exp-mono-≤ (≤F-trans
      (+-mono-≤ (-S U) (+-mono-≤ˡ (α i) (h-mono z₀ (sum xs) i (proj₁ (sum-range xs)))))
      (+-mono-≤ˡ (weights xs i) (-‿anti u≤U))))
    where
    u≤U : u ≤F U
    u≤U = normaliser-mono (weights xs) hi u U
      (λ j → +-mono-≤ˡ (α j) (h-mono (sum xs) z₂ j (proj₂ (sum-range xs)))) nu U-normalises

    -‿anti : u ≤F U → (-S U) ≤F (-S u)
    -‿anti le lt = le (<-respˡ (-‿inv U) (<-respʳ (-‿inv u) (-‿anti-< lt)))
      where
      -‿inv : ∀ (x : Sg) → (-S (-S x)) ≃ x
      -‿inv x = solve 1 (λ x → :- (:- x) := x) R.refl x

  -- true and guessed posteriors are the same
  odds≃0 : ∀ xs u v → Normalises (weights xs) u → Normalises (weights xs) v → ∀ i →
    ((weights xs i - u) - (weights xs i - v)) ≃ 0S
  odds≃0 xs u v nu nv i = R.trans (R.+-cong R.refl (R.-‿cong (R.+-cong R.refl (R.-‿cong
      (R.sym (normaliser-unique (weights xs) u v nu nv))))))
    (R.-‿inverseʳ (weights xs i - u))
