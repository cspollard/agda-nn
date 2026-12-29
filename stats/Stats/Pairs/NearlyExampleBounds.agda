{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- For Stats.Pairs.NearlyExample: the true marginals of
-- Stats.Pairs.NearlyExampleModel are within D = M ε of those of the head,
-- at pairs.  So the normalisers of the two posteriors are within D, the
-- true masses are at least c / e (almost), and the error of the head is at
-- most 2 D everywhere (error-small).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearlyExampleBounds (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Vec.Base using ([]; _∷_) renaming (Vec to Tuple)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; sym; trans; +-identityʳ; zeroˡ; *-cong; *-identityʳ; ≤-trans; ≤-reflexive)
  renaming (_*_ to _·ᶜ_)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; finite; mk≃)
open SubSemiring finite using (Is-0)
open SgLinAlg signedRing using (Vec; _≈V_; Σ-cong) renaming (Σ to ΣS)
open ExpFamAlg signedRing using (sumV; scaleA)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open ExpWeight lem₁ using (atSg)
open FinProd lem₁ using (projQ)
open SignedTest lem₁ using (_∘T_)
open SignedOrderTotal lem₁ using (≤S-stable) renaming (_<S_ to _<F_)
open EmbeddingSizeReals lem₁ using (isNaturalExp) renaming (expS to exp)
open BoolOn S using (BoolQ; trueQ; falseQ)
open SignedInstance lem₁ using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; 0<1; <⇒≤; *-pos; ≤-antisym) renaming (_≤_ to _≤F_; ≤-refl to ≤F-refl;
  ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; <-respˡ-≈ to <-respˡ; <-respʳ-≈ to <-respʳ;
  ≤-<-trans to ≤<-trans)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-<-≤; +-mono-<ˡ; -‿anti-<; -‿anti-≤; 0≤+0≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-lower; ∣∣-cong; ∣+∣≤; ∣x-y∣≈∣y-x∣; ∣-x∣≈∣x∣; 0≤*0≤; -0≈0)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (isExp; exp-mono-<; exp-0; exp-+) renaming (exp-cong to exp-congˢ)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-mono-≤)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_)

open import UAT.Base F L using (Point)
open import UAT.Pairs.SmallStatements F L isNaturalExp using (Normalises; sixtyfour; mean; posterior; logodds; sumᶠ)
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
open import Stats.Pairs.HiddenExampleMinimal lem₁ using (ℓ; marginals)

open import Stats.Pairs.FinalExampleData lem₁ using (module At)
open import Stats.Pairs.HiddenExampleBounds lem₁ using (h; respects; weights; c; 0<c; mass≥c)

open import Data.Real.Abstract.Exp.Cosh isNaturalExp isArchimedean using (cosh-square)
open import UAT.Pairs.FinalAlgebra F L isNaturalExp using (kl-normalised; cosh-four)
import UAT.Pairs.SplitStatements F L isNaturalExp as Alg
open import UAT.Pairs.SmallSquare F L isNaturalExp using (unique; sum-cong)
open import Stats.Pairs.LossBase lem₁ using (val-le)
open import Stats.Pairs.AverageFreeBase lem₁ using (FT; ft; val; _⊕ᵗ_; _⊗ᵗ_; κᵗ; Σᵗ; val-+; val-*; val-κ; val-Σ)
open import Stats.Pairs.SplitStatements lem₁ using (Logs)
open import Stats.Pairs.Split lem₁ using (normal-exists; kl-exists)
open import Stats.Pairs.NearlyStatements lem₁ using (TrueMarginals)
open import Stats.Pairs.NearlyMarginal lem₁ using (marginal-near)
open import Stats.Pairs.NearlyExampleModel lem₁
private
  module R = CommutativeRing signedRing

  0≤1 : 0S ≤F 1S
  0≤1 = <⇒≤ 0<1

  -‿anti : ∀ {x y : Sg} → x ≤F y → (-S y) ≤F (-S x)
  -‿anti = -‿anti-≤

------------------------------------------------------------------------
-- two log-weights, over variables

private
  abstract
    normaliser-mono : ∀ (a b : Fin 2 → Sg) u v → (∀ i → a i ≤F b i) → Normalises a u → Normalises b v → u ≤F v
    normaliser-mono a b u v le nu nv v<u = ≤F-refl {1S} (<-respʳ nv (<-respˡ nu sum<))
      where
      term : ∀ i → exp (a i - u) <F exp (b i - v)
      term i = exp-mono-< (≤<-trans (+-mono-≤ (-S u) (le i)) (+-mono-<ˡ (b i) (-‿anti-< v<u)))

      sum< : (exp (a zero - u) +S (exp (a (suc zero) - u) +S 0S)) <F (exp (b zero - v) +S (exp (b (suc zero) - v) +S 0S))
      sum< = +-mono-<-≤ (term zero) (+-mono-≤ 0S (<⇒≤ (term (suc zero))))

    -- log-weights within D have log-evidences within D
    evidence : ∀ (a b : Fin 2 → Sg) u v D → (∀ i → ∣ a i - b i ∣ ≤F D) → Normalises a u → Normalises b v →
      u ≤F (v +S D)
    evidence a b u v D near nu nv = normaliser-mono a (λ i → b i +S D) u (v +S D)
      (λ i → ≤F-respˡ (solve 2 (λ a b → b :+ (a :+ (:- b)) := a) R.refl (a i) (b i))
        (+-mono-≤ˡ (b i) (∣∣≤-lower (near i))))
      nu (trans-≈ nv)
      where
      trans-≈ : Normalises b v → Normalises (λ i → b i +S D) (v +S D)
      trans-≈ n = R.trans (sum-cong (λ i → exp-congˢ
        (solve 3 (λ b D v → (b :+ D) :+ (:- (v :+ D)) := b :+ (:- v)) R.refl (b i) D v))) n

    -- the term of one mass is at most 1
    mass≤1 : ∀ (a : Fin 2 → Sg) u → Normalises a u → exp (a zero - u) ≤F 1S
    mass≤1 a u nu = ≤F-respʳ nu (≤F-respˡ (R.+-identityʳ _)
      (+-mono-≤ˡ (exp (a zero - u)) (0≤+0≤ (<⇒≤ (exp-pos _)) ≤F-refl)))

    flip : ∀ (x y D : Sg) → ∣ x - y ∣ ≤F D → ∣ y - x ∣ ≤F D
    flip x y D = ≤F-respˡ (∣x-y∣≈∣y-x∣ x y)

    -- the two halves of a log-odds
    odds : ∀ (a w u v D : Sg) → ∣ a - w ∣ ≤F D → v ≤F (u +S D) → ((a - u) - (w - v)) ≤F (D +S D)
    odds a w u v D near le = ≤F-respˡ (R.sym shape) (+-mono-both (∣∣≤-lower near) v-u)
      where
      shape : ((a - u) - (w - v)) ≃ ((a - w) +S (v - u))
      shape = solve 4 (λ a u w v → (a :+ (:- u)) :+ (:- (w :+ (:- v))) := (a :+ (:- w)) :+ (v :+ (:- u))) R.refl a u w v

      v-u : (v - u) ≤F D
      v-u = ≤F-respʳ (solve 2 (λ u D → (u :+ D) :+ (:- u) := D) R.refl u D) (+-mono-≤ (-S u) le)

      +-mono-both : ∀ {x y z : Sg} → x ≤F z → y ≤F z → (x +S y) ≤F (z +S z)
      +-mono-both {x} {y} {z} p q = ≤F-trans (+-mono-≤ y p) (+-mono-≤ˡ z q)

------------------------------------------------------------------------
-- the constant: a lower bound of the masses of the true posterior.  Over
-- variables where possible, and with e^{−1} abstract: comparing terms with
-- an exponential of a signed value in them exhausts the heap

private
  z₀ : Fin 2 → Datum
  z₀ _ = 0#

  abstract
    product≤1 : ∀ (x y : Sg) → 0S ≤F y → x ≤F 1S → y ≤F 1S → (x *S y) ≤F 1S
    product≤1 x y 0≤y x≤1 y≤1 = ≤F-trans (*-mono-≤-nonneg 0≤y x≤1) (≤F-respˡ (R.sym (R.*-identityˡ y)) y≤1)

    below-one : ∀ (x : Sg) (a : Fin 2 → Sg) v → x ≤F exp (a zero - v) → Normalises a v → x ≤F 1S
    below-one x a v le nv = ≤F-trans le (mass≤1 a v nv)

    c≤1 : c ≤F 1S
    c≤1 = let v , nv = normaliser (weights z₀)
          in below-one c (weights z₀) v (mass≥c z₀ v nv zero) nv

abstract
  e⁻ : Sg
  e⁻ = exp (-S 1S)

  0<e⁻ : 0S <F e⁻
  0<e⁻ = exp-pos _

  e⁻≤1 : e⁻ ≤F 1S
  e⁻≤1 = ≤F-respʳ exp-0 (exp-mono-≤ (≤F-respʳ -0≈0 (-‿anti 0≤1)))

  e⁻≤ : ∀ y → y ≤F 1S → e⁻ ≤F exp (-S y)
  e⁻≤ y le = exp-mono-≤ (-‿anti le)

abstract
  γ : Sg
  γ = c *S e⁻

  γ-is : γ ≃ (c *S e⁻)
  γ-is = R.refl

abstract
  0<γ : 0S <F γ
  0<γ = <-respʳ (R.sym γ-is) (*-pos 0<c 0<e⁻)

  γ≤1 : γ ≤F 1S
  γ≤1 = ≤F-respˡ (R.sym γ-is) (product≤1 c e⁻ (<⇒≤ 0<e⁻) c≤1 e⁻≤1)

------------------------------------------------------------------------
-- at pairs

module Pairs (ε : Sg) (0≤ε : 0S ≤F ε) where

  open Perturbed ε 0≤ε

  D : Sg
  D = scaleA 2 ε

  abstract
    0≤D : 0S ≤F D
    0≤D = 0≤+0≤ 0≤ε (0≤+0≤ 0≤ε ≤F-refl)

  abstract
    -- the true marginals are within D of the head's
    near : ∀ (xs : Fin 2 → Datum) i → ∣ ℓ̃ xs i - ℓ PE.t xs i ∣ ≤F D
    near xs i = ≤F-respˡ (∣∣-cong (R.+-cong R.refl (R.-‿cong (R.trans (R.+-cong R.refl zeros) (R.+-identityʳ _)))))
      (marginal-near η A-stat finη finA ρ α PE.t s̃ (λ _ → 0S) ε (ℓ PE.t) ℓ̃ (marginals PE.t) truly close xs i)
      where
      zeros : ΣS 2 (λ (_ : Fin 2) → 0S) ≃ 0S
      zeros = R.trans (R.+-identityˡ _) (R.+-identityˡ _)

    near-weights : ∀ xs i → ∣ (α i +S ℓ̃ xs i) - weights xs i ∣ ≤F D
    near-weights xs i = ≤F-respˡ (∣∣-cong (solve 3 (λ x y a → x :+ (:- y) := (a :+ x) :+ (:- (a :+ y))) R.refl
      (ℓ̃ xs i) (ℓ PE.t xs i) (α i))) (near xs i)

  abstract
    almost : (DD≤1 : (D +S D) ≤F 1S) (xs : Fin 2 → Datum) → At η A-stat finη finA ρ α PE.t 0 PE.t (ℓ̃ {2}) h γ xs
    almost DD≤1 xs u v nu nv i = massᵗ , ≤F-trans
        (odds (α i +S ℓ̃ xs i) (weights xs i) u v D (near-weights xs i) v≤)
        DD≤1
      where
      a w : Fin 2 → Sg
      a j = α j +S ℓ̃ xs j
      w = weights xs

      v≤ : v ≤F (u +S D)
      v≤ = evidence w a v u D (λ j → flip (a j) (w j) D (near-weights xs j)) nv nu

      massᵗ : γ ≤F exp (a i - u)
      massᵗ = ≤F-trans step (≤F-respˡ (exp-+ (w i - v) (-S (D +S D))) (exp-mono-≤ below))
        where
        u≤ : u ≤F (v +S D)
        u≤ = evidence a w u v D (near-weights xs) nu nv

        step : γ ≤F (exp (w i - v) *S exp (-S (D +S D)))
        step = ≤F-respˡ (R.sym γ-is)
          (≤F-trans (*-mono-≤-nonneg (<⇒≤ 0<e⁻) (mass≥c xs v nv i))
            (≤F-respˡ (R.*-comm _ _) (≤F-respʳ (R.*-comm _ _)
              (*-mono-≤-nonneg (<⇒≤ (exp-pos (w i - v))) (e⁻≤ (D +S D) DD≤1)))))

        below : ((w i - v) +S (-S (D +S D))) ≤F (a i - u)
        below = ≤F-respˡ (solve 3 (λ w v D → (w :+ (:- D)) :+ (:- (v :+ D)) := (w :+ (:- v)) :+ (:- (D :+ D)))
            R.refl (w i) v D)
          (≤F-trans (+-mono-≤ (-S (v +S D)) wa) (+-mono-≤ˡ (a i) (-‿anti u≤)))
          where
          wa : (w i - D) ≤F a i
          wa = ≤F-respʳ (solve 2 (λ a D → (a :+ D) :+ (:- D) := a) R.refl (a i) D)
            (+-mono-≤ (-S D) (≤F-respˡ (solve 2 (λ w a → a :+ (w :+ (:- a)) := w) R.refl (w i) (a i))
              (+-mono-≤ˡ (a i) (∣∣≤-lower (flip (a i) (w i) D (near-weights xs i))))))

  abstract
    error-small : ∀ xs i j → ∣ error η A-stat finη finA ρ α PE.t 0 PE.t (ℓ̃ {2}) h xs i j ∣ ≤F (D +S D)
    error-small xs i j = ≤F-respˡ (∣∣-cong (R.sym (solve 4 (λ a b x y →
        (a :+ (:- b)) :+ (:- (x :+ (:- y))) := (a :+ (:- x)) :+ (y :+ (:- b))) R.refl
        (ℓ̃ xs i) (ℓ̃ xs j) (ℓ PE.t xs i) (ℓ PE.t xs j))))
      (∣+∣≤ (near xs i) (flip (ℓ̃ xs j) (ℓ PE.t xs j) D (near xs j)))

