{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Which priors see every parameter of an exponential family.  Each
-- proof has the type of the same name in Stats.Pairs.CorollaryStatements:
--
--   charges-seen    a prior that charges every neighbourhood of every θ
--   atoms-seen      a prior with an atom at every θ
--   pair-proper     δ_θ₀ + δ_θ₁, if there are no other parameters
--
--   likelihood-at   the likelihood of a data set is e^exponent, with the
--                   exponent ⟨Σ tstar, η(θ)⟩ − N A(θ)
--
-- Route for charges-seen: the exponent is a dot product with (A(θ), η(θ)), so
-- it is near its value at θ where these are near theirs, and e^s is
-- continuous in s (Stats.Pairs.ExpContinuity).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.ProperPriors (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring as RingProperties
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_; Func)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Nullary.Negation.Core using (¬_)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Continuous.ExpFamilyPostAlg using (module ExpFamilyPostAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.HeadsPrior using (module HeadsPrior)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; _+S_; -S_; 1S; signedRing; Bnd)
open OmegaSemiring A
  using (_≈_; 1#; sym; trans; +-cong; +-comm; *-identityˡ; *-identityʳ; ≤-trans; ≤-reflexive; ≤-+ʳ)
  renaming (_+_ to _⊞_; _≤_ to _≤ᶜ_)
open SgLinAlg signedRing using (Vec; _·_)
open ExpFamAlg signedRing using (sumV; scaleA)
open ExpFamilyPostAlg signedRing using (expo)
open ExpFamilyPost lem₁ using (module Posteriors)
open ExpWeight lem₁ using (expW; atSg; expW-pos; expW-fin)
open SFinite (lemOf lem₁) using (∫ᴹ)
open SFiniteNorm (lemOf lem₁) using (massP; inv-resp)
open SFiniteReweight (lemOf lem₁) using (reweightPre; mulH; ∫ᴹ-reweight)
open SignedLog lem₁ using (PosQ; PosQ-one)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Weights (lemOf lem₁) using (constW)
open HeadsPrior lem₁ using (atom-seen)
open HeadsStatements lem₁ using (Normalisable; Atom)
open PosteriorContrast lem₁ using (ηAt; pairPrior; ∫-pairPrior; sum-inverse)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Cut
open _⊑_
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (≤-respˡ-≈ to ≤F-respˡ)
open import Data.Real.Abstract.Field.Abs F L using (∣∣-cong)
open import Data.Real.Abstract.Field.Modulus F using (shrink-ˡ; shrink-ʳ)

open import Stats.Pairs.Affine lem₁ using (_≤1/_; dot-continuous)
open import Stats.Pairs.CorollaryStatements lem₁
open import Stats.Pairs.ExpContinuity lem₁ using (expW-near; expW-far)

private
  module R = CommutativeRing signedRing
  open RingProperties R.ring using (-‿distribˡ-*)

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
         {e} {D : Set e} (tstar : D → Vec k) where

  private
    Point : Set₁
    Point = Setoid.Carrier (QBS.Carrier Θ)

  -- The exponent of the likelihood, ⟨Σ tstar, η(θ)⟩ − N A(θ).
  exponent : ∀ {N} → (Fin N → D) → Point → Sg
  exponent {N} xs θ = expo (sumV (λ i → tstar (xs i))) N (ηAt {Θ} η A-stat finη finA θ) (atSg A-stat finA θ)

  likelihood-at : ∀ μ {N} (xs : Fin N → D) θ →
    map (likelihood {Θ} η A-stat finη finA tstar μ xs) ⟨$⟩ θ ≈ expW (exponent xs θ)
  likelihood-at μ {N} xs θ =
    trans (P.likData-factor (λ i → tstar (xs i)) θ) (P.priorWeight-at (sumV (λ i → tstar (xs i))) N θ)
    where module P = Posteriors {Θ} μ η A-stat finη finA

  private
    -- the exponent is the dot product of (−N , Σ tstar) with (A(θ) , η(θ))
    parameters : Point → Vec (suc k)
    parameters θ zero    = atSg A-stat finA θ
    parameters θ (suc j) = ηAt {Θ} η A-stat finη finA θ j

    weights : ∀ {N} → (Fin N → D) → Vec (suc k)
    weights {N} xs zero    = -S scaleA N 1S
    weights     xs (suc j) = sumV (λ i → tstar (xs i)) j

    exponent-dot : ∀ {N} (xs : Fin N → D) θ → exponent xs θ ≃ weights xs · parameters θ
    exponent-dot {N} xs θ = R.trans (R.+-comm _ _) (R.+-cong (-‿distribˡ-* (scaleA N 1S) (atSg A-stat finA θ)) R.refl)

    exponent-continuous : ∀ {N} (xs : Fin N → D) m → Σ[ n ∈ ℕ ] (∀ θ θ′ →
      (∀ j → (ηAt {Θ} η A-stat finη finA θ′ j +S -S ηAt {Θ} η A-stat finη finA θ j) ≤1/ n) →
      (atSg A-stat finA θ′ +S -S atSg A-stat finA θ) ≤1/ n →
      (exponent xs θ′ +S -S exponent xs θ) ≤1/ m)
    exponent-continuous xs m = proj₁ dot m , λ θ θ′ near-η near-A →
      ≤F-respˡ (∣∣-cong (R.+-cong (R.sym (exponent-dot xs θ′)) (R.-‿cong (R.sym (exponent-dot xs θ)))))
        (proj₂ dot m θ′ θ (λ { zero → near-A ; (suc j) → near-η j }) zero)
      where
      dot = dot-continuous parameters parameters {ω = λ n → n} (λ n x x′ close → close) (weights xs)


  charges-seen : ChargesSeen {Θ} η A-stat finη finA tstar
  charges-seen μ charges N xs ys θ a b₀ b ma nb b₀<b =
    U , U≤1 , (λ θ′ pos → inside θ′ (supported θ′ pos)) , U>0
    where
    v = likelihood {Θ} η A-stat finη finA tstar μ xs
    w = likelihood {Θ} η A-stat finη finA tstar μ ys

    below = expW-near (exponent xs θ) a (ap (proj₁ (likelihood-at μ xs θ)) a ma)
    above = expW-far (exponent ys θ) b₀ b (λ h → nb (ap (proj₂ (likelihood-at μ ys θ)) b₀ h)) b₀<b
    on-xs = exponent-continuous xs (proj₁ below)
    on-ys = exponent-continuous ys (proj₁ above)
    n = proj₁ on-xs +ℕ proj₁ on-ys

    charged = charges θ n
    U = proj₁ charged
    U≤1 = proj₁ (proj₂ charged)
    supported = proj₁ (proj₂ (proj₂ charged))
    U>0 = proj₂ (proj₂ (proj₂ charged))

    inside : ∀ θ′ →
      (∀ j → (ηAt {Θ} η A-stat finη finA θ′ j +S -S ηAt {Θ} η A-stat finη finA θ j) ≤1/ n) ×
      (atSg A-stat finA θ′ +S -S atSg A-stat finA θ) ≤1/ n →
      mem (map v ⟨$⟩ θ′) a × ¬ mem (map w ⟨$⟩ θ′) b
    inside θ′ (near-η , near-A) =
      ap (proj₂ (likelihood-at μ xs θ′)) a (proj₂ below (exponent xs θ′) (proj₂ on-xs θ θ′
        (λ j → shrink-ˡ (proj₁ on-xs) (proj₁ on-ys) (near-η j)) (shrink-ˡ (proj₁ on-xs) (proj₁ on-ys) near-A))) ,
      λ mb → proj₂ above (exponent ys θ′) (proj₂ on-ys θ θ′
        (λ j → shrink-ʳ (proj₁ on-xs) (proj₁ on-ys) (near-η j)) (shrink-ʳ (proj₁ on-xs) (proj₁ on-ys) near-A))
        (ap (proj₁ (likelihood-at μ ys θ′)) b mb)

  atoms-seen : AtomsSeen {Θ} η A-stat finη finA tstar
  atoms-seen μ atoms N xs ys θ = atom-seen {Θ} μ θ (atoms θ)
    (likelihood {Θ} η A-stat finη finA tstar μ xs) (likelihood {Θ} η A-stat finη finA tstar μ ys)

  pair-proper : PairProper {Θ} η A-stat finη finA tstar
  pair-proper θ₀ θ₁ either N =
    normalisable , atoms-seen (pairPrior {Θ} θ₀ θ₁) atom N
    where
    μ = pairPrior {Θ} θ₀ θ₁

    atom : ∀ θ → Atom {Θ} (∫ᴹ {Θ} μ) θ
    atom θ = 1# , PosQ-one , λ U → ≤-trans (≤-reflexive (*-identityˡ (map U ⟨$⟩ θ))) (bound U (either θ))
      where
      bound : ∀ U → Setoid._≈_ (QBS.Carrier Θ) θ θ₀ ⊎ Setoid._≈_ (QBS.Carrier Θ) θ θ₁ → (map U ⟨$⟩ θ) ≤ᶜ ∫ᴹ {Θ} μ U
      bound U (inj₁ e) = ≤-trans (≤-reflexive (Func.cong (map U) e))
        (≤-trans ≤-+ʳ (≤-reflexive (sym (∫-pairPrior {Θ} θ₀ θ₁ U))))
      bound U (inj₂ e) = ≤-trans (≤-reflexive (Func.cong (map U) e))
        (≤-trans ≤-+ʳ (≤-reflexive (trans (+-comm (map U ⟨$⟩ θ₁) (map U ⟨$⟩ θ₀)) (sym (∫-pairPrior {Θ} θ₀ θ₁ U)))))

    normalisable : ∀ (xs : Fin N → D) →
      Normalisable {Θ} (reweightPre {Θ} (likelihood {Θ} η A-stat finη finA tstar μ xs) μ)
    normalisable xs = proj₁ inverted , inv-resp (sym mass) (proj₂ inverted)
      where
      v = likelihood {Θ} η A-stat finη finA tstar μ xs
      at₀ = likelihood-at μ xs θ₀
      at₁ = likelihood-at μ xs θ₁

      positive : PosQ (map v ⟨$⟩ θ₀)
      positive = let q , 0<q , m = expW-pos (exponent xs θ₀) in q , 0<q , ap (proj₂ at₀) q m

      finite₀ : Bnd (map v ⟨$⟩ θ₀)
      finite₀ = let n , h = expW-fin (exponent xs θ₀) in n , ≤-trans (≤-reflexive at₀) h

      finite₁ : Bnd (map v ⟨$⟩ θ₁)
      finite₁ = let n , h = expW-fin (exponent xs θ₁) in n , ≤-trans (≤-reflexive at₁) h

      inverted = sum-inverse (map v ⟨$⟩ θ₀) (map v ⟨$⟩ θ₁) positive finite₀ finite₁

      mass : massP {Θ} (reweightPre {Θ} v μ) ≈ (map v ⟨$⟩ θ₀) ⊞ (map v ⟨$⟩ θ₁)
      mass = trans (∫ᴹ-reweight {Θ} v μ (constW {Θ} 1#))
        (trans (∫-pairPrior {Θ} θ₀ θ₁ (mulH {Θ} v (constW {Θ} 1#)))
          (+-cong (*-identityʳ (map v ⟨$⟩ θ₀)) (*-identityʳ (map v ⟨$⟩ θ₁))))
