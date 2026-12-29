{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The posteriors of the model of Stats.Pairs.MeasurableFailModel
-- (UAT.md, B24d).  The marginal likelihood of a set of data is e to the
-- sum of θ x² − A θ (marg-total), so
--
--   right-of     a head with that sum as its weight is right
--   right-pair   head is right at every pair of atoms
--   right-atom   head₁ is right at every atom
--   further      s is sufficient and minimal at every size
--   failure      tω is not sufficient at size 3, and s is not affine in
--                tω: 1/4 + 1/4 + 1/4 = 0 + 0 + 3/4, and the squares differ
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import Relation.Binary.Bundles using (Setoid)

module Stats.Pairs.MeasurableFailPosterior (lem₁ : LEM₁)
  (A : Setoid.Carrier (QBS.Carrier (BoolOn.BoolQ S)) → Bounded.Sg (Lebesgue.A (lemOf lem₁))) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PairsTheorem using (module PairsTheorem)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  Leb = Lebesgue.A (lemOf lem₁)

open Bounded Leb using (Sg; _≃_; _+S_; _*S_; -S_; 0S; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong)
open OmegaSemiring Leb using (_≈_; _*_; 1#; refl; sym; trans; *-cong; ≤-trans; ≤-reflexive)
open import QBS.Analysis.LowerReals using (module _⊑_)
open _⊑_ using (ap)
open SgLinAlg signedRing using (Vec; Σ; Σ-cong; Σ-+; _≈V_)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; atSg; expW-+; expW-cong; expW-pos; expW-fin)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-η; _≈ᴹ_)
open SFiniteNorm (lemOf lem₁) using (massP; normPre; inv-unique; ∫-normPre)
open SFiniteReweight (lemOf lem₁) using (reweightPre; mulH; ∫ᴹ-reweight)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SignedTest lem₁ using (SgT; FinT)
open Nuisance lem₁ using (marg-at; marginal-density; posterior-ratio)
open NuisanceStatements lem₁ using (Pt; Lik; marg; marginalPosterior; Positive)
open PairsTheorem lem₁ using (Affine; sum-sufficient)
open PosteriorContrast lem₁ using (expW-inj)
open BoolOn S using (BoolQ; trueQ; falseQ)
open Hom using (map)

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (+-identityʳ to +S-identityʳ)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; :-_; _:=_; con)
open import Data.Integer.Base using (+_)

open import Stats.Pairs.MeasurableFailAtoms lem₁ using (atom-sums; atom-inj; thirds; thirds-squares)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.Theorem lem₁ using (two)
open import Stats.Pairs.TheoremOneStatements lem₁
open import Stats.Pairs.MeasurableFailModel lem₁ A
open import Stats.Pairs.MeasurableFailStatements lem₁ A

------------------------------------------------------------------------
-- The marginal likelihood

-- θ x² − A θ
e : Data → Pt BoolQ → Sg
e x θ = atSg (datumTest x) (datumTest-fin x) θ

total : ∀ {N} → (Fin N → Data) → Pt BoolQ → Sg
total {N} xs θ = Σ N (λ i → e (xs i) θ)

squares : ∀ {N} → (Fin N → Data) → Sg
squares xs = sumV (λ i → s (xs i)) zero

constants : ℕ → Pt BoolQ → Sg
constants N θ = Σ N (λ _ → -S A θ)

total-true : ∀ {N} (xs : Fin N → Data) → total xs trueQ ≃ (squares xs +S constants N trueQ)
total-true {N} xs = Σ-+ N (λ i → value (xs i) *S value (xs i)) (λ _ → -S A trueQ)

total-false : ∀ {N} (xs : Fin N → Data) → total xs falseQ ≃ constants N falseQ
total-false xs = ≃-refl

weight : ∀ {N} → (Fin N → Data) → Hom S BoolQ WQ
weight xs = marginalWeight {BoolQ} {BoolQ} L-lik ρ xs

set : ∀ {N} → (Fin N → Data) → Lik {BoolQ} {BoolQ}
set xs = setLik {BoolQ} {BoolQ} L-lik ρ xs

abstract
  product : ∀ {N} (xs : Fin N → Data) θ ψ → (map (set xs) ⟨$⟩ (θ , ψ)) ≈ expW (total xs θ)
  product {zero}  xs θ ψ = sym (ExpWeight.expW-0 lem₁)
  product {suc N} xs θ ψ = trans (*-cong (refl {expW (e (xs zero) θ)}) (product (λ i → xs (suc i)) θ ψ))
    (sym (expW-+ (e (xs zero) θ) (total (λ i → xs (suc i)) θ)))

  marg-total : ∀ {N} (xs : Fin N → Data) θ → (map (weight xs) ⟨$⟩ θ) ≈ expW (total xs θ)
  marg-total xs θ = trans (marg-at {BoolQ} {BoolQ} ρ (set xs) θ)
    (trans (∫ᴹ-η {BoolQ} trueQ (fixH {BoolQ} {BoolQ} θ (set xs))) (product xs θ trueQ))

------------------------------------------------------------------------
-- Measures that agree have the same normalisation

norm-cong : ∀ (p p′ : Prior BoolQ) → _≈ᴹ_ {BoolQ} p p′ →
  ∀ n n′ (hn : massP {BoolQ} p * n ≈ 1#) (hn′ : massP {BoolQ} p′ * n′ ≈ 1#) f →
  n * ∫ᴹ {BoolQ} p f ≈ n′ * ∫ᴹ {BoolQ} p′ f
norm-cong p p′ same n n′ hn hn′ f =
  *-cong (inv-unique {massP {BoolQ} p} hn (trans (*-cong (same (constW {BoolQ} 1#)) (refl {n′})) hn′)) (same f)

posterior : Prior BoolQ → ∀ {N} → (Fin N → Data) → Prior BoolQ
posterior μ xs = marginalPosterior {BoolQ} {BoolQ} (joint {BoolQ} {BoolQ} L-lik ρ μ) (set xs)

density-of : ∀ μ {N} (xs : Fin N → Data) → _≈ᴹ_ {BoolQ} (posterior μ xs) (reweightPre {BoolQ} (weight xs) μ)
density-of μ xs = marginal-density {BoolQ} {BoolQ} μ ρ (set xs)

reweight-cong : ∀ μ (v w : Hom S BoolQ WQ) → (∀ θ → (map v ⟨$⟩ θ) ≈ (map w ⟨$⟩ θ)) →
  _≈ᴹ_ {BoolQ} (reweightPre {BoolQ} v μ) (reweightPre {BoolQ} w μ)
reweight-cong μ v w same f = trans (∫ᴹ-reweight {BoolQ} v μ f)
  (trans (∫ᴹ-cong {BoolQ} μ {mulH {BoolQ} v f} {mulH {BoolQ} w f} (λ θ → *-cong (same θ) (refl {map f ⟨$⟩ θ})))
    (sym (∫ᴹ-reweight {BoolQ} w μ f)))

------------------------------------------------------------------------
-- The head is right where its weight is the marginal likelihood

abstract
  right-of : ∀ (M : ℕ) (head : Vec 1 → SgT BoolQ) (fin : ∀ z → FinT (head z)) (μ : Prior BoolQ) (xs : Fin M → Data) →
    (∀ θ → atSg (head (sumV (λ i → tω (xs i)))) (fin (sumV (λ i → tω (xs i)))) θ ≃ total xs θ) →
    RightAt {BoolQ} {BoolQ} L-lik ρ M tω head fin μ xs
  right-of M head fin μ xs agree n n′ hn hn′ f =
    trans (∫-normPre {BoolQ} (reweightPre {BoolQ} V μ) n hn f)
      (trans (norm-cong (reweightPre {BoolQ} V μ) (posterior μ xs) same n n′ hn hn′ f)
        (sym (∫-normPre {BoolQ} (posterior μ xs) n′ hn′ f)))
    where
    V : Hom S BoolQ WQ
    V = headWeight {BoolQ} {BoolQ} L-lik ρ M tω head fin xs

    at-head : ∀ θ → (map V ⟨$⟩ θ) ≈ expW (total xs θ)
    at-head θ = expW-cong {atSg (head (sumV (λ i → tω (xs i)))) (fin (sumV (λ i → tω (xs i)))) θ} {total xs θ} (agree θ)

    same : _≈ᴹ_ {BoolQ} (reweightPre {BoolQ} V μ) (posterior μ xs)
    same g = trans (reweight-cong μ V (weight xs) (λ θ → trans (at-head θ) (sym (marg-total xs θ))) g)
      (sym (density-of μ xs g))

private
  G-pair : ∀ z a b → z ≃ (atom a +S atom b) → G z ≃ (sq a +S sq b)
  G-pair z a b h = read (lem₁ (IsPair z))
    where
    read : (d : IsPair z ⊎ (IsPair z → ⊥)) → pairSquares d ≃ (sq a +S sq b)
    read (inj₂ no) = ⊥-elim (no (lift (a , b , h)))
    read (inj₁ (lift (a′ , b′ , h′))) = pick (atom-sums a′ b′ a b (≃-trans (≃-sym h′) h))
      where
      pick : ((a′ ≡ a) × (b′ ≡ b)) ⊎ ((a′ ≡ b) × (b′ ≡ a)) → (sq a′ +S sq b′) ≃ (sq a +S sq b)
      pick (inj₁ (≡.refl , ≡.refl)) = ≃-refl
      pick (inj₂ (≡.refl , ≡.refl)) = solve 2 (λ x y → x :+ y := y :+ x) ≃-refl (sq b) (sq a)

  G-atom : ∀ z a → z ≃ atom a → G₁ z ≃ sq a
  G-atom z a h = read (lem₁ (IsAtom z))
    where
    read : (d : IsAtom z ⊎ (IsAtom z → ⊥)) → atomSquare d ≃ sq a
    read (inj₂ no) = ⊥-elim (no (lift (a , h)))
    read (inj₁ (lift (a′ , h′))) = pick (atom-inj a′ a (≃-trans (≃-sym h′) h))
      where
      pick : a′ ≡ a → sq a′ ≃ sq a
      pick ≡.refl = ≃-refl

abstract
  right-pair : ∀ μ a b → RightAt {BoolQ} {BoolQ} L-lik ρ 2 tω q finq μ (two (datum a) (datum b))
  right-pair μ a b = right-of 2 q finq μ xs agree
    where
    xs : Fin 2 → Data
    xs = two (datum a) (datum b)

    z : Sg
    z = sumV (λ i → tω (xs i)) zero

    sum : z ≃ (atom a +S atom b)
    sum = +S-cong (≃-refl {atom a}) (+S-identityʳ (atom b))

    agree : ∀ θ → atSg (q (sumV (λ i → tω (xs i)))) (finq (sumV (λ i → tω (xs i)))) θ ≃ total xs θ
    agree (inj₁ _) = ≃-trans (+S-cong (G-pair z a b sum) ≃-refl)
      (solve 3 (λ x y c → (x :+ y) :+ :- (c :+ c) := (x :+ :- c) :+ ((y :+ :- c) :+ con (+ 0))) ≃-refl
        (sq a) (sq b) (A trueQ))
    agree (inj₂ _) = solve 1 (λ c → :- (c :+ c) := (:- c) :+ ((:- c) :+ con (+ 0))) ≃-refl (A falseQ)

  right-atom : ∀ μ a → RightAt {BoolQ} {BoolQ} L-lik ρ 1 tω q₁ finq₁ μ (λ _ → datum a)
  right-atom μ a = right-of 1 q₁ finq₁ μ xs agree
    where
    xs : Fin 1 → Data
    xs _ = datum a

    z : Sg
    z = sumV (λ i → tω (xs i)) zero

    agree : ∀ θ → atSg (q₁ (sumV (λ i → tω (xs i)))) (finq₁ (sumV (λ i → tω (xs i)))) θ ≃ total xs θ
    agree (inj₁ _) = ≃-trans (+S-cong (G-atom z a (+S-identityʳ (atom a))) ≃-refl)
      (≃-sym (+S-identityʳ (sq a +S -S A trueQ)))
    agree (inj₂ _) = ≃-sym (+S-identityʳ (-S A falseQ))

------------------------------------------------------------------------
-- s is sufficient and minimal at every size

abstract
  s-sufficient : ∀ N → MarginalSufficient {BoolQ} {BoolQ} L-lik ρ s N
  s-sufficient N xs ys equal μ n n′ hn hn′ f =
    trans (∫-normPre {BoolQ} (posterior μ xs) n hn f)
      (trans (norm-cong (posterior μ xs) (posterior μ ys) same n n′ hn hn′ f)
        (sym (∫-normPre {BoolQ} (posterior μ ys) n′ hn′ f)))
    where
    totals : ∀ θ → total xs θ ≃ total ys θ
    totals (inj₁ _) = ≃-trans (total-true xs) (≃-trans (+S-cong (equal zero) ≃-refl) (≃-sym (total-true ys)))
    totals (inj₂ _) = ≃-refl

    weights : ∀ θ → (map (weight xs) ⟨$⟩ θ) ≈ (map (weight ys) ⟨$⟩ θ)
    weights θ = trans (marg-total xs θ)
      (trans (expW-cong {total xs θ} {total ys θ} (totals θ)) (sym (marg-total ys θ)))

    same : _≈ᴹ_ {BoolQ} (posterior μ xs) (posterior μ ys)
    same g = trans (density-of μ xs g)
      (trans (reweight-cong μ (weight xs) (weight ys) weights g) (sym (density-of μ ys g)))

  positive : ∀ {N} (xs : Fin N → Data) θ → Positive (marg {BoolQ} {BoolQ} ρ (set xs) θ)
  positive xs θ =
    (let r , 0<r , m = expW-pos (total xs θ) in r , 0<r , ap (≤-reflexive (sym (marg-total xs θ))) r m) ,
    (let k , le = expW-fin (total xs θ) in k , ≤-trans (≤-reflexive (marg-total xs θ)) le)

  s-minimal : ∀ N → MarginalMinimal {BoolQ} {BoolQ} L-lik ρ s N
  s-minimal N xs ys same zero = cancel (squares xs) (squares ys) (constants N trueQ) (constants N falseQ) logs
    where
    ratio : (marg {BoolQ} {BoolQ} ρ (set xs) trueQ * marg {BoolQ} {BoolQ} ρ (set ys) falseQ) ≈
      (marg {BoolQ} {BoolQ} ρ (set xs) falseQ * marg {BoolQ} {BoolQ} ρ (set ys) trueQ)
    ratio = posterior-ratio {BoolQ} {BoolQ} ρ (set xs) (set ys) (positive xs) (positive ys)
      (λ θ₀ θ₁ → same (PosteriorContrast.pairPrior lem₁ {BoolQ} θ₀ θ₁)) trueQ falseQ

    exps : ∀ (ws vs : Fin N → Data) θ θ′ →
      (marg {BoolQ} {BoolQ} ρ (set ws) θ * marg {BoolQ} {BoolQ} ρ (set vs) θ′) ≈ expW (total ws θ +S total vs θ′)
    exps ws vs θ θ′ = trans (*-cong (marg-total ws θ) (marg-total vs θ′)) (sym (expW-+ (total ws θ) (total vs θ′)))

    logs : ((squares xs +S constants N trueQ) +S constants N falseQ)
         ≃ (constants N falseQ +S (squares ys +S constants N trueQ))
    logs = ≃-trans (+S-cong (≃-sym (total-true xs)) ≃-refl) (≃-trans
      (expW-inj (trans (sym (exps xs ys trueQ falseQ)) (trans ratio (exps xs ys falseQ trueQ))))
      (+S-cong ≃-refl (total-true ys)))

    cancel : ∀ a b c d → ((a +S c) +S d) ≃ (d +S (b +S c)) → a ≃ b
    cancel a b c d h = ≃-trans (solve 3 (λ a c d → a := ((a :+ c) :+ d) :+ :- (c :+ d)) ≃-refl a c d)
      (≃-trans (+S-cong h ≃-refl) (solve 3 (λ b c d → (d :+ (b :+ c)) :+ :- (c :+ d) := b) ≃-refl b c d))

further : Further
further = s-sufficient , s-minimal , right-atom

------------------------------------------------------------------------
-- The conclusions fail

-- at variable indices x, y, z, so that no atom's fraction is unfolded
private
  module Thirds (x y z : Ix) (ex : x ≡ q1) (ey : y ≡ z0) (ez : z ≡ q3) where
    quarters others : Fin 3 → Data
    quarters _ = datum x
    others zero          = datum y
    others (suc zero)    = datum y
    others (suc (suc _)) = datum z

    equal : sumV (λ i → tω (quarters i)) ≈V sumV (λ i → tω (others i))
    equal zero = thirds x y z ex ey ez

    unequal : squares quarters ≃ squares others → ⊥
    unequal = thirds-squares x y z ex ey ez

    abstract
      not-sufficient : MarginalSufficient {BoolQ} {BoolQ} L-lik ρ tω 3 → ⊥
      not-sufficient sufficient =
        unequal (s-minimal 3 quarters others (sufficient quarters others equal) zero)

      not-affine : (Σ[ W ∈ SgLinAlg.Mat signedRing 1 1 ] Σ[ b ∈ Vec 1 ] Affine s tω W b) → ⊥
      not-affine (W , b , affine) = unequal (sum-sufficient s tω W b affine quarters others equal zero)

  module T = Thirds q1 z0 q3 ≡.refl ≡.refl ≡.refl

failure : Failure
failure = T.not-sufficient , T.not-affine
