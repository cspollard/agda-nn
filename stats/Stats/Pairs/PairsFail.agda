{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Pairs can fail when the statistic has more coordinates than the data:
-- data x on the line, statistic (x , x²), embedder x ↦ (x , eˣ).
--
--   sufficient-one, sufficient-two
--                     sufficient at sizes 1 and 2, for every exponential
--                     family with this statistic
--   not-sufficient    not sufficient at any size N ≥ 3, for normal laws
--                     with mean loc θ and precision given by rate ψ, if
--                     rate takes two values
--   example           such a family exists
--   no-box            the image contains no box with l i < u i
--
-- So a perfect embedder on pairs need not be sufficient at larger sizes:
-- the box in Stats.Pairs.Theorem cannot be dropped.
--
-- Route.  At size 2 the pool gives u + v and u v, for u = eˣ and v = eʸ,
-- hence the pair up to order.  At size 3 the data { 0 , log 5 , 3 log 2 }
-- and { log 2 , log 2 , log 2 + log 5 } have equal pools (that is,
-- e^x = 1 , 5 , 8 against 2 , 2 , 10) but sums of squares that differ
-- by 2 log 2 (3 log 2 − log 5) > 0.  Equal data are added for N > 3.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.PairsFail (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Core using (Op₁; Op₂)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_; module Equivalence)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary.Negation.Core using (¬_)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField; module IsOrderedHeytingField)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; module IsNaturalExp)

------------------------------------------------------------------------
-- The arithmetic, over an abstract field and exponential

------------------------------------------------------------------------
-- The statements

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_) renaming (_·_ to _∙_)
open ExpFamAlg signedRing using (sumV)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs; constT; FinT-constT)
open ExpWeight lem₁ using (atSg)
open Weights (lemOf lem₁) using (WQ)
open BoolOn S using (BoolQ; trueQ; falseQ; constQ; ifQ)
open OmegaSemiring (Lebesgue.A (lemOf lem₁)) using (0#; 1#; _+_; refl; +-cong; +-identityʳ)
open SubSemiring (Bounded.finite (Lebesgue.A (lemOf lem₁))) using (Is-0; Is-1; Is-+)
open Bounded (Lebesgue.A (lemOf lem₁)) using (mk≃)
open QBS using () renaming (∣_∣ to Pt)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open PosteriorContrast lem₁ using (pairPrior; posterior⇒contrast; same⇒Δη; Δη)
open IsOrderedHeytingField F using () renaming (refl to refl-S; sym to sym-S; trans to trans-S;
  +-cong to +S-cong; -‿cong to -S-cong; *-cong to *S-cong′; +-identityʳ to +S-identityʳ)
import Data.Real.Abstract.Exp.Log F L isNaturalExp as Lg

open import Stats.Pairs.PairsFailArithmetic using (module Arithmetic)
open import Stats.Pairs.PairsFailPools lem₁ using (embed-with; data3; module Pools)
open import Stats.Complete lem₁ using (signed-complete)
open import Stats.Pairs.Affine lem₁ using (InBox; module ContainsBox; ContainsBox)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt)
open import Stats.Pairs.GaussNuisanceStatements lem₁ using (powers; module Family; Unbounded)
open import Stats.Pairs.Example lem₁ using (sums-sufficient)
open import Stats.Pairs.GaussExample lem₁ using (gauss-example)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈; module _∈[_,_])

private
  module Ar = Arithmetic F isNaturalExp

-- the embedder x ↦ (x , eˣ)
embed : Sg → Vec 2
embed = embed-with expS

SufficientSmall : Set₂
SufficientSmall = ∀ {Θ : QBS S} (η : Fin 2 → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) →
  SufficientAt {Θ} η A-stat finη finA powers embed 1 × SufficientAt {Θ} η A-stat finη finA powers embed 2

-- normal laws with unknown mean and precision, the parameter being (θ , ψ)
NotSufficient : Set₂
NotSufficient = ∀ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) →
  Pt Θ → ∀ (ψ₀ ψ₁ : Pt Ψ) → (atSg rate finrate ψ₀ ≃ atSg rate finrate ψ₁ → ⊥) → ∀ n →
  ¬ SufficientAt {_×Q_ S Θ Ψ} (Family.η {Θ} {Ψ} loc rate base) (Family.A-stat {Θ} {Ψ} loc rate base)
      (Family.finη {Θ} {Ψ} loc rate base finloc finrate finbase)
      (Family.finA {Θ} {Ψ} loc rate base finloc finrate finbase) powers embed (3 +ℕ n)

Example : Set₂
Example =
  Σ[ Θ ∈ QBS S ] Σ[ loc ∈ SgT Θ ] Σ[ finloc ∈ FinT {Θ} loc ] Σ[ Ψ ∈ QBS S ]
  Σ[ rate ∈ SgT Ψ ] Σ[ finrate ∈ FinT {Ψ} rate ] Σ[ base ∈ SgT Ψ ] Σ[ finbase ∈ FinT {Ψ} base ]
    Unbounded {Θ} loc finloc ×
    (∀ n → ¬ SufficientAt {_×Q_ S Θ Ψ} (Family.η {Θ} {Ψ} loc rate base) (Family.A-stat {Θ} {Ψ} loc rate base)
        (Family.finη {Θ} {Ψ} loc rate base finloc finrate finbase)
        (Family.finA {Θ} {Ψ} loc rate base finloc finrate finbase) powers embed (3 +ℕ n))

NoBox : Set (lsuc 0ℓ)
NoBox = ¬ (Σ[ l ∈ Vec 2 ] Σ[ u ∈ Vec 2 ] (∀ i → l i <S u i) × ContainsBox embed l u)

------------------------------------------------------------------------
-- Proofs

no-box : NoBox
no-box (l , u , l<u , box) =
  Ar.one-value {section l} {section y′} {l (suc zero)} {u (suc zero)}
    (trans-S (attains l low zero) (sym-S (attains y′ high zero)))
    (attains l low (suc zero)) (attains y′ high (suc zero)) (l<u (suc zero))
  where
  section : Vec 2 → Sg
  section = ContainsBox.section box

  attains : ∀ y → InBox l u y → ∀ i → embed (section y) i ≃ y i
  attains = ContainsBox.attains box

  y′ : Vec 2
  y′ zero    = l zero
  y′ (suc _) = u (suc zero)

  low : InBox l u l
  low i = mk∈ (IsOrderedHeytingField.≤-refl F) (IsOrderedHeytingField.<⇒≤ F (l<u i))

  high : InBox l u y′
  high zero       = low zero
  high (suc zero) = mk∈ (IsOrderedHeytingField.<⇒≤ F (l<u (suc zero))) (IsOrderedHeytingField.≤-refl F)

sufficient-small : SufficientSmall
sufficient-small {Θ} η A-stat finη finA = one , two′
  where
  x₀ : ∀ v → (v +S 0S) ≃ v
  x₀ = +S-identityʳ

  one : SufficientAt {Θ} η A-stat finη finA powers embed 1
  one xs ys equal = sums-sufficient {Θ} η A-stat finη finA (λ i → powers (xs i)) (λ i → powers (ys i)) sums
    where
    e : xs zero ≃ ys zero
    e = trans-S (sym-S (x₀ (xs zero))) (trans-S (equal zero) (x₀ (ys zero)))

    sums : sumV (λ i → powers (xs i)) ≈V sumV (λ i → powers (ys i))
    sums zero       = +S-cong e refl-S
    sums (suc zero) = +S-cong (*S-cong′ e e) refl-S

  two′ : SufficientAt {Θ} η A-stat finη finA powers embed 2
  two′ xs ys equal = sums-sufficient {Θ} η A-stat finη finA (λ i → powers (xs i)) (λ i → powers (ys i)) sums
    where
    x y x′ y′ : Sg
    x = xs zero
    y = xs (suc zero)
    x′ = ys zero
    y′ = ys (suc zero)

    drop : ∀ s t → (s +S (t +S 0S)) ≃ (s +S t)
    drop s t = +S-cong refl-S (x₀ t)

    e : (x +S y) ≃ (x′ +S y′)
    e = trans-S (sym-S (drop x y)) (trans-S (equal zero) (drop x′ y′))

    eexp : (expS x +S expS y) ≃ (expS x′ +S expS y′)
    eexp = trans-S (sym-S (drop (expS x) (expS y))) (trans-S (equal (suc zero)) (drop (expS x′) (expS y′)))

    sums : sumV (λ i → powers (xs i)) ≈V sumV (λ i → powers (ys i))
    sums zero       = equal zero
    sums (suc zero) = trans-S (drop (x *S x) (y *S y))
      (trans-S (Ar.pairs x y x′ y′ e eexp) (sym-S (drop (x′ *S x′) (y′ *S y′))))

-- sealed: a logarithm must never be unfolded
private
  abstract
    a-log : Sg
    a-log = Lg.Logs.log isArchimedean signed-complete Ar.two Ar.0<two

    b-log : Sg
    b-log = Lg.Logs.log isArchimedean signed-complete Ar.five Ar.0<five

    exp-a : expS a-log ≃ Ar.two
    exp-a = Lg.Logs.exp-log isArchimedean signed-complete Ar.0<two

    exp-b : expS b-log ≃ Ar.five
    exp-b = Lg.Logs.exp-log isArchimedean signed-complete Ar.0<five

private
  dot2 : ∀ (u v : Vec 2) → (u ∙ v) ≃ ((u zero *S v zero) +S ((u (suc zero) *S v (suc zero)) +S 0S))
  dot2 u v = refl-S

  -- pools that agree in the first coordinate and differ in the second
  second : ∀ (e s s′ : Vec 2) g → s zero ≃ s′ zero → 0S <S g → s (suc zero) ≃ (s′ (suc zero) +S g) →
    (e ∙ s) ≃ (e ∙ s′) → e (suc zero) ≃ 0S
  second e s s′ g e0 0<g e1 eq = Ar.contrast (e zero) (e (suc zero)) (s zero) (s′ zero) (s (suc zero))
    (s′ (suc zero)) g e0 0<g e1 (trans-S (sym-S (dot2 e s)) (trans-S eq (dot2 e s′)))

not-sufficient : NotSufficient
not-sufficient {Θ} {Ψ} loc rate base finloc finrate finbase θ ψ₀ ψ₁ differ n suff =
  differ (Ar.negated (atSg rate finrate ψ₀) (atSg rate finrate ψ₁)
    (trans-S (sym-S (+S-cong (η-second ψ₀) (-S-cong (η-second ψ₁)))) e₁≈0))
  where
  module G = Family {Θ} {Ψ} loc rate base

  fη = G.finη finloc finrate finbase
  fA = G.finA finloc finrate finbase

  module P = Pools isNaturalExp a-log b-log exp-a exp-b

  xs ys : Fin (3 +ℕ n) → Sg
  xs = data3 n 0S b-log P.c
  ys = data3 n a-log a-log P.d

  t t′ : Fin (3 +ℕ n) → Vec 2
  t i = powers (xs i)
  t′ i = powers (ys i)

  θ₀ θ₁ : Pt (_×Q_ S Θ Ψ)
  θ₀ = θ , ψ₀
  θ₁ = θ , ψ₁

  Δ : Vec 2
  Δ = Δη {_×Q_ S Θ Ψ} G.η G.A-stat fη fA θ₀ θ₁

  η-second : ∀ ψ → atSg (G.η (suc zero)) (fη (suc zero)) (θ , ψ) ≃ (-S atSg rate finrate ψ)
  η-second ψ = mk≃ 0# Is-0 refl

  contrasts : (Δ ∙ sumV t) ≃ (Δ ∙ sumV t′)
  contrasts = same⇒Δη {_×Q_ S Θ Ψ} G.η G.A-stat fη fA t t′
    (posterior⇒contrast {_×Q_ S Θ Ψ} G.η G.A-stat fη fA t t′
      (λ φ χ → suff xs ys (P.equal-pools n) (pairPrior {_×Q_ S Θ Ψ} φ χ))) θ₀ θ₁

  e₁≈0 : Δ (suc zero) ≃ 0S
  e₁≈0 = second Δ (sumV t) (sumV t′) P.gap (P.first-sums n) P.0<gap (P.second-sums n) contrasts

-- the means of Stats.Pairs.GaussExample, and two precisions 1 and 2
example : Example
example =
  let (Θ , loc , finloc , unbounded) , _ = gauss-example
      θ = proj₁ (proj₁ (unbounded 0S))
  in Θ , loc , finloc , BoolQ , rate , finrate , constT 0S , FinT-constT 0S , unbounded ,
     not-sufficient {Θ} {BoolQ} loc rate (constT 0S) finloc finrate (FinT-constT 0S) θ trueQ falseQ differ
  where
  rate : SgT BoolQ
  rate = ifQ {WQ} 1# (1# + 1#) , constQ {BoolQ} {WQ} 0#

  finrate : FinT rate
  finrate (inj₁ _) = Is-1 , Is-0
  finrate (inj₂ _) = Is-+ Is-1 Is-1 , Is-0

  differ : atSg rate finrate trueQ ≃ atSg rate finrate falseQ → ⊥
  differ e = Ar.one≠two (trans-S (sym-S at-true) (trans-S e at-false))
    where
    at-true : atSg rate finrate trueQ ≃ 1S
    at-true = mk≃ 0# Is-0 refl

    at-false : atSg rate finrate falseQ ≃ (1S +S 1S)
    at-false = mk≃ 0# Is-0 (+-cong (+-cong refl (+-identityʳ 0#)) refl)
