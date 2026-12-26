{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- No training size is enough for every model.  The proof has the type
-- NotEnough of Stats.JoinStatements:
--
--   not-enough   for every N there are three kinds of data, an embedding
--                t into ℕ, and a model whose head can be exact at N,
--                while the pool does not determine the likelihood ratios
--                of data sets of size N + 1
--
-- Route: no-universal-size gives t and s such that the sum of t
-- determines the sum of s up to size N and not at N + 1.  The parameter
-- has two points, the likelihood of x is 1 at one and 2^(s x) at the
-- other, so a data set's likelihood ratio is 2 to the sum of s, and the
-- prior with an atom at both points sees everything.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.JoinExample (lem₁ : LEM₁) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-0-commutativeMonoid) renaming (≤-reflexive to ≤ℕ-reflexive)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 1ℚᵘ; ½; _<_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (from-yes)

open import QBS.Core
open import QBS.Limits using (_×Q_; 1Q; fstQ)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; _⊑_; mk⊑; ⊗-mono; ⊑-refl)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (<-irrefl; ≃-refl; <-trans; <-≤-trans; 0<½; nat; nat-nonneg)
open import QBS.Analysis.MeasFun using (ratC)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.HeadsPrior using (module HeadsPrior)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open Cut
open _⊑_

import UAT.Exchange.Base as Base
open import UAT.Exchange.SizeExamples using (no-universal-size)

open import Stats.JoinStatements lem₁
open import Stats.Join lem₁
  using (positive-one; positive-mul; cancelˡ; val-positive; proportional-posterior)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A
  using (_≈_; _≤_; 1#; refl; sym; trans; *-cong; *-assoc; *-identityˡ; *-identityʳ; +-comm; ≤-trans; ≤-reflexive; ≤-+ʳ)
  renaming (_*_ to _·_; _+_ to _⊞_)
open Weights lem using (WQ; constW)
open SignedLog lem₁ using (PosQ-one)
open MonusAlg lem₁ using (rat-bnd)
open SFinite lem using (module C; XW; ∫ᴹ)
open SFiniteReweight lem using (reweightPre; mulH; ∫ᴹ-reweight)
open SFiniteNorm lem using (massP; inv-resp)
open HeadsStatements lem₁ using (lik; Normalisable; Atom; Seen)
open HeadsPrior lem₁ using (atom-seen)
open NuisanceStatements lem₁ using (Pt; Lik; Positive)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior; sum-inverse)
open BoolOn S using (BoolQ; ifQ; trueQ; falseQ)
open Hom

------------------------------------------------------------------------
-- Powers of two

private
  two : Cut
  two = ratC (nat 2)

  pw : ℕ → Cut
  pw zero    = 1#
  pw (suc n) = two · pw n

  1<2 : 1ℚᵘ < nat 2
  1<2 = from-yes (1ℚᵘ ℚP.<? nat 2)

  two-positive : Positive two
  two-positive = (½ , 0<½ , inj₁ (from-yes (½ ℚP.<? nat 2))) , rat-bnd two (nat 2 , below)
    where
    below : ∀ q → mem two q → q < nat 2
    below q (inj₁ h) = h
    below q (inj₂ h) = <-≤-trans h (nat-nonneg 2)

  pw-positive : ∀ n → Positive (pw n)
  pw-positive zero    = positive-one
  pw-positive (suc n) = positive-mul two-positive (pw-positive n)

  pw-+ : ∀ m n → pw (m + n) ≈ pw m · pw n
  pw-+ zero    n = sym (*-identityˡ (pw n))
  pw-+ (suc m) n = trans (*-cong (refl {two}) (pw-+ m n)) (sym (*-assoc two (pw m) (pw n)))

  1≤two : 1# ≤ two
  1≤two = mk⊑ (λ q h → inj₁ (<-trans h 1<2))

  1≤pw : ∀ n → 1# ≤ pw n
  1≤pw zero    = ⊑-refl
  1≤pw (suc n) = ≤-trans (≤-reflexive (sym (*-identityˡ 1#))) (⊗-mono 1≤two (1≤pw n))

  pw-suc≠1 : ∀ n → pw (suc n) ≈ 1# → ⊥
  pw-suc≠1 n e = <-irrefl ≃-refl (ap two≤1 1ℚᵘ (inj₁ 1<2))
    where
    two≤1 : two ≤ 1#
    two≤1 = ≤-trans (≤-reflexive (sym (*-identityʳ two)))
      (≤-trans (⊗-mono (⊑-refl {two}) (1≤pw n)) (≤-reflexive e))

  pw-injective : ∀ m n → pw m ≈ pw n → m ≡ n
  pw-injective zero    zero    e = ≡.refl
  pw-injective zero    (suc n) e = ⊥-elim (pw-suc≠1 n (sym e))
  pw-injective (suc m) zero    e = ⊥-elim (pw-suc≠1 m e)
  pw-injective (suc m) (suc n) e =
    ≡.cong suc (pw-injective m n (cancelˡ two (pw m) (pw n) two-positive e))

------------------------------------------------------------------------
-- The model, for given s

private
  Θ Ψ : QBS S
  Θ = BoolQ
  Ψ = 1Q S

  ΘΨ : QBS S
  ΘΨ = _×Q_ S Θ Ψ

  yes-point no-point : Pt ΘΨ
  yes-point = trueQ , tt
  no-point  = falseQ , tt

  μ : C.Pre (XW ΘΨ)
  μ = pairPrior {ΘΨ} yes-point no-point

  module Model (s : Fin 3 → ℕ) where
    L : Fin 3 → Lik {Θ} {Ψ}
    L x = _∘H_ S (ifQ {WQ} 1# (pw (s x))) (fstQ S)

    val : List (Fin 3) → Pt ΘΨ → Cut
    val xs p = map (lik {Θ} {Ψ} L xs) ⟨$⟩ p

    total : List (Fin 3) → ℕ
    total = Base.pool +-0-commutativeMonoid s

    positive : PositiveLik {Θ} {Ψ} L
    positive x (inj₁ _ , _) = positive-one
    positive x (inj₂ _ , _) = pw-positive (s x)

    val-yes : ∀ xs → val xs yes-point ≈ 1#
    val-yes []       = refl
    val-yes (x ∷ xs) = trans (*-identityˡ (val xs yes-point)) (val-yes xs)

    val-no : ∀ xs → val xs no-point ≈ pw (total xs)
    val-no []       = refl
    val-no (x ∷ xs) = trans (*-cong (refl {pw (s x)}) (val-no xs)) (sym (pw-+ (s x) (total xs)))

    val-same : ∀ xs ys → total xs ≡ total ys → ∀ p → val xs p ≈ val ys p
    val-same xs ys e (inj₁ _ , _) = trans (val-yes xs) (sym (val-yes ys))
    val-same xs ys e (inj₂ _ , _) =
      trans (val-no xs) (trans (≡.subst (λ n → pw (total xs) ≈ pw n) e (refl {pw (total xs)})) (sym (val-no ys)))

    atom : ∀ p → Atom {ΘΨ} (∫ᴹ {ΘΨ} μ) p
    atom (inj₁ _ , _) = 1# , PosQ-one , λ U → ≤-trans (≤-reflexive (*-identityˡ (map U ⟨$⟩ yes-point)))
      (≤-trans ≤-+ʳ (≤-reflexive (sym (∫-pairPrior {ΘΨ} yes-point no-point U))))
    atom (inj₂ _ , _) = 1# , PosQ-one , λ U → ≤-trans (≤-reflexive (*-identityˡ (map U ⟨$⟩ no-point)))
      (≤-trans ≤-+ʳ (≤-reflexive (trans (+-comm (map U ⟨$⟩ no-point) (map U ⟨$⟩ yes-point))
        (sym (∫-pairPrior {ΘΨ} yes-point no-point U)))))

    normalisable : ∀ xs → Normalisable {ΘΨ} (reweightPre {ΘΨ} (lik {Θ} {Ψ} L xs) μ)
    normalisable xs = proj₁ inverted , inv-resp (sym mass) (proj₂ inverted)
      where
      v = lik {Θ} {Ψ} L xs
      pos = val-positive {Θ} {Ψ} L positive xs
      inverted = sum-inverse (val xs yes-point) (val xs no-point)
        (proj₁ (pos yes-point)) (proj₂ (pos yes-point)) (proj₂ (pos no-point))
      mass : massP {ΘΨ} (reweightPre {ΘΨ} v μ) ≈ val xs yes-point ⊞ val xs no-point
      mass = trans (∫ᴹ-reweight {ΘΨ} v μ (constW {ΘΨ} 1#))
        (trans (∫-pairPrior {ΘΨ} yes-point no-point (mulH {ΘΨ} v (constW {ΘΨ} 1#)))
          (OmegaSemiring.+-cong A (*-identityʳ (val xs yes-point)) (*-identityʳ (val xs no-point))))

    seen : ∀ xs ys p → Seen {ΘΨ} μ (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys) p
    seen xs ys p = atom-seen {ΘΨ} μ p (atom p) (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys)

    -- equal likelihood ratios are equal sums of s
    ratios-total : ∀ xs ys → SameLik {Θ} {Ψ} L xs ys → total xs ≡ total ys
    ratios-total xs ys h = pw-injective (total xs) (total ys) (trans (sym right) (trans (sym (h yes-point no-point)) left))
      where
      left : val xs yes-point · val ys no-point ≈ pw (total ys)
      left = trans (*-cong (val-yes xs) (val-no ys)) (*-identityˡ (pw (total ys)))
      right : val xs no-point · val ys yes-point ≈ pw (total xs)
      right = trans (*-cong (val-no xs) (val-yes ys)) (*-identityʳ (pw (total xs)))

------------------------------------------------------------------------

not-enough : NotEnough
not-enough N =
  t , Θ , Ψ , L , μ , positive , ((λ zs _ → normalisable zs) , (λ as bs p _ _ → seen as bs p)) , exact ,
  λ sufficient → differ (ratios-total xs ys (sufficient xs ys lx ly same-t))
  where
  kinds = no-universal-size N
  t     = proj₁ kinds
  s     = proj₁ (proj₂ kinds)
  open Model s

  determined = proj₁ (proj₂ (proj₂ kinds))
  larger     = proj₂ (proj₂ (proj₂ kinds))
  xs         = proj₁ larger
  ys         = proj₁ (proj₂ larger)
  lx         = proj₁ (proj₂ (proj₂ larger))
  ly         = proj₁ (proj₂ (proj₂ (proj₂ larger)))
  same-t     = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ larger))))
  differ     = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ larger))))

  exact : ExactAt {Θ} {Ψ} L +-0-commutativeMonoid t μ N
  exact as bs la lb e = proportional-posterior {ΘΨ} μ (lik {Θ} {Ψ} L as) (lik {Θ} {Ψ} L bs)
    (1# , positive-one , λ p → trans (val-same as bs totals p) (sym (*-identityˡ (val bs p))))
    where
    totals : total as ≡ total bs
    totals = determined as bs (≡.trans la (≡.sym lb)) (≤ℕ-reflexive la) e
