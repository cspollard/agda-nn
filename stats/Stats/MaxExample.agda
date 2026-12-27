{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A pool that is no sum: the hypotheses of the statements of
-- Stats.NuisanceHead can be met with the maximum.
--
-- The data are whole numbers, pooled by (ℕ , ⊔ , 0); the embedder and the
-- statistic are the datum itself.  θ is a whole number, the nuisance ψ a
-- Boolean, and
--
--   L x (θ , ψ) = 1{x ≤ θ} · w ψ ,   w false = 1 ,  w true = 2 .
--
-- L is not positive, so the statements that start from a positive model
-- (every-sense and after) do not apply.
--
--   Minimal        each head is minimal for the maximum at every size
--   Sufficient     and the maximum is sufficient for it at every size
--   Met            so, with exchanges of 2 data linking every size, the
--                  hypotheses of SmallSizesMinimal hold with d = 2
--   ForEmbedder    hence every embedder of whole numbers that is
--                  sufficient for the head up to size d, with pools linked
--                  by exchanges of at most d data, determines the maximum
--   Example        SmallSizesMinimal applied to the maximum itself
--
-- for the profile head, and for the marginal head under all joint priors.
--
-- The statements are types, followed by their proofs.
--
-- Route: the likelihood of a data set is 1{max ≤ θ} · (w ψ)ⁿ.  If two
-- maxima are a < b, then at θ = a the second data set has likelihood 0 and
-- the first does not: so the profile ratios between a and b differ, and so
-- do the posteriors under the prior with one atom at (a , false) and one at
-- (b , false).  Exchanges of 2 data link every size (selective-linked).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.MaxExample (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeMonoid; CommutativeSemiring)
import Algebra.Properties.CommutativeSemigroup as CommSemigroupProperties
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n) renaming (_≤_ to _≤ℕ_; _<_ to _<ℕ_; _⊔_ to _⊔ℕ_)
open import Data.Nat.Properties as ℕP using (_≤?_; ⊔-0-commutativeMonoid)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Function.Base using (id)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Level; Lift; lift; lower) renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (does)
open import Relation.Nullary.Decidable using (dec-true; dec-false)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Complete using (ΣQ; copairΣ)
open import QBS.Limits using (1Q; _×Q_; fstQ; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceProfile using (module NuisanceProfile)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

import UAT.Exchange.Base as Base
open import UAT.Exchange.Linked using (selective-linked)
open import UAT.Exchange.Minimal using (MinimalAt; PoolsDetermine)

open import Stats.NuisanceHead lem₁ using (profile-small-sizes; marginal-small-sizes)
open import Stats.NuisanceHeadStatements lem₁ using (ProfileHead; MarginalHead)
open import Stats.Pairs.GaussIntegral lem₁ using (pos≤0)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A
  using (_≈_; _≤_; _+_; 0#; 1#; refl; sym; trans; ≤-trans; ≤-reflexive; +-cong; +-identityˡ; +-identityʳ;
         *-cong; *-comm; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ; *-mono)
  renaming (_*_ to _·_)
open CommSemigroupProperties (CommutativeSemiring.*-commutativeSemigroup (OmegaSemiring.commutativeSemiring A))
  using (interchange)
open Bounded A using (finite)
open SubSemiring finite using (Is-1)
open Weights lem using (WQ; constW)
open SignedLog lem₁ using (PosQ-one)
open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-map)
open SFiniteIncl lem using (ιPre)
open SFiniteNorm lem using (massP; normPre; ∫-normPre)
open SFiniteReweight lem using (reweightPre; mulH; ∫ᴹ-reweight)
open HeadsStatements lem₁ using (lik)
open Nuisance lem₁ using (joint-marginal)
open NuisanceProfile lem₁ using (joint-profile; profile-exists)
open NuisanceStatements lem₁ using (Pt; Lik; Positive)
open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior; sum-inverse)
open BoolOn S using (BoolQ; falseQ; constQ; ifQ)
open Hom

------------------------------------------------------------------------
-- The model

Θ : QBS S
Θ = ΣQ S {I = Lift _ ℕ} (λ _ → 1Q S)

meanQ : ℕ → Pt Θ
meanQ k = lift k , tt

table : (ℕ → Cut) → Hom S Θ WQ
table f = copairΣ S (λ _ → 1Q S) (λ i → constQ {1Q S} {WQ} (f (lower i)))

-- 1{x ≤ θ}
gate : ℕ → ℕ → Cut
gate x k = if does (x ≤? k) then 1# else 0#

weight : Hom S BoolQ WQ
weight = ifQ {WQ} (1# + 1#) 1#

private
  ΘΨ = _×Q_ S Θ BoolQ

L : ℕ → Lik {Θ} {BoolQ}
L x = mulH {ΘΨ} (_∘H_ S (table (gate x)) (fstQ S {Θ} {BoolQ})) (_∘H_ S weight (sndQ S {Θ} {BoolQ}))

maxima : CommutativeMonoid 0ℓ 0ℓ
maxima = ⊔-0-commutativeMonoid

Prior : Set₁
Prior = C.Pre (XW ΘΨ)

profileHead : Rel (List ℕ) (lsuc 0ℓ)
profileHead = ProfileHead {Θ} {BoolQ} L

-- under all joint priors
marginalHead : Rel (List ℕ) (lsuc 0ℓ)
marginalHead = MarginalHead {Θ} {BoolQ} L {I = Prior} id

------------------------------------------------------------------------
-- Statements

module _ (_~_ : Rel (List ℕ) (lsuc 0ℓ)) where
  open Base maxima using (SufficientAt; SufficientUpTo; LinkedAt)

  Minimal Sufficient : Set₁
  Minimal = ∀ K → MinimalAt maxima id maxima id _~_ K
  Sufficient = ∀ n → SufficientAt id _~_ n

  Met : Set₁
  Met = (∀ k → k ≤ℕ 2 → MinimalAt maxima id maxima id _~_ k) × SufficientUpTo id _~_ 2 × (∀ n → LinkedAt id 2 n)

  ForEmbedder : ∀ c ℓ → Set _
  ForEmbedder c ℓ = ∀ (M : CommutativeMonoid c ℓ) (t : ℕ → CommutativeMonoid.Carrier M) {d} →
    Base.SufficientUpTo M t _~_ d → ∀ n → Base.LinkedAt M t d n → PoolsDetermine M t maxima id n

  Example : Set
  Example = ∀ n → PoolsDetermine maxima id maxima id n

------------------------------------------------------------------------
-- The likelihood of a data set

private
  top : List ℕ → ℕ
  top = Base.pool maxima id

  val : List ℕ → ℕ → Pt BoolQ → Cut
  val xs k b = map (lik {Θ} {BoolQ} L xs) ⟨$⟩ (meanQ k , b)

  power : Cut → ℕ → Cut
  power c zero    = 1#
  power c (suc n) = c · power c n

  gate-yes : ∀ {x k} → x ≤ℕ k → gate x k ≡ 1#
  gate-yes {x} {k} h = ≡.cong (λ d → if d then 1# else 0#) (dec-true (x ≤? k) h)

  gate-no : ∀ {x k} → k <ℕ x → gate x k ≡ 0#
  gate-no {x} {k} h = ≡.cong (λ d → if d then 1# else 0#) (dec-false (x ≤? k) (ℕP.<⇒≱ h))

  ≡⇒≈ : ∀ {a b : Cut} → a ≡ b → a ≈ b
  ≡⇒≈ ≡.refl = refl

  gate-⊔ : ∀ x m k → gate x k · gate m k ≈ gate (x ⊔ℕ m) k
  gate-⊔ x m k = first (ℕP.≤-<-connex x k)
    where
    second : x ≤ℕ k → m ≤ℕ k ⊎ k <ℕ m → gate x k · gate m k ≈ gate (x ⊔ℕ m) k
    second h (inj₁ g) = trans (*-cong (≡⇒≈ (gate-yes h)) (≡⇒≈ (gate-yes g)))
      (trans (*-identityˡ 1#) (sym (≡⇒≈ (gate-yes (ℕP.⊔-lub h g)))))
    second h (inj₂ g) = trans (*-cong (refl {gate x k}) (≡⇒≈ (gate-no g)))
      (trans (zeroʳ _) (sym (≡⇒≈ (gate-no (ℕP.<-≤-trans g (ℕP.m≤n⊔m x m))))))

    first : x ≤ℕ k ⊎ k <ℕ x → gate x k · gate m k ≈ gate (x ⊔ℕ m) k
    first (inj₁ h) = second h (ℕP.≤-<-connex m k)
    first (inj₂ h) = trans (*-cong (≡⇒≈ (gate-no h)) (refl {gate m k}))
      (trans (zeroˡ _) (sym (≡⇒≈ (gate-no (ℕP.<-≤-trans h (ℕP.m≤m⊔n x m))))))

  val-at : ∀ xs k b → val xs k b ≈ gate (top xs) k · power (map weight ⟨$⟩ b) (length xs)
  val-at [] k b = sym (trans (*-identityʳ _) (≡⇒≈ (gate-yes z≤n)))
  val-at (x ∷ xs) k b = trans (*-cong (refl {gate x k · (map weight ⟨$⟩ b)}) (val-at xs k b))
    (trans (interchange _ _ _ _) (*-cong (gate-⊔ x (top xs) k) refl))

  power-one : ∀ n → power 1# n ≈ 1#
  power-one zero    = refl
  power-one (suc n) = trans (*-identityˡ _) (power-one n)

  val-one : ∀ xs k → top xs ≤ℕ k → val xs k falseQ ≈ 1#
  val-one xs k h = trans (val-at xs k falseQ)
    (trans (*-cong (≡⇒≈ (gate-yes h)) (power-one (length xs))) (*-identityˡ 1#))

  val-zero : ∀ xs k b → k <ℕ top xs → val xs k b ≈ 0#
  val-zero xs k b h = trans (val-at xs k b) (trans (*-cong (≡⇒≈ (gate-no h)) refl) (zeroˡ _))

  -- equal maxima and sizes, equal likelihoods
  val-same : ∀ xs ys → length xs ≡ length ys → top xs ≡ top ys → ∀ p →
    map (lik {Θ} {BoolQ} L xs) ⟨$⟩ p ≈ 1# · (map (lik {Θ} {BoolQ} L ys) ⟨$⟩ p)
  val-same xs ys l e ((lift k , _) , b) = trans (val-at xs k b)
    (trans (≡⇒≈ (≡.cong₂ (λ m n → gate m k · power (map weight ⟨$⟩ b) n) e l))
      (trans (sym (val-at ys k b)) (sym (*-identityˡ _))))

  positive-one : Positive 1#
  positive-one = PosQ-one , Is-1

  one≰zero : 1# ≤ 0# → ⊥
  one≰zero = pos≤0 PosQ-one

  -- one direction is enough
  equal-tops : ∀ xs ys → (top xs <ℕ top ys → ⊥) → (top ys <ℕ top xs → ⊥) → top xs ≡ top ys
  equal-tops xs ys l r = pick (ℕP.<-cmp (top xs) (top ys))
    where
    pick : _ → top xs ≡ top ys
    pick (tri< a _ _) = ⊥-elim (l a)
    pick (tri≈ _ b _) = b
    pick (tri> _ _ c) = ⊥-elim (r c)

------------------------------------------------------------------------
-- The profile head

private
  profile-less : ∀ xs ys → profileHead xs ys → top xs <ℕ top ys → ⊥
  profile-less xs ys same a<b = one≰zero (≤-trans 1≤PaP′b
    (≤-trans (≤-reflexive (same P P′ isP isP′ (meanQ a) (meanQ b)))
      (≤-trans (*-mono (P (meanQ b)) P′a≤0) (≤-reflexive (zeroʳ _)))))
    where
    a = top xs
    b = top ys
    P = proj₁ (profile-exists {Θ} {BoolQ} (lik {Θ} {BoolQ} L xs))
    isP = proj₂ (profile-exists {Θ} {BoolQ} (lik {Θ} {BoolQ} L xs))
    P′ = proj₁ (profile-exists {Θ} {BoolQ} (lik {Θ} {BoolQ} L ys))
    isP′ = proj₂ (profile-exists {Θ} {BoolQ} (lik {Θ} {BoolQ} L ys))

    1≤Pa : 1# ≤ P (meanQ a)
    1≤Pa = ≤-trans (≤-reflexive (sym (val-one xs a ℕP.≤-refl))) (proj₁ (isP (meanQ a)) falseQ)

    1≤P′b : 1# ≤ P′ (meanQ b)
    1≤P′b = ≤-trans (≤-reflexive (sym (val-one ys b ℕP.≤-refl))) (proj₁ (isP′ (meanQ b)) falseQ)

    P′a≤0 : P′ (meanQ a) ≤ 0#
    P′a≤0 = proj₂ (isP′ (meanQ a)) 0# (λ ψ → ≤-reflexive (val-zero ys a ψ a<b))

    1≤PaP′b : 1# ≤ P (meanQ a) · P′ (meanQ b)
    1≤PaP′b = ≤-trans 1≤Pa (≤-trans (≤-reflexive (sym (*-identityʳ _))) (*-mono (P (meanQ a)) 1≤P′b))

  profile-sym : ∀ xs ys → profileHead xs ys → profileHead ys xs
  profile-sym xs ys same P P′ isP isP′ θ₀ θ₁ =
    trans (*-comm _ _) (trans (sym (same P′ P isP′ isP θ₀ θ₁)) (*-comm _ _))

profile-minimal : Minimal profileHead
profile-minimal K xs ys _ _ same = equal-tops xs ys (profile-less xs ys same)
  (profile-less ys xs (profile-sym xs ys same))

profile-sufficient : Sufficient profileHead
profile-sufficient n xs ys lx ly e = joint-profile {Θ} {BoolQ} (lik {Θ} {BoolQ} L xs) (lik {Θ} {BoolQ} L ys)
  (1# , positive-one , val-same xs ys (≡.trans lx (≡.sym ly)) e)

------------------------------------------------------------------------
-- The marginal head

private
  marginal-less : ∀ xs ys → marginalHead xs ys → top xs <ℕ top ys → ⊥
  marginal-less xs ys same a<b = one≰zero (≤-reflexive
    (trans (sym n-inverse) (trans (*-cong (refl {1# + 1#}) n≈0) (zeroʳ _))))
    where
    a = top xs
    b = top ys
    p q : Pt ΘΨ
    p = meanQ a , falseQ
    q = meanQ b , falseQ
    μ = pairPrior {ΘΨ} p q

    post : List ℕ → C.Pre (XW Θ)
    post zs = NuisanceStatements.marginalPosterior lem₁ {Θ} {BoolQ} μ (lik {Θ} {BoolQ} L zs)

    ∫-post : ∀ zs (g : Hom S Θ WQ) {u v} → val zs a falseQ ≈ u → val zs b falseQ ≈ v →
      ∫ᴹ {Θ} (post zs) g ≈ u · (map g ⟨$⟩ meanQ a) + v · (map g ⟨$⟩ meanQ b)
    ∫-post zs g eu ev = trans (∫ᴹ-map {ΘΨ} {Θ} (fstQ S) (reweightPre {ΘΨ} (lik {Θ} {BoolQ} L zs) μ) g)
      (trans (∫ᴹ-reweight {ΘΨ} (lik {Θ} {BoolQ} L zs) μ (_∘H_ S g (fstQ S)))
      (trans (∫-pairPrior {ΘΨ} p q (mulH {ΘΨ} (lik {Θ} {BoolQ} L zs) (_∘H_ S g (fstQ S))))
        (+-cong (*-cong eu refl) (*-cong ev refl))))

    xa : val xs a falseQ ≈ 1#
    xa = val-one xs a ℕP.≤-refl
    xb : val xs b falseQ ≈ 1#
    xb = val-one xs b (ℕP.<⇒≤ a<b)
    ya : val ys a falseQ ≈ 0#
    ya = val-zero ys a falseQ a<b
    yb : val ys b falseQ ≈ 1#
    yb = val-one ys b ℕP.≤-refl

    inverse = sum-inverse 1# 1# PosQ-one Is-1 Is-1
    n = proj₁ inverse
    n-inverse : (1# + 1#) · n ≈ 1#
    n-inverse = proj₂ inverse

    hx : massP {Θ} (post xs) · n ≈ 1#
    hx = trans (*-cong (trans (∫-post xs (constW {Θ} 1#) xa xb) (+-cong (*-identityˡ 1#) (*-identityˡ 1#)))
      (refl {n})) n-inverse

    hy : massP {Θ} (post ys) · 1# ≈ 1#
    hy = trans (*-identityʳ _) (trans (∫-post ys (constW {Θ} 1#) ya yb)
      (trans (+-cong (zeroˡ _) (*-identityˡ 1#)) (+-identityˡ 1#)))

    -- the indicator of θ ≤ a
    f : Hom S Θ WQ
    f = table (λ k → gate k a)

    fa : map f ⟨$⟩ meanQ a ≈ 1#
    fa = ≡⇒≈ (gate-yes ℕP.≤-refl)
    fb : map f ⟨$⟩ meanQ b ≈ 0#
    fb = ≡⇒≈ (gate-no a<b)

    mean-x : ∫ᴹ {Θ} (ιPre {Θ} (normPre {Θ} (post xs) n hx)) f ≈ n
    mean-x = trans (∫-normPre {Θ} (post xs) n hx f) (trans (*-cong (refl {n})
      (trans (∫-post xs f xa xb) (trans (+-cong (trans (*-cong (refl {1#}) fa) (*-identityˡ 1#))
        (trans (*-cong (refl {1#}) fb) (zeroʳ _))) (+-identityʳ 1#)))) (*-identityʳ n))

    mean-y : ∫ᴹ {Θ} (ιPre {Θ} (normPre {Θ} (post ys) 1# hy)) f ≈ 0#
    mean-y = trans (∫-normPre {Θ} (post ys) 1# hy f) (trans (*-identityˡ _)
      (trans (∫-post ys f ya yb) (trans (+-cong (zeroˡ _) (trans (*-cong (refl {1#}) fb) (zeroʳ _)))
        (+-identityˡ 0#))))

    n≈0 : n ≈ 0#
    n≈0 = trans (sym mean-x) (trans (same μ n 1# hx hy f) mean-y)

  marginal-sym : ∀ xs ys → marginalHead xs ys → marginalHead ys xs
  marginal-sym xs ys same μ n n′ hn hn′ f = sym (same μ n′ n hn′ hn f)

marginal-minimal : Minimal marginalHead
marginal-minimal K xs ys _ _ same = equal-tops xs ys (marginal-less xs ys same)
  (marginal-less ys xs (marginal-sym xs ys same))

marginal-sufficient : Sufficient marginalHead
marginal-sufficient n xs ys lx ly e μ = joint-marginal {Θ} {BoolQ} (lik {Θ} {BoolQ} L xs) (lik {Θ} {BoolQ} L ys)
  (1# , positive-one , val-same xs ys (≡.trans lx (≡.sym ly)) e) μ

------------------------------------------------------------------------
-- The hypotheses are met

private
  linked : ∀ n → Base.LinkedAt maxima id 2 n
  linked = selective-linked maxima id ℕP.⊔-sel

profile-met : Met profileHead
profile-met = (λ k _ → profile-minimal k) , (λ n _ → profile-sufficient n) , linked

marginal-met : Met marginalHead
marginal-met = (λ k _ → marginal-minimal k) , (λ n _ → marginal-sufficient n) , linked

profile-for-embedder : ∀ {c ℓ} → ForEmbedder profileHead c ℓ
profile-for-embedder M t suff n l =
  profile-small-sizes {Θ} {BoolQ} L M t maxima id (λ k _ → profile-minimal k) suff n l

marginal-for-embedder : ∀ {c ℓ} → ForEmbedder marginalHead c ℓ
marginal-for-embedder M t suff n l =
  marginal-small-sizes {Θ} {BoolQ} L M t maxima id {I = Prior} id (λ k _ → marginal-minimal k) suff n l

profile-example : Example profileHead
profile-example n = profile-for-embedder maxima id (proj₁ (proj₂ profile-met)) n (linked n)

marginal-example : Example marginalHead
marginal-example n = marginal-for-embedder maxima id (proj₁ (proj₂ marginal-met)) n (linked n)
