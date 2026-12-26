{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- From one training size to sufficiency in every sense at every size.
-- Each proof has the type of the same name in Stats.JoinStatements:
--
--   exact-up-to     a head exact at the one size N is the same as equal
--                   likelihood ratios after exchanges of at most N data
--   enough-for-all  N is enough for every model if equal pools are
--                   RootLinked by exchanges of at most N data
--   join-model      exact at N, and N enough for the model, gives
--                   sufficiency in every sense at every size
--   join            the two together
--
-- Route: positive values in (0, ∞) under multiplication are a
-- cancellative commutative monoid with unique roots, so likelihood
-- ratios are a Rooted posterior (independent-rooted), for which
-- root-linked-enough applies.  A head exact at N gives equal ratios at
-- size N (qbs's full-head), one-size gives the smaller sizes, and
-- ratio-sufficient turns equal ratios at every size into sufficiency.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Join (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; _*_; _<_; _≤_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Level; 0ℓ) renaming (suc to lsuc)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Binary.Structures using (IsEquivalence)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; _⊑_; mk⊑)
open import QBS.Analysis.LowerInverse using (invC)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas
  using (<-irrefl; ≃-refl; <-trans; <-≤-trans; <-≤; ≤-trans; ≤-or->; *-mono-≤-nn; *-mono-≤-nnʳ)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.HeadsPrior using (module HeadsPrior)
open import QBS.Inference.Heads using (module Heads)
open import QBS.Inference.NuisanceProfileAlg using (powC; powQ; powQ-pos; below-pow; mem-scaled; Below)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open Cut
open _⊑_

import UAT.Exchange.Base as Base
import UAT.Exchange.SizeStatements as Size
import UAT.Exchange.Statements as E
open import UAT.Exchange.SizeCriterion using (independent-rooted; root-linked-enough; one-size)

open import Stats.JoinStatements lem₁

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A using (_≈_; 1#; refl; sym; trans; *-cong; *-comm; *-assoc; *-identityˡ; *-identityʳ)
  renaming (_*_ to _·_)
open Weights lem using (WQ)
open Bounded A using (finite)
open SignedLog lem₁ using (PosQ; PosQ-one; PosQ-mul)
open LebesgueShiftAlg lem using (bnd-rat)
open SFinite lem using (module C; XW)
open SFiniteReweight lem using (reweightPre)
open SFiniteNorm lem using (inv-ok)
open HeadsStatements lem₁ using (lik; SamePosterior; SufficientEverySense)
open HeadsPrior lem₁ using (full-head; ratio-proportional)
open Heads lem₁ using (ratio-sufficient)
open NuisanceStatements lem₁ using (Pt; Lik; Positive; Proportional)
open PosteriorContrast lem₁ using (point; norm-scale; reweight-scale)
open Hom

------------------------------------------------------------------------
-- The values in (0, ∞)

positive-one : Positive 1#
positive-one = PosQ-one , SubSemiring.Is-1 finite

positive-mul : ∀ {x y} → Positive x → Positive y → Positive (x · y)
positive-mul {x} {y} (px , bx) (py , by) = PosQ-mul {x} {y} px py , SubSemiring.Is-* finite bx by

inverse : ∀ x → Positive x → Σ Cut (λ n → x · n ≈ 1#)
inverse x (px , bx) = invC x , inv-ok x px (proj₁ (bnd-rat x bx) , λ m → <-irrefl ≃-refl (proj₂ (bnd-rat x bx) _ m))

cancelˡ : ∀ x y z → Positive x → x · y ≈ x · z → y ≈ z
cancelˡ x y z px e = trans (sym (back y)) (trans (*-cong (refl {proj₁ i}) e) (back z))
  where
  i = inverse x px
  back : ∀ w → proj₁ i · (x · w) ≈ w
  back w = trans (sym (*-assoc (proj₁ i) x w))
    (trans (*-cong (trans (*-comm (proj₁ i) x) (proj₂ i)) (refl {w})) (*-identityˡ w))

positives : CommutativeMonoid (lsuc 0ℓ) (lsuc 0ℓ)
positives = record
  { Carrier = Σ Cut Positive
  ; _≈_ = λ a b → proj₁ a ≈ proj₁ b
  ; _∙_ = λ a b → proj₁ a · proj₁ b , positive-mul (proj₂ a) (proj₂ b)
  ; ε = 1# , positive-one
  ; isCommutativeMonoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record
          { isEquivalence = record
            { refl = λ {a} → refl {proj₁ a}
            ; sym = λ {a} {b} → sym {proj₁ a} {proj₁ b}
            ; trans = λ {a} {b} {c} → trans {proj₁ a} {proj₁ b} {proj₁ c} }
          ; ∙-cong = λ e f → *-cong e f }
        ; assoc = λ a b c → *-assoc (proj₁ a) (proj₁ b) (proj₁ c) }
      ; identity = (λ a → *-identityˡ (proj₁ a)) , (λ a → *-identityʳ (proj₁ a)) }
    ; comm = λ a b → *-comm (proj₁ a) (proj₁ b) } }

------------------------------------------------------------------------
-- Roots are unique

private
  powQ-mono : ∀ {q r} → 0ℚᵘ < q → q ≤ r → ∀ n → powQ q n ≤ powQ r n
  powQ-mono 0<q q≤r zero = ℚP.≤-refl
  powQ-mono {q} {r} 0<q q≤r (suc n) = ≤-trans (*-mono-≤-nnʳ (<-≤ (powQ-pos 0<q n)) q≤r)
    (*-mono-≤-nn (<-≤ (ℚP.<-≤-trans 0<q q≤r)) (powQ-mono 0<q q≤r n))

  root-⊑ : ∀ {x y} k → PosQ y → powC x (suc k) ⊑ powC y (suc k) → x ⊑ y
  root-⊑ {x} {y} k (q₀ , 0<q₀ , m₀) le = mk⊑ (λ q mq → decide q mq (lem (mem y q)))
    where
    absurd : ∀ q → (mem y q → ⊥) → Σ ℚᵘ (λ r → q < r × mem x r) → mem y q
    absurd q no (r , q<r , mr) = ⊥-elim (<-irrefl ≃-refl (<-≤-trans strict mono))
      where
      below : Below y q
      below p mp = pick (≤-or-> q p)
        where
        pick : q ≤ p ⊎ p < q → p < q
        pick (inj₁ q≤p) = ⊥-elim (no (down y q≤p mp))
        pick (inj₂ p<q) = p<q
      0<q : 0ℚᵘ < q
      0<q = <-trans 0<q₀ (below q₀ m₀)
      0<r : 0ℚᵘ < r
      0<r = <-trans 0<q q<r
      strict : r * powQ r k < powQ q (suc k)
      strict = below-pow {y} {q} 0<q below (suc k) _ (ap le _ (mem-scaled {x} {x} {r} {r} 0<r mr 0<r mr k))
      mono : powQ q (suc k) ≤ r * powQ r k
      mono = powQ-mono 0<q (<-≤ q<r) (suc k)

    decide : ∀ q → mem x q → mem y q ⊎ (mem y q → ⊥) → mem y q
    decide q _ (inj₁ h) = h
    decide q mq (inj₂ no) = absurd q no (open′ x mq)

------------------------------------------------------------------------
-- Equal ratios give equal posteriors

proportional-posterior : ∀ {X : QBS S} (μ : C.Pre (XW X)) (v w : Hom S X WQ) →
                         Proportional {X} v w → SamePosterior {X} μ v w
proportional-posterior {X} μ v w (c , _ , e) n n′ hn hn′ =
  norm-scale {X} c (reweightPre {X} v μ) (reweightPre {X} w μ) (reweight-scale {X} c v w μ e) n n′ hn hn′

------------------------------------------------------------------------
-- The statements

module _ {Θ Ψ : QBS S} {δ : Level} {D : Set δ} (L : D → Lik {Θ} {Ψ}) where

  private
    ΘΨ = _×Q_ S Θ Ψ

    val : List D → Pt ΘΨ → Cut
    val xs p = map (lik {Θ} {Ψ} L xs) ⟨$⟩ p

  val-positive : PositiveLik {Θ} {Ψ} L → ∀ xs p → Positive (val xs p)
  val-positive pos [] p = positive-one
  val-positive pos (x ∷ xs) p = positive-mul (pos x p) (val-positive pos xs p)

  module _ {c ℓ : Level} (M : CommutativeMonoid c ℓ) (t : D → CommutativeMonoid.Carrier M) where
    open Base M

    -- likelihood ratios are a Rooted posterior: they are the SameLikelihood of the positive values
    private
      module Ratios (pos : PositiveLik {Θ} {Ψ} L) where
        L′ : Pt ΘΨ → D → CommutativeMonoid.Carrier positives
        L′ p x = map (L x) ⟨$⟩ p , pos x p

        pool-lik : ∀ p xs → proj₁ (Base.pool positives (L′ p) xs) ≈ val xs p
        pool-lik p [] = refl
        pool-lik p (x ∷ xs) = *-cong (refl {map (L x) ⟨$⟩ p}) (pool-lik p xs)

        to : ∀ xs ys → SameLik {Θ} {Ψ} L xs ys → E.SameLikelihood positives L′ xs ys
        to xs ys h p q = trans (*-cong (pool-lik p xs) (pool-lik q ys))
          (trans (h p q) (sym (*-cong (pool-lik q xs) (pool-lik p ys))))

        from : ∀ xs ys → E.SameLikelihood positives L′ xs ys → SameLik {Θ} {Ψ} L xs ys
        from xs ys h p q = trans (sym (*-cong (pool-lik p xs) (pool-lik q ys)))
          (trans (h p q) (*-cong (pool-lik q xs) (pool-lik p ys)))

        in-positives : Size.Rooted positives (E.SameLikelihood positives L′)
        in-positives = independent-rooted positives L′ (λ x y z → cancelˡ (proj₁ x) (proj₁ y) (proj₁ z) (proj₂ x))
          (λ k a b e → let h = trans (sym (power-unfold k a)) (trans e (power-unfold k b)) in
             root-⊑ k (proj₁ (proj₂ b)) (proj₁ h) , root-⊑ k (proj₁ (proj₂ a)) (proj₂ h))
          where
          power-unfold : ∀ k a → proj₁ (Size.power positives L′ (suc k) a) ≈ powC (proj₁ a) (suc k)
          power-unfold k a = *-cong (refl {proj₁ a}) (unfold k)
            where
            unfold : ∀ j → proj₁ (Size.power positives L′ j a) ≈ powC (proj₁ a) j
            unfold zero = refl
            unfold (suc j) = *-cong (refl {proj₁ a}) (unfold j)

        rooted : Size.Rooted M (SameLik {Θ} {Ψ} L)
        rooted =
            ( ( record
                  { isEquiv = record
                    { refl = λ {xs} → from xs xs (IsEquivalence.refl eq)
                    ; sym = λ {xs} {ys} h → from ys xs (IsEquivalence.sym eq (to xs ys h))
                    ; trans = λ {xs} {ys} {zs} h g → from xs zs (IsEquivalence.trans eq (to xs ys h) (to ys zs g)) }
                  ; reorder = λ {xs} {ys} p → from xs ys (Base.IsPosterior.reorder post p) }
              , λ d as bs zs l le h → from (as ++ zs) (bs ++ zs) (congruent d as bs zs l le (to as bs h)) )
            , λ as bs zs l h → from as bs (cancellative as bs zs l (to (as ++ zs) (bs ++ zs) h)) )
          , λ k xs ys l h → from xs ys (closed k xs ys l (to (Size.copies (suc k) xs) (Size.copies (suc k) ys) h))
          where
          post = proj₁ (proj₁ (proj₁ in-positives))
          eq = Base.IsPosterior.isEquiv post
          congruent = proj₂ (proj₁ (proj₁ in-positives))
          cancellative = proj₂ (proj₁ in-positives)
          closed = proj₂ in-positives

    enough-for-all : EnoughForAll {Θ} {Ψ} L M t
    enough-for-all pos N ev suff n = root-linked-enough M t N ev (SameLik {Θ} {Ψ} L) (Ratios.rooted pos) suff n

    exact-up-to : ExactUpTo {Θ} {Ψ} L M t
    exact-up-to x₀ pos μ N (normalisable , seen) = to-ratios , from-ratios
      where
      at-size : ExactAt {Θ} {Ψ} L M t μ N → SufficientAt t (SameLik {Θ} {Ψ} L) N
      at-size exact xs ys lx ly e =
        full-head {ΘΨ} μ (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys) (normalisable xs lx) (normalisable ys ly)
          (exact xs ys lx ly e) (λ p → seen xs ys p lx ly) (λ p → seen ys xs p ly lx)

      to-ratios : ExactAt {Θ} {Ψ} L M t μ N → SufficientUpTo t (SameLik {Θ} {Ψ} L) N
      to-ratios exact = one-size M t (SameLik {Θ} {Ψ} L) x₀ (proj₁ (Ratios.rooted pos)) N (at-size exact)

      -- the prior has a point, where the likelihoods are positive
      p₀ : Pt ΘΨ
      p₀ = point {ΘΨ} μ

      from-ratios : SufficientUpTo t (SameLik {Θ} {Ψ} L) N → ExactAt {Θ} {Ψ} L M t μ N
      from-ratios suff xs ys lx ly e = proportional-posterior {ΘΨ} μ (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys)
        (ratio-proportional {ΘΨ} (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys) p₀ (val-positive pos xs p₀)
          (val-positive pos ys p₀) (suff N ℕP.≤-refl xs ys lx ly e))

    join-model : JoinModel {Θ} {Ψ} L M t
    join-model x₀ p₀ pos μ N proper enough exact =
      ratio-sufficient {Θ} {Ψ} L (SamePool {Θ} {Ψ} L M t) 0 p₀ pos
        (λ xs ys (len , e) → enough upto (length xs) xs ys ≡.refl (≡.sym len) e)
      where
      upto = proj₁ (exact-up-to x₀ pos μ N proper) exact

    join : Join {Θ} {Ψ} L M t
    join x₀ p₀ pos μ N proper ev exact =
      join-model x₀ p₀ pos μ N proper (enough-for-all pos N ev) exact
