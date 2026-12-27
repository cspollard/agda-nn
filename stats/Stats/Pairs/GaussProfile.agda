{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A Gaussian with unknown mean θ, and its unknown variance profiled out.
-- Each proof has the type of the same name in
-- Stats.Pairs.GaussProfileStatements:
--
--   gauss-profile-minimal   the profile likelihood ratios of θ determine Σx
--                           and Σx², at every size
--   gauss-profile-sums      so an embedder that is profile sufficient at one
--                           size M ≥ 2m determines Σx and Σx², at every size
--   gauss-profile-joint     and is sufficient for (θ , ψ), at every size
--
-- That the hypotheses can be met is in Stats.Pairs.GaussProfileExample.
--
-- Route.  The likelihood at (θ , ψ) is e^{−S(θ) e^{−2b} − N b}, with
-- S(θ) = Σ(xᵢ − θ)².  Where S and S′ are positive at θ₀ and θ₁, equal profile
-- ratios give S(θ₀) S′(θ₁) = S(θ₁) S′(θ₀) (Stats.Pairs.GaussProfileScale).
-- A quadratic vanishes at one θ at most, so only θ far out are used, where
-- both are positive.  S − S′ is affine in θ.  If Σx differ, it takes both
-- signs, against the equation.  If only Σx² differ, it is a constant δ ≠ 0,
-- and the equation says that S′ takes the same value at any two θ.  For
-- N = 0 there is nothing to prove.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussProfile (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring as RingProperties
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Continuous.ExpFamilyPostAlg using (module ExpFamilyPostAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.NuisanceProfile using (module NuisanceProfile)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A using (_≈_; 0#; refl; sym; trans; ≤-trans; ≤-reflexive; +-cong)
open Bounded A using (Sg; finite; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; mk≃; ≃-refl; ≃-sym; ≃-trans)
open SubSemiring finite using (Is-0)
open ExpFamAlg signedRing using (sumV; scaleA)
open SgLinAlg signedRing using (Vec; _≈V_)
open ExpWeight lem₁ using (expW; atSg; expW-cong)
open ExpFamilyPost lem₁ using (module Posteriors)
open ExpFamilyPostAlg signedRing using (expo)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; _≃S?_; ≤S-resp; ≤S-refl; ≤S-trans; ≤S-total; ≤S-antisym; ≤S-<S-trans; <S-resp-≃)
open SignedTest lem₁ using (SgT; FinT)
open NuisanceProfile lem₁ using (profile-exists)
open NuisanceStatements lem₁ using (Pt; IsSup)
open PosteriorContrast lem₁ using (pairPrior)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open import Data.Real.Abstract.Field.Properties F using (-‿anti-<)
open Hom

open import Stats.Pairs.CorollaryStatements lem₁ using () renaming (likelihood to priorLikelihood)
open import Stats.Pairs.GaussArithmetic lem₁
open import Stats.Pairs.GaussNuisanceStatements lem₁
open import Stats.Pairs.GaussProfileArithmetic lem₁ using (mirror; apart)
open import Stats.Pairs.GaussProfileScale lem₁ using (module Scale)
open import Stats.Pairs.GaussProfileStatements lem₁
open import Stats.Pairs.GaussWeight lem₁ using (e)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.Profile lem₁ using (profile-sums; profile-joint)
open import Stats.Pairs.ProfileStatements lem₁ using (likelihood; SameProfiles)

private
  module R = CommutativeRing signedRing

  -- two signed values that are not equal are ordered
  compare : ∀ (x y : Sg) → (x <S y → ⊥) → (y <S x → ⊥) → x ≃ y
  compare x y h k = go (x ≃S? y)
    where
    go : Dec (x ≃ y) → x ≃ y
    go (yes eq) = eq
    go (no ne) = order (≤S-total x y)
      where
      order : x ≤S y ⊎ y ≤S x → x ≃ y
      order (inj₁ le) = ⊥-elim (h (λ ge → ne (≤S-antisym le ge)))
      order (inj₂ ge) = ⊥-elim (k (λ le → ne (≤S-antisym le ge)))

  upper₂ : ∀ x y → Σ[ w ∈ Sg ] (x ≤S w) × (y ≤S w)
  upper₂ x y = go (≤S-total x y)
    where
    go : x ≤S y ⊎ y ≤S x → Σ[ w ∈ Sg ] (x ≤S w) × (y ≤S w)
    go (inj₁ le) = y , le , ≤S-refl
    go (inj₂ ge) = x , ≤S-refl , ge

  upper₃ : ∀ x y z → Σ[ w ∈ Sg ] (x ≤S w) × (y ≤S w) × (z ≤S w)
  upper₃ x y z =
    let v , x≤v , y≤v = upper₂ x y
        w , v≤w , z≤w = upper₂ v z
    in w , ≤S-trans x≤v v≤w , ≤S-trans y≤v v≤w , z≤w

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) {e₀} {D : Set e₀} (value : D → Sg) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

    module G = Family {Θ} {Ψ} loc rate base

    stat : D → Vec 2
    stat x = powers (value x)

    fη = G.finη finloc finrate finbase
    fA = G.finA finloc finrate finbase

    T B : _ → Sg
    T ψ = atSg rate finrate ψ
    B ψ = atSg base finbase ψ

    θv : _ → Sg
    θv θ = atSg loc finloc θ

    n : ℕ → Sg
    n N = scaleA N 1S

    a q : ∀ {N} → (Fin N → D) → Sg
    a xs = sumV (λ i → stat (xs i)) zero
    q xs = sumV (λ i → stat (xs i)) (suc zero)

    -- Σ (xᵢ − θ)², as a function of the value of θ
    sq : ∀ {N} → (Fin N → D) → Sg → Sg
    sq {N} xs t = quad (n N) (a xs) (q xs) t

    sq-nonneg : ∀ N (xs : Fin N → D) t → 0S ≤S sq xs t
    sq-nonneg zero    xs t = ≤S-resp ≃-refl (≃-sym (quad-zero t)) ≤S-refl
    sq-nonneg (suc N) xs t = quad-step (n N) (a (λ i → xs (suc i))) (q (λ i → xs (suc i))) (value (xs zero)) t
      (sq-nonneg N (λ i → xs (suc i)) t)

    n-nonneg : ∀ k → 0S ≤S n k
    n-nonneg zero    = ≤S-refl
    n-nonneg (suc k) = one-nonneg (n-nonneg k)

    lik : ∀ {N} → (Fin N → D) → Hom S ΘΨ _
    lik xs = likelihood {Θ} {Ψ} G.η G.A-stat fη fA stat xs

    -- the values of η and A at (θ , ψ).  (Each is checked on its own, as in
    -- Stats.Pairs.GaussNuisance.)
    η₀-at : ∀ θ ψ → atSg (G.η zero) (fη zero) (θ , ψ) ≃ ((θv θ *S T ψ) +S (θv θ *S T ψ))
    η₀-at θ ψ = ≃-refl

    η₁-at : ∀ θ ψ → atSg (G.η (suc zero)) (fη (suc zero)) (θ , ψ) ≃ (-S (T ψ))
    η₁-at θ ψ = ≃-refl

    A-at : ∀ θ ψ → atSg G.A-stat fA (θ , ψ) ≃ (((θv θ *S θv θ) *S T ψ) +S B ψ)
    A-at θ ψ = ≃-refl

    exponent′ : ∀ (k x y t u b c₀ c₁ z : Sg) (c : ℕ) → scaleA c 1S ≃ k →
      c₀ ≃ ((t *S u) +S (t *S u)) → c₁ ≃ (-S u) → z ≃ (((t *S t) *S u) +S b) →
      (((x *S c₀) +S ((y *S c₁) +S 0S)) +S (-S (scaleA c 1S *S z)))
      ≃ ((-S (quad k x y t *S u)) +S (-S (k *S b)))
    exponent′ k x y t u b c₀ c₁ z c ek h₀ h₁ hz = ≃-trans
      (R.+-cong (R.+-cong (R.*-cong (R.refl {x}) h₀) (R.+-cong (R.*-cong (R.refl {y}) h₁) R.refl))
        (R.-‿cong (R.*-cong ek hz)))
      (exponent k x y t u b)

    -- the likelihood at (θ , ψ) is e^{−τ S(θ) − N b}
    lik-at : ∀ {N} (xs : Fin N → D) θ ψ →
      map (lik xs) ⟨$⟩ (θ , ψ) ≈ expW ((-S (sq xs (θv θ) *S T ψ)) +S (-S (n N *S B ψ)))
    lik-at {N} xs θ ψ = trans (P.likData-factor t (θ , ψ))
      (trans (P.priorWeight-at (sumV t) N (θ , ψ))
        (expW-cong {expo (sumV t) N (P.ηAt (θ , ψ)) (P.AAt (θ , ψ))}
                   {(-S (sq xs (θv θ) *S T ψ)) +S (-S (n N *S B ψ))}
          (exponent′ (n N) (a xs) (q xs) (θv θ) (T ψ) (B ψ)
            (P.ηAt (θ , ψ) zero) (P.ηAt (θ , ψ) (suc zero)) (P.AAt (θ , ψ)) N ≃-refl
            (η₀-at θ ψ) (η₁-at θ ψ) (A-at θ ψ))))
      where
      μ : Prior ΘΨ
      μ = pairPrior {ΘΨ} (θ , ψ) (θ , ψ)
      module P = Posteriors {ΘΨ} μ G.η G.A-stat fη fA
      t : Fin N → Vec 2
      t i = stat (xs i)

  ----------------------------------------------------------------------
  -- Minimality

  module _ (unbounded : Unbounded {Θ} loc finloc) (tied : Tied {Ψ} rate base)
    (scales : AllScales {Ψ} base finbase) where

    private
      -- τ = e^{−2b}
      T≃ : ∀ ψ → T ψ ≃ e (-S (B ψ +S B ψ))
      T≃ ψ = mk≃ 0# Is-0
        (+-cong (+-cong (proj₁ (tied ψ)) (sym (proj₂ (tied ψ)))) refl)

    module _ (M : ℕ) where

      private
        N : ℕ
        N = suc M

        module Σψ = Scale {Ψ} base finbase scales N

        0<n : 0S <S n N
        0<n = one-pos (n-nonneg M)

        term-at : ∀ (xs : Fin N → D) θ ψ → map (lik xs) ⟨$⟩ (θ , ψ) ≈ expW (Σψ.term (sq xs (θv θ)) ψ)
        term-at xs θ ψ = trans (lik-at xs θ ψ)
          (expW-cong {(-S (sq xs (θv θ) *S T ψ)) +S (-S (n N *S B ψ))} {Σψ.term (sq xs (θv θ)) ψ}
            (R.+-cong (R.-‿cong (R.*-cong (R.refl {sq xs (θv θ)}) (T≃ ψ))) R.refl))

        as-sup : ∀ (xs : Fin N → D) θ p → IsSup (λ ψ → map (lik xs) ⟨$⟩ (θ , ψ)) p → Σψ.Sup (sq xs (θv θ)) p
        as-sup xs θ p (bound , least) =
          (λ ψ → ≤-trans (≤-reflexive (sym (term-at xs θ ψ))) (bound ψ)) ,
          (λ b h → least b (λ ψ → ≤-trans (≤-reflexive (term-at xs θ ψ)) (h ψ)))

        -- two quadratics, and the equation that equal profile ratios give
        Both : (Sg → Sg) → (Sg → Sg) → Pt Θ → Set₁
        Both f f′ θ = (0S <S f (θv θ)) × (0S <S f′ (θv θ))

        Ratio : (Sg → Sg) → (Sg → Sg) → Set₁
        Ratio f f′ = ∀ θ₀ θ₁ → Both f f′ θ₀ → Both f f′ θ₁ →
          (f (θv θ₀) *S f′ (θv θ₁)) ≃ (f (θv θ₁) *S f′ (θv θ₀))

        swap : ∀ {f f′} → Ratio f f′ → Ratio f′ f
        swap {f} {f′} h θ₀ θ₁ (p₀ , p₀′) (p₁ , p₁′) =
          ≃-trans (R.*-comm _ _) (≃-trans (≃-sym (h θ₀ θ₁ (p₀′ , p₀) (p₁′ , p₁))) (R.*-comm _ _))

        ratio : ∀ (xs ys : Fin N → D) → SameProfiles {Θ} {Ψ} G.η G.A-stat fη fA stat xs ys → Ratio (sq xs) (sq ys)
        ratio xs ys same θ₀ θ₁ (x₀ , y₀) (x₁ , y₁) =
          Σψ.sup-cross {sq xs (θv θ₀)} {sq xs (θv θ₁)} {sq ys (θv θ₀)} {sq ys (θv θ₁)} 0<n (n-nonneg N) x₀ x₁ y₀ y₁
            (as-sup xs θ₀ (P θ₀) (isP θ₀)) (as-sup xs θ₁ (P θ₁) (isP θ₁))
            (as-sup ys θ₀ (P′ θ₀) (isP′ θ₀)) (as-sup ys θ₁ (P′ θ₁) (isP′ θ₁))
            (same P P′ isP isP′ θ₀ θ₁)
          where
          ex = profile-exists {Θ} {Ψ} (lik xs)
          ex′ = profile-exists {Θ} {Ψ} (lik ys)
          P = proj₁ ex
          isP = proj₂ ex
          P′ = proj₁ ex′
          isP′ = proj₂ ex′

        -- far to the right, and far to the left, a quadratic is positive
        right : ∀ a₁ q₁ → (∀ t → 0S ≤S quad (n N) a₁ q₁ t) → Σ[ r ∈ Sg ] (∀ t → r <S t → 0S <S quad (n N) a₁ q₁ t)
        right a₁ q₁ pos = proj₁ up , λ t r<t → ≤S-<S-trans (pos 0S) (proj₂ up t r<t)
          where up = grows (n N) a₁ q₁ 0<n 0S

        left : ∀ a₁ q₁ → (∀ t → 0S ≤S quad (n N) a₁ q₁ t) →
          Σ[ r ∈ Sg ] (∀ t → r <S (-S t) → 0S <S quad (n N) a₁ q₁ t)
        left a₁ q₁ pos = proj₁ up , λ t r< →
          proj₁ <S-resp-≃ (≃-sym (mirror (n N) a₁ q₁ t))
            (≤S-<S-trans (≤S-resp ≃-refl (mirror (n N) a₁ q₁ 0S) (pos 0S)) (proj₂ up (-S t) r<))
          where up = grows (n N) (-S a₁) q₁ 0<n (-S 0S)

        both-right : ∀ a₁ q₁ a₂ q₂ → (∀ t → 0S ≤S quad (n N) a₁ q₁ t) → (∀ t → 0S ≤S quad (n N) a₂ q₂ t) → ∀ s →
          Σ[ θ ∈ Pt Θ ] (s <S θv θ) × Both (quad (n N) a₁ q₁) (quad (n N) a₂ q₂) θ
        both-right a₁ q₁ a₂ q₂ pos₁ pos₂ s =
          let r₁ , up₁ = right a₁ q₁ pos₁
              r₂ , up₂ = right a₂ q₂ pos₂
              w , s≤w , r₁≤w , r₂≤w = upper₃ s r₁ r₂
              θ , w<θ = proj₂ (unbounded w)
          in θ , ≤S-<S-trans s≤w w<θ , up₁ (θv θ) (≤S-<S-trans r₁≤w w<θ) , up₂ (θv θ) (≤S-<S-trans r₂≤w w<θ)

        both-left : ∀ a₁ q₁ a₂ q₂ → (∀ t → 0S ≤S quad (n N) a₁ q₁ t) → (∀ t → 0S ≤S quad (n N) a₂ q₂ t) → ∀ s →
          Σ[ θ ∈ Pt Θ ] (θv θ <S s) × Both (quad (n N) a₁ q₁) (quad (n N) a₂ q₂) θ
        both-left a₁ q₁ a₂ q₂ pos₁ pos₂ s =
          let r₁ , up₁ = left a₁ q₁ pos₁
              r₂ , up₂ = left a₂ q₂ pos₂
              w , s≤w , r₁≤w , r₂≤w = upper₃ (-S s) r₁ r₂
              θ , θ<-w = proj₁ (unbounded (-S w))
              w<-θ : w <S (-S θv θ)
              w<-θ = proj₂ <S-resp-≃ (RingProperties.-‿involutive R.ring w) (-‿anti-< θ<-w)
              θ<s : θv θ <S s
              θ<s = proj₂ <S-resp-≃ (RingProperties.-‿involutive R.ring (θv θ))
                (proj₁ <S-resp-≃ (RingProperties.-‿involutive R.ring s) (-‿anti-< (≤S-<S-trans s≤w w<-θ)))
          in θ , θ<s , up₁ (θv θ) (≤S-<S-trans r₁≤w w<-θ) , up₂ (θv θ) (≤S-<S-trans r₂≤w w<-θ)

        -- Σx differ
        slopes : ∀ a₁ q₁ a₂ q₂ → (∀ t → 0S ≤S quad (n N) a₁ q₁ t) → (∀ t → 0S ≤S quad (n N) a₂ q₂ t) →
          Ratio (quad (n N) a₁ q₁) (quad (n N) a₂ q₂) → a₁ <S a₂ → ⊥
        slopes a₁ q₁ a₂ q₂ pos₁ pos₂ same a< =
          let r , below , above = affine-signs (n N) a₁ q₁ a₂ q₂ a<
              θ₀ , θ₀<r , p₀ = both-left a₁ q₁ a₂ q₂ pos₁ pos₂ r
              θ₁ , r<θ₁ , p₁ = both-right a₁ q₁ a₂ q₂ pos₁ pos₂ r
          in clash {quad (n N) a₂ q₂ (θv θ₀)} {quad (n N) a₁ q₁ (θv θ₀)}
               {quad (n N) a₂ q₂ (θv θ₁)} {quad (n N) a₁ q₁ (θv θ₁)}
               (below (θv θ₀) θ₀<r) (above (θv θ₁) r<θ₁) (proj₁ p₀) (proj₂ p₁)
               (≃-trans (R.*-comm _ _) (≃-sym (same θ₀ θ₁ p₀ p₁)))

        -- only Σx² differ
        levels : ∀ a₁ q₁ a₂ q₂ → (∀ t → 0S ≤S quad (n N) a₁ q₁ t) → (∀ t → 0S ≤S quad (n N) a₂ q₂ t) →
          Ratio (quad (n N) a₁ q₁) (quad (n N) a₂ q₂) → a₁ ≃ a₂ → q₂ <S q₁ → ⊥
        levels a₁ q₁ a₂ q₂ pos₁ pos₂ same a≃ q< =
          let θ₀ , _ , p₀ = both-right a₁ q₁ a₂ q₂ pos₁ pos₂ 0S
              r , up = grows (n N) a₂ q₂ 0<n (θv θ₀)
              θ₁ , r<θ₁ , p₁ = both-right a₁ q₁ a₂ q₂ pos₁ pos₂ r
          in apart {u = quad (n N) a₂ q₂ (θv θ₀)} {v = quad (n N) a₂ q₂ (θv θ₁)} {δ = q₁ +S -S q₂}
               (shift (n N) a₁ q₁ a₂ q₂ (θv θ₀) a≃) (shift (n N) a₁ q₁ a₂ q₂ (θv θ₁) a≃)
               (same θ₀ θ₁ p₀ p₁) (positive-diff {q₂} {q₁} q<) (up (θv θ₁) r<θ₁)

      minimal-suc : ∀ (xs ys : Fin N → D) → SameProfiles {Θ} {Ψ} G.η G.A-stat fη fA stat xs ys →
        sumV (λ i → stat (xs i)) ≈V sumV (λ i → stat (ys i))
      minimal-suc xs ys same = result
        where
        h : Ratio (sq xs) (sq ys)
        h = ratio xs ys same

        h′ : Ratio (sq ys) (sq xs)
        h′ = swap {sq xs} {sq ys} h

        a≃ : a xs ≃ a ys
        a≃ = compare (a xs) (a ys)
          (slopes (a xs) (q xs) (a ys) (q ys) (sq-nonneg N xs) (sq-nonneg N ys) h)
          (slopes (a ys) (q ys) (a xs) (q xs) (sq-nonneg N ys) (sq-nonneg N xs) h′)

        q≃ : q xs ≃ q ys
        q≃ = compare (q xs) (q ys)
          (levels (a ys) (q ys) (a xs) (q xs) (sq-nonneg N ys) (sq-nonneg N xs) h′ (≃-sym a≃))
          (levels (a xs) (q xs) (a ys) (q ys) (sq-nonneg N xs) (sq-nonneg N ys) h a≃)

        result : sumV (λ i → stat (xs i)) ≈V sumV (λ i → stat (ys i))
        result zero       = a≃
        result (suc zero) = q≃

  gauss-profile-minimal : GaussProfileMinimal {Θ} {Ψ} loc rate base finloc finrate finbase value
  gauss-profile-minimal unbounded tied scales zero    xs ys same = λ j → ≃-refl
  gauss-profile-minimal unbounded tied scales (suc M) xs ys same = minimal-suc unbounded tied scales M xs ys same

  gauss-profile-sums : ∀ {d} (m : ℕ) (tω : D → Vec d) →
    GaussProfileSums {Θ} {Ψ} loc rate base finloc finrate finbase value m tω
  gauss-profile-sums m tω unbounded tied scales 1≤m box conn {M} m≤M suff =
    profile-sums {Θ} {Ψ} G.η G.A-stat fη fA stat m tω stat 1≤m box conn {M} m≤M
      (gauss-profile-minimal unbounded tied scales M) suff

  gauss-profile-joint : ∀ {d} (m : ℕ) (tω : D → Vec d) →
    GaussProfileJoint {Θ} {Ψ} loc rate base finloc finrate finbase value m tω
  gauss-profile-joint m tω unbounded tied scales 1≤m box conn {M} m≤M suff =
    profile-joint {Θ} {Ψ} G.η G.A-stat fη fA stat m tω 1≤m box conn {M} m≤M
      (gauss-profile-minimal unbounded tied scales M) suff
