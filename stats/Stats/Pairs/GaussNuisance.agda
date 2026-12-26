{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A Gaussian with unknown mean θ, and its unknown variance integrated out.
-- Each proof has the type of the same name in
-- Stats.Pairs.GaussNuisanceStatements:
--
--   gauss-minimal   the posteriors of θ determine Σx and Σx²
--   gauss-known     with a constant τ, Σx is enough
--   gauss-marginal  so an embedder that is sufficient for the mean at one
--                   size M ≥ 2m determines Σx and Σx², at every size
--
-- That the hypotheses can be met is in Stats.Pairs.GaussExample.
--
-- Route.  The likelihood at (θ , ψ) is e^{−τ S(θ) − N b}, with
-- S(θ) = Σ(xᵢ − θ)², so the marginal likelihood at θ is G(S(θ))
-- (Stats.Pairs.GaussWeight).  Equal marginal posteriors under the two-point
-- priors give G(S θ₀) G(S′ θ₁) = G(S θ₁) G(S′ θ₀) (qbs's posterior-ratio).
-- S − S′ is affine in θ.  If Σx differ, it takes both signs, and as G falls
-- strictly, one side is larger than the other.  If only Σx² differ, it is a
-- constant δ ≠ 0, which G-chebyshev excludes.  For gauss-known the two
-- likelihoods are proportional.  gauss-marginal is marginal-sums
-- (Stats.Pairs.Marginal) with gauss-minimal.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussNuisance (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using ()
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (module _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Continuous.ExpFamilyPostAlg using (module ExpFamilyPostAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A using (_≈_; _*_; refl; sym; trans; *-cong; *-comm)
open Bounded A using (Sg; finite; ι; ι-*; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open SubSemiring finite using (Is-*; Is-resp)
open SgLinAlg signedRing using (Vec; _≈V_)
open ExpFamAlg signedRing using (sumV; scaleA)
open Weights lem using (WQ)
open SFinite lem using (module C; TQ; ∫ᴹ-cong)
open ExpWeight lem₁ using (expW; atSg; expW-cong; expW-+; expW-pos; expW-fin)
open ExpFamilyPost lem₁ using (module Posteriors)
open ExpFamilyPostAlg signedRing using (expo)
open SignedField lem₁ using (ι-cong; ι-pos)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; _≃S?_; ≤S-resp; ≤S-refl; ≤S-total; ≤S-antisym)
open SignedTest lem₁ using (SgT; FinT)
open Nuisance lem₁ using (marg-at; posterior-ratio; joint-marginal)
open NuisanceStatements lem₁ using (marg; Positive)
open PosteriorContrast lem₁ using (pairPrior)
open BoolOn S using (constQ)
open Hom

open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.GaussArithmetic lem₁
open import Stats.Pairs.GaussIntegral lem₁ using (≤ι)
open import Stats.Pairs.GaussNuisanceStatements lem₁
open import Stats.Pairs.GaussWeight lem₁ using (module Weight)
open import Stats.Pairs.Marginal lem₁ using (marginal-sums)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior; times)

private
  module R = CommutativeRing signedRing

  -- two signed values that are not equal are ordered
  compare : ∀ (x y : Sg) → (x <S y → ⊥) → (y <S x → ⊥) → x ≃ y
  compare x y h k = go (x ≃S? y)
    where
    go : Dec (x ≃ y) → x ≃ y
    go (yes e) = e
    go (no ne) = order (≤S-total x y)
      where
      order : x ≤S y ⊎ y ≤S x → x ≃ y
      order (inj₁ le) = ⊥-elim (h (λ ge → ne (≤S-antisym le ge)))
      order (inj₂ ge) = ⊥-elim (k (λ le → ne (≤S-antisym le ge)))

module _ {Θ Ψ : QBS S} (loc : SgT Θ) (rate base : SgT Ψ)
  (finloc : FinT loc) (finrate : FinT rate) (finbase : FinT base) {e} {D : Set e} (value : D → Sg) where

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

    lik : Prior ΘΨ → ∀ {N} → (Fin N → D) → Hom S ΘΨ WQ
    lik μ xs = likelihood {ΘΨ} G.η G.A-stat fη fA stat μ xs

    -- the likelihood at (θ , ψ) is e^{−τ S(θ) − N b}
    -- the values of η and A at (θ , ψ).  (Each is checked on its own: in the
    -- exponent as a whole the check unfolds the cuts.)
    η₀-at : ∀ θ ψ → atSg (G.η zero) (fη zero) (θ , ψ) ≃ ((θv θ *S T ψ) +S (θv θ *S T ψ))
    η₀-at θ ψ = ≃-refl

    η₁-at : ∀ θ ψ → atSg (G.η (suc zero)) (fη (suc zero)) (θ , ψ) ≃ (-S (T ψ))
    η₁-at θ ψ = ≃-refl

    A-at : ∀ θ ψ → atSg G.A-stat fA (θ , ψ) ≃ (((θv θ *S θv θ) *S T ψ) +S B ψ)
    A-at θ ψ = ≃-refl

    -- the exponent, for any values of η and A equal to these
    exponent′ : ∀ (k x y t u b e₀ e₁ z : Sg) (c : ℕ) → scaleA c 1S ≃ k →
      e₀ ≃ ((t *S u) +S (t *S u)) → e₁ ≃ (-S u) → z ≃ (((t *S t) *S u) +S b) →
      (((x *S e₀) +S ((y *S e₁) +S 0S)) +S (-S (scaleA c 1S *S z)))
      ≃ ((-S (quad k x y t *S u)) +S (-S (k *S b)))
    exponent′ k x y t u b e₀ e₁ z c ek h₀ h₁ hz = ≃-trans
      (R.+-cong (R.+-cong (R.*-cong (R.refl {x}) h₀) (R.+-cong (R.*-cong (R.refl {y}) h₁) R.refl))
        (R.-‿cong (R.*-cong ek hz)))
      (exponent k x y t u b)

    -- the likelihood at (θ , ψ) is e^{−τ S(θ) − N b}
    lik-at : ∀ μ {N} (xs : Fin N → D) θ ψ →
      map (lik μ xs) ⟨$⟩ (θ , ψ) ≈ expW ((-S (sq xs (θv θ) *S T ψ)) +S (-S (n N *S B ψ)))
    lik-at μ {N} xs θ ψ = trans (P.likData-factor t (θ , ψ))
      (trans (P.priorWeight-at (sumV t) N (θ , ψ))
        (expW-cong {expo (sumV t) N (P.ηAt (θ , ψ)) (P.AAt (θ , ψ))}
                   {(-S (sq xs (θv θ) *S T ψ)) +S (-S (n N *S B ψ))}
          (exponent′ (n N) (a xs) (q xs) (θv θ) (T ψ) (B ψ)
            (P.ηAt (θ , ψ) zero) (P.ηAt (θ , ψ) (suc zero)) (P.AAt (θ , ψ)) N ≃-refl
            (η₀-at θ ψ) (η₁-at θ ψ) (A-at θ ψ))))
      where
      module P = Posteriors {ΘΨ} μ G.η G.A-stat fη fA
      t : Fin N → Vec 2
      t i = stat (xs i)

  ----------------------------------------------------------------------
  -- With τ constant

  gauss-known : GaussKnown {Θ} {Ψ} loc rate base finloc finrate finbase value
  gauss-known t τ≡t ρ N xs ys equal π =
    joint-marginal {Θ} {Ψ} (lik μ xs) (lik μ ys) (expW c , (expW-pos c , expW-fin c) , prop) μ
    where
    μ : Prior ΘΨ
    μ = times {Θ} {Ψ} ρ π

    δ c : Sg
    δ = q xs +S -S (q ys)
    c = -S (δ *S t)

    prop : ∀ x → map (lik μ xs) ⟨$⟩ x ≈ expW c * (map (lik μ ys) ⟨$⟩ x)
    prop (θ , ψ) = trans (lik-at μ xs θ ψ) (trans (expW-cong exps)
      (trans (expW-+ c rest) (*-cong (refl {expW c}) (sym (lik-at μ ys θ ψ)))))
      where
      s s′ rest : Sg
      s = sq xs (θv θ)
      s′ = sq ys (θv θ)
      rest = (-S (s′ *S T ψ)) +S (-S (n N *S B ψ))

      s≃ : s ≃ (s′ +S δ)
      s≃ = shift (n N) (a xs) (q xs) (a ys) (q ys) (θv θ) (equal zero)

      first : (-S (s *S T ψ)) ≃ ((-S (δ *S t)) +S (-S (s′ *S T ψ)))
      first = ≃-trans (R.-‿cong (R.*-cong s≃ R.refl)) (≃-trans (neg-split s′ δ (T ψ))
        (≃-trans (R.+-comm (-S (s′ *S T ψ)) (-S (δ *S T ψ)))
          (R.+-cong (R.-‿cong (R.*-cong (R.refl {δ}) (τ≡t ψ))) R.refl)))

      exps : ((-S (s *S T ψ)) +S (-S (n N *S B ψ))) ≃ (c +S rest)
      exps = ≃-trans (R.+-cong first R.refl) (R.+-assoc c (-S (s′ *S T ψ)) (-S (n N *S B ψ)))

  ----------------------------------------------------------------------
  -- With τ spread

  module _ (unbounded : Unbounded {Θ} loc finloc) (nonneg : Nonnegative {Ψ} rate finrate)
    (ρ : Prior Ψ) (spread : Spread {Ψ} rate finrate ρ) (N : ℕ) (moment : Moment {Ψ} base ρ N) where

    private
      module W = Weight rate base finrate finbase nonneg ρ spread N moment
      open W using (G)

      κ : Hom S Θ (TQ Ψ)
      κ = constQ {Θ} {TQ Ψ} ρ

      μ₀ : Prior Θ → Prior ΘΨ
      μ₀ π = times {Θ} {Ψ} ρ π

      marg-G : ∀ π (xs : Fin N → D) θ → marg κ (lik (μ₀ π) xs) θ ≈ G (sq xs (θv θ))
      marg-G π xs θ = trans (marg-at κ (lik (μ₀ π) xs) θ)
        (∫ᴹ-cong {Ψ} ρ {_} {W.F (sq xs (θv θ))} (λ ψ →
          trans (lik-at (μ₀ π) xs θ ψ) (sym (W.F-exp (sq xs (θv θ)) ψ))))

      -- G(S θ₀) G(S′ θ₁) = G(S θ₁) G(S′ θ₀), for two quadratics
      Ratio : (Sg → Sg) → (Sg → Sg) → Set₁
      Ratio f f′ = ∀ θ₀ θ₁ → G (f (θv θ₀)) * G (f′ (θv θ₁)) ≈ G (f (θv θ₁)) * G (f′ (θv θ₀))

      swap : ∀ {f f′} → Ratio f f′ → Ratio f′ f
      swap h θ₀ θ₁ = trans (*-comm _ _) (trans (sym (h θ₀ θ₁)) (*-comm _ _))

      -- Σx differ
      slopes : ∀ m a₁ q₁ a₂ q₂ → (∀ t → 0S ≤S quad m a₁ q₁ t) → (∀ t → 0S ≤S quad m a₂ q₂ t) →
        Ratio (quad m a₁ q₁) (quad m a₂ q₂) → a₁ <S a₂ → ⊥
      slopes m a₁ q₁ a₂ q₂ pos₁ pos₂ ratio a< =
        clash {x₀} {y₀} {x₁} {y₁} y₀<x₀ x₁<y₁ (ι-pos by₀ (W.G-pos s₂₀)) (ι-pos bx₁ (W.G-pos s₁₁)) equal
        where
        signs = affine-signs m a₁ q₁ a₂ q₂ a<
        r = proj₁ signs
        left = proj₁ (unbounded r)
        right = proj₂ (unbounded r)
        θ₀ = proj₁ left
        θ₁ = proj₁ right

        s₁₀ s₂₀ s₁₁ s₂₁ : Sg
        s₁₀ = quad m a₁ q₁ (θv θ₀)
        s₂₀ = quad m a₂ q₂ (θv θ₀)
        s₁₁ = quad m a₁ q₁ (θv θ₁)
        s₂₁ = quad m a₂ q₂ (θv θ₁)

        bx₀ = W.G-fin (pos₁ (θv θ₀))
        by₀ = W.G-fin (pos₂ (θv θ₀))
        bx₁ = W.G-fin (pos₁ (θv θ₁))
        by₁ = W.G-fin (pos₂ (θv θ₁))

        x₀ y₀ x₁ y₁ : Sg
        x₀ = ι bx₀
        y₀ = ι by₀
        x₁ = ι bx₁
        y₁ = ι by₁

        y₀<x₀ : y₀ <S x₀
        y₀<x₀ le = W.G-decreasing {s₁₀} {s₂₀} (pos₁ (θv θ₀)) (proj₁ (proj₂ signs) (θv θ₀) (proj₂ left))
          (≤ι {ba = bx₀} {bb = by₀} le)

        x₁<y₁ : x₁ <S y₁
        x₁<y₁ le = W.G-decreasing {s₂₁} {s₁₁} (pos₂ (θv θ₁)) (proj₂ (proj₂ signs) (θv θ₁) (proj₂ right))
          (≤ι {ba = by₁} {bb = bx₁} le)

        equal : (x₀ *S y₁) ≃ (y₀ *S x₁)
        equal = ≃-trans (≃-sym (ι-* bx₀ by₁)) (≃-trans
          (ι-cong (Is-* bx₀ by₁) (Is-* by₀ bx₁) (trans (ratio θ₀ θ₁) (*-comm _ _))) (ι-* by₀ bx₁))

      -- only Σx² differ
      levels : ∀ m a₁ q₁ a₂ q₂ → 0S <S m → (∀ t → 0S ≤S quad m a₁ q₁ t) → (∀ t → 0S ≤S quad m a₂ q₂ t) →
        Ratio (quad m a₁ q₁) (quad m a₂ q₂) → a₁ ≃ a₂ → q₂ <S q₁ → ⊥
      levels m a₁ q₁ a₂ q₂ 0<m pos₁ pos₂ ratio a≃ q< =
        W.G-chebyshev {u} {δ} {v} (pos₂ (θv θ₀)) (positive-diff {q₂} {q₁} q<) (proj₂ up (θv θ₁) (proj₂ right))
          (≤S-resp ≃-refl (lifted θ₁) (pos₁ (θv θ₁))) equal
        where
        θ₀ = proj₁ (proj₁ (unbounded 0S))
        up = grows m a₂ q₂ 0<m (θv θ₀)
        right = proj₂ (unbounded (proj₁ up))
        θ₁ = proj₁ right

        u v δ : Sg
        u = quad m a₂ q₂ (θv θ₀)
        v = quad m a₂ q₂ (θv θ₁)
        δ = q₁ +S -S q₂

        lifted : ∀ θ → quad m a₁ q₁ (θv θ) ≃ (quad m a₂ q₂ (θv θ) +S δ)
        lifted θ = shift m a₁ q₁ a₂ q₂ (θv θ) a≃

        equal : G (u +S δ) * G v ≈ G (v +S δ) * G u
        equal = trans (*-cong (sym (W.G-cong (lifted θ₀))) (refl {G v}))
          (trans (ratio θ₀ θ₁) (*-cong (W.G-cong (lifted θ₁)) (refl {G u})))

    gauss-minimal-at : ∀ (xs ys : Fin N → D) →
      (∀ π → NuisanceStatements.SameMarginal lem₁ {Θ} {Ψ} (μ₀ π) (lik (μ₀ π) xs) (lik (μ₀ π) ys)) →
      sumV (λ i → stat (xs i)) ≈V sumV (λ i → stat (ys i))
    gauss-minimal-at xs ys same = result
      where
      -- the likelihood does not depend on the prior
      π₀ : Prior Θ
      π₀ = pairPrior {Θ} (proj₁ (proj₁ (unbounded 0S))) (proj₁ (proj₁ (unbounded 0S)))

      positive : ∀ (zs : Fin N → D) θ → Positive (marg κ (lik (μ₀ π₀) zs) θ)
      positive zs θ =
          (proj₁ pos , proj₁ (proj₂ pos) , _⊑_.ap (proj₂ eq) (proj₁ pos) (proj₂ (proj₂ pos)))
        , Is-resp (sym eq) (W.G-fin (sq-nonneg N zs (θv θ)))
        where
        eq = marg-G π₀ zs θ
        pos = W.G-pos (sq zs (θv θ))

      ratio : Ratio (sq xs) (sq ys)
      ratio θ₀ θ₁ = trans (*-cong (sym (marg-G π₀ xs θ₀)) (sym (marg-G π₀ ys θ₁)))
        (trans (posterior-ratio {Θ} {Ψ} κ (lik (μ₀ π₀) xs) (lik (μ₀ π₀) ys) (positive xs) (positive ys)
                 (λ φ₀ φ₁ → same (pairPrior {Θ} φ₀ φ₁)) θ₀ θ₁)
               (*-cong (marg-G π₀ xs θ₁) (marg-G π₀ ys θ₀)))

      a≃ : a xs ≃ a ys
      a≃ = compare (a xs) (a ys)
        (slopes (n N) (a xs) (q xs) (a ys) (q ys) (sq-nonneg N xs) (sq-nonneg N ys) ratio)
        (slopes (n N) (a ys) (q ys) (a xs) (q xs) (sq-nonneg N ys) (sq-nonneg N xs) (swap {sq xs} {sq ys} ratio))

      q≃ : ∀ M → M ≡.≡ N → q xs ≃ q ys
      q≃ zero    ≡.refl = ≃-refl
      q≃ (suc M) ≡.refl = compare (q xs) (q ys)
        (levels (n N) (a ys) (q ys) (a xs) (q xs) 0<n (sq-nonneg N ys) (sq-nonneg N xs) (swap {sq xs} {sq ys} ratio)
          (≃-sym a≃))
        (levels (n N) (a xs) (q xs) (a ys) (q ys) 0<n (sq-nonneg N xs) (sq-nonneg N ys) ratio a≃)
        where
        nonneg-n : ∀ k → 0S ≤S n k
        nonneg-n zero    = ≤S-refl
        nonneg-n (suc k) = one-nonneg (nonneg-n k)

        0<n : 0S <S n N
        0<n = one-pos (nonneg-n M)

      result : sumV (λ i → stat (xs i)) ≈V sumV (λ i → stat (ys i))
      result zero       = a≃
      result (suc zero) = q≃ N ≡.refl

  gauss-minimal : GaussMinimal {Θ} {Ψ} loc rate base finloc finrate finbase value
  gauss-minimal unbounded nonneg ρ spread N moment =
    gauss-minimal-at unbounded nonneg ρ spread N moment

  gauss-marginal : ∀ {d} (m : ℕ) (tω : D → Vec d) →
    GaussMarginal {Θ} {Ψ} loc rate base finloc finrate finbase value m tω
  gauss-marginal m tω unbounded nonneg ρ spread 1≤m box conn {M} m≤M moment suff =
    marginal-sums {Θ} {Ψ} G.η G.A-stat fη fA stat (times {Θ} {Ψ} ρ) m tω stat 1≤m box conn {M} m≤M
      (gauss-minimal unbounded nonneg ρ spread M moment) suff
