{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem from a continuous head that is right on a dense set
-- of data sets.  Each proof has the type of the same name in
-- Stats.Pairs.AlmostStatements:
--
--   dense-sufficient   the embedder is sufficient at size M
--   dense-head         the head is right for every data set of size M,
--                      under every prior
--   dense-pairs        and with Regular tω and M ≥ 2 the embedder is
--                      sufficient at every size
--   one-prior-sufficient, one-prior-head, one-prior-pairs   the same from
--                      a head right under one prior
--
-- Route.  Write h z θ for the head's log-weight and E xs θ for the
-- exponent ⟨Σ tstar, η(θ)⟩ − M A(θ) of the likelihood.  For good xs, at
-- the pool z of xs, the posteriors give equal likelihood ratios (for
-- δ_θ₀ + δ_θ₁ by its two atoms, under one prior by qbs's full-head), so
--   h z θ₀ + E xs θ₁ ≃ h z θ₁ + E xs θ₀.                            (*)
-- Both sides are continuous in xs, seen through tω and tstar, so (*)
-- holds for every data set (Stats.Pairs.AlmostLimit).  By (*) the head's
-- weight is proportional to the likelihood, and data sets with equal
-- pools have equal contrasts.  That the head respects ≈V of pools also
-- follows from its continuity.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Almost (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Group as GroupProperties
open import Data.Fin.Base using (Fin; zero)
open import Data.Nat.Base using (ℕ; _≤_) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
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
open import QBS.Inference.PosteriorContrastAlg using (module PosteriorContrastAlg)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; _+S_; -S_; signedRing; Bnd; ≃-refl; ≃-sym; ≃-trans; +S-cong)
open OmegaSemiring A
  using (_≈_; _*_; 1#; refl; sym; trans; +-cong; +-comm; *-cong; *-comm; *-identityˡ; *-identityʳ; ≤-trans; ≤-reflexive;
         ≤-+ʳ; commutativeSemiring)
  renaming (_+_ to _⊞_; _≤_ to _≤ᶜ_)
open SgLinAlg signedRing using (Vec; _≈V_; _·_; Σ-cong)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; atSg; expW-cong; expW-+; expW-pos; expW-fin)
open SFinite (lemOf lem₁) using (∫ᴹ)
open SFiniteNorm (lemOf lem₁) using (massP; inv-resp; ∫-normPre)
open SFiniteReweight (lemOf lem₁) using (reweightPre; mulH; ∫ᴹ-reweight)
open SignedLog lem₁ using (PosQ; PosQ-one)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Weights (lemOf lem₁) using (constW)
open HeadsPrior lem₁ using (atom-seen; full-head; scaled-≤)
open HeadsStatements lem₁ using (Normalisable; Atom)
open PosteriorContrast lem₁
  using (ηAt; pairPrior; ∫-pairPrior; sum-inverse; point; norm-scale; reweight-scale; expW-inj; contrast⇒posterior)
open PosteriorContrastAlg signedRing using (drop-expo)
open Hom

private
  module R = CommutativeRing signedRing
  open GroupProperties R.+-group using (∙-cancelˡ)

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; shrink-ˡ; shrink-ʳ)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; :-_; _:=_)
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  using () renaming (solve to solve*; _:*_ to _:×_; _:=_ to _:≈_)

open import Stats.Pairs.Affine lem₁ using (_≤1/_; dot-continuous)
open import Stats.Pairs.AlmostLimit lem₁
open import Stats.Pairs.AlmostStatements lem₁
open import Stats.Pairs.Corollaries lem₁ using (one-size)
open import Stats.Pairs.CorollaryStatements lem₁ using (Regular)
open import Stats.Pairs.ProperPriors lem₁ using (exponent; likelihood-at)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt)

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
         {e} {D : Set e} {m : ℕ} (tstar : D → Vec k) (tω : D → Vec m) (M : ℕ)
         (q : Vec m → SgT Θ) (finq : ∀ z → FinT (q z)) where

  private
    Point : Set₁
    Point = Setoid.Carrier (QBS.Carrier Θ)

    Data : Set e
    Data = Fin M → D

    Z : Data → Vec m
    Z = pool {Θ} η A-stat finη finA tstar tω M q finq

    V : Data → Hom S Θ _
    V xs = headWeight {Θ} η A-stat finη finA tstar tω M q finq (Z xs)

    W : _ → Data → Hom S Θ _
    W = trueWeight {Θ} η A-stat finη finA tstar tω M q finq

    h : Vec m → Point → Sg
    h z θ = atSg (q z) (finq z) θ

    E : Data → Point → Sg
    E xs θ = exponent {Θ} η A-stat finη finA tstar xs θ

    -- (*) at a data set
    Star : Data → Set₁
    Star xs = ∀ θ₀ θ₁ → h (Z xs) θ₀ +S E xs θ₁ ≃ h (Z xs) θ₁ +S E xs θ₀

    ratio⇒star : ∀ μ xs θ₀ θ₁ →
      (map (V xs) ⟨$⟩ θ₀) * (map (W μ xs) ⟨$⟩ θ₁) ≈ (map (V xs) ⟨$⟩ θ₁) * (map (W μ xs) ⟨$⟩ θ₀) →
      h (Z xs) θ₀ +S E xs θ₁ ≃ h (Z xs) θ₁ +S E xs θ₀
    ratio⇒star μ xs θ₀ θ₁ ratio = expW-inj {h (Z xs) θ₀ +S E xs θ₁} {h (Z xs) θ₁ +S E xs θ₀}
      (trans (split θ₀ θ₁) (trans ratio (sym (split θ₁ θ₀))))
      where
      split : ∀ θ θ′ → expW (h (Z xs) θ +S E xs θ′) ≈ (map (V xs) ⟨$⟩ θ) * (map (W μ xs) ⟨$⟩ θ′)
      split θ θ′ = trans (expW-+ (h (Z xs) θ) (E xs θ′))
        (*-cong (refl {map (V xs) ⟨$⟩ θ}) (sym (likelihood-at {Θ} η A-stat finη finA tstar μ xs θ′)))

  --------------------------------------------------------------------
  -- (*) from the posteriors under δ_θ₀ + δ_θ₁

  private
    module TwoPoint (θ₀ θ₁ : Point) where
      μ = pairPrior {Θ} θ₀ θ₁

      atom : ∀ θ → (∀ U → (map U ⟨$⟩ θ) ≤ᶜ ∫ᴹ {Θ} μ U) → Atom {Θ} (∫ᴹ {Θ} μ) θ
      atom θ le = 1# , PosQ-one , λ U → ≤-trans (≤-reflexive (*-identityˡ (map U ⟨$⟩ θ))) (le U)

      atom₀ : Atom {Θ} (∫ᴹ {Θ} μ) θ₀
      atom₀ = atom θ₀ (λ U → ≤-trans ≤-+ʳ (≤-reflexive (sym (∫-pairPrior {Θ} θ₀ θ₁ U))))

      atom₁ : Atom {Θ} (∫ᴹ {Θ} μ) θ₁
      atom₁ = atom θ₁ (λ U → ≤-trans ≤-+ʳ
        (≤-reflexive (trans (+-comm (map U ⟨$⟩ θ₁) (map U ⟨$⟩ θ₀)) (sym (∫-pairPrior {Θ} θ₀ θ₁ U)))))

      -- a weight e^s at both points can be normalised
      normalisable : ∀ (v : Hom S Θ _) s₀ s₁ → map v ⟨$⟩ θ₀ ≈ expW s₀ → map v ⟨$⟩ θ₁ ≈ expW s₁ →
        Normalisable {Θ} (reweightPre {Θ} v μ)
      normalisable v s₀ s₁ at₀ at₁ = proj₁ inverted , inv-resp (sym mass) (proj₂ inverted)
        where
        positive : PosQ (expW s₀)
        positive = expW-pos s₀

        finite : ∀ s → Bnd (expW s)
        finite = expW-fin

        inverted = sum-inverse (expW s₀) (expW s₁) positive (finite s₀) (finite s₁)

        mass : massP {Θ} (reweightPre {Θ} v μ) ≈ expW s₀ ⊞ expW s₁
        mass = trans (∫ᴹ-reweight {Θ} v μ (constW {Θ} 1#))
          (trans (∫-pairPrior {Θ} θ₀ θ₁ (mulH {Θ} v (constW {Θ} 1#)))
            (+-cong (trans (*-identityʳ (map v ⟨$⟩ θ₀)) at₀) (trans (*-identityʳ (map v ⟨$⟩ θ₁)) at₁)))

    pair-star : ∀ xs θ₀ θ₁ → RightAt {Θ} η A-stat finη finA tstar tω M q finq (pairPrior {Θ} θ₀ θ₁) xs →
      h (Z xs) θ₀ +S E xs θ₁ ≃ h (Z xs) θ₁ +S E xs θ₀
    pair-star xs θ₀ θ₁ right = ratio⇒star μ xs θ₀ θ₁ (cancel (trans (sym (regroup n (v θ₀) n′ (w θ₁)))
      (trans (*-cong (scaled θ₀ atom₀) (sym (scaled θ₁ atom₁)))
      (trans (*-comm (n′ * w θ₀) (n * v θ₁)) (regroup n (v θ₁) n′ (w θ₀))))))
      where
      open TwoPoint θ₀ θ₁
      v w : Point → Cut
      v θ = map (V xs) ⟨$⟩ θ
      w θ = map (W μ xs) ⟨$⟩ θ

      at = likelihood-at {Θ} η A-stat finη finA tstar μ xs
      norm-v = normalisable (V xs) (h (Z xs) θ₀) (h (Z xs) θ₁) refl refl
      norm-w = normalisable (W μ xs) (E xs θ₀) (E xs θ₁) (at θ₀) (at θ₁)
      n = proj₁ norm-v
      hn = proj₂ norm-v
      n′ = proj₁ norm-w
      hn′ = proj₂ norm-w

      tested : ∀ f → n * ∫ᴹ {Θ} μ (mulH {Θ} (V xs) f) ≈ n′ * ∫ᴹ {Θ} μ (mulH {Θ} (W μ xs) f)
      tested f = trans (*-cong (refl {n}) (sym (∫ᴹ-reweight {Θ} (V xs) μ f)))
        (trans (sym (∫-normPre {Θ} (reweightPre {Θ} (V xs) μ) n hn f))
        (trans (right n n′ hn hn′ f) (trans (∫-normPre {Θ} (reweightPre {Θ} (W μ xs) μ) n′ hn′ f)
          (*-cong (refl {n′}) (∫ᴹ-reweight {Θ} (W μ xs) μ f)))))

      scaled : ∀ θ → Atom {Θ} (∫ᴹ {Θ} μ) θ → n * v θ ≈ n′ * w θ
      scaled θ a = ≤-antisym′
        (scaled-≤ {Θ} μ (V xs) (W μ xs) n n′ hn hn′ tested θ (atom-seen {Θ} μ θ a (V xs) (W μ xs)))
        (scaled-≤ {Θ} μ (W μ xs) (V xs) n′ n hn′ hn (λ f → sym (tested f)) θ (atom-seen {Θ} μ θ a (W μ xs) (V xs)))
        where open OmegaSemiring A using () renaming (≤-antisym to ≤-antisym′)

      regroup : ∀ a b c d → (a * b) * (c * d) ≈ (a * c) * (b * d)
      regroup = solve* 4 (λ a b c d → (a :× b) :× (c :× d) :≈ (a :× c) :× (b :× d)) refl

      cancel : ∀ {a b} → (n * n′) * a ≈ (n * n′) * b → a ≈ b
      cancel {a} {b} eq = trans (sym (back a)) (trans (*-cong (refl {mv * mw}) eq) (back b))
        where
        mv = massP {Θ} (reweightPre {Θ} (V xs) μ)
        mw = massP {Θ} (reweightPre {Θ} (W μ xs) μ)

        back : ∀ t → (mv * mw) * ((n * n′) * t) ≈ t
        back t = trans (solve* 5 (λ a b c d t → (a :× b) :× ((c :× d) :× t) :≈ ((a :× c) :× (b :× d)) :× t)
            refl mv mw n n′ t)
          (trans (*-cong (trans (*-cong hn hn′) (*-identityˡ 1#)) (refl {t})) (*-identityˡ t))

  --------------------------------------------------------------------
  -- continuity

  module _ (continuous : HeadContinuous q finq) where

    private
      head-resp : ∀ z z′ θ → z ≈V z′ → h z θ ≃ h z′ θ
      head-resp z z′ θ eq = near-all (λ n →
        near-sym (proj₂ (continuous θ z n) z′ (λ j → near-refl (≃-sym (eq j)) _)))

      E-near : ∀ θ n → Σ[ ε ∈ ℕ ] (∀ (xs ys : Data) → (∀ i j → (tstar (xs i) j +S -S tstar (ys i) j) ≤1/ ε) →
        (E xs θ +S -S E ys θ) ≤1/ n)
      E-near θ n = proj₁ sums , λ xs ys close → near-+ n
        (near-resp (commute xs) (commute ys)
          (proj₂ dot (n ⊗ 1) (T xs) (T ys)
            (proj₂ sums (λ i → tstar (xs i)) (λ i → tstar (ys i)) close) zero))
        (near-refl ≃-refl (n ⊗ 1))
        where
        c : Vec k
        c = ηAt {Θ} η A-stat finη finA θ

        T : Data → Vec k
        T xs = sumV (λ i → tstar (xs i))

        dot = dot-continuous {D = Vec k} (λ t → t) (λ t → t) {ω = λ n → n} (λ n x x′ close → close) c
        sums = sum-near {k} M (proj₁ dot (n ⊗ 1))

        commute : ∀ xs → c · T xs ≃ T xs · c
        commute xs = Σ-cong k (λ j → R.*-comm (c j) (T xs j))

    -- (*) passes to the limit
    limit : ∀ {g} (Good : Data → Set g) → Dense {Θ} η A-stat finη finA tstar tω M q finq Good →
      (∀ ys → Good ys → Star ys) → ∀ xs → Star xs
    limit Good dense star xs θ₀ θ₁ = near-all at-precision
      where
      at-precision : ∀ n → ((h (Z xs) θ₀ +S E xs θ₁) +S -S (h (Z xs) θ₁ +S E xs θ₀)) ≤1/ n
      at-precision n = defect n
        (head-near θ₀ (proj₁ (continuous θ₀ (Z xs) n₂)) (proj₂ (continuous θ₀ (Z xs) n₂))
          (λ j → shrink-ˡ δ₀ δ₁ (pools j)))
        (head-near θ₁ (proj₁ (continuous θ₁ (Z xs) n₂)) (proj₂ (continuous θ₁ (Z xs) n₂))
          (λ j → shrink-ʳ δ₀ δ₁ (pools j)))
        (proj₂ (E-near θ₀ n₂) xs ys (λ i j → shrink-ˡ ε₀ ε₁ (stats i j)))
        (proj₂ (E-near θ₁ n₂) xs ys (λ i j → shrink-ʳ ε₀ ε₁ (stats i j)))
        (star ys good θ₀ θ₁)
        where
        n₂ = (n ⊗ 1) ⊗ 1
        δ₀ = proj₁ (continuous θ₀ (Z xs) n₂)
        δ₁ = proj₁ (continuous θ₁ (Z xs) n₂)
        ε₀ = proj₁ (E-near θ₀ n₂)
        ε₁ = proj₁ (E-near θ₁ n₂)
        sums = sum-near {m} M (δ₀ +ℕ δ₁)
        dz = proj₁ sums
        approx = dense xs (dz +ℕ (ε₀ +ℕ ε₁))
        ys = proj₁ approx
        good = proj₁ (proj₂ approx)
        close = proj₂ (proj₂ approx)

        pools : ∀ j → (Z ys j +S -S Z xs j) ≤1/ (δ₀ +ℕ δ₁)
        pools = proj₂ sums (λ i → tω (ys i)) (λ i → tω (xs i))
          (λ i j → shrink-ˡ dz (ε₀ +ℕ ε₁) (proj₁ close i j))

        stats : ∀ i j → (tstar (xs i) j +S -S tstar (ys i) j) ≤1/ (ε₀ +ℕ ε₁)
        stats i j = near-sym (shrink-ʳ dz (ε₀ +ℕ ε₁) (proj₂ close i j))

        head-near : ∀ θ δ → (∀ z′ → (∀ j → (z′ j +S -S Z xs j) ≤1/ δ) → (h z′ θ +S -S h (Z xs) θ) ≤1/ n₂) →
          (∀ j → (Z ys j +S -S Z xs j) ≤1/ δ) → (h (Z xs) θ +S -S h (Z ys) θ) ≤1/ n₂
        head-near θ δ est near = near-sym (est (Z ys) near)

  --------------------------------------------------------------------
  -- conclusions from (*) at every data set

    module _ (star : ∀ xs → Star xs) where

      from-star-sufficient : SufficientAt {Θ} η A-stat finη finA tstar tω M
      from-star-sufficient xs ys equal = contrast⇒posterior {Θ} η A-stat finη finA t t′ contrast
        where
        t t′ : Fin M → Vec k
        t i = tstar (xs i)
        t′ i = tstar (ys i)

        contrast : ∀ θ₀ θ₁ → _
        contrast θ₀ θ₁ = drop-expo M (sumV t) (sumV t′) (ηAt {Θ} η A-stat finη finA θ₀)
          (ηAt {Θ} η A-stat finη finA θ₁) (atSg A-stat finA θ₀) (atSg A-stat finA θ₁)
          (∙-cancelˡ h₁ _ _ crossed)
          where
          h₀ = h (Z xs) θ₀
          h₁ = h (Z xs) θ₁

          second : h₀ +S E ys θ₁ ≃ h₁ +S E ys θ₀
          second = ≃-trans (+S-cong (head-resp (Z xs) (Z ys) θ₀ equal) ≃-refl)
            (≃-trans (star ys θ₀ θ₁) (+S-cong (≃-sym (head-resp (Z xs) (Z ys) θ₁ equal)) ≃-refl))

          swap : ∀ a b c → (a +S b) +S c ≃ (a +S c) +S b
          swap = solve 3 (λ a b c → (a :+ b) :+ c := (a :+ c) :+ b) R.refl

          crossed : h₁ +S (E xs θ₀ +S E ys θ₁) ≃ h₁ +S (E ys θ₀ +S E xs θ₁)
          crossed = ≃-trans (≃-sym (R.+-assoc h₁ (E xs θ₀) (E ys θ₁)))
            (≃-trans (+S-cong (≃-sym (star xs θ₀ θ₁)) ≃-refl)
            (≃-trans (swap h₀ (E xs θ₁) (E ys θ₁))
            (≃-trans (+S-cong second ≃-refl) (R.+-assoc h₁ (E ys θ₀) (E xs θ₁)))))

      from-star-head : EverywhereRight {Θ} η A-stat finη finA tstar tω M q finq
      from-star-head μ xs = norm-scale {Θ} (expW d) (reweightPre {Θ} (V xs) μ) (reweightPre {Θ} (W μ xs) μ)
        (reweight-scale {Θ} (expW d) (V xs) (W μ xs) μ proportional)
        where
        θ₀ = point {Θ} μ
        d = h (Z xs) θ₀ +S -S E xs θ₀

        shifted : ∀ θ → h (Z xs) θ ≃ d +S E xs θ
        shifted θ = ≃-trans (solve 2 (λ a b → a := (a :+ b) :+ (:- b)) R.refl (h (Z xs) θ) (E xs θ₀))
          (≃-trans (+S-cong (star xs θ θ₀) ≃-refl)
            (solve 3 (λ a b c → (a :+ b) :+ (:- c) := (a :+ (:- c)) :+ b) R.refl (h (Z xs) θ₀) (E xs θ) (E xs θ₀)))

        proportional : ∀ θ → map (V xs) ⟨$⟩ θ ≈ expW d * (map (W μ xs) ⟨$⟩ θ)
        proportional θ = trans (expW-cong {h (Z xs) θ} {d +S E xs θ} (shifted θ))
          (trans (expW-+ d (E xs θ))
            (*-cong (refl {expW d}) (sym (likelihood-at {Θ} η A-stat finη finA tstar μ xs θ))))

      from-star-pairs : Regular tω → 2 ≤ M → EverySizeSufficient {Θ} η A-stat finη finA tstar tω M q finq
      from-star-pairs regular 2≤M =
        one-size {Θ} η A-stat finη finA tstar tω regular 2≤M from-star-sufficient

  --------------------------------------------------------------------
  -- the theorems

  module _ {g} (Good : Data → Set g) where

    private
      pairs-star : HeadContinuous q finq → Dense {Θ} η A-stat finη finA tstar tω M q finq Good →
        HeadRightPairs {Θ} η A-stat finη finA tstar tω M q finq Good → ∀ xs → Star xs
      pairs-star continuous dense right = limit continuous Good dense
        (λ ys good θ₀ θ₁ → pair-star ys θ₀ θ₁ (right θ₀ θ₁ ys good))

      one-star : ∀ μ → HeadContinuous q finq → Dense {Θ} η A-stat finη finA tstar tω M q finq Good →
        OneProper {Θ} η A-stat finη finA tstar tω M q finq Good μ →
        HeadRightOn {Θ} η A-stat finη finA tstar tω M q finq Good μ → ∀ xs → Star xs
      one-star μ continuous dense proper right = limit continuous Good dense (λ ys good θ₀ θ₁ →
        let ok = proper ys good
        in ratio⇒star μ ys θ₀ θ₁ (full-head {Θ} μ (V ys) (W μ ys) (proj₁ (proj₁ ok)) (proj₂ (proj₁ ok))
          (right ys good) (λ θ → proj₁ (proj₂ ok θ)) (λ θ → proj₂ (proj₂ ok θ)) θ₀ θ₁))

    dense-sufficient : DenseSufficient {Θ} η A-stat finη finA tstar tω M q finq Good
    dense-sufficient continuous dense right = from-star-sufficient continuous (pairs-star continuous dense right)

    dense-head : DenseHead {Θ} η A-stat finη finA tstar tω M q finq Good
    dense-head continuous dense right = from-star-head continuous (pairs-star continuous dense right)

    dense-pairs : DensePairs {Θ} η A-stat finη finA tstar tω M q finq Good
    dense-pairs continuous dense right = from-star-pairs continuous (pairs-star continuous dense right)

    one-prior-sufficient : OnePriorSufficient {Θ} η A-stat finη finA tstar tω M q finq Good
    one-prior-sufficient μ continuous dense proper right =
      from-star-sufficient continuous (one-star μ continuous dense proper right)

    one-prior-head : OnePriorHead {Θ} η A-stat finη finA tstar tω M q finq Good
    one-prior-head μ continuous dense proper right =
      from-star-head continuous (one-star μ continuous dense proper right)

    one-prior-pairs : OnePriorPairs {Θ} η A-stat finη finA tstar tω M q finq Good
    one-prior-pairs μ continuous dense proper right =
      from-star-pairs continuous (one-star μ continuous dense proper right)
