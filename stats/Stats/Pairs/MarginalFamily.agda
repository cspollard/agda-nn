{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The "if" direction of Corollary 2 of the PAIRS paper, with a nuisance ψ of
-- fixed prior ρ: the marginal likelihood is an exponential family in η′ with
-- the statistic s.  Each proof has the type of the same name in
-- Stats.Pairs.MinimalStatements:
--
--   marginal-spans-separates   η′ spanning is separating
--   family-minimal      then the posteriors of θ determine the sum of s
--   family-sufficient   and are determined by it
--   family-sums-determine, family-every-size   so an embedder that is
--                       marginally sufficient at one size M ≥ 2m determines
--                       the sum of s, and is sufficient at every size
--
-- Route.  The marginal likelihood of xs at θ is h(xs) e^{η′(θ) · Σs − A(θ)}.
-- Equal marginal posteriors under the two-point priors give equal ratios of
-- marginal likelihoods (qbs's posterior-ratio), h cancels and A does, so the
-- contrasts of Σs agree.  Equal Σs give proportional marginal likelihoods,
-- and the marginal posterior is the marginal likelihood times the prior of θ
-- (qbs's marginal-density).  The embedder is Stats.Pairs.Marginal.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.MarginalFamily (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Inference.PosteriorContrastAlg using (module PosteriorContrastAlg)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A using (_≈_; _*_; _+_; 0#; 1#; refl; sym; trans; *-cong; +-identityʳ; *-comm; *-assoc; *-identityˡ)
open Bounded A using (Sg; finite; _≃_; _+S_; -S_; signedRing; ≃-trans)
open SubSemiring finite using (Is-0; Is-*; Is-resp)
open SgLinAlg signedRing using (Vec; _·_; Σ-cong)
open ExpFamAlg signedRing using (sumV)
open PosteriorContrastAlg signedRing using (contrast⇒dot)
open SFinite lem using (TQ; ∫ᴹ)
open SFiniteSum lem using (scalePre; ∫ᴹ-scale)
open SFiniteReweight lem using (reweightPre)
open ExpWeight lem₁ using (expW; expW-cong; expW-+; expW-pos; expW-fin)
open SignedLog lem₁ using (PosQ-mul)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open Nuisance lem₁ using (posterior-ratio; marginal-density)
open NuisanceStatements lem₁ using (Pt; Positive; marg; marginalLik; marginalPosterior)
open PosteriorContrast lem₁ using (pairPrior; expW-inj; sum-inverse; norm-scale; reweight-scale)
open BoolOn S using (constQ)
open Hom

open import Stats.Pairs.CorollaryStatements lem₁ using (likelihood)
open import Stats.Pairs.Marginal lem₁ using (marginal-sums; marginal-every-size)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior; times)
open import Stats.Pairs.MinimalStatements lem₁
import Stats.Pairs.SpanAlg signedRing as SpanAlg

private
  module R = CommutativeRing signedRing

  -- A common term on each side of an equation of signed values cancels.
  module Cancel {c ℓ} (CR : CommutativeRing c ℓ) where
    open CommutativeRing CR using () renaming (_≈_ to _∼_; _+_ to _⊕_; -_ to ⊖_; +-cong to ⊕-cong)
    open import Data.Real.Abstract.Solver.Ring CR
    open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid CR)

    cancel : ∀ p q r s a b → ((p ⊕ (⊖ a)) ⊕ (q ⊕ (⊖ b))) ∼ ((r ⊕ (⊖ b)) ⊕ (s ⊕ (⊖ a))) → (p ⊕ q) ∼ (s ⊕ r)
    cancel p q r s a b e = begin
      p ⊕ q
        ≈⟨ solve 4 (λ p q a b → p :+ q := ((p :+ (:- a)) :+ (q :+ (:- b))) :+ (a :+ b)) Setoid-refl p q a b ⟩
      ((p ⊕ (⊖ a)) ⊕ (q ⊕ (⊖ b))) ⊕ (a ⊕ b)
        ≈⟨ ⊕-cong e Setoid-refl ⟩
      ((r ⊕ (⊖ b)) ⊕ (s ⊕ (⊖ a))) ⊕ (a ⊕ b)
        ≈⟨ solve 4 (λ r s a b → ((r :+ (:- b)) :+ (s :+ (:- a))) :+ (a :+ b) := s :+ r) Setoid-refl r s a b ⟩
      s ⊕ r ∎
      where Setoid-refl = CommutativeRing.refl CR

  open Cancel signedRing using (cancel)

  -- x has the inverse sum-inverse gives, for x + 0
  inverse : ∀ x → Positive x → Cut
  inverse x (p , b) = proj₁ (sum-inverse x 0# p b Is-0)

  inverse-ok : ∀ x (p : Positive x) → inverse x p * x ≈ 1#
  inverse-ok x (p , b) = trans (*-comm _ _)
    (trans (*-cong (sym (+-identityʳ x)) refl) (proj₂ (sum-inverse x 0# p b Is-0)))

  cancel-factor : ∀ x (p : Positive x) {u v} → x * u ≈ x * v → u ≈ v
  cancel-factor x p {u} {v} e = trans (back u) (trans (*-cong (refl {inverse x p}) e) (sym (back v)))
    where
    back : ∀ u → u ≈ inverse x p * (x * u)
    back u = trans (sym (*-identityˡ u))
      (trans (*-cong (sym (inverse-ok x p)) refl) (*-assoc (inverse x p) x u))

  positive-* : ∀ {x y} → Positive x → Positive y → Positive (x * y)
  positive-* {x} {y} (p , b) (q , c) = PosQ-mul {x} {y} p q , Is-* b c

  positive-resp : ∀ {x y} → x ≈ y → Positive x → Positive y
  positive-resp e ((q , 0<q , m) , b) = (q , 0<q , _⊑_.ap (proj₁ e) q m) , Is-resp e b

  positive-exp : ∀ s → Positive (expW s)
  positive-exp s = expW-pos s , expW-fin s


module _ {Θ : QBS S} {j : ℕ} (η′ : Pt Θ → Vec j) where

  marginal-spans-separates : MarginalSpans {Θ} η′ → MarginalSeparates {Θ} η′
  marginal-spans-separates spans v w same = SpanAlg.spans⇒separates gen pairs v w (λ x → same (proj₁ x) (proj₂ x))
    where
    gen : Pt Θ × Pt Θ → Vec j
    gen (θ₀ , θ₁) i = η′ θ₀ i +S -S η′ θ₁ i

    pairs : SpanAlg.Spanning gen
    pairs c = let n , r , θ₀ , θ₁ , eq = spans c in n , r , (λ i → θ₀ i , θ₁ i) , eq

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  {e} {D : Set e} (tstar : D → Vec k) (ρ : Prior Ψ) {j : ℕ} (η′ : Pt Θ → Vec j) (s : D → Vec j) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

    κ : Hom S Θ (TQ Ψ)
    κ = constQ {Θ} {TQ Ψ} ρ

    lik : Prior ΘΨ → ∀ {N} → (Fin N → D) → Hom S ΘΨ _
    lik μ xs = likelihood {ΘΨ} η A-stat finη finA tstar μ xs

    Σs : ∀ {N} → (Fin N → D) → Vec j
    Σs xs = sumV (λ i → s (xs i))

    dot-comm : ∀ (u v : Vec j) → u · v ≃ v · u
    dot-comm u v = Σ-cong j (λ i → R.*-comm (u i) (v i))

  family-minimal : FamilyMinimal {Θ} {Ψ} η A-stat finη finA tstar ρ η′ s
  family-minimal sep A′ N fam xs ys same = sep (Σs xs) (Σs ys) contrast
    where
    contrast : ∀ θ₀ θ₁ → (λ i → η′ θ₀ i +S -S η′ θ₁ i) · Σs xs ≃ (λ i → η′ θ₀ i +S -S η′ θ₁ i) · Σs ys
    contrast θ₀ θ₁ = contrast⇒dot (Σs xs) (Σs ys) (η′ θ₀) (η′ θ₁) exponents
      where
      μ₀ : Prior ΘΨ
      μ₀ = times {Θ} {Ψ} ρ (pairPrior {Θ} θ₀ θ₁)

      hx = proj₁ (fam xs)
      hy = proj₁ (fam ys)
      px = proj₁ (proj₂ (fam xs))
      py = proj₁ (proj₂ (fam ys))

      ex ey : Pt Θ → Sg
      ex θ = (η′ θ · Σs xs) +S -S (A′ θ)
      ey θ = (η′ θ · Σs ys) +S -S (A′ θ)

      mx : ∀ θ → marg κ (lik μ₀ xs) θ ≈ hx * expW (ex θ)
      mx θ = proj₂ (proj₂ (fam xs)) μ₀ θ

      my : ∀ θ → marg κ (lik μ₀ ys) θ ≈ hy * expW (ey θ)
      my θ = proj₂ (proj₂ (fam ys)) μ₀ θ

      ratio : marg κ (lik μ₀ xs) θ₀ * marg κ (lik μ₀ ys) θ₁ ≈ marg κ (lik μ₀ xs) θ₁ * marg κ (lik μ₀ ys) θ₀
      ratio = posterior-ratio {Θ} {Ψ} κ (lik μ₀ xs) (lik μ₀ ys)
        (λ θ → positive-resp (sym (mx θ)) (positive-* px (positive-exp (ex θ))))
        (λ θ → positive-resp (sym (my θ)) (positive-* py (positive-exp (ey θ))))
        (λ φ₀ φ₁ → same (pairPrior {Θ} φ₀ φ₁)) θ₀ θ₁

      split : ∀ θ θ′ → marg κ (lik μ₀ xs) θ * marg κ (lik μ₀ ys) θ′ ≈ (hx * hy) * expW (ex θ +S ey θ′)
      split θ θ′ = trans (*-cong (mx θ) (my θ′)) (trans (swap hx (expW (ex θ)) hy (expW (ey θ′)))
        (*-cong (refl {hx * hy}) (sym (expW-+ (ex θ) (ey θ′)))))
        where
        swap : ∀ a b c d → (a * b) * (c * d) ≈ (a * c) * (b * d)
        swap a b c d = trans (*-assoc a b (c * d))
          (trans (*-cong (refl {a}) (trans (sym (*-assoc b c d))
                   (trans (*-cong (*-comm b c) (refl {d})) (*-assoc c b d))))
            (sym (*-assoc a c (b * d))))

      logs : (ex θ₀ +S ey θ₁) ≃ (ex θ₁ +S ey θ₀)
      logs = expW-inj (cancel-factor (hx * hy) (positive-* px py)
        (trans (sym (split θ₀ θ₁)) (trans ratio (split θ₁ θ₀))))

      exponents : (Σs xs · η′ θ₀) +S (Σs ys · η′ θ₁) ≃ (Σs ys · η′ θ₀) +S (Σs xs · η′ θ₁)
      exponents = ≃-trans (R.+-cong (dot-comm (Σs xs) (η′ θ₀)) (dot-comm (Σs ys) (η′ θ₁)))
        (≃-trans (cancel (η′ θ₀ · Σs xs) (η′ θ₁ · Σs ys) (η′ θ₁ · Σs xs) (η′ θ₀ · Σs ys) (A′ θ₀) (A′ θ₁) logs)
          (R.+-cong (dot-comm (η′ θ₀) (Σs ys)) (dot-comm (η′ θ₁) (Σs xs))))

  family-sufficient : FamilySufficient {Θ} {Ψ} η A-stat finη finA tstar ρ η′ s
  family-sufficient A′ N fam xs ys equal π =
    norm-scale {Θ} c (marginalPosterior {Θ} {Ψ} μ (lik μ xs)) (marginalPosterior {Θ} {Ψ} μ (lik μ ys)) scaled
    where
    μ : Prior ΘΨ
    μ = times {Θ} {Ψ} ρ π

    hx = proj₁ (fam xs)
    hy = proj₁ (fam ys)
    py = proj₁ (proj₂ (fam ys))

    c : Cut
    c = hx * inverse hy py

    proportional : ∀ θ → marg κ (lik μ xs) θ ≈ c * marg κ (lik μ ys) θ
    proportional θ = trans (proj₂ (proj₂ (fam xs)) μ θ) (trans (*-cong (refl {hx}) same-exp)
      (trans (sym one) (*-cong (refl {c}) (sym (proj₂ (proj₂ (fam ys)) μ θ)))))
      where
      vy = expW ((η′ θ · Σs ys) +S -S (A′ θ))

      same-exp : expW ((η′ θ · Σs xs) +S -S (A′ θ)) ≈ vy
      same-exp = expW-cong (R.+-cong (Σ-cong j (λ i → R.*-cong (R.refl {η′ θ i}) (equal i))) (R.refl { -S (A′ θ)}))

      one : c * (hy * vy) ≈ hx * vy
      one = trans (*-assoc hx _ _) (*-cong (refl {hx}) (trans (sym (*-assoc (inverse hy py) hy vy))
        (trans (*-cong (inverse-ok hy py) (refl {vy})) (*-identityˡ vy))))

    scaled : SFinite._≈ᴹ_ lem {Θ} (marginalPosterior {Θ} {Ψ} μ (lik μ xs))
      (scalePre {Θ} c (marginalPosterior {Θ} {Ψ} μ (lik μ ys)))
    scaled f = begin
      ∫ᴹ {Θ} (marginalPosterior {Θ} {Ψ} μ (lik μ xs)) f    ≈⟨ marginal-density {Θ} {Ψ} π κ (lik μ xs) f ⟩
      ∫ᴹ {Θ} (reweightPre {Θ} (marginalLik κ (lik μ xs)) π) f
        ≈⟨ reweight-scale {Θ} c (marginalLik κ (lik μ xs)) (marginalLik κ (lik μ ys)) π proportional f ⟩
      ∫ᴹ {Θ} (scalePre {Θ} c (reweightPre {Θ} (marginalLik κ (lik μ ys)) π)) f
        ≈⟨ ∫ᴹ-scale {Θ} c (reweightPre {Θ} (marginalLik κ (lik μ ys)) π) f ⟩
      c * ∫ᴹ {Θ} (reweightPre {Θ} (marginalLik κ (lik μ ys)) π) f
        ≈⟨ *-cong (refl {c}) (sym (marginal-density {Θ} {Ψ} π κ (lik μ ys) f)) ⟩
      c * ∫ᴹ {Θ} (marginalPosterior {Θ} {Ψ} μ (lik μ ys)) f
        ≈⟨ sym (∫ᴹ-scale {Θ} c (marginalPosterior {Θ} {Ψ} μ (lik μ ys)) f) ⟩
      ∫ᴹ {Θ} (scalePre {Θ} c (marginalPosterior {Θ} {Ψ} μ (lik μ ys))) f ∎
      where open SetoidReasoning (OmegaSemiring.setoid A)

  module _ {d : ℕ} (m : ℕ) (tω : D → Vec d) where

    family-sums-determine : FamilySumsDetermine {Θ} {Ψ} η A-stat finη finA tstar ρ η′ s m tω
    family-sums-determine spans 1≤m box conn {M} m≤M A′ fam suff =
      marginal-sums {Θ} {Ψ} η A-stat finη finA tstar (times {Θ} {Ψ} ρ) m tω s 1≤m box conn {M} m≤M
        (family-minimal (marginal-spans-separates {Θ} η′ spans) A′ M fam) suff

    family-every-size : FamilyEverySize {Θ} {Ψ} η A-stat finη finA tstar ρ η′ s m tω
    family-every-size spans 1≤m box conn {M} m≤M A′ fam suff =
      marginal-every-size {Θ} {Ψ} η A-stat finη finA tstar (times {Θ} {Ψ} ρ) m tω s 1≤m box conn {M} m≤M
        (family-minimal (marginal-spans-separates {Θ} η′ spans) (A′ M) M (fam M))
        (λ N → family-sufficient (A′ N) N (fam N)) suff
