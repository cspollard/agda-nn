{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A nuisance with unbounded natural parameters has continuous log
-- marginal likelihoods.  The proofs have the types of the same names in
-- Stats.Pairs.UnboundedStatements:
--
--   corner-marginal   positive mass of ρ(θ), a continuous statistic and
--                     the corner condition give ContinuousMarginal
--   bounded-corner    a bounded nuisance with finite marginal
--                     likelihoods satisfies the corner condition
--
-- Before them:
--
--   positive   if ρ(θ) has positive mass, Z M T θ > 0.  1 ≤ e^{K} times
--              the integrand once K is large, pointwise, so the mass is
--              at most the sup over K of e^{K} Z (monotone convergence)
--   same-lik   the product of the data's likelihoods is the integrand at
--              the sum of their statistics
--
-- Route for corner-marginal: log Z is continuous in T
-- (Stats.Pairs.UnboundedContinuous), and the sum of the statistic over a
-- data set is continuous in the data.
--
-- Route for bounded-corner: if ∣η∣ ≤ H, a corner of the box of half
-- width 1 raises the exponent by at most the number of coordinates of η
-- times H.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.UnboundedMarginal (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (tabulate)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _⊔_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; ≤-trans)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyPostAlg using (module ExpFamilyPostAlg)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  A = Lebesgue.A (lemOf lem₁)

open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; finite; Bnd)
open OmegaSemiring A
  using (_≈_; _*_; 0#; 1#; sym; trans; *-cong; *-comm; *-assoc; *-identityˡ; ≤-reflexive)
  renaming (_≤_ to _≤ᶜ_; ≤-trans to ≤ᶜ-trans)
open SubSemiring finite using (Is-*)
open SgLinAlg signedRing using (Vec; _·_)
open ExpFamAlg signedRing using (sumV; scaleA)
open ExpFamilyPostAlg signedRing using (expo; expo-zero; expo-draw)
open ExpSieve lem₁ using (expW-mono)
open ExpWeight lem₁ using (expW; atSg; expW-0; expW-+; expW-cong; expW-pos; expW-fin)
open Product (lemOf lem₁) using (cmul)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; TQ; ∫ᴹ; ∫ᴹ-cong)
open SFiniteNorm (lemOf lem₁) using (massP)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SignedLog lem₁ using (PosQ; PosQ-mul)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-stable)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SupTest (lemOf lem₁) using (supH; supH-pt; ∫ᴹ-sup)
open HeadsStatements lem₁ using (lik)
open Nuisance lem₁ using (marg-at)
open NuisanceStatements lem₁ using (Pt; Positive; Lik; marg)
open SignedInstance lem₁ using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-trans to ≤F-trans; <⇒≤ to <⇒≤F; 0<1 to 0<1F; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ; ≤-refl to ≤F-refl)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣-cong; ∣∣≤-lower; ∣∣≤-upper)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:=_)

open import Stats.Pairs.Affine lem₁ using (_≤1/_)
open import Stats.Pairs.AlmostLimit lem₁ using (sum-near)
open import Stats.Pairs.AlmostMarginalBounded lem₁ using (∫-within)
open import Stats.Pairs.TheoremOneStatements lem₁ using (setLik; LogMarginal; LogContinuous)
open import Stats.Pairs.UnboundedContinuous lem₁ using (corner-continuous)
open import Stats.Pairs.UnboundedFamily lem₁ using (weight-at)
open import Stats.Pairs.UnboundedStatements lem₁

private
  module R = CommutativeRing signedRing
  module RP = Algebra.Properties.Ring R.ring

  minus-one : ∀ x → (-S 1S) *S x ≃ -S x
  minus-one x = R.trans (R.sym (RP.-‿distribˡ-* 1S x)) (R.-‿cong (R.*-identityˡ x))

  toS : ∀ {x y : Sg} → x ≤F y → x ≤S y
  toS = ≤S-stable

  -- the largest of finitely many naturals
  maxOf : ∀ M → (Fin M → ℕ) → ℕ
  maxOf zero    f = 0
  maxOf (suc M) f = f zero ⊔ maxOf M (λ i → f (suc i))

  below-max : ∀ M (f : Fin M → ℕ) i → f i ≤ maxOf M f
  below-max (suc M) f zero    = m≤m⊔n (f zero) _
  below-max (suc M) f (suc i) = ≤-trans (below-max M (λ i → f (suc i)) i) (m≤n⊔m (f zero) _)

  zero-exponent : ∀ {k} (c : Vec k) a → 1# ≈ expW (expo (λ _ → 0S) 0 c a)
  zero-exponent c a = sym (trans (expW-cong {expo (λ _ → 0S) 0 c a} {0S} (expo-zero c a)) expW-0)

  one-draw : ∀ {k} (t c : Vec k) a → (t · c) +S -S (scaleA 1 1S *S a) ≃ (t · c) +S -S a
  one-draw t c a = R.+-cong R.refl (R.-‿cong (R.trans (R.*-cong (R.+-identityʳ 1S) R.refl) (R.*-identityˡ a)))

  draw : ∀ {k} (t s c : Vec k) N a →
    expW ((t · c) +S -S (scaleA 1 1S *S a)) * expW (expo s N c a) ≈ expW (expo (λ j → t j +S s j) (suc N) c a)
  draw t s c N a = trans (sym (expW-+ _ _))
    (expW-cong {((t · c) +S -S (scaleA 1 1S *S a)) +S expo s N c a} {expo (λ j → t j +S s j) (suc N) c a}
      (R.trans (R.+-cong (one-draw t c a) R.refl) (expo-draw t s N c a)))

  one≤ : ∀ x e → -S e ≤F x → 0S ≤F (x +S e)
  one≤ x e le = ≤F-respˡ (R.-‿inverseˡ e) (+-mono-≤ e le)

  -- 0 < e^{-s} (e^{s} x) = x
  cancel-exp : ∀ (s : Sg) (x : Cut) → PosQ (expW s * x) → PosQ x
  cancel-exp s x p =
    let q , 0<q , m = PosQ-mul {expW (-S s)} {expW s * x} (expW-pos (-S s)) p
    in q , 0<q , _⊑_.ap (≤-reflexive undo) q m
    where
    undo : expW (-S s) * (expW s * x) ≈ x
    undo = trans (sym (*-assoc (expW (-S s)) (expW s) x))
      (trans (*-cong (trans (sym (expW-+ (-S s) s)) (trans (expW-cong {(-S s) +S s} {0S} (R.-‿inverseˡ s)) expW-0))
        (OmegaSemiring.refl A)) (*-identityˡ x))

  -- the logarithm does not depend on the proof that the value is positive
  log-≤ : ∀ (x y : Cut) (p p′ : Positive x) (q : Positive y) n →
    (logOf x p′ +S -S logOf y q) ≤1/ n → (logOf x p +S -S logOf y q) ≤1/ n
  log-≤ x y p p′ q n = ≤F-respˡ (∣∣-cong (R.+-cong (logOf-irr x p′ p) R.refl))

  gain : ℕ → Sg → Sg
  gain zero    H = 0S
  gain (suc k) H = H +S gain k H

  step≤ : ∀ b t x H → ∣ x ∣ ≤F H → ((t +S sign b 1S) *S x) ≤F (H +S (t *S x))
  step≤ b t x H le = ≤F-respˡ (R.sym (R.trans (R.distribʳ x t (sign b 1S)) (R.+-comm _ _)))
    (+-mono-≤′ (side b) ≤F-refl)
    where
    +-mono-≤′ : ∀ {u v w z : Sg} → u ≤F v → w ≤F z → (u +S w) ≤F (v +S z)
    +-mono-≤′ {u} {v} {w} {z} p q = ≤F-trans (+-mono-≤ w p)
      (≤F-respˡ (R.+-comm w v) (≤F-respʳ (R.+-comm z v) (+-mono-≤ v q)))

    side : ∀ b → (sign b 1S *S x) ≤F H
    side true  = ≤F-respˡ (R.sym (R.*-identityˡ x)) (∣∣≤-lower le)
    side false = ≤F-respˡ (R.sym (minus-one x)) (∣∣≤-upper le)

  corner-dot : ∀ k (T c : Vec k) σ H → (∀ j → ∣ c j ∣ ≤F H) → (shift T 1S σ · c) ≤F (gain k H +S (T · c))
  corner-dot zero T c σ H le = ≤F-respʳ (R.sym (R.+-identityˡ 0S)) ≤F-refl
  corner-dot (suc k) T c σ H le = ≤F-respʳ
    (solve 4 (λ h x g y → (h :+ x) :+ (g :+ y) := (h :+ g) :+ (x :+ y)) R.refl H (T zero *S c zero) (gain k H)
      ((λ j → T (suc j)) · (λ j → c (suc j))))
    (≤F-trans (+-mono-≤ _ (step≤ (σ zero) (T zero) (c zero) H (le zero)))
      (≤F-respˡ (R.+-comm _ _) (≤F-respʳ (R.+-comm _ _)
        (+-mono-≤ (H +S (T zero *S c zero))
          (corner-dot k (λ j → T (suc j)) (λ j → c (suc j)) (λ j → σ (suc j)) H (λ j → le (suc j)))))))

  raise : ∀ x y am g → x ≤F (g +S y) → (x +S -S am) ≤F (g +S (y +S -S am))
  raise x y am g le = ≤F-respʳ (R.+-assoc g y (-S am)) (+-mono-≤ (-S am) le)

  below : ∀ (x y z : Cut) → Bnd x → Bnd y → z ≤ᶜ (x * y) → Bnd z
  below x y z bx by le = proj₁ (Is-* bx by) , ≤ᶜ-trans le (proj₂ (Is-* bx by))

  -- if 1 ≤ e^{K} w(x) for some K at every x, then positive mass gives ∫ w > 0
  mass-pos : ∀ {X : QBS S} (p : C.Pre (XW X)) (w : Hom S X WQ) →
    (∀ x → Σ[ K ∈ ℕ ] (1# ≤ᶜ (expW (fromℕ K) * (map w ⟨$⟩ x)))) → PosQ (massP {X} p) → PosQ (∫ᴹ {X} p w)
  mass-pos {X} p w large (q , 0<q , m) =
    let bounded = ≤ᶜ-trans (∫ᴹ-≤X (λ x → above x)) (≤-reflexive (∫ᴹ-sup p h increasing))
        K , mK = _⊑_.ap bounded q m
    in cancel-exp (fromℕ K) (∫ᴹ {X} p w) (q , 0<q , _⊑_.ap (≤-reflexive (cmul {X} p (expW (fromℕ K)) w)) q mK)
    where
    h : ℕ → Hom S X WQ
    h K = mulH {X} (constW {X} (expW (fromℕ K))) w

    increasing : ∀ n x → (map (h n) ⟨$⟩ x) ≤ᶜ (map (h (suc n)) ⟨$⟩ x)
    increasing n x = ≤ᶜ-trans (≤-reflexive (*-comm _ _))
      (≤ᶜ-trans (OmegaSemiring.*-mono A (map w ⟨$⟩ x) (expW-mono (toS (fromℕ-mono-≤ (Data.Nat.Properties.n≤1+n n)))))
        (≤-reflexive (*-comm _ _)))

    above : ∀ x → 1# ≤ᶜ (map (supH h) ⟨$⟩ x)
    above x = record { ap = λ r below →
      _⊑_.ap (≤-reflexive (sym (supH-pt h x))) r (proj₁ (large x) , _⊑_.ap (proj₂ (large x)) r below) }

    ∫ᴹ-≤X : (∀ x → 1# ≤ᶜ (map (supH h) ⟨$⟩ x)) → massP {X} p ≤ᶜ ∫ᴹ {X} p (supH h)
    ∫ᴹ-≤X le = SupTest.∫ᴹ-monoX (lemOf lem₁) p le

module _ {Θ Ψ : QBS S} {k : ℕ}
  (η : Fin k → SgT (_×Q_ S Θ Ψ)) (A-stat : SgT (_×Q_ S Θ Ψ)) (finη : FinTs η) (finA : FinT A-stat)
  (ρ : Hom S Θ (TQ Ψ)) where

  private
    ΘΨ : QBS S
    ΘΨ = _×Q_ S Θ Ψ

    c : Pt ΘΨ → Vec k
    c p j = atSg (η j) (finη j) p

    a : Pt ΘΨ → Sg
    a p = atSg A-stat finA p

  private
    law : Pt Θ → C.Pre (XW Ψ)
    law θ = map ρ ⟨$⟩ θ

    at-θ : ℕ → Vec k → Pt Θ → Hom S Ψ WQ
    at-θ M T θ = fixH {Θ} {Ψ} θ (weight {Θ} {Ψ} η A-stat finη finA ρ M T)

  abstract
    -- e^{K} times the integrand is at least 1 for a large K
    large : ∀ M T θ ψ → Σ[ K ∈ ℕ ] (1# ≤ᶜ (expW (fromℕ K) * (map (at-θ M T θ) ⟨$⟩ ψ)))
    large M T θ ψ = K , ≤ᶜ-trans (≤-reflexive (sym expW-0)) (≤ᶜ-trans
      (expW-mono (toS (one≤ (fromℕ K) E (<⇒≤F (proj₂ bound)))))
      (≤-reflexive (trans (expW-+ (fromℕ K) E)
        (*-cong (OmegaSemiring.refl A) (sym (weight-at η A-stat finη finA ρ M T (θ , ψ)))))))
      where
      E : Sg
      E = (T · c (θ , ψ)) +S -S (scaleA M 1S *S a (θ , ψ))

      bound : Σ[ n ∈ ℕ ] ((-S E) <S fromℕ n)
      bound = IsArchimedean.archimedean isArchimedean (-S E)

      K : ℕ
      K = proj₁ bound

    positive : PositiveMass {Θ} {Ψ} η A-stat finη finA ρ → ∀ M T θ → PosQ (Z {Θ} {Ψ} η A-stat finη finA ρ M T θ)
    positive mass M T θ =
      let q , 0<q , m = mass-pos {Ψ} (law θ) (at-θ M T θ) (large M T θ) (mass θ)
      in q , 0<q , _⊑_.ap (≤-reflexive (sym (marg-at {Θ} {Ψ} ρ (weight {Θ} {Ψ} η A-stat finη finA ρ M T) θ))) q m

  module _ {e} {D : Set e} (t : D → Vec k) where

    private
      L₁ : D → Lik {Θ} {Ψ}
      L₁ = L-lik {Θ} {Ψ} η A-stat finη finA ρ t

      T : ∀ {N} → (Fin N → D) → Vec k
      T xs = sumV (λ i → t (xs i))

    abstract
      same-lik : ∀ {N} (xs : Fin N → D) p →
        (map (lik {Θ} {Ψ} L₁ (tabulate xs)) ⟨$⟩ p) ≈ expW (expo (T xs) N (c p) (a p))
      same-lik {zero}  xs p = zero-exponent (c p) (a p)
      same-lik {suc N} xs p = trans
        (*-cong (weight-at η A-stat finη finA ρ 1 (t (xs zero)) p) (same-lik (λ i → xs (suc i)) p))
        (draw (t (xs zero)) (T (λ i → xs (suc i))) (c p) N (a p))

      same-marg : ∀ {N} (xs : Fin N → D) θ →
        marg {Θ} {Ψ} ρ (setLik {Θ} {Ψ} L₁ ρ xs) θ ≈ Z {Θ} {Ψ} η A-stat finη finA ρ N (T xs) θ
      same-marg {N} xs θ = trans (marg-at {Θ} {Ψ} ρ (setLik {Θ} {Ψ} L₁ ρ xs) θ)
        (trans (∫ᴹ-cong {Ψ} (map ρ ⟨$⟩ θ)
            (λ ψ → trans (same-lik xs (θ , ψ)) (sym (weight-at η A-stat finη finA ρ N (T xs) (θ , ψ)))))
          (sym (marg-at {Θ} {Ψ} ρ (weight {Θ} {Ψ} η A-stat finη finA ρ N (T xs)) θ)))

    module _ (M : ℕ) {r} (Near : ℕ → D → D → Set r) where

      -- sums of the statistic are continuous in the data
      data-close : (∀ {n n′} → n ≤ n′ → ∀ x y → Near n′ x y → Near n x y) →
        StatisticContinuous {Θ} {Ψ} η A-stat finη finA ρ t M Near → ∀ (xs : Fin M → D) m →
        Σ[ δ ∈ ℕ ] (∀ (ys : Fin M → D) → (∀ i → Near δ (xs i) (ys i)) → ∀ j → (T ys j +S -S T xs j) ≤1/ m)
      data-close decreasing t-continuous xs m = maxOf M (λ i → proj₁ (each i)) , λ ys near →
        proj₂ sums (λ i → t (ys i)) (λ i → t (xs i))
          (λ i → proj₂ (each i) (ys i) (decreasing (below-max M (λ i → proj₁ (each i)) i) (xs i) (ys i) (near i)))
        where
        sums : Σ[ δ ∈ ℕ ] (∀ (u v : Fin M → Vec k) → (∀ i j → (u i j +S -S v i j) ≤1/ δ) →
          ∀ j → (sumV u j +S -S sumV v j) ≤1/ m)
        sums = sum-near {k} M m

        each : ∀ i → Σ[ δ ∈ ℕ ] (∀ y → Near δ (xs i) y → ∀ j → (t y j +S -S t (xs i) j) ≤1/ proj₁ sums)
        each i = t-continuous (xs i) (proj₁ sums)

      abstract
        corner-marginal : CornerMarginal {Θ} {Ψ} η A-stat finη finA ρ t M Near
        corner-marginal mass decreasing t-continuous corner tω q finq = ℓ , log-marginal , continuous
          where
          pos : ∀ (xs : Fin M → D) θ → PosQ (Z {Θ} {Ψ} η A-stat finη finA ρ M (T xs) θ)
          pos xs θ = positive mass M (T xs) θ

          at : ∀ (xs : Fin M → D) θ → Σ[ fin ∈ Bnd (Z {Θ} {Ψ} η A-stat finη finA ρ M (T xs) θ) ] (∀ n → Σ[ δ ∈ ℕ ]
                 Within {Θ} {Ψ} η A-stat finη finA ρ M θ (T xs) (pos xs θ , fin) n δ)
          at xs θ = corner-continuous η A-stat finη finA ρ M θ (T xs) (proj₁ (corner θ xs))
            (proj₁ (proj₂ (corner θ xs))) (proj₂ (proj₂ (corner θ xs))) (pos xs θ)

          Pz : ∀ (xs : Fin M → D) θ → Positive (Z {Θ} {Ψ} η A-stat finη finA ρ M (T xs) θ)
          Pz xs θ = pos xs θ , proj₁ (at xs θ)

          ℓ : (Fin M → D) → Pt Θ → Sg
          ℓ xs θ = logOf (Z {Θ} {Ψ} η A-stat finη finA ρ M (T xs) θ) (Pz xs θ)

          log-marginal : LogMarginal {Θ} {Ψ} L₁ ρ M ℓ
          log-marginal xs θ = trans (same-marg xs θ) (sym (exp-logOf (Z {Θ} {Ψ} η A-stat finη finA ρ M (T xs) θ) (Pz xs θ)))

          continuous : LogContinuous {Θ} {Ψ} L₁ ρ M tω q finq Near ℓ
          continuous θ xs n = proj₁ d , λ ys near →
            let here = proj₂ near-T (T ys) (proj₂ d ys near)
            in log-≤ (Z {Θ} {Ψ} η A-stat finη finA ρ M (T ys) θ) (Z {Θ} {Ψ} η A-stat finη finA ρ M (T xs) θ)
                 (Pz ys θ) (proj₁ here) (Pz xs θ) n (proj₂ here)
            where
            near-T : Σ[ δ ∈ ℕ ] Within {Θ} {Ψ} η A-stat finη finA ρ M θ (T xs) (Pz xs θ) n δ
            near-T = proj₂ (at xs θ) n

            d : Σ[ δ ∈ ℕ ] (∀ ys → (∀ i → Near δ (xs i) (ys i)) → ∀ j → (T ys j +S -S T xs j) ≤1/ proj₁ near-T)
            d = data-close decreasing t-continuous xs (proj₁ near-T)

      abstract
        bounded-corner : BoundedCorner {Θ} {Ψ} η A-stat finη finA ρ t M
        bounded-corner bounded finite-marginal θ xs = 1S , 0<1F , corner
          where
          H : ℕ
          H = proj₁ (bounded θ)

          corner : CornerFinite {Θ} {Ψ} η A-stat finη finA ρ M θ (T xs) 1S
          corner σ = below (expW (gain k (fromℕ H))) (Z {Θ} {Ψ} η A-stat finη finA ρ M (T xs) θ)
            (Z {Θ} {Ψ} η A-stat finη finA ρ M (shift (T xs) 1S σ) θ)
            (expW-fin (gain k (fromℕ H))) (finite-marginal θ xs)
            (≤ᶜ-trans (≤-reflexive (marg-at {Θ} {Ψ} ρ (weight {Θ} {Ψ} η A-stat finη finA ρ M (shift (T xs) 1S σ)) θ))
              (≤ᶜ-trans (∫-within {Ψ} (map ρ ⟨$⟩ θ)
                  (fixH {Θ} {Ψ} θ (weight {Θ} {Ψ} η A-stat finη finA ρ M (shift (T xs) 1S σ)))
                  (fixH {Θ} {Ψ} θ (weight {Θ} {Ψ} η A-stat finη finA ρ M (T xs)))
                  (gain k (fromℕ H)) pointwise)
                (≤-reflexive (*-cong (OmegaSemiring.refl A)
                  (sym (marg-at {Θ} {Ψ} ρ (weight {Θ} {Ψ} η A-stat finη finA ρ M (T xs)) θ))))))
            where
            pointwise : ∀ ψ → (map (weight {Θ} {Ψ} η A-stat finη finA ρ M (shift (T xs) 1S σ)) ⟨$⟩ (θ , ψ)) ≤ᶜ
              (expW (gain k (fromℕ H)) * (map (weight {Θ} {Ψ} η A-stat finη finA ρ M (T xs)) ⟨$⟩ (θ , ψ)))
            pointwise ψ = ≤ᶜ-trans (≤-reflexive (weight-at η A-stat finη finA ρ M (shift (T xs) 1S σ) (θ , ψ)))
              (≤ᶜ-trans (expW-mono (toS (raise (shift (T xs) 1S σ · c (θ , ψ)) (T xs · c (θ , ψ))
                  (scaleA M 1S *S a (θ , ψ)) (gain k (fromℕ H))
                  (corner-dot k (T xs) (c (θ , ψ)) σ (fromℕ H) (λ j → proj₂ (bounded θ) ψ j)))))
                (≤-reflexive (trans (expW-+ (gain k (fromℕ H)) ((T xs · c (θ , ψ)) +S -S (scaleA M 1S *S a (θ , ψ)))) (*-cong (OmegaSemiring.refl A)
                  (sym (weight-at η A-stat finη finA ρ M (T xs) (θ , ψ)))))))
