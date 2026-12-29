{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The distance Near of Upstream.Field.Distance for measures: the proofs of
-- Stats.Pairs.MetricStatements, and what a head needs.
--
--   marginal-topical    integrating ψ out is monotone and commutes with
--                       constants; near-marginal: so it does not expand Near
--   near-Σ              errors add over N data
--   log-marginal        the log of ∫ρ e^{E(z,·)} is a finite measurable
--                       function of z, if the integral is between exponentials
--   between-near        it is, if E(z,·) is near a log-weight with a known
--                       integral
--   kl-loss, kl-final   the bounds at size N from joint log-weights within e
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Distance (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Limits using (_×Q_)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _*_; 0#; 1#; refl; sym; trans; *-cong; ≤-trans; ≤-reflexive; *-mono;
  *-identityˡ; *-assoc)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; mk≃; finite)
open SubSemiring finite using (Is-0)
open SgLinAlg signedRing using () renaming (Σ to ΣS)
open ExpWeight lem₁ using (expW; expWT; expW-+; expW-cong; expW-0; expW-pos; expW-fin)
open ExpSieve lem₁ using (expW-mono)
open ExpFamilyKL lem₁ using (expW-logS)
open Entropy lem₁ using (logT)
open SignedLog lem₁ using (PosQ; logS; logP-fin; logN-fin)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; TQ; ∫ᴹ)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SFiniteStrong (lemOf lem₁) using (fixH)
open Product (lemOf lem₁) using (cmul)
open SignedOrderTotal lem₁ using (≤S-stable)
open Nuisance lem₁ using (∫ᴹ-≤; marg-at)
open NuisanceStatements lem₁ using (marginalLik)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open BoolOn S using (constQ)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)
open _⊑_ using (ap)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-refl to ≤F-refl; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ; square-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (∣∣≤-upper; ∣∣≤-lower)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; :-_; _:=_)

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; ft; test; val)
open import Stats.Pairs.SplitStatements lem₁ using (Logs)
open import Stats.Pairs.HiddenBound lem₁ using (bound-loss; bound-final)
open import Stats.Pairs.AlmostMarginalBounded lem₁ using (logs-upper)

open import Upstream.Field.Distance F L
open import Stats.Pairs.MetricStatements lem₁

private
  module R = CommutativeRing signedRing

near-Σ : ∀ {i} {I : Set i} N {d : Fin N → Sg} {f g : Fin N → I → Sg} → (∀ m → Near (d m) (f m) (g m)) →
  Near (ΣS N d) (λ i → ΣS N (λ m → f m i)) (λ i → ΣS N (λ m → g m i))
near-Σ zero    h = near-refl ≤F-refl
near-Σ (suc N) h = near-+ (h zero) (near-Σ N (λ m → h (suc m)))

private
  -- over variables, so that the integral is not unfolded
  expW-logs : ∀ (v : Sg) (x : Cut) (px : PosQ x) (bx : BndQ x) → v ≃ logS x px bx → expW v ≈ x
  expW-logs v x px bx v≃ = trans (expW-cong {v} {logS x px bx} v≃) (expW-logS x px bx)

module _ {Ψ 𝒵 : QBS S} (ρ : C.Pre (XW Ψ)) (E : FT (_×Q_ S 𝒵 Ψ)) where

  private
    w : Hom S (_×Q_ S 𝒵 Ψ) WQ
    w = expWT (test E)

  -- e^{E(z,·)}
  slice : Pt 𝒵 → Hom S Ψ WQ
  slice z = fixH {𝒵} {Ψ} z w

  Between : Pt 𝒵 → Set₁
  Between z = Σ[ lo ∈ Sg ] Σ[ hi ∈ Sg ] ((expW lo ≤ ∫ᴹ {Ψ} ρ (slice z)) × (∫ᴹ {Ψ} ρ (slice z) ≤ expW hi))

  private
    m̂ : Hom S 𝒵 WQ
    m̂ = marginalLik {𝒵} {Ψ} (constQ {𝒵} {TQ Ψ} ρ) w

    at-z : ∀ z → (map m̂ ⟨$⟩ z) ≈ ∫ᴹ {Ψ} ρ (slice z)
    at-z z = marg-at {𝒵} {Ψ} (constQ {𝒵} {TQ Ψ} ρ) w z

  abstract
    log-marginal : (∀ z → Between z) → Σ[ logm ∈ FT 𝒵 ] (∀ z → ∫ᴹ {Ψ} ρ (slice z) ≈ expW (val logm z))
    log-marginal between = logm , λ z →
      sym (trans (expW-logs (val logm z) (map m̂ ⟨$⟩ z) (positive z) (bounded z) (mk≃ 0# Is-0 refl)) (at-z z))
      where
      positive : ∀ z → PosQ (map m̂ ⟨$⟩ z)
      positive z = let lo , _ , lower , _ = between z
                       r , 0<r , mr = expW-pos lo
                   in r , 0<r , ap (≤-trans lower (≤-reflexive (sym (at-z z)))) r mr

      bounded : ∀ z → BndQ (map m̂ ⟨$⟩ z)
      bounded z = let _ , hi , _ , upper = between z
                      n , le = expW-fin hi
                  in bnd-rat (map m̂ ⟨$⟩ z) (n , ≤-trans (≤-reflexive (at-z z)) (≤-trans upper le))

      logm : FT 𝒵
      logm = ft (logT m̂) (λ z → logP-fin (map m̂ ⟨$⟩ z) (bounded z) , logN-fin (map m̂ ⟨$⟩ z) (positive z))

module _ {Ψ : QBS S} (ρ : C.Pre (XW Ψ)) where

  private
    -- weights within e^{a} have integrals within it
    integrals : ∀ (f g : Hom S Ψ WQ) (F₁ F₂ : Pt Ψ → Sg) (a : Sg) → (∀ ψ → (map f ⟨$⟩ ψ) ≈ expW (F₁ ψ)) →
      (∀ ψ → (map g ⟨$⟩ ψ) ≈ expW (F₂ ψ)) → (∀ ψ → F₁ ψ ≤F (a +S F₂ ψ)) →
      ∫ᴹ {Ψ} ρ f ≤ (expW a * ∫ᴹ {Ψ} ρ g)
    integrals f g F₁ F₂ a f≈ g≈ le = ≤-trans (∫ᴹ-≤ {Ψ} ρ f (mulH {Ψ} (constW {Ψ} (expW a)) g) pointwise)
      (≤-reflexive (cmul {Ψ} ρ (expW a) g))
      where
      pointwise : ∀ ψ → (map f ⟨$⟩ ψ) ≤ (expW a * (map g ⟨$⟩ ψ))
      pointwise ψ = ≤-trans (≤-reflexive (f≈ ψ)) (≤-trans (expW-mono (≤S-stable (le ψ)))
        (≤-reflexive (trans (expW-+ a (F₂ ψ)) (*-cong (refl {expW a}) (sym (g≈ ψ))))))

    -- e^{−a + l} ≤ x  from  e^{l} ≤ e^{a} x
    shrink : ∀ (a l : Sg) (x : Cut) → expW l ≤ (expW a * x) → expW (-S a +S l) ≤ x
    shrink a l x le = ≤-trans (≤-reflexive (expW-+ (-S a) l))
      (≤-trans (*-mono (expW (-S a)) le)
        (≤-reflexive (trans (sym (*-assoc (expW (-S a)) (expW a) x))
          (trans (*-cong (trans (sym (expW-+ (-S a) a))
                           (trans (expW-cong { -S a +S a} {0S} (R.-‿inverseˡ a)) expW-0))
                         (refl {x}))
                 (*-identityˡ x)))))

    -- u ≤ a + v from u − v ≤ a
    shift : ∀ (u v a : Sg) → (u +S -S v) ≤F a → u ≤F (a +S v)
    shift u v a h = ≤F-respˡ (solve 2 (λ u v → v :+ (u :+ (:- v)) := u) R.refl u v)
      (≤F-respʳ (R.+-comm v a) (+-mono-≤ˡ v h))

  -- integrating is monotone, on the logs
  integral-mono : ∀ (f g : Hom S Ψ WQ) (E G : Pt Ψ → Sg) (l₁ l₂ : Sg) → (∀ ψ → (map f ⟨$⟩ ψ) ≈ expW (E ψ)) →
    (∀ ψ → (map g ⟨$⟩ ψ) ≈ expW (G ψ)) → ∫ᴹ {Ψ} ρ f ≈ expW l₁ → ∫ᴹ {Ψ} ρ g ≈ expW l₂ →
    (∀ ψ → E ψ ≤F G ψ) → l₁ ≤F l₂
  integral-mono f g E G l₁ l₂ f≈ g≈ t₁ t₂ le = ≤F-respˡ (solve 2 (λ x y → y :+ (x :+ (:- y)) := x) R.refl l₁ l₂)
    (≤F-respʳ (R.+-identityʳ l₂) (+-mono-≤ˡ l₂ (logs-upper (∫ᴹ {Ψ} ρ f) (∫ᴹ {Ψ} ρ g) l₁ l₂ 0S (sym t₁) (sym t₂)
      (integrals f g E G 0S f≈ g≈ (λ ψ → ≤F-respʳ (R.sym (R.+-identityˡ (G ψ))) (le ψ))))))

  -- a constant added to the log-weight is added to the log of the integral
  integral-shift : ∀ (f : Hom S Ψ WQ) (E : Pt Ψ → Sg) (l s : Sg) → (∀ ψ → (map f ⟨$⟩ ψ) ≈ expW (E ψ)) → ∫ᴹ {Ψ} ρ f ≈ expW l →
    Σ[ g ∈ Hom S Ψ WQ ] ((∀ ψ → (map g ⟨$⟩ ψ) ≈ expW (E ψ +S s)) × (∫ᴹ {Ψ} ρ g ≈ expW (l +S s)))
  integral-shift f E l s f≈ t = mulH {Ψ} (constW {Ψ} (expW s)) f ,
    (λ ψ → trans (*-cong (refl {expW s}) (f≈ ψ)) (trans (sym (expW-+ s (E ψ))) (expW-cong {s +S E ψ} {E ψ +S s} (R.+-comm s (E ψ))))) ,
    trans (cmul {Ψ} ρ (expW s) f) (trans (*-cong (refl {expW s}) t) (trans (sym (expW-+ s l)) (expW-cong {s +S l} {l +S s} (R.+-comm s l))))

  between-near : ∀ {𝒵 : QBS S} (E : FT (_×Q_ S 𝒵 Ψ)) z (lik : Hom S Ψ WQ) (G : Pt Ψ → Sg) (a l : Sg) →
    (∀ ψ → (map lik ⟨$⟩ ψ) ≈ expW (G ψ)) → ∫ᴹ {Ψ} ρ lik ≈ expW l →
    Near a (λ ψ → val E (z , ψ)) G → Between ρ E z
  between-near E z lik G a l lik≈ total (s , near) =
    (-S (a +S -S s) +S l) , ((a +S s) +S l) , shrink (a +S -S s) l _ lower , upper
    where
    H : Pt Ψ → Sg
    H ψ = val E (z , ψ)

    upper : ∫ᴹ {Ψ} ρ (slice ρ E z) ≤ expW ((a +S s) +S l)
    upper = ≤-trans (integrals (slice ρ E z) lik H G (a +S s) (λ ψ → refl) lik≈ (λ ψ →
        ≤F-respʳ (solve 3 (λ a g s → a :+ (g :+ s) := (a :+ s) :+ g) R.refl a (G ψ) s)
          (shift (H ψ) (G ψ +S s) a (∣∣≤-lower (near ψ)))))
      (≤-reflexive (trans (*-cong (refl {expW (a +S s)}) total) (sym (expW-+ (a +S s) l))))

    lower : expW l ≤ (expW (a +S -S s) * ∫ᴹ {Ψ} ρ (slice ρ E z))
    lower = ≤-trans (≤-reflexive (sym total))
      (integrals lik (slice ρ E z) G H (a +S -S s) lik≈ (λ ψ → refl) (λ ψ →
        ≤F-respˡ (solve 2 (λ g s → (:- s) :+ (g :+ s) := g) R.refl (G ψ) s)
          (≤F-respʳ (solve 3 (λ a h s → (:- s) :+ (a :+ h) := (a :+ (:- s)) :+ h) R.refl a (H ψ) s)
            (+-mono-≤ˡ (-S s) (shift (G ψ +S s) (H ψ) a
              (≤F-respˡ (solve 2 (λ u v → :- (u :+ (:- v)) := v :+ (:- u)) R.refl (H ψ) (G ψ +S s))
                (∣∣≤-upper (near ψ))))))))

marginal-topical : ∀ {Ψ : QBS S} {n} (ρ : Fin n → C.Pre (XW Ψ)) → MarginalTopical {Ψ} {n} ρ
marginal-topical {Ψ} ρ = record
  { closed = λ { {E} s (l , h) → (λ i → l i +S s) , λ i → let f , f≈ , t = h i in integral-shift {Ψ} (ρ i) f (λ ψ → E (i , ψ)) (l i) s f≈ t }
  ; mono = λ { {E} {G} (l , h) (m , k) le i → let f , f≈ , t = h i ; g , g≈ , u = k i in
      integral-mono {Ψ} (ρ i) f g (λ ψ → E (i , ψ)) (λ ψ → G (i , ψ)) (l i) (m i) f≈ g≈ t u (λ ψ → le (i , ψ)) }
  ; shift = λ _ _ _ → R.refl }

near-marginal : ∀ {Ψ : QBS S} {n} (ρ : Fin n → C.Pre (XW Ψ)) (f g : Fin n → Hom S Ψ WQ)
  (F₁ G : Fin n × Pt Ψ → Sg) (l₁ l₂ : Fin n → Sg) (a : Sg) →
  (∀ i ψ → (map (f i) ⟨$⟩ ψ) ≈ expW (F₁ (i , ψ))) → (∀ i ψ → (map (g i) ⟨$⟩ ψ) ≈ expW (G (i , ψ))) →
  (∀ i → ∫ᴹ {Ψ} (ρ i) (f i) ≈ expW (l₁ i)) → (∀ i → ∫ᴹ {Ψ} (ρ i) (g i) ≈ expW (l₂ i)) →
  Near a F₁ G → Near a l₁ l₂
near-marginal ρ f g F₁ G l₁ l₂ a f≈ g≈ total₁ total₂ =
  topical-near (HasMarginal ρ) (λ _ → proj₁) (marginal-topical ρ)
    (l₁ , λ i → f i , f≈ i , total₁ i) (l₂ , λ i → g i , g≈ i , total₂ i)

module _ {n : ℕ} {𝒳 𝒵 : QBS S} (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳))
         (J : Logs {n} 𝒳) (lin : Logs {n} 𝒵) (e : Sg) where

  kl-loss : KLLoss {n} {𝒳} {𝒵} T P J lin e
  kl-loss close = bound-loss T P J lin (λ x → proj₁ (close x)) e (e *S e) (λ x → proj₂ (close x))
    (square-nonneg e) ≤F-refl

  kl-final : KLFinal {n} {𝒳} {𝒵} T P J lin e
  kl-final close = bound-final T P J lin (λ x → proj₁ (close x)) e (e *S e) (λ x → proj₂ (close x))
    (square-nonneg e) ≤F-refl
