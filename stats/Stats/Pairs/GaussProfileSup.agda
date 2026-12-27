{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The suprema of Stats.Pairs.GaussProfileScale, for an exponential w that
-- is given only by its laws, so that the checker never unfolds it.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussProfileSup (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A
  using (_≈_; _≤_; _*_; 1#; refl; sym; trans; ≤-trans; ≤-reflexive; ≤-antisym; *-cong; *-comm; *-assoc; *-mono; *-identityˡ)
open Bounded A using (Sg; Bnd; finite; ι; ι-*; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans)
open SubSemiring finite using (Is-*)
open ExpFamAlg signedRing using (scaleA)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open ExpWeight lem₁ using (atSg)
open SignedField lem₁ using (ι-cong; ι-pos)
open SignedLog lem₁ using (PosQ; PosQ-mul)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-resp; ≤S-trans; ≤S-total)
open SignedTest lem₁ using (SgT; FinT)
open NuisanceStatements lem₁ using (Pt; IsSup)
open Hom

open import Stats.Pairs.GaussProfileArithmetic lem₁
open import Stats.Pairs.GaussProfileStatements lem₁ using (AllScales)

private
  module R = CommutativeRing signedRing

-- an ordered pair is weakly ordered
<⇒≤S : ∀ {x y} → x <S y → x ≤S y
<⇒≤S {x} {y} h = go (≤S-total x y)
  where
  go : x ≤S y ⊎ y ≤S x → x ≤S y
  go (inj₁ le) = le
  go (inj₂ ge) = ⊥-elim (h ge)

----------------------------------------------------------------------
-- The suprema over ψ

module Sups
  (w : Sg → Cut)
  (w-cong : ∀ {s t} → s ≃ t → w s ≈ w t)
  (w-+ : ∀ s t → w (s +S t) ≈ w s * w t)
  (w-0 : w 0S ≈ 1#)
  (w-pos : ∀ s → PosQ (w s))
  (w-fin : ∀ s → Bnd (w s))
  (w-mono : ∀ {s t} → s ≤S t → w s ≤ w t)
  (w-inj : ∀ {s t} → ι (w-fin s) ≃ ι (w-fin t) → s ≃ t)
  (w-above : ∀ {x} → 0S ≤S x → (1S +S x) ≤S ι (w-fin x))
  (w-log : ∀ {x} → 0S <S x → Σ[ l ∈ Sg ] ι (w-fin l) ≃ x)
  {Ψ : QBS S} (base : SgT Ψ) (finbase : FinT base) (scales : AllScales {Ψ} base finbase) (N : ℕ) where

  -- w s as a signed value
  e : Sg → Sg
  e s = ι (w-fin s)

  private
    e-cong : ∀ {s t} → s ≃ t → e s ≃ e t
    e-cong {s} {t} h = ι-cong (w-fin s) (w-fin t) (w-cong h)

    e-+ : ∀ s t → e (s +S t) ≃ (e s *S e t)
    e-+ s t = ≃-trans (ι-cong (w-fin (s +S t)) (Is-* (w-fin s) (w-fin t)) (w-+ s t)) (ι-* (w-fin s) (w-fin t))

    e-nonneg : ∀ s → 0S ≤S e s
    e-nonneg s = <⇒≤S {0S} {e s} (ι-pos (w-fin s) (w-pos s))

    -- so e^{2x} ≥ x
    e-double : ∀ {x} → 0S ≤S x → x ≤S e (x +S x)
    e-double {x} 0≤x = ≤S-trans (above x 0≤x) (w-above (sum≥0 0≤x 0≤x))

  n : Sg
  n = scaleA N 1S

  private
    B : Pt Ψ → Sg
    B ψ = atSg base finbase ψ

  term : Sg → Pt Ψ → Sg
  term s ψ = (-S (s *S e (-S (B ψ +S B ψ)))) +S (-S (n *S B ψ))

  Sup : Sg → Cut → Set₁
  Sup s p = IsSup (λ ψ → w (term s ψ)) p

  sup-pos : ∀ {s p} → Sup s p → PosQ p
  sup-pos {s} {p} sup = proj₁ pos , proj₁ (proj₂ pos) , _⊑_.ap (proj₁ sup ψ) (proj₁ pos) (proj₂ (proj₂ pos))
    where
    ψ = proj₁ (scales 0S)
    pos = w-pos (term s ψ)

  sup-fin : ∀ {s p} → 0S ≤S n → 0S <S s → Sup s p → Bnd p
  sup-fin {s} {p} 0≤n 0<s sup = proj₁ (w-fin (n *S c)) ,
    ≤-trans (proj₂ sup (w (n *S c)) (λ ψ → w-mono {term s ψ} {n *S c} (bounded ψ)))
      (proj₂ (w-fin (n *S c)))
    where
    quotient = quot-bound n s 0≤n 0<s
    c = proj₁ quotient
    0≤c = proj₁ (proj₂ quotient)
    large = proj₂ (proj₂ quotient)

    0≤s : 0S ≤S s
    0≤s = <⇒≤S {0S} {s} 0<s

    bounded : ∀ ψ → term s ψ ≤S (n *S c)
    bounded ψ = ≤S-resp (≃-sym at-t) ≃-refl (split (≤S-total t c))
      where
      t E : Sg
      t = -S (B ψ)
      E = e (t +S t)

      at-t : term s ψ ≃ ((-S (s *S E)) +S (-S (n *S (-S t))))
      at-t = R.+-cong (R.-‿cong (R.*-cong (R.refl {s}) (e-cong (neg-double (B ψ)))))
        (R.-‿cong (R.*-cong (R.refl {n}) (neg-neg (B ψ))))

      split : t ≤S c ⊎ c ≤S t → ((-S (s *S E)) +S (-S (n *S (-S t)))) ≤S (n *S c)
      split (inj₁ t≤c) = bound-low n t c s E 0≤n 0≤s (e-nonneg (t +S t)) t≤c
      split (inj₂ c≤t) = ≤S-resp (≃-sym (R.+-cong (R.-‿cong (R.*-cong (R.refl {s}) E≃)) R.refl)) ≃-refl
        (bound-high n t c s K G 0≤n (large K (e-double 0≤c)) (e-double 0≤u) 0≤u)
        where
        u K G : Sg
        u = t +S (-S c)
        K = e (c +S c)
        G = e (u +S u)
        0≤u : 0S ≤S u
        0≤u = nonneg-diff c≤t
        E≃ : E ≃ (K *S G)
        E≃ = ≃-trans (e-cong (split-double t c)) (e-+ (c +S c) (u +S u))

  sup-scale : ∀ {s₀ s₁ p₀ p₁} d → s₀ ≃ (e (d +S d) *S s₁) → Sup s₀ p₀ → Sup s₁ p₁ → p₀ ≈ w (-S (n *S d)) * p₁
  sup-scale {s₀} {s₁} {p₀} {p₁} d s≃ sup₀ sup₁ = ≤-antisym upper lower
    where
    v v⁻ : Cut
    v = w (n *S d)
    v⁻ = w (-S (n *S d))

    one : v⁻ * v ≈ 1#
    one = trans (sym (w-+ (-S (n *S d)) (n *S d)))
      (trans (w-cong {(-S (n *S d)) +S (n *S d)} {0S} (R.-‿inverseˡ (n *S d))) w-0)

    moved : ∀ ψ ψ′ → B ψ′ ≃ (B ψ +S (-S d)) → w (term s₁ ψ′) ≈ v * w (term s₀ ψ)
    moved ψ ψ′ b≃ = trans (w-cong {term s₁ ψ′} {(n *S d) +S term s₀ ψ} eq) (w-+ (n *S d) (term s₀ ψ))
      where
      E D : Sg
      E = e (-S (B ψ +S B ψ))
      D = e (d +S d)
      E≃ : e (-S (B ψ′ +S B ψ′)) ≃ (E *S D)
      E≃ = ≃-trans (e-cong (≃-trans (R.-‿cong (R.+-cong b≃ b≃)) (double-shift (B ψ) d)))
        (e-+ (-S (B ψ +S B ψ)) (d +S d))
      eq : term s₁ ψ′ ≃ ((n *S d) +S term s₀ ψ)
      eq = ≃-trans (R.+-cong (R.-‿cong (R.*-cong (R.refl {s₁}) E≃)) (R.-‿cong (R.*-cong (R.refl {n}) b≃)))
        (term-shift n s₀ s₁ E D (B ψ) d s≃)

    back : ∀ x → v⁻ * (v * x) ≈ x
    back x = trans (sym (*-assoc v⁻ v x)) (trans (*-cong one refl) (*-identityˡ x))

    upper : p₀ ≤ v⁻ * p₁
    upper = proj₂ sup₀ (v⁻ * p₁) (λ ψ →
      let ψ′ , b≃ = scales (B ψ +S (-S d)) in
      ≤-trans (≤-reflexive (sym (trans (*-cong (refl {v⁻}) (moved ψ ψ′ b≃)) (back (w (term s₀ ψ))))))
        (*-mono v⁻ (proj₁ sup₁ ψ′)))

    above₁ : p₁ ≤ v * p₀
    above₁ = proj₂ sup₁ (v * p₀) (λ ψ →
      let ψ″ , b≃ = scales (B ψ +S d)
          shifted : B ψ ≃ (B ψ″ +S (-S d))
          shifted = ≃-sym (≃-trans (R.+-cong b≃ R.refl) (≃-trans (R.+-assoc (B ψ) d (-S d))
            (≃-trans (R.+-cong (R.refl {B ψ}) (R.-‿inverseʳ d)) (R.+-identityʳ (B ψ)))))
      in ≤-trans (≤-reflexive (moved ψ″ ψ shifted)) (*-mono v (proj₁ sup₀ ψ″)))

    lower : v⁻ * p₁ ≤ p₀
    lower = ≤-trans (*-mono v⁻ above₁) (≤-reflexive (back p₀))

  private
    -- the d with s₀ = e^{2d} s₁
    ratio-log : ∀ {s₀ s₁} → 0S <S s₀ → 0S <S s₁ → Σ[ d ∈ Sg ] s₀ ≃ (e (d +S d) *S s₁)
    ratio-log {s₀} {s₁} 0<s₀ 0<s₁ = d , ≃-sym (≃-trans (R.*-cong (R.refl {e (d +S d)}) (≃-sym (proj₂ l₁)))
      (≃-trans (≃-sym (e-+ (d +S d) t₁)) (≃-trans (e-cong total) (proj₂ l₀))))
      where
      l₀ = w-log 0<s₀
      l₁ = w-log 0<s₁
      t₀ t₁ : Sg
      t₀ = proj₁ l₀
      t₁ = proj₁ l₁
      halved = halve (t₀ +S (-S t₁))
      d = proj₁ halved
      total : ((d +S d) +S t₁) ≃ t₀
      total = ≃-trans (R.+-cong (proj₂ halved) R.refl) (≃-trans (R.+-assoc t₀ (-S t₁) t₁)
        (≃-trans (R.+-cong (R.refl {t₀}) (R.-‿inverseˡ t₁)) (R.+-identityʳ t₀)))

  sup-cross : ∀ {s₀ s₁ s₀′ s₁′ p₀ p₁ p₀′ p₁′} → 0S <S n → 0S ≤S n →
    0S <S s₀ → 0S <S s₁ → 0S <S s₀′ → 0S <S s₁′ →
    Sup s₀ p₀ → Sup s₁ p₁ → Sup s₀′ p₀′ → Sup s₁′ p₁′ →
    p₀ * p₁′ ≈ p₁ * p₀′ → (s₀ *S s₁′) ≃ (s₁ *S s₀′)
  sup-cross {s₀} {s₁} {s₀′} {s₁′} {p₀} {p₁} {p₀′} {p₁′} 0<n 0≤n 0<s₀ 0<s₁ 0<s₀′ 0<s₁′
    sup₀ sup₁ sup₀′ sup₁′ same =
    cross {s₀} {s₁} {s₀′} {s₁′} {e (d +S d)} {e (d′ +S d′)} (proj₂ r) (proj₂ r′) (e-cong (R.+-cong d≃ d≃))
    where
    r = ratio-log 0<s₀ 0<s₁
    r′ = ratio-log 0<s₀′ 0<s₁′
    d d′ : Sg
    d = proj₁ r
    d′ = proj₁ r′

    X : Cut
    X = p₁ * p₁′
    bX : Bnd X
    bX = Is-* (sup-fin 0≤n 0<s₁ sup₁) (sup-fin 0≤n 0<s₁′ sup₁′)
    pX : PosQ X
    pX = PosQ-mul {p₁} {p₁′} (sup-pos sup₁) (sup-pos sup₁′)

    v v′ : Cut
    v = w (-S (n *S d))
    v′ = w (-S (n *S d′))

    weights : v * X ≈ v′ * X
    weights = trans (sym (*-assoc v p₁ p₁′))
      (trans (*-cong (sym (sup-scale d (proj₂ r) sup₀ sup₁)) (refl {p₁′}))
      (trans same
      (trans (*-cong (refl {p₁}) (sup-scale d′ (proj₂ r′) sup₀′ sup₁′))
      (trans (sym (*-assoc p₁ v′ p₁′))
      (trans (*-cong (*-comm p₁ v′) (refl {p₁′})) (*-assoc v′ p₁ p₁′))))))

    split : ∀ t → ι (Is-* (w-fin t) bX) ≃ (e t *S ι bX)
    split t = ι-* (w-fin t) bX

    signed : (e (-S (n *S d)) *S ι bX) ≃ (e (-S (n *S d′)) *S ι bX)
    signed = ≃-trans (≃-sym (split (-S (n *S d))))
      (≃-trans (ι-cong (Is-* (w-fin (-S (n *S d))) bX) (Is-* (w-fin (-S (n *S d′))) bX) weights)
        (split (-S (n *S d′))))

    d≃ : d ≃ d′
    d≃ = cancel-neg {n} {d} {d′} 0<n (w-inj (cancel {p = ι bX} (ι-pos bX pX) signed))
