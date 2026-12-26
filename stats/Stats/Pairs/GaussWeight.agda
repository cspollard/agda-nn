{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The marginal likelihood of Stats.Pairs.GaussNuisance as a function of
-- one number,
--
--   G s = ∫ e^{−τ(ψ) s} e^{−N b(ψ)} dρ(ψ)
--
--   G-pos          G s > 0, as ρ has mass where τ ≤ a given number
--   G-fin          G s < ∞ for s ≥ 0, by the moment condition, as τ ≥ 0
--   G-decreasing   G falls strictly on [ 0 , ∞ ), as τ is larger than
--                  some t > 0 with positive mass
--   G-chebyshev    for u ≥ 0, δ > 0 and v > u, G(u + δ) G v is not
--                  G(v + δ) G u
--
-- Route.  G-decreasing: the two integrands differ by a weight that is
-- positive where τ is large.  G-chebyshev: it is Stats.Pairs.GaussIntegral's
-- chebyshev for the density e^{−τ u − N b} and the functions e^{−τ (v − u)}
-- and e^{−τ δ}, which fall in τ, both strictly between τ ≤ s and τ ≥ t.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.GaussWeight (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A
  using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; ≤-trans; ≤-reflexive; ≤-refl; +-mono; zeroˡ; +-cong; +-comm; +-identityʳ; *-cong; *-comm; *-assoc; *-mono; *-identityˡ; *-identityʳ)
open Bounded A using (Sg; Bnd; finite; ι; ι-+; ι-*; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-sym; ≃-trans)
open SubSemiring finite using (Is-+; Is-*; Is-resp)
open ExpFamAlg signedRing using (scaleA)
open Weights lem using (WQ)
open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight lem using (mulH)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-cong; expW-+; expW-0; expW-pos; expW-fin; expW-bnd; log-expW)
open ExpSieve lem₁ using (expW-mono; logS-mono)
open SignedLog lem₁ using (PosQ; PosQ-mul)
open SignedField lem₁ using (pos-rep)
open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-resp; ≤S-trans; ≤S-total; ≤S-stable; +S-mono-≤; ≤S-refl)
open SignedTest lem₁ using (SgT; FinT; scaleT; -T_)
open NuisanceStatements lem₁ using (pow)
open Hom

open import Stats.Pairs.GaussArithmetic lem₁
open import Stats.Pairs.GaussIntegral lem₁
open import Stats.Pairs.GaussNuisanceStatements lem₁ using (Moment; Nonnegative; Spread)

private
  module R = CommutativeRing signedRing

  *-monoˡ : ∀ {x y z} → x ≤ y → x * z ≤ y * z
  *-monoˡ {x} {y} {z} h = ≤-trans (≤-reflexive (*-comm x z)) (≤-trans (*-mono z h) (≤-reflexive (*-comm z y)))

  +-monoʳ : ∀ {x y z} → x ≤ y → z + x ≤ z + y
  +-monoʳ h = +-mono ≤-refl h

  PosQ-resp : ∀ {a b} → a ≈ b → PosQ a → PosQ b
  PosQ-resp e (q , 0<q , m) = q , 0<q , _⊑_.ap (proj₁ e) q m

  Bnd-resp : ∀ {a b} → a ≈ b → Bnd a → Bnd b
  Bnd-resp {a} {b} = Is-resp {a} {b}

  <⇒≤S : ∀ {x y} → x <S y → x ≤S y
  <⇒≤S {x} {y} h = go (≤S-total x y)
    where
    go : x ≤S y ⊎ y ≤S x → x ≤S y
    go (inj₁ le) = le
    go (inj₂ ge) = ⊥-elim (h ge)

-- e^s as a signed value
e : Sg → Sg
e s = ι {expW s} (expW-fin s)

e-mono : ∀ {s t} → s ≤S t → e s ≤S e t
e-mono {s} {t} h = ι≤ (expW-fin s) (expW-fin t) (expW-mono {s} {t} h)

-- and it rises strictly
e-strict : ∀ {s t} → s <S t → e s <S e t
e-strict {s} {t} s<t le = s<t (≤S-resp (log-expW t) (log-expW s)
  (logS-mono {expW t} {expW s} (expW-pos t) (expW-bnd t) (expW-pos s) (expW-bnd s)
    (≤ι {expW t} {expW s} {expW-fin t} {expW-fin s} le)))

-- The pointwise inequality of G-chebyshev, for any two bounded functions g, h
-- of τ that fall in τ, strictly between s₀ and t₀.
private
  pointwise : ∀ (g h : Sg → Cut) (bg : ∀ τ → Bnd (g τ)) (bh : ∀ τ → Bnd (h τ)) →
    (∀ {τ₁ τ₂} → τ₁ ≤S τ₂ → ι (bg τ₂) ≤S ι (bg τ₁)) → (∀ {τ₁ τ₂} → τ₁ ≤S τ₂ → ι (bh τ₂) ≤S ι (bh τ₁)) →
    ∀ s₀ t₀ → ι (bg t₀) <S ι (bg s₀) → ι (bh t₀) <S ι (bh s₀) →
    Σ[ κ ∈ Cut ] PosQ κ × (∀ (τ₁ τ₂ : Sg) (u v : Cut) → u ≤ 1# → v ≤ 1# →
      (PosQ u → τ₁ ≤S s₀) → (PosQ v → t₀ ≤S τ₂) →
      (((g τ₁ * h τ₂) + (g τ₂ * h τ₁)) + (κ * (u * v))) ≤ ((g τ₁ * h τ₁) + (g τ₂ * h τ₂)))
  pointwise g h bg bh g-falls h-falls s₀ t₀ g-gap h-gap = κ , κ-pos , key
    where
    gs gt hs ht : Sg
    gs = ι (bg s₀)
    gt = ι (bg t₀)
    hs = ι (bh s₀)
    ht = ι (bh t₀)

    rep = pos-rep (gap-pos gs gt hs ht g-gap h-gap)

    κ : Cut
    κ = proj₁ rep

    κ-pos : PosQ κ
    κ-pos = proj₁ (proj₂ rep)

    κ-bnd : Bnd κ
    κ-bnd = proj₁ (proj₂ (proj₂ rep))

    κ-gap : gap gs gt hs ht ≃ ι κ-bnd
    κ-gap = proj₂ (proj₂ (proj₂ rep))

    key : ∀ (τ₁ τ₂ : Sg) (u v : Cut) → u ≤ 1# → v ≤ 1# → (PosQ u → τ₁ ≤S s₀) → (PosQ v → t₀ ≤S τ₂) →
      (((g τ₁ * h τ₂) + (g τ₂ * h τ₁)) + (κ * (u * v))) ≤ ((g τ₁ * h τ₁) + (g τ₂ * h τ₂))
    key τ₁ τ₂ u v u≤1 v≤1 u-low v-high = go (lem (PosQ u)) (lem (PosQ v))
      where
      a a′ b b′ : Cut
      a = g τ₁
      a′ = g τ₂
      b = h τ₁
      b′ = h τ₂

      cross-bnd : Bnd ((a * b′) + (a′ * b))
      cross-bnd = Is-+ (Is-* (bg τ₁) (bh τ₂)) (Is-* (bg τ₂) (bh τ₁))
      diag-bnd : Bnd ((a * b) + (a′ * b′))
      diag-bnd = Is-+ (Is-* (bg τ₁) (bh τ₁)) (Is-* (bg τ₂) (bh τ₂))

      ga ga′ ha ha′ : Sg
      ga = ι (bg τ₁)
      ga′ = ι (bg τ₂)
      ha = ι (bh τ₁)
      ha′ = ι (bh τ₂)

      cross≃ : ι cross-bnd ≃ ((ga *S ha′) +S (ga′ *S ha))
      cross≃ = ≃-trans (ι-+ (Is-* (bg τ₁) (bh τ₂)) (Is-* (bg τ₂) (bh τ₁)))
        (R.+-cong (ι-* (bg τ₁) (bh τ₂)) (ι-* (bg τ₂) (bh τ₁)))
      diag≃ : ι diag-bnd ≃ ((ga *S ha) +S (ga′ *S ha′))
      diag≃ = ≃-trans (ι-+ (Is-* (bg τ₁) (bh τ₁)) (Is-* (bg τ₂) (bh τ₂)))
        (R.+-cong (ι-* (bg τ₁) (bh τ₁)) (ι-* (bg τ₂) (bh τ₂)))

      -- the functions fall in τ
      plain : ((ga *S ha′) +S (ga′ *S ha)) ≤S ((ga *S ha) +S (ga′ *S ha′))
      plain = order (≤S-total τ₁ τ₂)
        where
        order : τ₁ ≤S τ₂ ⊎ τ₂ ≤S τ₁ → ((ga *S ha′) +S (ga′ *S ha)) ≤S ((ga *S ha) +S (ga′ *S ha′))
        order (inj₁ le) = rearrange ga ga′ ha ha′ (g-falls le) (h-falls le)
        order (inj₂ ge) = ≤S-resp (R.+-comm (ga′ *S ha) (ga *S ha′)) (R.+-comm (ga′ *S ha′) (ga *S ha))
          (rearrange ga′ ga ha′ ha (g-falls ge) (h-falls ge))

      uv≤1 : u * v ≤ 1#
      uv≤1 = ≤-trans (*-monoˡ u≤1) (≤-trans (≤-reflexive (*-identityˡ _)) v≤1)

      with-gap : PosQ u → PosQ v → (((a * b′) + (a′ * b)) + (κ * (u * v))) ≤ ((a * b) + (a′ * b′))
      with-gap p q = ≤-trans (+-monoʳ (≤-trans (*-mono κ uv≤1) (≤-reflexive (*-identityʳ κ))))
        (≤ι {ba = Is-+ cross-bnd κ-bnd} {bb = diag-bnd}
          (≤S-resp (≃-sym (≃-trans (ι-+ cross-bnd κ-bnd) (R.+-cong cross≃ (≃-sym κ-gap)))) (≃-sym diag≃)
            (rearrange-gap ga ga′ ha ha′ gs gt hs ht
              (g-falls (u-low p)) (g-falls (v-high q)) (h-falls (u-low p)) (h-falls (v-high q))
              (<⇒≤S {gt} {gs} g-gap) (<⇒≤S {ht} {hs} h-gap))))

      without : u * v ≤ 0# → (((a * b′) + (a′ * b)) + (κ * (u * v))) ≤ ((a * b) + (a′ * b′))
      without z = ≤-trans (+-monoʳ (≤-trans (*-mono κ z) (≤-reflexive (trans (*-comm κ 0#) (zeroˡ κ)))))
        (≤-trans (≤-reflexive (+-identityʳ _))
          (≤ι {ba = cross-bnd} {bb = diag-bnd} (≤S-resp (≃-sym cross≃) (≃-sym diag≃) plain)))

      go : PosQ u ⊎ (PosQ u → ⊥) → PosQ v ⊎ (PosQ v → ⊥) →
        (((a * b′) + (a′ * b)) + (κ * (u * v))) ≤ ((a * b) + (a′ * b′))
      go (inj₁ p) (inj₁ q) = with-gap p q
      go (inj₂ np) _ = without (≤-trans (*-monoˡ (no-pos u np)) (≤-reflexive (zeroˡ v)))
      go (inj₁ _) (inj₂ nq) = without (≤-trans (*-mono u (no-pos v nq))
        (≤-reflexive (trans (*-comm u 0#) (zeroˡ u))))

module Weight {Ψ : QBS S} (rate base : SgT Ψ) (finrate : FinT rate) (finbase : FinT base)
  (nonneg : Nonnegative {Ψ} rate finrate) (ρ : C.Pre (XW Ψ)) (spread : Spread {Ψ} rate finrate ρ)
  (N : ℕ) (moment : Moment {Ψ} base ρ N) where

  private
    T B : _ → Sg
    T ψ = atSg rate finrate ψ
    B ψ = atSg base finbase ψ

    n : Sg
    n = scaleA N 1S

    ∫ : Hom S Ψ WQ → Cut
    ∫ = ∫ᴹ {Ψ} ρ

  w : Hom S Ψ WQ
  w = pow {Ψ} N (expWT (-T base))

  private
    pow-exp : ∀ k ψ → map (pow {Ψ} k (expWT (-T base))) ⟨$⟩ ψ ≈ expW (-S (scaleA k 1S *S B ψ))
    pow-exp zero    ψ = sym (trans (expW-cong {t = 0S} (neg-none (B ψ))) expW-0)
    pow-exp (suc k) ψ = trans (*-cong (refl {expW (-S (B ψ))}) (pow-exp k ψ))
      (trans (sym (expW-+ (-S (B ψ)) (-S (scaleA k 1S *S B ψ))))
             (sym (expW-cong (neg-more (scaleA k 1S) (B ψ)))))

  w-at : ∀ ψ → map w ⟨$⟩ ψ ≈ expW (-S (n *S B ψ))
  w-at = pow-exp N

  -- e^{−τ s}
  E : Sg → Hom S Ψ WQ
  E s = expWT (-T (scaleT s rate))

  -- the integrand of G (at ψ, the value of E s is expW (-S (s *S T ψ)))
  F : Sg → Hom S Ψ WQ
  F s = mulH {Ψ} (E s) w

  F-exp : ∀ s ψ → map (F s) ⟨$⟩ ψ ≈ expW ((-S (s *S T ψ)) +S (-S (n *S B ψ)))
  F-exp s ψ = trans (*-cong (refl {expW (-S (s *S T ψ))}) (w-at ψ))
    (sym (expW-+ (-S (s *S T ψ)) (-S (n *S B ψ))))

  private
    F-pos : ∀ s ψ → PosQ (map (F s) ⟨$⟩ ψ)
    F-pos s ψ = PosQ-resp (sym (F-exp s ψ)) (expW-pos ((-S (s *S T ψ)) +S (-S (n *S B ψ))))

    F-bnd : ∀ s ψ → Bnd (map (F s) ⟨$⟩ ψ)
    F-bnd s ψ = Bnd-resp (sym (F-exp s ψ)) (expW-fin ((-S (s *S T ψ)) +S (-S (n *S B ψ))))

    E-cong : ∀ {s s′} → s ≃ s′ → ∀ ψ → map (E s) ⟨$⟩ ψ ≈ map (E s′) ⟨$⟩ ψ
    E-cong {s} {s′} h ψ = expW-cong {s = -S (s *S T ψ)} {t = -S (s′ *S T ψ)} (R.-‿cong (R.*-cong h R.refl))

    E-add : ∀ a b ψ → (map (E a) ⟨$⟩ ψ) * (map (E b) ⟨$⟩ ψ) ≈ map (E (a +S b)) ⟨$⟩ ψ
    E-add a b ψ = trans (sym (expW-+ (-S (a *S T ψ)) (-S (b *S T ψ))))
      (sym (expW-cong (neg-split a b (T ψ))))

    E≤1 : ∀ {s} → 0S ≤S s → ∀ ψ → map (E s) ⟨$⟩ ψ ≤ 1#
    E≤1 {s} h ψ = ≤-trans (expW-mono { -S (s *S T ψ)} {0S} (nonpos {s} {T ψ} h (nonneg ψ))) (≤-reflexive expW-0)

  G : Sg → Cut
  G s = ∫ (F s)

  G-cong : ∀ {s s′} → s ≃ s′ → G s ≈ G s′
  G-cong {s} {s′} h = ∫ᴹ-cong {Ψ} ρ {F s} {F s′} (λ ψ → *-cong (E-cong h ψ) (refl {map w ⟨$⟩ ψ}))

  private
    s₀ t₀ : Sg
    s₀ = proj₁ spread
    t₀ = proj₁ (proj₂ spread)
    s<t : s₀ <S t₀
    s<t = proj₁ (proj₂ (proj₂ spread))

    low = proj₁ (proj₂ (proj₂ (proj₂ spread)))
    high = proj₂ (proj₂ (proj₂ (proj₂ spread)))

    U V : Hom S Ψ WQ
    U = proj₁ low
    V = proj₁ high
    U≤1 : ∀ ψ → map U ⟨$⟩ ψ ≤ 1#
    U≤1 = proj₁ (proj₂ low)
    V≤1 : ∀ ψ → map V ⟨$⟩ ψ ≤ 1#
    V≤1 = proj₁ (proj₂ high)
    U-low : ∀ ψ → PosQ (map U ⟨$⟩ ψ) → T ψ ≤S s₀
    U-low = proj₁ (proj₂ (proj₂ low))
    V-high : ∀ ψ → PosQ (map V ⟨$⟩ ψ) → t₀ ≤S T ψ
    V-high = proj₁ (proj₂ (proj₂ high))
    U-mass : PosQ (∫ U)
    U-mass = proj₂ (proj₂ (proj₂ low))
    V-mass : PosQ (∫ V)
    V-mass = proj₂ (proj₂ (proj₂ high))

  G-pos : ∀ s → PosQ (G s)
  G-pos s = pos-int ρ U (F s) U≤1 (λ ψ _ → F-pos s ψ , F-bnd s ψ) U-mass

  G-fin : ∀ {s} → 0S ≤S s → Bnd (G s)
  G-fin {s} h = proj₁ moment , ≤-trans
    (∫-mono ρ {F s} {w} (λ ψ → ≤-trans (*-monoˡ (E≤1 h ψ)) (≤-reflexive (*-identityˡ _))))
    (proj₂ moment)

  -- s₀ ≥ 0, as some ψ has 0 ≤ τ ≤ s₀
  private
    0≤s₀ : 0S ≤S s₀
    0≤s₀ = ≤S-stable (λ neg → witness ρ U U-mass (λ ψ p → neg (≤S-trans (nonneg ψ) (U-low ψ p))))

    0<t₀ : 0S <S t₀
    0<t₀ le = s<t (≤S-trans le 0≤s₀)

    F-falls : ∀ {s₁ s₂} → s₁ ≤S s₂ → ∀ ψ → map (F s₂) ⟨$⟩ ψ ≤ map (F s₁) ⟨$⟩ ψ
    F-falls {s₁} {s₂} le ψ = ≤-trans (≤-reflexive (F-exp s₂ ψ)) (≤-trans
      (expW-mono {(-S (s₂ *S T ψ)) +S (-S (n *S B ψ))} {(-S (s₁ *S T ψ)) +S (-S (n *S B ψ))}
        (+S-mono-≤ { -S (s₂ *S T ψ)} { -S (s₁ *S T ψ)} { -S (n *S B ψ)} { -S (n *S B ψ)}
          (anti {s₁} {s₂} {T ψ} le (nonneg ψ)) (≤S-refl { -S (n *S B ψ)})))
      (≤-reflexive (sym (F-exp s₁ ψ))))

    -- F s₁ ≤ F s₂ would give e^{−τ s₁} ≤ e^{−τ s₂}
    F-apart : ∀ {s₁ s₂} → s₁ <S s₂ → ∀ ψ → PosQ (map V ⟨$⟩ ψ) → map (F s₁) ⟨$⟩ ψ ≤ map (F s₂) ⟨$⟩ ψ → ⊥
    F-apart {s₁} {s₂} s₁<s₂ ψ p h = e-strict {y₂} {y₁}
      (SignedOrderTotal.+S-mono-< lem₁ {x₂} {x₁} c (anti< {s₁} {s₂} {T ψ} s₁<s₂ 0<T))
      (ι≤ {expW y₁} {expW y₂} (expW-fin y₁) (expW-fin y₂)
        (≤-trans (≤-reflexive (sym (F-exp s₁ ψ))) (≤-trans h (≤-reflexive (F-exp s₂ ψ)))))
      where
      0<T : 0S <S T ψ
      0<T le = 0<t₀ (≤S-trans (V-high ψ p) le)
      x₁ x₂ c y₁ y₂ : Sg
      x₁ = -S (s₁ *S T ψ)
      x₂ = -S (s₂ *S T ψ)
      c = -S (n *S B ψ)
      y₁ = x₁ +S c
      y₂ = x₂ +S c

  G-decreasing : ∀ {s₁ s₂} → 0S ≤S s₁ → s₁ <S s₂ → G s₁ ≤ G s₂ → ⊥
  G-decreasing {s₁} {s₂} 0≤s₁ s₁<s₂ =
    strictly ρ (F s₁) (F s₂) V V≤1 (F-bnd s₁) (F-bnd s₂) (F-falls (<⇒≤S {s₁} {s₂} s₁<s₂))
      (F-apart s₁<s₂) V-mass (G-fin (≤S-trans 0≤s₁ (<⇒≤S {s₁} {s₂} s₁<s₂)))

  G-chebyshev : ∀ {u δ v} → 0S ≤S u → 0S <S δ → u <S v → 0S ≤S (v +S δ) → G (u +S δ) * G v ≈ G (v +S δ) * G u → ⊥
  G-chebyshev {u} {δ} {v} 0≤u 0<δ u<v 0≤vδ same =
    chebyshev ρ (F u) (E d) (E δ) U V κ key κ-pos FU-mass FV-mass
      (Bnd-resp (sym Igh) (G-fin 0≤vδ)) (G-fin 0≤u)
      (trans (*-cong Ih Ig) (trans same (*-cong (sym Igh) (refl {G u}))))
    where
    d : Sg
    d = v +S -S u

    0<d : 0S <S d
    0<d = positive-diff {u} {v} u<v

    u+d : (u +S d) ≃ v
    u+d = add-diff u v

    Ig : ∫ (mulH {Ψ} (F u) (E d)) ≈ G v
    Ig = trans (∫ᴹ-cong {Ψ} ρ {mulH {Ψ} (F u) (E d)} {F (u +S d)} (λ ψ →
        trans (move (map (E u) ⟨$⟩ ψ) (map w ⟨$⟩ ψ) (map (E d) ⟨$⟩ ψ))
              (*-cong (E-add u d ψ) (refl {map w ⟨$⟩ ψ}))))
      (G-cong u+d)
      where
      move : ∀ a b c → (a * b) * c ≈ (a * c) * b
      move a b c = trans (*-assoc a b c) (trans (*-cong (refl {a}) (*-comm b c)) (sym (*-assoc a c b)))

    Ih : ∫ (mulH {Ψ} (F u) (E δ)) ≈ G (u +S δ)
    Ih = ∫ᴹ-cong {Ψ} ρ {mulH {Ψ} (F u) (E δ)} {F (u +S δ)} (λ ψ →
      trans (move (map (E u) ⟨$⟩ ψ) (map w ⟨$⟩ ψ) (map (E δ) ⟨$⟩ ψ))
            (*-cong (E-add u δ ψ) (refl {map w ⟨$⟩ ψ})))
      where
      move : ∀ a b c → (a * b) * c ≈ (a * c) * b
      move a b c = trans (*-assoc a b c) (trans (*-cong (refl {a}) (*-comm b c)) (sym (*-assoc a c b)))

    Igh : ∫ (mulH {Ψ} (F u) (mulH {Ψ} (E d) (E δ))) ≈ G (v +S δ)
    Igh = trans (∫ᴹ-cong {Ψ} ρ {mulH {Ψ} (F u) (mulH {Ψ} (E d) (E δ))} {F ((u +S d) +S δ)} (λ ψ →
        trans (move (map (E u) ⟨$⟩ ψ) (map w ⟨$⟩ ψ) (map (E d) ⟨$⟩ ψ) (map (E δ) ⟨$⟩ ψ))
          (*-cong (trans (*-cong (E-add u d ψ) (refl {map (E δ) ⟨$⟩ ψ})) (E-add (u +S d) δ ψ))
                  (refl {map w ⟨$⟩ ψ}))))
      (G-cong (R.+-cong u+d R.refl))
      where
      move : ∀ a b c f → (a * b) * (c * f) ≈ ((a * c) * f) * b
      move a b c f = trans (*-assoc a b (c * f)) (trans (*-cong (refl {a}) (*-comm b (c * f)))
        (trans (sym (*-assoc a (c * f) b)) (*-cong (sym (*-assoc a c f)) (refl {b}))))

    FU-mass : PosQ (∫ (mulH {Ψ} (F u) U))
    FU-mass = pos-int ρ U (mulH {Ψ} (F u) U) U≤1 (λ ψ p →
      PosQ-mul {map (F u) ⟨$⟩ ψ} {map U ⟨$⟩ ψ} (F-pos u ψ) p , Is-* (F-bnd u ψ) (≤1⇒bnd (U≤1 ψ))) U-mass

    FV-mass : PosQ (∫ (mulH {Ψ} (F u) V))
    FV-mass = pos-int ρ V (mulH {Ψ} (F u) V) V≤1 (λ ψ p →
      PosQ-mul {map (F u) ⟨$⟩ ψ} {map V ⟨$⟩ ψ} (F-pos u ψ) p , Is-* (F-bnd u ψ) (≤1⇒bnd (V≤1 ψ))) V-mass

    g h : Hom S Ψ WQ
    g = E d
    h = E δ

    -- g and h as functions of τ
    at : Sg → Sg → Cut
    at x τ = expW (-S (x *S τ))

    at-bnd : ∀ x τ → Bnd (at x τ)
    at-bnd x τ = expW-fin (-S (x *S τ))

    falls : ∀ {x} → 0S ≤S x → ∀ {τ₁ τ₂} → τ₁ ≤S τ₂ → ι (at-bnd x τ₂) ≤S ι (at-bnd x τ₁)
    falls {x} h {τ₁} {τ₂} le = e-mono { -S (x *S τ₂)} { -S (x *S τ₁)}
      (≤S-resp (R.-‿cong (R.*-comm τ₂ x)) (R.-‿cong (R.*-comm τ₁ x)) (anti {τ₁} {τ₂} {x} le h))

    gap< : ∀ {x} → 0S <S x → ι (at-bnd x t₀) <S ι (at-bnd x s₀)
    gap< {x} h le = e-strict { -S (x *S t₀)} { -S (x *S s₀)}
      (λ le′ → anti< {s₀} {t₀} {x} s<t h (≤S-resp (R.-‿cong (R.*-comm x s₀)) (R.-‿cong (R.*-comm x t₀)) le′)) le

    gaps : Σ[ κ ∈ Cut ] PosQ κ × (∀ (τ₁ τ₂ : Sg) (u v : Cut) → u ≤ 1# → v ≤ 1# →
      (PosQ u → τ₁ ≤S s₀) → (PosQ v → t₀ ≤S τ₂) →
      (((at d τ₁ * at δ τ₂) + (at d τ₂ * at δ τ₁)) + (κ * (u * v)))
        ≤ ((at d τ₁ * at δ τ₁) + (at d τ₂ * at δ τ₂)))
    gaps = pointwise (at d) (at δ) (at-bnd d) (at-bnd δ) (falls (<⇒≤S {0S} {d} 0<d)) (falls (<⇒≤S {0S} {δ} 0<δ))
      s₀ t₀ (gap< 0<d) (gap< 0<δ)

    κ : Cut
    κ = proj₁ gaps

    κ-pos : PosQ κ
    κ-pos = proj₁ (proj₂ gaps)

    key : ∀ x y → (((map g ⟨$⟩ x) * (map h ⟨$⟩ y)) + ((map g ⟨$⟩ y) * (map h ⟨$⟩ x)))
                    + (κ * ((map U ⟨$⟩ x) * (map V ⟨$⟩ y)))
                  ≤ ((map g ⟨$⟩ x) * (map h ⟨$⟩ x)) + ((map g ⟨$⟩ y) * (map h ⟨$⟩ y))
    key x y = proj₂ (proj₂ gaps) (T x) (T y) (map U ⟨$⟩ x) (map V ⟨$⟩ y) (U≤1 x) (V≤1 y) (U-low x) (V-high y)
