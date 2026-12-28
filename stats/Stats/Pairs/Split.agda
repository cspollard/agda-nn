{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The best head is the posterior given the pool: the statements of
-- Stats.Pairs.SplitStatements.
--
--   split-law      E KL(p ‖ q) = E KL(p ‖ r) + E KL(r ‖ q)
--   best-head      E KL(p ‖ r) ≤ E KL(p ‖ q)
--   unique         E KL(r ‖ r′) = 0 for two posteriors given the pool
--   nothing-lost   if p = r ∘ T then nothing is lost
--
-- and kl-exists, normal-exists (Stats.Pairs.SplitParts).
--
-- Route of split-law.  No finite mean is assumed.  Let u and w be the
-- positive and negative part of log r − log q, functions of the pool.
-- Pointwise (UAT.Pairs.SplitAlgebra)
--   KL(p ‖ q) + Σ p w = KL(p ‖ r) + Σ p u,   KL(r ‖ q) + Σ r w = Σ r u.
-- Integrate, and use the posterior given the pool with g = u and g = w:
-- the means of Σ p u and Σ r u agree, and those of Σ p w and Σ r w.  The
-- last, M, is at most the mass of P, as Σ r w ≤ Σ q = 1; cancel it.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Split (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-assoc; +-comm;
  +-identityˡ; +-identityʳ; zeroˡ; ≤-trans; ≤-reflexive; ≤-antisym; ≤-+ʳ; 0-least; commutativeSemiring)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃)
open Sg
open SubSemiring finite using (Is-1; Is-+)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open Product (lemOf lem₁) using (cmul)
open SignedExpect lem₁ using (bnd≤; bnd≈)
open ExpWeight lem₁ using (expW-cong)
open SignedLimitsAlg lem₁ using (cancel-le)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-stable; ≤S-trans; ≃⇒≤S)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)

open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using () renaming (exp-cong to expS-cong)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (refl to refl-S; sym to sym-S; trans to trans-S;
  +-cong to +S-cong; -‿cong to -S-cong; ≤-respˡ-≈ to ≤F-respˡ; _≤_ to _≤F_)

open import UAT.Pairs.SmallStatements F L isNaturalExp using (sumᶠ)
open import UAT.Pairs.SplitAlgebra F L isNaturalExp using (split; split-self; neg-bound; part-bound; same-zero; opposite)
import UAT.Pairs.SplitStatements F L isNaturalExp as Alg

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; val; _⊕ᵗ_; negᵗ)
  renaming (val-+ to valᵗ-+; val-- to valᵗ--)
open import Stats.Pairs.LossBase lem₁ using (Val; val-+; val-*; val-≃; val-le; val-ι; ι; canon-val; canon-nonneg;
  canon-nonpos; canonS)
open import Stats.Pairs.SplitStatements lem₁
import Stats.Pairs.SplitParts lem₁ as Parts
open Parts
open Parts public using (normal-exists; kl-exists)

open SignedOrderTotal lem₁ using (≤S-total)

private
  cancel-bnd : ∀ {k a b} → Bnd k → k + a ≈ k + b → a ≈ b
  cancel-bnd bk e = ≤-antisym (cancel-le bk (≤-reflexive e)) (cancel-le bk (≤-reflexive (sym e)))

----------------------------------------------------------------------------
-- the negative part of c − b is at most e^{b − c}

private
  neg-part≤ : ∀ {X : QBS S} (d : FT X) (z : Pt X) (b c : Sg) → val d z ≃ (c +S (-S b)) →
    val (wᵗ d) z ≤F expS (b +S (-S c))
  neg-part≤ d z b c d≃ = [ up , down ]′ (≤S-total 0S (val d z))
    where
    s : Sg
    s = val d z

    up : 0S ≤S s → val (wᵗ d) z ≤F expS (b +S (-S c))
    up 0≤s = ≤F-respˡ (sym-S zero) (proj₂ (part-bound (b +S (-S c))))
      where
      zero : val (wᵗ d) z ≃ 0S
      zero = val-same {val (wᵗ d) z} {0S} (trans (val-w d z) (+-cong (canon-nonneg s 0≤s) refl)) val-0

    down : s ≤S 0S → val (wᵗ d) z ≤F expS (b +S (-S c))
    down s≤0 = ≤F-respˡ (sym-S is-neg) (≤F-respˡ (-S-cong (sym-S d≃)) (opposite b c))
      where
      minus : Val (-S s) (map (wH d) ⟨$⟩ z)
      minus = val-≃ {s = -S canonS s} (-S-cong (canon-val s))
                (sym (trans (+-cong refl (canon-nonpos s s≤0)) (+-identityʳ _)))
      is-neg : val (wᵗ d) z ≃ (-S s)
      is-neg = val-same {val (wᵗ d) z} { -S s} (val-w d z) minus

----------------------------------------------------------------------------
-- the split

split-law : ∀ {n} {𝒳 𝒵 : QBS S} (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳)) → SplitLaw {n} T P
split-law {n} {𝒳} {𝒵} T P finite-P p q r Dp Dq Dr post kpq kpr krq Kpq Kpr Krq =
  cancel-bnd M-bnd (trans (+-comm M _) (trans total (trans (+-cong refl (trans U≈ (sym Kr-total)))
    (trans (sym (+-assoc _ _ _)) (+-comm _ M)))))
  where
  d : Fin n → FT 𝒵
  d i = r i ⊕ᵗ negᵗ (q i)

  g∘T : Hom S 𝒵 WQ → Hom S 𝒳 WQ
  g∘T g = _∘H_ S g T

  -- Σ e^{a} (g ∘ T), for the weights of a and a test g of the pool
  Σw : Logs {n} 𝒳 → (FT 𝒵 → Hom S 𝒵 WQ) → Hom S 𝒳 WQ
  Σw a g = ΣH {𝒳} n (λ i → mulH {𝒳} (weight {n} {𝒳} a i) (g∘T (g (d i))))

  r∘T : Logs {n} 𝒳
  r∘T = pull {n} T r

  Up Wp Ur Wr : Hom S 𝒳 WQ
  Up = Σw p uH
  Wp = Σw p wH
  Ur = Σw r∘T uH
  Wr = Σw r∘T wH

  -- at a data set
  module At (x : Pt 𝒳) where
    z : Pt 𝒵
    z = map T ⟨$⟩ x

    a b c u w : Fin n → Sg
    a = at-point {n} {𝒳} p x
    b = at-point {n} {𝒳} (pull {n} T q) x
    c = at-point {n} {𝒳} r∘T x
    u i = val (uᵗ (d i)) z
    w i = val (wᵗ (d i)) z

    d-val : ∀ i → val (d i) z ≃ (c i +S (-S b i))
    d-val i = trans-S (valᵗ-+ (r i) (negᵗ (q i)) z) (+S-cong (mk≃ 0# Is-0 refl)
      (trans-S (valᵗ-- (q i) z) (-S-cong (mk≃ 0# Is-0 refl))))
      where open SubSemiring finite using (Is-0)

    uw : Alg.Parts b c u w
    uw i = trans-S (parts (d i) z) (d-val i)

    -- the value of Σ e^{e} v
    under-val : ∀ (a′ : Logs {n} 𝒳) (g : FT 𝒵 → Hom S 𝒵 WQ) (v : Fin n → Sg) →
      (∀ i → Val (v i) (map (g∘T (g (d i))) ⟨$⟩ x)) →
      Val (Alg.under (at-point {n} {𝒳} a′ x) v) (map (Σw a′ g) ⟨$⟩ x)
    under-val a′ g v hv = val-under {𝒳} {n} (at-point {n} {𝒳} a′ x) v (weight {n} {𝒳} a′)
      (λ i → g∘T (g (d i))) x (λ i → val-weight (a′ i) x) hv

    vu : ∀ i → Val (u i) (map (g∘T (uH (d i))) ⟨$⟩ x)
    vu i = val-u (d i) z

    vw : ∀ i → Val (w i) (map (g∘T (wH (d i))) ⟨$⟩ x)
    vw i = val-w (d i) z

    all = pointwise a b c u w (map kpq ⟨$⟩ x) (map kpr ⟨$⟩ x) (map krq ⟨$⟩ x)
      (map Up ⟨$⟩ x) (map Wp ⟨$⟩ x) (map Ur ⟨$⟩ x) (map Wr ⟨$⟩ x) uw (Kpq x) (Kpr x) (Krq x)
      (under-val p wH w vw) (under-val p uH u vu) (under-val r∘T wH w vw) (under-val r∘T uH u vu)
      (Dq z) (λ i → neg-part≤ (d i) z (b i) (c i) (d-val i))

    first : (map kpq ⟨$⟩ x) + (map Wp ⟨$⟩ x) ≈ (map kpr ⟨$⟩ x) + (map Up ⟨$⟩ x)
    first = proj₁ all

    second : (map krq ⟨$⟩ x) + (map Wr ⟨$⟩ x) ≈ (map Ur ⟨$⟩ x)
    second = proj₁ (proj₂ all)

    bounded : map Wr ⟨$⟩ x ≤ 1#
    bounded = proj₂ (proj₂ all)

  -- the means
  same-mean : ∀ (g : FT 𝒵 → Hom S 𝒵 WQ) → ∫ᴹ {𝒳} P (Σw p g) ≈ ∫ᴹ {𝒳} P (Σw r∘T g)
  same-mean g = ∫ΣH {𝒳} P n (λ i → mulH {𝒳} (weight {n} {𝒳} p i) (g∘T (g (d i))))
    (λ i → mulH {𝒳} (weight {n} {𝒳} r∘T i) (g∘T (g (d i)))) (λ i → post i (g (d i)))

  M : _
  M = ∫ᴹ {𝒳} P Wr

  U≈ : ∫ᴹ {𝒳} P Up ≈ ∫ᴹ {𝒳} P Ur
  U≈ = same-mean uH

  total : ∫ᴹ {𝒳} P kpq + M ≈ ∫ᴹ {𝒳} P kpr + ∫ᴹ {𝒳} P Up
  total = trans (+-cong refl (sym (same-mean wH))) (trans (sym (∫ᴹ-addX {𝒳} P kpq Wp))
    (trans (∫ᴹ-cong {𝒳} P {addX {𝒳} kpq Wp} {addX {𝒳} kpr Up} At.first) (∫ᴹ-addX {𝒳} P kpr Up)))

  Kr-total : ∫ᴹ {𝒳} P krq + M ≈ ∫ᴹ {𝒳} P Ur
  Kr-total = trans (sym (∫ᴹ-addX {𝒳} P krq Wr)) (∫ᴹ-cong {𝒳} P {addX {𝒳} krq Wr} {Ur} At.second)

  M-bnd : Bnd M
  M-bnd = bnd≤ {𝒳} (∫ᴹ-monoX P {Wr} {constW {𝒳} 1#} At.bounded) finite-P

----------------------------------------------------------------------------
-- consequences

private
  pull-density : ∀ {n} {𝒳 𝒵 : QBS S} (T : Hom S 𝒳 𝒵) (r : Logs {n} 𝒵) → Density {n} {𝒵} r → Density {n} {𝒳} (pull {n} T r)
  pull-density T r Dr x = Dr (map T ⟨$⟩ x)

best-head : ∀ {n} {𝒳 𝒵 : QBS S} (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳)) → BestHead {n} T P
best-head {n} {𝒳} {𝒵} T P finite-P p r Dp Dr post kpr Kpr q Dq kpq Kpq =
  ≤-trans ≤-+ʳ (≤-reflexive (sym (split-law {n} T P finite-P p q r Dp Dq Dr post kpq kpr (proj₁ krq) Kpq Kpr (proj₂ krq))))
  where
  krq = kl-exists {n} 𝒳 (pull {n} T r) (pull {n} T q) (pull-density {n} T r Dr) (pull-density {n} T q Dq)

unique : ∀ {n} {𝒳 𝒵 : QBS S} (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳)) → Unique {n} T P
unique {n} {𝒳} {𝒵} T P finite-P p r r′ Dp Dr Dr′ post post′ kpr krr′ Kpr Krr′ K-bnd =
  ≤-antisym (≤-trans ≤-+ʳ (≤-reflexive zero)) 0-least
  where
  kpr′ = kl-exists {n} 𝒳 p (pull {n} T r′) Dp (pull-density {n} T r′ Dr′)
  kr′r = kl-exists {n} 𝒳 (pull {n} T r′) (pull {n} T r) (pull-density {n} T r′ Dr′) (pull-density {n} T r Dr)

  K K′ a b : _
  K  = ∫ᴹ {𝒳} P kpr
  K′ = ∫ᴹ {𝒳} P (proj₁ kpr′)
  a  = ∫ᴹ {𝒳} P krr′
  b  = ∫ᴹ {𝒳} P (proj₁ kr′r)

  one : K′ ≈ K + a
  one = split-law {n} T P finite-P p r′ r Dp Dr′ Dr post (proj₁ kpr′) kpr krr′ (proj₂ kpr′) Kpr Krr′

  two : K ≈ K′ + b
  two = split-law {n} T P finite-P p r r′ Dp Dr Dr′ post′ kpr (proj₁ kpr′) (proj₁ kr′r) Kpr (proj₂ kpr′) (proj₂ kr′r)

  zero : a + b ≈ 0#
  zero = cancel-bnd K-bnd (trans (sym (+-assoc K a b)) (trans (+-cong (sym one) refl) (trans (sym two) (sym (+-identityʳ K)))))

nothing-lost : ∀ {n} {𝒳 𝒵 : QBS S} (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳)) → NothingLost {n} T P
nothing-lost {n} {𝒳} {𝒵} T P p r same = post , none
  where
  post : PoolPosterior {n} T P p r
  post i g = ∫ᴹ-cong {𝒳} P {mulH {𝒳} (weight {n} {𝒳} p i) (_∘H_ S g T)}
    {mulH {𝒳} (weight {n} {𝒳} (pull {n} T r) i) (_∘H_ S g T)}
    (λ x → *-cong (expW-cong {val (p i) x} {val (pull {n} T r i) x} (same i x)) refl)

  none : ∀ kpr → KLIs {n} {𝒳} p (pull {n} T r) kpr → ∫ᴹ {𝒳} P kpr ≈ 0#
  none kpr K = trans (∫ᴹ-cong {𝒳} P {kpr} {mulH {𝒳} (constW {𝒳} 0#) (constW {𝒳} 1#)} zeros)
    (trans (cmul P 0# (constW {𝒳} 1#)) (zeroˡ _))
    where
    zeros : ∀ x → map kpr ⟨$⟩ x ≈ 0# * 1#
    zeros x = trans (val-inj {0S} (val-≃ {s = Alg.kl (at-point {n} {𝒳} p x) (at-point {n} {𝒳} (pull {n} T r) x)} {t = 0S}
        (same-zero (at-point {n} {𝒳} p x) (at-point {n} {𝒳} (pull {n} T r) x) (λ i → same i x)) (K x)) val-0)
      (sym (zeroˡ 1#))
