{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- e^s is continuous in s, as seen by the rationals in and out of the
-- cut:
--
--   expW-near   a rational below e^s stays below e^s′ for s′ near s
--   expW-far    if b₀ is not below e^s and b₀ < b, then b is not below
--               e^s′ for s′ near s
--
-- Route: take logarithms, so that no estimate of e^δ is needed.  The
-- gap between two rationals becomes a gap between their logarithms, and
-- an s′ within that gap of s is on the right side of one of them.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.ExpContinuity (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.AbelianGroup as AbelianGroupProperties
open import Data.Nat.Base using (ℕ; zero)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; _<_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (Equivalence)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; _⊑_; mk⊑)
open import QBS.Analysis.MeasFun using (ratC)
open import QBS.Analysis.RationalLemmas using (dense; <-irrefl; <-trans; <-≤; ≃-refl)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _+S_; -S_; signedRing)
open ExpWeight lem₁ using (expW; expW-pos; expW-bnd; log-expW)
open ExpSieve lem₁ using (logS-mono; expW-mono)
open ExpFamilyKL lem₁ using (expW-logS)
open SignedLog lem₁ using (PosQ; logS)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-resp; ≤S-stable)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Cut
open _⊑_

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using () renaming (_≤_ to _≤F_; ≤-trans to ≤F-trans; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; x≤∣x∣; ∣x-y∣≈∣y-x∣)
open import Data.Real.Abstract.Field.Modulus F using (small-ℕ)
open import Data.Real.Abstract.Field.Properties F using (x<y⇔0<y-x; -‿anti-≤; +-mono-≤; +-mono-≤-≤)

private
  module R = CommutativeRing signedRing
  module G = AbelianGroupProperties R.+-abelianGroup

  ------------------------------------------------------------------------
  -- Arithmetic

  -- x − (x − y) = y
  back : ∀ x y → x +S -S (x +S -S y) R.≈ y
  back x y = R.trans (R.+-cong R.refl (R.trans (R.sym (G.⁻¹-∙-comm x (-S y)))
    (R.+-cong R.refl (G.⁻¹-involutive y)))) (G.\\-leftDividesˡ x y)

  module _ {s s′ q lo hi : Sg} (close : ∣ s′ +S -S s ∣ ≤F q) (gap : q ≤F hi +S -S lo) where

    lower : hi ≤F s → lo ≤F s′
    lower above = ≤F-respˡ (back hi lo) (≤F-respʳ (back s s′) (+-mono-≤-≤ above (-‿anti-≤ step)))
      where
      step : s +S -S s′ ≤F hi +S -S lo
      step = ≤F-trans (≤F-respʳ (∣x-y∣≈∣y-x∣ s s′) (x≤∣x∣ (s +S -S s′))) (≤F-trans close gap)

    upper : s ≤F lo → s′ ≤F hi
    upper below = ≤F-respˡ (G.//-rightDividesˡ s s′) (≤F-respʳ (G.//-rightDividesˡ lo hi)
      (≤F-trans (+-mono-≤ s (≤F-trans (x≤∣x∣ (s′ +S -S s)) (≤F-trans close gap))) (G-mono below)))
      where
      G-mono : s ≤F lo → (hi +S -S lo) +S s ≤F (hi +S -S lo) +S lo
      G-mono h = ≤F-respˡ (R.+-comm s _) (≤F-respʳ (R.+-comm lo _) (+-mono-≤ (hi +S -S lo) h))

  ------------------------------------------------------------------------
  -- Positive rationals as cuts

  pos : ∀ {q} → 0ℚᵘ < q → PosQ (ratC q)
  pos 0<q = let d , 0<d , d<q = dense 0<q in d , 0<d , inj₁ d<q

  bnd : ∀ {q} → 0ℚᵘ < q → BndQ (ratC q)
  bnd {q} 0<q = q , λ { r (inj₁ r<q) → r<q ; r (inj₂ r<0) → <-trans r<0 0<q }

------------------------------------------------------------------------
-- Continuity, over an abstract exponential E with logarithms ln of the
-- positive rationals.  (With expW itself in the place of E, checking
-- these runs out of memory.)

private
 module Abstract
    (E : Sg → Cut) (E-pos : ∀ s → PosQ (E s))
    (ln : ∀ q → 0ℚᵘ < q → Sg)
    (exp-ln : ∀ q (0<q : 0ℚᵘ < q) → E (ln q 0<q) ⊑ ratC q)
    (ln-exp : ∀ q (0<q : 0ℚᵘ < q) → ratC q ⊑ E (ln q 0<q))
    (mono : ∀ s t → s ≤S t → E s ⊑ E t)
    (reflect : ∀ s t → E s ⊑ E t → s ≤S t) where

  below-ln : ∀ s q (0<q : 0ℚᵘ < q) → mem (E s) q → ln q 0<q ≤S s
  below-ln s q 0<q m = reflect (ln q 0<q) s (mk⊑ (λ r h → under r (ap (exp-ln q 0<q) r h)))
    where
    under : ∀ r → mem (ratC q) r → mem (E s) r
    under r (inj₁ r<q) = down (E s) (<-≤ r<q) m
    under r (inj₂ r<0) = neg (E s) r<0

  -- a gap between positive rationals is one between their logarithms
  ln-gap : ∀ p q (0<p : 0ℚᵘ < p) (0<q : 0ℚᵘ < q) → p < q →
    Σ[ m ∈ ℕ ] (1/[1+ m ] ≤F ln q 0<q +S -S ln p 0<p)
  ln-gap p q 0<p 0<q p<q = small-ℕ isArchimedean (Equivalence.to x<y⇔0<y-x strict)
    where
    strict : ¬ (ln q 0<q ≤S ln p 0<p)
    strict le = let d , p<d , d<q = dense p<q in
      absurd d p<d (ap (exp-ln p 0<p) d (ap (mono (ln q 0<q) (ln p 0<p) le) d (ap (ln-exp q 0<q) d (inj₁ d<q))))
      where
      absurd : ∀ d → p < d → ¬ mem (ratC p) d
      absurd d p<d (inj₁ d<p) = <-irrefl ≃-refl (<-trans p<d d<p)
      absurd d p<d (inj₂ d<0) = <-irrefl ≃-refl (<-trans 0<p (<-trans p<d d<0))

  near : ∀ s a → mem (E s) a → Σ[ m ∈ ℕ ] (∀ s′ → ∣ s′ +S -S s ∣ ≤F 1/[1+ m ] → mem (E s′) a)
  near s a ma = sign (0ℚᵘ ℚP.<? a)
    where
    sign : Dec (0ℚᵘ < a) → Σ[ m ∈ ℕ ] (∀ s′ → ∣ s′ +S -S s ∣ ≤F 1/[1+ m ] → mem (E s′) a)
    sign (no a≯0) = zero , λ s′ _ → let p , 0<p , mp = E-pos s′ in down (E s′) (ℚP.≤-trans (ℚP.≮⇒≥ a≯0) (<-≤ 0<p)) mp
    sign (yes 0<a) = proj₁ gap , within
      where
      q = proj₁ (open′ (E s) ma)
      a<q = proj₁ (proj₂ (open′ (E s) ma))
      mq = proj₂ (proj₂ (open′ (E s) ma))
      c = proj₁ (dense a<q)
      a<c = proj₁ (proj₂ (dense a<q))
      c<q = proj₂ (proj₂ (dense a<q))
      0<c = <-trans 0<a a<c
      0<q = <-trans 0<c c<q
      gap = ln-gap c q 0<c 0<q c<q

      within : ∀ s′ → ∣ s′ +S -S s ∣ ≤F 1/[1+ proj₁ gap ] → mem (E s′) a
      within s′ close = ap (mono (ln c 0<c) s′ step) a (ap (ln-exp c 0<c) a (inj₁ a<c))
        where
        step : ln c 0<c ≤S s′
        step = ≤S-stable (lower {s = s} {s′ = s′} {lo = ln c 0<c} {hi = ln q 0<q} close (proj₂ gap)
          (λ lt → lt (below-ln s q 0<q mq)))

  far : ∀ s b₀ b → ¬ mem (E s) b₀ → b₀ < b →
    Σ[ m ∈ ℕ ] (∀ s′ → ∣ s′ +S -S s ∣ ≤F 1/[1+ m ] → ¬ mem (E s′) b)
  far s b₀ b out b₀<b = proj₁ gap , beyond
    where
    inside : ∀ q → mem (E s) q → q < b₀
    inside q mq = ℚP.≰⇒> (λ le → out (down (E s) le mq))

    0<b₀ : 0ℚᵘ < b₀
    0<b₀ = let p , 0<p , mp = E-pos s in <-trans 0<p (inside p mp)

    0<b = <-trans 0<b₀ b₀<b
    gap = ln-gap b₀ b 0<b₀ 0<b b₀<b

    at-most : s ≤S ln b₀ 0<b₀
    at-most = reflect s (ln b₀ 0<b₀) (mk⊑ (λ r h → ap (ln-exp b₀ 0<b₀) r (inj₁ (inside r h))))

    beyond : ∀ s′ → ∣ s′ +S -S s ∣ ≤F 1/[1+ proj₁ gap ] → ¬ mem (E s′) b
    beyond s′ close mb = absurd (ap (exp-ln b 0<b) b (ap (mono s′ (ln b 0<b) below) b mb))
      where
      below : s′ ≤S ln b 0<b
      below = ≤S-stable (upper {s = s} {s′ = s′} {lo = ln b₀ 0<b₀} {hi = ln b 0<b} close (proj₂ gap)
        (λ lt → lt at-most))

      absurd : ¬ mem (ratC b) b
      absurd (inj₁ b<b) = <-irrefl ≃-refl b<b
      absurd (inj₂ b<0) = <-irrefl ≃-refl (<-trans 0<b b<0)

------------------------------------------------------------------------
-- At e^s

private
  ln : ∀ q → 0ℚᵘ < q → Sg
  ln q 0<q = logS (ratC q) (pos 0<q) (bnd 0<q)

  exp-ln : ∀ q (0<q : 0ℚᵘ < q) → expW (ln q 0<q) ⊑ ratC q
  exp-ln q 0<q = proj₁ (expW-logS (ratC q) (pos 0<q) (bnd 0<q))

  ln-exp : ∀ q (0<q : 0ℚᵘ < q) → ratC q ⊑ expW (ln q 0<q)
  ln-exp q 0<q = proj₂ (expW-logS (ratC q) (pos 0<q) (bnd 0<q))

  mono : ∀ s t → s ≤S t → expW s ⊑ expW t
  mono s t le = expW-mono {s} {t} le

  reflect : ∀ s t → expW s ⊑ expW t → s ≤S t
  reflect s t le = ≤S-resp (log-expW s) (log-expW t)
    (logS-mono {expW s} {expW t} (expW-pos s) (expW-bnd s) (expW-pos t) (expW-bnd t) le)

  module At = Abstract expW expW-pos ln exp-ln ln-exp mono reflect

expW-near : ∀ s a → mem (expW s) a →
  Σ[ m ∈ ℕ ] (∀ s′ → ∣ s′ +S -S s ∣ ≤F 1/[1+ m ] → mem (expW s′) a)
expW-near = At.near

expW-far : ∀ s b₀ b → ¬ mem (expW s) b₀ → b₀ < b →
  Σ[ m ∈ ℕ ] (∀ s′ → ∣ s′ +S -S s ∣ ≤F 1/[1+ m ] → ¬ mem (expW s′) b)
expW-far = At.far
