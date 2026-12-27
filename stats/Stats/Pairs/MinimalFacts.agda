{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The arithmetic of Stats.Pairs.MinimalExample and
-- Stats.Pairs.KnownVariance:
--
--   Facts     ring identities, over an abstract commutative ring (the ring
--             solver at signed values is too slow)
--   invertible, 0≄1, two-nonzero, apart   facts about signed values
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.MinimalFacts (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring as RingProperties
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (Σ-syntax; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; 0S; 1S; signedRing; ≃-sym)
open SignedField lem₁ using (#⇒invertibleS)
open SignedOrderTotal lem₁
  using (_<S_; _≤S?_; _#S_; ≤S-antisym; ≃⇒≤S; 0<1S; <S-resp-≃; <S-asym; +S-mono-<)

private
  module R = CommutativeRing signedRing

-- the ring identities
module Facts {c ℓ} (CR : CommutativeRing c ℓ) where
  open CommutativeRing CR using (-‿cong)
    renaming (Carrier to C; _≈_ to _∼_; _+_ to _⊕_; _*_ to _⊛_; -_ to ⊖_; 0# to o; 1# to i;
              refl to ∼-refl; sym to ∼-sym; trans to ∼-trans; +-cong to ⊕-cong; *-cong to ⊛-cong)
  open import Data.Real.Abstract.Solver.Ring CR
  open RingProperties (CommutativeRing.ring CR) using (+-cancelˡ; +-cancelʳ)
  open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid CR)

  -- two coordinates that are equal see only the sum of v
  moved : ∀ δ P Z →
    ((δ ⊛ (i ⊕ P)) ⊕ ((δ ⊛ (o ⊕ Z)) ⊕ o)) ∼ ((δ ⊛ (o ⊕ P)) ⊕ ((δ ⊛ (i ⊕ Z)) ⊕ o))
  moved = solve 3 (λ d P Z → d :* (con (+ 1) :+ P) :+ (d :* (con (+ 0) :+ Z) :+ con (+ 0))
                             := d :* (con (+ 0) :+ P) :+ (d :* (con (+ 1) :+ Z) :+ con (+ 0))) ∼-refl

  zero-one : ∀ Z → (o ⊕ Z) ∼ (i ⊕ Z) → o ∼ i
  zero-one Z = +-cancelʳ Z o i

  divide : ∀ m n v w → (m ⊛ n) ∼ i → (m ⊛ v) ∼ (m ⊛ w) → v ∼ w
  divide m n v w inv e = ∼-trans (back v) (∼-trans (⊛-cong ∼-refl e) (∼-sym (back w)))
    where
    back : ∀ v → v ∼ (n ⊛ (m ⊛ v))
    back v = begin
      v             ≈⟨ solve 1 (λ v → v := con (+ 1) :* v) ∼-refl v ⟩
      i ⊛ v         ≈⟨ ⊛-cong (∼-sym inv) ∼-refl ⟩
      (m ⊛ n) ⊛ v   ≈⟨ solve 3 (λ m n v → (m :* n) :* v := n :* (m :* v)) ∼-refl m n v ⟩
      n ⊛ (m ⊛ v)   ∎

  product : ∀ a x b y → (a ⊛ x) ∼ i → (b ⊛ y) ∼ i → ((a ⊛ b) ⊛ (x ⊛ y)) ∼ i
  product a x b y e f = ∼-trans
    (solve 4 (λ a x b y → (a :* b) :* (x :* y) := (a :* x) :* (b :* y)) ∼-refl a x b y)
    (∼-trans (⊛-cong e f) (solve 0 (con (+ 1) :* con (+ 1) := con (+ 1)) ∼-refl))

  -- The difference of natural parameters for two means at the rate t.  (The
  -- values are variables, with equations, so that the signed values are
  -- never unfolded.)
  means : ∀ {p q r s} a b t v₀ v₁ → p ∼ ((a ⊛ t) ⊕ (a ⊛ t)) → q ∼ (⊖ t) → r ∼ ((b ⊛ t) ⊕ (b ⊛ t)) → s ∼ (⊖ t) →
    (((p ⊕ (⊖ r)) ⊛ v₀) ⊕ (((q ⊕ (⊖ s)) ⊛ v₁) ⊕ o)) ∼ ((((i ⊕ i) ⊛ t) ⊛ (a ⊕ (⊖ b))) ⊛ v₀)
  means a b t v₀ v₁ ep eq er es = ∼-trans
    (⊕-cong (⊛-cong (⊕-cong ep (-‿cong er)) ∼-refl) (⊕-cong (⊛-cong (⊕-cong eq (-‿cong es)) ∼-refl) ∼-refl))
    (solve 5 (λ a b t v w →
      ((a :* t :+ a :* t) :+ (:- (b :* t :+ b :* t))) :* v :+ (((:- t) :+ (:- (:- t))) :* w :+ con (+ 0))
        := (((con (+ 1) :+ con (+ 1)) :* t) :* (a :+ (:- b))) :* v) ∼-refl a b t v₀ v₁)

  -- the second coordinate, once the first ones agree
  rates : ∀ p q v₀ v₁ w₀ w₁ → v₀ ∼ w₀ → ((p ⊛ v₀) ⊕ ((q ⊛ v₁) ⊕ o)) ∼ ((p ⊛ w₀) ⊕ ((q ⊛ w₁) ⊕ o)) →
    (q ⊛ v₁) ∼ (q ⊛ w₁)
  rates p q v₀ v₁ w₀ w₁ e h = ∼-trans (tidy v₁) (∼-trans
    (+-cancelˡ (p ⊛ w₀) _ _ (∼-trans (⊕-cong (⊛-cong ∼-refl (∼-sym e)) ∼-refl) h)) (∼-sym (tidy w₁)))
    where
    tidy : ∀ v → (q ⊛ v) ∼ ((q ⊛ v) ⊕ o)
    tidy v = solve 1 (λ x → x := x :+ con (+ 0)) ∼-refl (q ⊛ v)

  -- t₁ − t₀ vanishes only if they are equal
  difference : ∀ t₀ t₁ → ((⊖ t₀) ⊕ (⊖ (⊖ t₁))) ∼ o → t₀ ∼ t₁
  difference t₀ t₁ e = begin
    t₀                              ≈⟨ solve 2 (λ x y → x := y :+ (:- ((:- x) :+ (:- (:- y))))) ∼-refl t₀ t₁ ⟩
    t₁ ⊕ (⊖ ((⊖ t₀) ⊕ (⊖ (⊖ t₁))))   ≈⟨ ⊕-cong ∼-refl (CommutativeRing.-‿cong CR e) ⟩
    t₁ ⊕ (⊖ o)                       ≈⟨ solve 1 (λ y → y :+ (:- con (+ 0)) := y) ∼-refl t₁ ⟩
    t₁                              ∎

  -- the exponent of the Gaussian likelihood, split at the rate u (with the
  -- values as variables, as in means)
  split : ∀ {e₀ e₁ z z′ k} a q t u n →
    e₀ ∼ ((t ⊛ u) ⊕ (t ⊛ u)) → e₁ ∼ (⊖ u) → k ∼ ((t ⊛ u) ⊕ (t ⊛ u)) → z′ ∼ z →
    (((a ⊛ e₀) ⊕ ((q ⊛ e₁) ⊕ o)) ⊕ (⊖ (n ⊛ z′))) ∼ ((⊖ (u ⊛ q)) ⊕ (((k ⊛ a) ⊕ o) ⊕ (⊖ (n ⊛ z))))
  split {z = z} a q t u n e e′ ek ez = ∼-trans
    (⊕-cong (⊕-cong (⊛-cong ∼-refl e) (⊕-cong (⊛-cong ∼-refl e′) ∼-refl)) (-‿cong (⊛-cong ∼-refl ez)))
    (∼-trans
      (solve 5 (λ a q t u m → (a :* (t :* u :+ t :* u) :+ (q :* (:- u) :+ con (+ 0))) :+ (:- m)
          := (:- (u :* q)) :+ (((t :* u :+ t :* u) :* a :+ con (+ 0)) :+ (:- m))) ∼-refl a q t u (n ⊛ z))
      (⊕-cong ∼-refl (⊕-cong (⊕-cong (⊛-cong (∼-sym ek) ∼-refl) ∼-refl) ∼-refl)))

  scale : ∀ c m n → (m ⊛ n) ∼ i → c ∼ (((c ⊛ n) ⊛ m) ⊕ o)
  scale c m n inv = ∼-sym (∼-trans (solve 3 (λ c m n → (c :* n) :* m :+ con (+ 0) := c :* (m :* n)) ∼-refl c m n)
    (∼-trans (⊛-cong ∼-refl inv) (solve 1 (λ c → c :* con (+ 1) := c) ∼-refl c)))

invertible : ∀ x → (x ≃ 0S → ⊥) → Σ[ y ∈ Sg ] (x *S y) ≃ 1S
invertible x ne = #⇒invertibleS (pick (x ≤S? 0S) (0S ≤S? x))
  where
  pick : Dec _ → Dec _ → x #S 0S
  pick (yes p) (yes q) = ⊥-elim (ne (≤S-antisym p q))
  pick (no p) _ = inj₂ p
  pick (yes _) (no q) = inj₁ q

0≄1 : 0S ≃ 1S → ⊥
0≄1 e = 0<1S (≃⇒≤S (≃-sym e))

-- 1 + 1
two-nonzero : (1S +S 1S) ≃ 0S → ⊥
two-nonzero e = <S-asym 0<1S (proj₁ <S-resp-≃ e (proj₂ <S-resp-≃ (R.+-identityˡ 1S) (+S-mono-< 1S 0<1S)))

-- two means that are below and above 0 differ
apart : ∀ {x y} → x <S 0S → 0S <S y → x ≃ y → ⊥
apart x<0 0<y e = <S-asym x<0 (proj₁ <S-resp-≃ (≃-sym e) 0<y)
