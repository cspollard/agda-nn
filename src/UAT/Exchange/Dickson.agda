{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Dickson's lemma, with excluded middle as a hypothesis: every set P of
-- vectors of naturals has a finite list of elements of P such that each
-- element of P is above one of them, entry by entry.
--
-- Induction on the length.  Given g in P, an element of P either is
-- above g, or has some entry i below that of g.  In the second case fix
-- i and the value of the entry: what remains is a set of shorter
-- vectors, and there are finitely many choices of i and value.
------------------------------------------------------------------------

open import Level using (Level)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

module UAT.Exchange.Dickson {p : Level} (em : (A : Set p) → Dec A) where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.Any as Any
import Data.List.Relation.Unary.Any.Properties as Any
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_)
open import Data.Nat.Properties using (_≤?_; ≰⇒>; m≤n⇒m<n∨m≡n; ≤-pred; n≮0)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; insertAt; removeAt)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst; cong)
open import Relation.Nullary.Negation.Core using (¬_)

infix 4 _≼_
_≼_ : ∀ {k} → Vec ℕ k → Vec ℕ k → Set
_≼_ = Pointwise _≤_

private

  above-or-below : ∀ {k} (g u : Vec ℕ k) → g ≼ u ⊎ (Σ[ i ∈ Fin k ] lookup u i < lookup g i)
  above-or-below []      []      = inj₁ []
  above-or-below (a ∷ g) (b ∷ u) = head (a ≤? b)
    where
    tail : a ≤ b → g ≼ u ⊎ (Σ[ i ∈ Fin _ ] lookup u i < lookup g i) →
           (a ∷ g) ≼ (b ∷ u) ⊎ (Σ[ i ∈ Fin _ ] lookup (b ∷ u) i < lookup (a ∷ g) i)
    tail a≤b (inj₁ g≼u)     = inj₁ (a≤b ∷ g≼u)
    tail a≤b (inj₂ (i , h)) = inj₂ (suc i , h)

    head : Dec (a ≤ b) → (a ∷ g) ≼ (b ∷ u) ⊎ (Σ[ i ∈ Fin _ ] lookup (b ∷ u) i < lookup (a ∷ g) i)
    head (yes a≤b) = tail a≤b (above-or-below g u)
    head (no a≰b)  = inj₂ (zero , ≰⇒> a≰b)

  insert-≼ : ∀ {k} (h : Vec ℕ k) (u : Vec ℕ (suc k)) i → h ≼ removeAt u i → insertAt h i (lookup u i) ≼ u
  insert-≼ h (b ∷ u)     zero    l = Data.Nat.Properties.≤-refl ∷ l
  insert-≼ (a ∷ h) (b ∷ c ∷ u) (suc i) (x ∷ l) = x ∷ insert-≼ h (c ∷ u) i l

  insert-remove : ∀ {k} (u : Vec ℕ (suc k)) i → insertAt (removeAt u i) i (lookup u i) ≡ u
  insert-remove (b ∷ u)     zero    = refl
  insert-remove (b ∷ c ∷ u) (suc i) = cong (b ∷_) (insert-remove (c ∷ u) i)

Basis : ∀ {k} → (Vec ℕ k → Set p) → Set p
Basis {k} P = Σ[ gs ∈ List (Vec ℕ k) ] All P gs × (∀ u → P u → Any (_≼ u) gs)

private
  module Cover {k} (P : Vec ℕ k → Set p) where

    -- finitely many elements of P cover those for which Q holds
    Covered : ∀ {q} → (Vec ℕ k → Set q) → Set _
    Covered Q = Σ[ gs ∈ List (Vec ℕ k) ] All P gs × (∀ u → P u → Q u → Any (_≼ u) gs)

    weaken : ∀ {q r} {Q : Vec ℕ k → Set q} {R : Vec ℕ k → Set r} →
             (∀ u → Q u → R u) → Covered R → Covered Q
    weaken f (gs , a , c) = gs , a , λ u pu q → c u pu (f u q)

    empty : ∀ {q} {Q : Vec ℕ k → Set q} → (∀ u → ¬ Q u) → Covered Q
    empty n = [] , [] , λ u _ q → ⊥-elim (n u q)

    union : ∀ {q r} {Q : Vec ℕ k → Set q} {R : Vec ℕ k → Set r} →
            Covered Q → Covered R → Covered (λ u → Q u ⊎ R u)
    union {Q = Q} {R} (gs , a , c) (hs , b , d) = gs ++ hs , All.++⁺ a b , cover
      where
      cover : ∀ u → P u → Q u ⊎ R u → Any (_≼ u) (gs ++ hs)
      cover u pu (inj₁ q) = Any.++⁺ˡ (c u pu q)
      cover u pu (inj₂ r) = Any.++⁺ʳ gs (d u pu r)

    fins : ∀ {q} n (Q : Fin n → Vec ℕ k → Set q) → (∀ i → Covered (Q i)) →
           Covered (λ u → Σ[ i ∈ Fin n ] Q i u)
    fins zero    Q c = empty (λ _ → λ { (() , _) })
    fins (suc n) Q c = weaken split (union (c zero) (fins n (λ i → Q (suc i)) (λ i → c (suc i))))
      where
      split : ∀ u → Σ[ i ∈ Fin (suc n) ] Q i u → Q zero u ⊎ (Σ[ i ∈ Fin n ] Q (suc i) u)
      split u (zero , q)  = inj₁ q
      split u (suc i , q) = inj₂ (i , q)

    below : ∀ {q} n (Q : ℕ → Vec ℕ k → Set q) → (∀ v → Covered (Q v)) →
            Covered (λ u → Σ[ v ∈ ℕ ] v < n × Q v u)
    below zero    Q c = empty (λ _ h → n≮0 (proj₁ (proj₂ h)))
    below (suc n) Q c = weaken split (union (c n) (below n Q c))
      where
      split : ∀ u → Σ[ v ∈ ℕ ] v < suc n × Q v u → Q n u ⊎ (Σ[ v ∈ ℕ ] v < n × Q v u)
      split u (v , lt , q) = pick (m≤n⇒m<n∨m≡n (≤-pred lt))
        where
        pick : v < n ⊎ v ≡ n → Q n u ⊎ (Σ[ v ∈ ℕ ] v < n × Q v u)
        pick (inj₁ v<n)  = inj₂ (v , v<n , q)
        pick (inj₂ refl) = inj₁ q

dickson : ∀ k (P : Vec ℕ k → Set p) → Basis P
dickson zero    P = base (em (P []))
  where
  base : Dec (P []) → Basis P
  base (yes h) = [ [] ] , h ∷ [] , λ { [] _ → here [] }
  base (no n)  = [] , [] , λ { [] h → ⊥-elim (n h) }
dickson (suc k) P = step (em (Σ[ g ∈ Vec ℕ (suc k) ] P g))
  where
  open Cover P

  -- the elements of P whose entry i is v
  slice : ∀ i v → Covered (λ u → lookup u i ≡ v)
  slice i v = map (λ h → insertAt h i v) hs , All.map⁺ (proj₁ (proj₂ rec)) , cover
    where
    rec = dickson k (λ h → P (insertAt h i v))
    hs  = proj₁ rec

    cover : ∀ u → P u → lookup u i ≡ v → Any (_≼ u) (map (λ h → insertAt h i v) hs)
    cover u pu refl = Any.map⁺ (Any.map (λ {h} l → insert-≼ h u i l)
      (proj₂ (proj₂ rec) (removeAt u i) (subst P (sym (insert-remove u i)) pu)))

  step : Dec (Σ[ g ∈ Vec ℕ (suc k) ] P g) → Basis P
  step (no none)      = [] , [] , λ u pu → ⊥-elim (none (u , pu))
  step (yes (g , pg)) = g ∷ proj₁ rest , pg ∷ proj₁ (proj₂ rest) , cover
    where
    rest : Covered (λ u → Σ[ i ∈ Fin (suc k) ] Σ[ v ∈ ℕ ] v < lookup g i × lookup u i ≡ v)
    rest = fins (suc k) _ (λ i → below (lookup g i) (λ v u → lookup u i ≡ v) (slice i))

    cover : ∀ u → P u → Any (_≼ u) (g ∷ proj₁ rest)
    cover u pu = pick (above-or-below g u)
      where
      pick : g ≼ u ⊎ (Σ[ i ∈ Fin (suc k) ] lookup u i < lookup g i) → Any (_≼ u) (g ∷ proj₁ rest)
      pick (inj₁ g≼u)     = here g≼u
      pick (inj₂ (i , h)) = there (proj₂ (proj₂ rest) u pu (i , lookup u i , h , refl))
