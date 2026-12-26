{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- With finitely many kinds of data some training size is enough.  The
-- proof has the type UAT.Exchange.SizeStatements.FiniteData; excluded
-- middle at the level of M's equality is a hypothesis.
--
-- A data set over Fin k is, up to order, its vector u of counts.  Write
-- u ∼ v if sizes and pools agree, and order the vectors
-- lexicographically.  Call u reducible if some smaller v has u ∼ v.
-- Reducibility is preserved by adding data, so by Dickson's lemma every
-- reducible u contains one of finitely many reducible g₁ … g_j.
-- Exchanging gᵢ for a smaller equivalent is one step of bounded size,
-- and repeating it ends at the one irreducible vector of the class.
------------------------------------------------------------------------

module UAT.Exchange.SizeFinite where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; replicate)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; prep; ↭-refl; ↭-sym; ↭-trans; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++⁺; ++⁺ˡ; ++⁺ʳ; ++-comm; map⁺; shift; ↭-length)
open import Data.List.Properties using (++-assoc; length-++; map-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_)
open import Data.Nat.ListAction using (sum)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties using (<-cmp; +-monoˡ-<; m≤m+n; m≤n+m; ≤-trans; m≤n⇒∃[o]m+o≡n)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
import Data.Vec.Base as Vec
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise; []; _∷_)
open import Induction.WellFounded using (Acc; acc; WellFounded)
open import Level using (Level; Lift; lift; lower)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

import UAT.Exchange.Base as Base
import UAT.Exchange.Chains as Chains
import UAT.Exchange.SizeStatements as S
import UAT.Exchange.Dickson as Dickson

private
  variable
    c ℓ : Level
    k : ℕ

------------------------------------------------------------------------
-- Vectors of counts

private
  infixl 6 _⊕_
  _⊕_ : Vec ℕ k → Vec ℕ k → Vec ℕ k
  _⊕_ = zipWith _+_

  -- the data set with these counts
  expand : Vec ℕ k → List (Fin k)
  expand []      = []
  expand (n ∷ u) = replicate n zero ++ map suc (expand u)

  size : Vec ℕ k → ℕ
  size u = length (expand u)

  bump : Fin k → Vec ℕ k → Vec ℕ k
  bump zero    (n ∷ u) = suc n ∷ u
  bump (suc i) (n ∷ u) = n ∷ bump i u

  none : ∀ k → Vec ℕ k
  none zero    = []
  none (suc k) = 0 ∷ none k

  count : List (Fin k) → Vec ℕ k
  count []       = none _
  count (x ∷ xs) = bump x (count xs)

  expand-none : ∀ k → expand (none k) ≡ []
  expand-none zero    = refl
  expand-none (suc k) = cong (map suc) (expand-none k)

  expand-bump : (i : Fin k) (u : Vec ℕ k) → expand (bump i u) ↭ i ∷ expand u
  expand-bump zero    (n ∷ u) = ↭-refl
  expand-bump (suc i) (n ∷ u) =
    ↭-trans (++⁺ˡ (replicate n zero) (map⁺ suc (expand-bump i u)))
            (shift (suc i) (replicate n zero) (map suc (expand u)))

  expand-count : (xs : List (Fin k)) → xs ↭ expand (count xs)
  expand-count []       = ↭-reflexive (sym (expand-none _))
  expand-count (x ∷ xs) = ↭-trans (prep x (expand-count xs)) (↭-sym (expand-bump x (count xs)))

  replicate-+ : ∀ m n → replicate {A = Fin (suc k)} (m + n) zero ≡ replicate m zero ++ replicate n zero
  replicate-+ zero    n = refl
  replicate-+ (suc m) n = cong (zero ∷_) (replicate-+ m n)

  interchange↭ : ∀ {a} {A : Set a} (as bs cs ds : List A) → (as ++ bs) ++ (cs ++ ds) ↭ (as ++ cs) ++ (bs ++ ds)
  interchange↭ as bs cs ds =
    ↭-trans (↭-reflexive (++-assoc as bs (cs ++ ds)))
    (↭-trans (++⁺ˡ as (↭-trans (↭-reflexive (sym (++-assoc bs cs ds)))
               (↭-trans (++⁺ʳ ds (++-comm bs cs)) (↭-reflexive (++-assoc cs bs ds)))))
             (↭-reflexive (sym (++-assoc as cs (bs ++ ds)))))

  expand-⊕ : (u v : Vec ℕ k) → expand (u ⊕ v) ↭ expand u ++ expand v
  expand-⊕ []      []      = ↭-refl
  expand-⊕ (m ∷ u) (n ∷ v) =
    ↭-trans (++⁺ (↭-reflexive (replicate-+ m n))
                 (↭-trans (map⁺ suc (expand-⊕ u v)) (↭-reflexive (map-++ suc (expand u) (expand v)))))
            (interchange↭ (replicate m zero) (replicate n zero) (map suc (expand u)) (map suc (expand v)))

  size-⊕ : (u v : Vec ℕ k) → size (u ⊕ v) ≡ size u + size v
  size-⊕ u v = trans (↭-length (expand-⊕ u v)) (length-++ (expand u))

  above : {g u : Vec ℕ k} → Pointwise _≤_ g u → Σ[ z ∈ Vec ℕ k ] u ≡ g ⊕ z
  above []      = [] , refl
  above (h ∷ l) = proj₁ (m≤n⇒∃[o]m+o≡n h) ∷ proj₁ rec , cong₂ _∷_ (sym (proj₂ (m≤n⇒∃[o]m+o≡n h))) (proj₂ rec)
    where rec = above l

  ----------------------------------------------------------------------
  -- The lexicographic order

  infix 4 _≺_
  data _≺_ : Vec ℕ k → Vec ℕ k → Set where
    first : ∀ {m n} {u v : Vec ℕ k} → m < n → (m ∷ u) ≺ (n ∷ v)
    later : ∀ {n} {u v : Vec ℕ k} → u ≺ v → (n ∷ u) ≺ (n ∷ v)

  lex : WellFounded (_≺_ {k}) → ∀ {n} {u : Vec ℕ k} → Acc _<_ n → Acc _≺_ u → Acc _≺_ (n ∷ u)
  lex {k = k} wf {n} (acc smaller) au = inner au
    where
    inner : ∀ {u : Vec ℕ k} → Acc _≺_ u → Acc _≺_ (n ∷ u)
    inner {u} (acc lowerᵘ) = acc step
      where
      step : ∀ {w} → w ≺ (n ∷ u) → Acc _≺_ w
      step (first m<n) = lex wf (smaller m<n) (wf _)
      step (later v≺u) = inner (lowerᵘ v≺u)

  -- by induction on the length
  ≺-wellFounded : ∀ k → WellFounded (_≺_ {k})
  ≺-wellFounded zero    []      = acc λ ()
  ≺-wellFounded (suc k) (n ∷ u) = lex (≺-wellFounded k) (<-wellFounded n) (≺-wellFounded k u)

  ≺-⊕ : {u v : Vec ℕ k} (z : Vec ℕ k) → u ≺ v → (u ⊕ z) ≺ (v ⊕ z)
  ≺-⊕ (a ∷ z) (first m<n) = first (+-monoˡ-< a m<n)
  ≺-⊕ (a ∷ z) (later h)   = later (≺-⊕ z h)

  ≺-total : (u v : Vec ℕ k) → ¬ u ≺ v → ¬ v ≺ u → u ≡ v
  ≺-total []      []      _ _ = refl
  ≺-total (m ∷ u) (n ∷ v) p q = pick (<-cmp m n)
    where
    pick : Tri (m < n) (m ≡ n) (n < m) → m ∷ u ≡ n ∷ v
    pick (tri< m<n _ _)  = ⊥-elim (p (first m<n))
    pick (tri> _ _ n<m)  = ⊥-elim (q (first n<m))
    pick (tri≈ _ refl _) = cong (m ∷_) (≺-total u v (λ h → p (later h)) (λ h → q (later h)))

------------------------------------------------------------------------
-- Vectors whose data sets give the same size and pool.  A record, so
-- that the vectors can be read off from a proof.

private
  module Same (M : CommutativeMonoid c ℓ) (t : Fin k → CommutativeMonoid.Carrier M) where
    open CommutativeMonoid M using (_≈_)
    open Base M using (pool)

    record _∼_ (u v : Vec ℕ k) : Set ℓ where
      constructor same-as
      field
        sizes : Lift ℓ (size u ≡ size v)
        pools : pool t (expand u) ≈ pool t (expand v)

------------------------------------------------------------------------
-- The theorem

finite-data : (M : CommutativeMonoid c ℓ) → S.FiniteData M
finite-data {ℓ = ℓ} M em k t = N , everywhere
  where
  open CommutativeMonoid M using (_≈_; _∙_; ∙-congʳ)
    renaming (refl to ≈refl; sym to ≈sym; trans to ≈trans)
  open Base M
  open Chains M t using (pool-++; pool-↭; linked-permute; linked-sym; linked-≡)

  P : List (Fin k) → _
  P = pool t

  open Same M t using (_∼_; same-as)

  ∼-sym : ∀ {u v} → u ∼ v → v ∼ u
  ∼-sym (same-as (lift s) e) = same-as (lift (sym s)) (≈sym e)

  ∼-trans : ∀ {u v w} → u ∼ v → v ∼ w → u ∼ w
  ∼-trans (same-as (lift s) e) (same-as (lift s′) e′) = same-as (lift (trans s s′)) (≈trans e e′)

  pool-⊕ : ∀ u z → P (expand (u ⊕ z)) ≈ (P (expand u) ∙ P (expand z))
  pool-⊕ u z = ≈trans (pool-↭ (expand-⊕ u z)) (pool-++ (expand u) (expand z))

  ∼-⊕ : ∀ {u v} z → u ∼ v → (u ⊕ z) ∼ (v ⊕ z)
  ∼-⊕ {u} {v} z (same-as (lift s) e) = same-as
      (lift (trans (size-⊕ u z) (trans (cong (_+ size z) s) (sym (size-⊕ v z)))))
      (≈trans (pool-⊕ u z) (≈trans (∙-congʳ e) (≈sym (pool-⊕ v z))))

  Reducible : Vec ℕ k → Set ℓ
  Reducible u = Σ[ v ∈ Vec ℕ k ] Lift ℓ (v ≺ u) × u ∼ v

  open Dickson em using (dickson)

  basis = dickson k Reducible
  gs    = proj₁ basis

  total : List (Vec ℕ k) → ℕ
  total hs = sum (map size hs)

  N : ℕ
  N = total gs

  bounded : ∀ {q} {Q : Vec ℕ k → Set q} {R : Vec ℕ k → Set ℓ} (hs : List (Vec ℕ k)) →
            All R hs → Any Q hs → Σ[ g ∈ Vec ℕ k ] R g × Q g × size g ≤ total hs
  bounded (h ∷ hs) (r ∷ _)  (here q)  = h , r , q , m≤m+n (size h) (total hs)
  bounded (h ∷ hs) (_ ∷ rs) (there a) =
    proj₁ rec , proj₁ (proj₂ rec) , proj₁ (proj₂ (proj₂ rec)) ,
    ≤-trans (proj₂ (proj₂ (proj₂ rec))) (m≤n+m (total hs) (size h))
    where rec = bounded hs rs a

  -- a reducible vector gets smaller by one exchange
  reduce : ∀ u → Reducible u → Σ[ v ∈ Vec ℕ k ] v ≺ u × u ∼ v × Linked t N (expand u) (expand v)
  reduce u r = g′ ⊕ z , smaller , related , linked
    where
    found = bounded gs (proj₁ (proj₂ basis)) (proj₂ (proj₂ basis) u r)
    g     = proj₁ found
    red   = proj₁ (proj₂ found)
    le    = proj₂ (proj₂ (proj₂ found))
    z     = proj₁ (above (proj₁ (proj₂ (proj₂ found))))
    eq    = proj₂ (above (proj₁ (proj₂ (proj₂ found))))
    g′    = proj₁ red

    g∼g′ : g ∼ g′
    g∼g′ = proj₂ (proj₂ red)

    smaller : (g′ ⊕ z) ≺ u
    smaller = subst ((g′ ⊕ z) ≺_) (sym eq) (≺-⊕ z (lower (proj₁ (proj₂ red))))

    related : u ∼ (g′ ⊕ z)
    related = subst (_∼ (g′ ⊕ z)) (sym eq) (∼-⊕ z g∼g′)

    linked : Linked t N (expand u) (expand (g′ ⊕ z))
    linked =
         linked-≡ (cong expand eq)
      ◅◅ linked-permute (expand-⊕ g z)
      ◅◅ (exchange (expand g) (expand g′) (expand z) (lower (Same._∼_.sizes g∼g′)) le (Same._∼_.pools g∼g′) ◅ ε)
      ◅◅ linked-permute (↭-sym (expand-⊕ g′ z))

  Normal : Vec ℕ k → Set ℓ
  Normal u = Σ[ w ∈ Vec ℕ k ] (¬ Reducible w) × u ∼ w × Linked t N (expand u) (expand w)

  normalise : ∀ u → Acc _≺_ u → Normal u
  normalise u (acc smaller) = pick (em (Reducible u))
    where
    pick : Dec (Reducible u) → Normal u
    pick (no irr) = u , irr , same-as (lift refl) ≈refl , ε
    pick (yes r)  = go (reduce u r)
      where
      go : Σ[ v ∈ Vec ℕ k ] v ≺ u × u ∼ v × Linked t N (expand u) (expand v) → Normal u
      go (v , v≺u , u∼v , l) =
        proj₁ rec , proj₁ (proj₂ rec) , ∼-trans u∼v (proj₁ (proj₂ (proj₂ rec))) ,
        l ◅◅ proj₂ (proj₂ (proj₂ rec))
        where rec = normalise v (smaller v≺u)

  everywhere : S.Everywhere M t (Linked t N)
  everywhere xs ys len e =
       linked-permute (expand-count xs)
    ◅◅ proj₂ (proj₂ (proj₂ nu))
    ◅◅ linked-≡ (cong expand same)
    ◅◅ linked-sym (proj₂ (proj₂ (proj₂ nv)))
    ◅◅ linked-permute (↭-sym (expand-count ys))
    where
    u  = count xs
    v  = count ys
    nu = normalise u (≺-wellFounded k u)
    nv = normalise v (≺-wellFounded k v)
    w₁ = proj₁ nu
    w₂ = proj₁ nv

    u∼v : u ∼ v
    u∼v = same-as
      (lift (trans (sym (↭-length (expand-count xs))) (trans len (↭-length (expand-count ys)))))
      (≈trans (≈sym (pool-↭ (expand-count xs))) (≈trans e (pool-↭ (expand-count ys))))

    w₁∼w₂ : w₁ ∼ w₂
    w₁∼w₂ = ∼-trans (∼-sym (proj₁ (proj₂ (proj₂ nu)))) (∼-trans u∼v (proj₁ (proj₂ (proj₂ nv))))

    same : w₁ ≡ w₂
    same = ≺-total w₁ w₂
      (λ h → proj₁ (proj₂ nv) (w₁ , lift h , ∼-sym w₁∼w₂))
      (λ h → proj₁ (proj₂ nu) (w₂ , lift h , w₁∼w₂))
