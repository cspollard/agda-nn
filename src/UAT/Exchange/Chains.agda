{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- How pools and chains of exchanges behave under the operations on
-- lists (definitions: UAT.Exchange.Base).
--
--   pool-++, pool-↭       the pool is a homomorphism and ignores order
--   step-sym, linked-sym  exchanges can be undone
--   linked-++             chains can be run side by side
--   linked-pool           a chain does not change the pool
--   linked-replicate      equal embeddings can be swapped one at a time
--   Stably d xs ys        linked after adding the same data to both; an
--                         equivalence, compatible with ++, from which
--                         common data can be removed
--   copies m xs           m copies of the list xs
------------------------------------------------------------------------

open import Algebra.Bundles using (CommutativeMonoid)

module UAT.Exchange.Chains {c ℓ} (M : CommutativeMonoid c ℓ) {x} {X : Set x}
                           (t : X → CommutativeMonoid.Carrier M) where

open import Data.List.Base using (List; []; _∷_; [_]; _++_; length; replicate)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; refl; prep; swap; trans; ↭-refl; ↭-sym; ↭-trans; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++⁺ʳ; ++-comm; ++⁺ˡ)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; s≤s; z≤n)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Level using (_⊔_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
import Relation.Binary.Construct.Closure.ReflexiveTransitive as Star
import Relation.Binary.PropositionalEquality.Core as ≡
open ≡ using (_≡_)

open CommutativeMonoid M renaming (ε to 1ᴹ)
open import UAT.Exchange.Base M

private
  P : List X → Carrier
  P = pool t

------------------------------------------------------------------------
-- Pools

pool-++ : ∀ xs ys → P (xs ++ ys) ≈ (P xs ∙ P ys)
pool-++ []       ys = sym (identityˡ (P ys))
pool-++ (x ∷ xs) ys = trans′ (∙-congˡ (pool-++ xs ys)) (sym (assoc (t x) (P xs) (P ys)))
  where trans′ = CommutativeMonoid.trans M

pool-↭ : ∀ {xs ys} → xs ↭ ys → P xs ≈ P ys
pool-↭ refl         = CommutativeMonoid.refl M
pool-↭ (prep x p)   = ∙-congˡ (pool-↭ p)
pool-↭ (swap x y p) =
  CommutativeMonoid.trans M (sym (assoc _ _ _))
    (CommutativeMonoid.trans M (∙-cong (comm (t x) (t y)) (pool-↭ p)) (assoc _ _ _))
pool-↭ (trans p q)  = CommutativeMonoid.trans M (pool-↭ p) (pool-↭ q)

------------------------------------------------------------------------
-- Exchanges

step-sym : ∀ {d xs ys} → Step t d xs ys → Step t d ys xs
step-sym (permute p)                  = permute (↭-sym p)
step-sym (exchange as bs zs len le e) =
  exchange bs as zs (≡.sym len) (≡.subst (_≤ _) len le) (sym e)

linked-sym : ∀ {d xs ys} → Linked t d xs ys → Linked t d ys xs
linked-sym = Star.reverse step-sym

linked-permute : ∀ {d xs ys} → xs ↭ ys → Linked t d xs ys
linked-permute p = permute p ◅ ε

linked-≡ : ∀ {d xs ys} → xs ≡ ys → Linked t d xs ys
linked-≡ ≡.refl = ε

step-++ʳ : ∀ {d xs ys} ws → Step t d xs ys → Step t d (xs ++ ws) (ys ++ ws)
step-++ʳ ws (permute p)                  = permute (++⁺ʳ ws p)
step-++ʳ ws (exchange as bs zs len le e) =
  ≡.subst₂ (Step t _) (≡.sym (++-assoc as zs ws)) (≡.sym (++-assoc bs zs ws))
           (exchange as bs (zs ++ ws) len le e)

linked-++ʳ : ∀ {d xs ys} ws → Linked t d xs ys → Linked t d (xs ++ ws) (ys ++ ws)
linked-++ʳ ws = Star.gmap (_++ ws) (step-++ʳ ws)

linked-++ˡ : ∀ {d xs ys} ws → Linked t d xs ys → Linked t d (ws ++ xs) (ws ++ ys)
linked-++ˡ {xs = xs} {ys} ws l =
  linked-permute (++-comm ws xs) ◅◅ linked-++ʳ ws l ◅◅ linked-permute (++-comm ys ws)

linked-++ : ∀ {d as as′ bs bs′} → Linked t d as as′ → Linked t d bs bs′ → Linked t d (as ++ bs) (as′ ++ bs′)
linked-++ {as′ = as′} {bs = bs} l l′ = linked-++ʳ bs l ◅◅ linked-++ˡ as′ l′

-- A single exchange, at the front of a list.
linked-exchange : ∀ {d} as bs zs → length as ≡ length bs → length as ≤ d → P as ≈ P bs →
                  Linked t d (as ++ zs) (bs ++ zs)
linked-exchange as bs zs len le e = exchange as bs zs len le e ◅ ε

step-pool : ∀ {d xs ys} → Step t d xs ys → P xs ≈ P ys
step-pool (permute p)                  = pool-↭ p
step-pool (exchange as bs zs len le e) =
  CommutativeMonoid.trans M (pool-++ as zs)
    (CommutativeMonoid.trans M (∙-congʳ e) (sym (pool-++ bs zs)))

linked-pool : ∀ {d xs ys} → Linked t d xs ys → P xs ≈ P ys
linked-pool ε        = CommutativeMonoid.refl M
linked-pool (s ◅ l)  = CommutativeMonoid.trans M (step-pool s) (linked-pool l)

linked-one : ∀ {d a b} zs → 1 ≤ d → t a ≈ t b → Linked t d (a ∷ zs) (b ∷ zs)
linked-one {a = a} {b} zs 1≤d e = linked-exchange [ a ] [ b ] zs ≡.refl 1≤d (∙-congʳ e)

linked-replicate : ∀ {d a b} n → 1 ≤ d → t a ≈ t b → Linked t d (replicate n a) (replicate n b)
linked-replicate zero    1≤d e = ε
linked-replicate {a = a} {b} (suc n) 1≤d e =
  linked-one (replicate n a) 1≤d e ◅◅ linked-++ˡ [ b ] (linked-replicate n 1≤d e)

------------------------------------------------------------------------
-- Stably linked

Stably : ℕ → List X → List X → Set (x ⊔ ℓ)
Stably d xs ys = Σ[ zs ∈ List X ] Linked t d (xs ++ zs) (ys ++ zs)

private
  swap-tail : ∀ (as bs cs : List X) → as ++ (bs ++ cs) ↭ as ++ (cs ++ bs)
  swap-tail as bs cs = ++⁺ˡ as (++-comm bs cs)

  assoc↭ : ∀ (as bs cs : List X) → (as ++ bs) ++ cs ↭ as ++ (bs ++ cs)
  assoc↭ as bs cs = ↭-reflexive (++-assoc as bs cs)

stably : ∀ {d xs ys} → Linked t d xs ys → Stably d xs ys
stably {xs = xs} {ys} l = [] , linked-++ʳ [] l

stably-sym : ∀ {d xs ys} → Stably d xs ys → Stably d ys xs
stably-sym (zs , l) = zs , linked-sym l

stably-trans : ∀ {d as bs cs} → Stably d as bs → Stably d bs cs → Stably d as cs
stably-trans {as = as} {bs} {cs} (z₁ , l₁) (z₂ , l₂) = z₁ ++ z₂ ,
     linked-permute (↭-sym (assoc↭ as z₁ z₂))
  ◅◅ linked-++ʳ z₂ l₁
  ◅◅ linked-permute (↭-trans (assoc↭ bs z₁ z₂) (↭-trans (swap-tail bs z₁ z₂) (↭-sym (assoc↭ bs z₂ z₁))))
  ◅◅ linked-++ʳ z₁ l₂
  ◅◅ linked-permute (↭-trans (assoc↭ cs z₂ z₁) (swap-tail cs z₂ z₁))

-- Exchange the two middle blocks of four.
middle↭ : ∀ (as bs cs ds : List X) → (as ++ bs) ++ (cs ++ ds) ↭ (as ++ cs) ++ (bs ++ ds)
middle↭ as bs cs ds =
  ↭-trans (assoc↭ as bs (cs ++ ds))
  (↭-trans (++⁺ˡ as (↭-trans (↭-sym (assoc↭ bs cs ds))
                    (↭-trans (++⁺ʳ ds (++-comm bs cs)) (assoc↭ cs bs ds))))
           (↭-sym (assoc↭ as cs (bs ++ ds))))

stably-++ : ∀ {d as bs cs ds} → Stably d as bs → Stably d cs ds → Stably d (as ++ cs) (bs ++ ds)
stably-++ {as = as} {bs} {cs} {ds} (z₁ , l₁) (z₂ , l₂) = z₁ ++ z₂ ,
     linked-permute (middle↭ as cs z₁ z₂)
  ◅◅ linked-++ l₁ l₂
  ◅◅ linked-permute (middle↭ bs z₁ ds z₂)

stably-cancel : ∀ {d xs ys} ws → Stably d (xs ++ ws) (ys ++ ws) → Stably d xs ys
stably-cancel {xs = xs} {ys} ws (zs , l) = ws ++ zs ,
  linked-≡ (≡.sym (++-assoc xs ws zs)) ◅◅ l ◅◅ linked-≡ (++-assoc ys ws zs)

------------------------------------------------------------------------
-- Copies

copies : ℕ → List X → List X
copies zero    xs = []
copies (suc m) xs = xs ++ copies m xs

linked-copies : ∀ {d xs ys} m → Linked t d xs ys → Linked t d (copies m xs) (copies m ys)
linked-copies zero    l = ε
linked-copies (suc m) l = linked-++ l (linked-copies m l)

-- m copies of a, then m copies of xs, are m copies of a ∷ xs.
copies-∷ : ∀ m a xs → replicate m a ++ copies m xs ↭ copies m (a ∷ xs)
copies-∷ zero    a xs = ↭-refl
copies-∷ (suc m) a xs = prep a
  (↭-trans (↭-sym (assoc↭ (replicate m a) xs (copies m xs)))
  (↭-trans (++⁺ʳ (copies m xs) (++-comm (replicate m a) xs))
  (↭-trans (assoc↭ xs (replicate m a) (copies m xs))
           (++⁺ˡ xs (copies-∷ m a xs)))))

replicate-+ : ∀ m n (a : X) → replicate (m + n) a ≡ replicate m a ++ replicate n a
replicate-+ zero    n a = ≡.refl
replicate-+ (suc m) n a = ≡.cong (a ∷_) (replicate-+ m n a)
