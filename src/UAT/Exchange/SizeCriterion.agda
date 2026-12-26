{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Which training sizes are enough: the criterion.  Each proof has the
-- type of the same name in UAT.Exchange.SizeStatements.
--
--   linked-enough, stably-linked-enough, root-linked-enough
--                        if sets with equal pools are linked (stably,
--                        rootwise) by exchanges of at most N data, then
--                        N is enough for every posterior of the class
--   criterion            and only then: each of the three relations is
--                        itself a posterior of its class
--   larger-size          larger N is enough too
--   one-size             for cancelling posteriors, training at the
--                        single size N does as well as at all sizes ≤ N
--   size-one             N = 1 is enough iff the pool determines the
--                        embeddings of the data, up to order
--   independent-rooted   independent data with unique roots are rooted
------------------------------------------------------------------------

module UAT.Exchange.SizeCriterion where

open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Properties.CommutativeSemigroup as CommSemigroupProperties
open import Data.List.Base using (List; []; _∷_; [_]; _++_; length; map)
open import Data.List.Properties using (++-assoc; length-++)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; ↭-refl; ↭-sym; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional as ↭
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++⁺ˡ; ++⁺ʳ; ++-comm)
import Data.List.Relation.Binary.Permutation.Setoid as SetoidPermutation
import Data.List.Relation.Binary.Permutation.Homogeneous as Homogeneous
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-refl; *-comm)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using (Level; _⊔_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
import Relation.Binary.Construct.Closure.ReflexiveTransitive as Star
open import Relation.Binary.Core using (Rel)
import Relation.Binary.PropositionalEquality.Core as ≡
open ≡ using (_≡_)
open import Relation.Binary.Structures using (IsEquivalence)

import UAT.Exchange.Base as Base
import UAT.Exchange.Chains as Chains
import UAT.Exchange.Statements as E
import UAT.Exchange.SizeStatements as S
open import UAT.Exchange.Theorem

private
  variable
    c ℓ x r θ : Level

------------------------------------------------------------------------
-- Copies of a data set

module _ {X : Set x} where

  private
    C : ℕ → List X → List X
    C = S.copies

  copies-length : ∀ k (xs ys : List X) → length xs ≡ length ys → length (C k xs) ≡ length (C k ys)
  copies-length zero    xs ys e = ≡.refl
  copies-length (suc k) xs ys e =
    ≡.trans (length-++ xs) (≡.trans (≡.cong₂ _+_ e (copies-length k xs ys e)) (≡.sym (length-++ ys)))

  copies-+ : ∀ j k (xs : List X) → C (j + k) xs ≡ C j xs ++ C k xs
  copies-+ zero    k xs = ≡.refl
  copies-+ (suc j) k xs =
    ≡.trans (≡.cong (xs ++_) (copies-+ j k xs)) (≡.sym (++-assoc xs (C j xs) (C k xs)))

  copies-* : ∀ j k (xs : List X) → C j (C k xs) ≡ C (j * k) xs
  copies-* zero    k xs = ≡.refl
  copies-* (suc j) k xs =
    ≡.trans (≡.cong (C k xs ++_) (copies-* j k xs)) (≡.sym (copies-+ k (j * k) xs))

  private
    middle : ∀ (as bs cs ds : List X) → (as ++ bs) ++ (cs ++ ds) ↭ (as ++ cs) ++ (bs ++ ds)
    middle as bs cs ds =
      ↭-trans (↭-reflexive (++-assoc as bs (cs ++ ds)))
      (↭-trans (++⁺ˡ as (↭-trans (↭-reflexive (≡.sym (++-assoc bs cs ds)))
                 (↭-trans (++⁺ʳ ds (++-comm bs cs))
                          (↭-reflexive (++-assoc cs bs ds)))))
               (↭-reflexive (≡.sym (++-assoc as cs (bs ++ ds)))))

  copies-++ : ∀ k (xs ys : List X) → C k (xs ++ ys) ↭ C k xs ++ C k ys
  copies-++ zero    xs ys = ↭-refl
  copies-++ (suc k) xs ys =
    ↭-trans (++⁺ˡ (xs ++ ys) (copies-++ k xs ys)) (middle xs ys (C k xs) (C k ys))

------------------------------------------------------------------------
-- The criterion

module _ (M : CommutativeMonoid c ℓ) {X : Set x} (t : X → CommutativeMonoid.Carrier M) where
  open CommutativeMonoid M renaming (ε to 1ᴹ) using ()
  open Base M
  open Chains M t using (linked-permute; Stably; stably; stably-sym; stably-trans;
                         stably-++; stably-cancel)

  private
    linked-respects : (_~_ : Rel (List X) r) → S.Any M _~_ → ∀ {d} → SufficientUpTo t _~_ d →
                      ∀ {xs ys} → Linked t d xs ys → xs ~ ys
    linked-respects _~_ (post , cong) {d} suff = along
      where
      open IsEquivalence (IsPosterior.isEquiv post) renaming (refl to ~refl; trans to ~trans)

      one : ∀ {xs ys} → Step t d xs ys → xs ~ ys
      one (permute p)                  = IsPosterior.reorder post p
      one (exchange as bs zs len le e) =
        cong d as bs zs len le (suff (length as) le as bs ≡.refl (≡.sym len) e)

      along : ∀ {xs ys} → Linked t d xs ys → xs ~ ys
      along ε       = ~refl
      along (s ◅ l) = ~trans (one s) (along l)

  linked-enough : S.LinkedEnough M t
  linked-enough N ev _~_ (post , cong) suff n =
    linked-theorem M t _~_ post (cong N) suff n (λ xs ys lx ly e → ev xs ys (≡.trans lx (≡.sym ly)) e)

  stably-linked-enough : S.StablyLinkedEnough M t
  stably-linked-enough N ev _~_ ((post , cong) , canc) suff n =
    stably-linked-theorem M t _~_ post (cong N) canc suff n
      (λ xs ys lx ly e → ev xs ys (≡.trans lx (≡.sym ly)) e)

  root-linked-enough : S.RootLinkedEnough M t
  root-linked-enough N ev _~_ ((any , canc) , root) suff n xs ys lx ly e =
    root k xs ys len (canc (S.copies (suc k) xs) (S.copies (suc k) ys) zs
      (copies-length (suc k) xs ys len) (linked-respects _~_ any suff l))
    where
    len = ≡.trans lx (≡.sym ly)
    r′  = ev xs ys len e
    k   = proj₁ r′
    zs  = proj₁ (proj₂ r′)
    l   = proj₂ (proj₂ r′)

  --------------------------------------------------------------------
  -- Each relation is a posterior of its class

  private
    linked-any : ∀ d → S.Any M (Linked t d)
    linked-any d = proj₁ sh , proj₁ (proj₂ sh)
      where sh = sharp M t d

    linked-sufficient : ∀ d → SufficientUpTo t (Linked t d) d
    linked-sufficient d = proj₁ (proj₂ (proj₂ (sharp M t d)))

    stably-cancelling : ∀ d → S.Cancelling M (Stably d)
    stably-cancelling d =
        ( record
            { isEquiv = record { refl = stably ε ; sym = stably-sym ; trans = stably-trans }
            ; reorder = λ p → stably (linked-permute p)
            }
        , λ k as bs zs _ _ h → stably-++ h (stably {xs = zs} ε))
      , λ as bs zs _ h → stably-cancel zs h

    stably-copies : ∀ {d xs ys} m → Stably d xs ys → Stably d (S.copies m xs) (S.copies m ys)
    stably-copies zero    h = stably ε
    stably-copies (suc m) h = stably-++ h (stably-copies m h)

    stably-≡ : ∀ {d xs xs′ ys ys′} → xs ≡ xs′ → ys ≡ ys′ → Stably d xs ys → Stably d xs′ ys′
    stably-≡ {d} = ≡.subst₂ (Stably d)

    stably-perm : ∀ {d xs xs′ ys ys′} → xs ↭ xs′ → ys ↭ ys′ → Stably d xs ys → Stably d xs′ ys′
    stably-perm p q h =
      stably-trans (stably (linked-permute (↭-sym p))) (stably-trans h (stably (linked-permute q)))

    module _ (d : ℕ) where
      private
        R : Rel (List X) (x ⊔ ℓ)
        R = S.RootLinked M t d

        C : ℕ → List X → List X
        C = S.copies

        -- copies of copies
        more : ∀ m k {xs ys} → Stably d (C k xs) (C k ys) → Stably d (C (m * k) xs) (C (m * k) ys)
        more m k {xs} {ys} h = stably-≡ (copies-* m k xs) (copies-* m k ys) (stably-copies m h)

        root-trans : ∀ {as bs cs} → R as bs → R bs cs → R as cs
        root-trans {as} {bs} {cs} (k , p) (k′ , q) = k + k′ * suc k ,
          stably-trans (more (suc k′) (suc k) p)
            (≡.subst (λ n → Stably d (C n bs) (C n cs)) (*-comm (suc k) (suc k′))
                     (more (suc k) (suc k′) q))

        root-sym : ∀ {as bs} → R as bs → R bs as
        root-sym (k , p) = k , stably-sym p

        root-linked : ∀ {as bs} → Linked t d as bs → R as bs
        root-linked l = 0 , stably-copies 1 (stably l)

      root-rooted : S.Rooted M R
      root-rooted =
          ( ( record
                { isEquiv = record { refl = 0 , stably ε ; sym = root-sym ; trans = root-trans }
                ; reorder = λ p → root-linked (linked-permute p)
                }
            , congruent)
          , cancellative)
        , closed
        where
        congruent : ∀ e → Congruent R e
        congruent e as bs zs _ _ (k , p) = k ,
          stably-perm (↭-sym (copies-++ (suc k) as zs)) (↭-sym (copies-++ (suc k) bs zs))
                      (stably-++ p (stably {xs = C (suc k) zs} ε))

        cancellative : Cancellative R
        cancellative as bs zs _ (k , p) = k ,
          stably-cancel (C (suc k) zs) (stably-perm (copies-++ (suc k) as zs) (copies-++ (suc k) bs zs) p)

        closed : S.RootClosed M R
        closed k xs ys _ (j , p) = k + j * suc k , stably-≡ (copies-* (suc j) (suc k) xs) (copies-* (suc j) (suc k) ys) p

      root-sufficient : SufficientUpTo t R d
      root-sufficient n n≤d xs ys lx ly e = root-linked (linked-sufficient d n n≤d xs ys lx ly e)

  criterion : S.Criterion M t
  criterion N =
      ( (λ enough xs ys len e →
           enough (Linked t N) (linked-any N) (linked-sufficient N) (length xs) xs ys ≡.refl (≡.sym len) e)
      , λ ev → linked-enough N ev)
    , ( (λ enough xs ys len e →
           enough (Stably N) (stably-cancelling N) (λ n n≤N xs ys lx ly e → stably (linked-sufficient N n n≤N xs ys lx ly e))
                  (length xs) xs ys ≡.refl (≡.sym len) e)
      , λ ev → stably-linked-enough N ev)
    , ( (λ enough xs ys len e →
           enough (S.RootLinked M t N) (root-rooted N) (root-sufficient N) (length xs) xs ys ≡.refl (≡.sym len) e)
      , λ ev → root-linked-enough N ev)

  larger-size : S.LargerSize M t
  larger-size {N} {N′} N≤N′ ev xs ys len e = k , proj₁ (proj₂ r′) , Star.map grow (proj₂ (proj₂ r′))
    where
    r′ = ev xs ys len e
    k  = proj₁ r′

    grow : ∀ {as bs} → Step t N as bs → Step t N′ as bs
    grow (permute p)                   = permute p
    grow (exchange as bs zs ln le h) = exchange as bs zs ln (≤-trans le N≤N′) h

  one-size : (_~_ : Rel (List X) r) → S.OneSize M t _~_
  one-size _~_ x₀ (_ , canc) N suff n n≤N = smaller-sizes M t _~_ x₀ canc n≤N suff

  --------------------------------------------------------------------
  -- Exchanges of one datum

  size-one : S.SizeOne M t
  size-one = to , from
    where
    open CommutativeMonoid M using (Carrier; _≈_; _∙_; setoid; identityʳ; sym; trans; refl)
    open SetoidPermutation setoid using () renaming (_↭_ to _↭ₛ_)

    ≋-refl : ∀ as → Pointwise _≈_ as as
    ≋-refl []       = []
    ≋-refl (a ∷ as) = refl ∷ ≋-refl as

    ↭ₛ-refl : ∀ {as bs} → as ≡ bs → as ↭ₛ bs
    ↭ₛ-refl {as} ≡.refl = Homogeneous.refl (≋-refl as)

    step-map : ∀ {xs ys} → Step t 1 xs ys → map t xs ↭ₛ map t ys
    step-map (permute p) = of p
      where
      of : ∀ {xs ys} → xs ↭ ys → map t xs ↭ₛ map t ys
      of ↭.refl          = ↭ₛ-refl ≡.refl
      of (↭.prep z p)    = Homogeneous.prep refl (of p)
      of (↭.swap y z p)  = Homogeneous.swap refl refl (of p)
      of (↭.trans p q)   = Homogeneous.trans (of p) (of q)
    step-map (exchange [] [] zs _ _ _) = ↭ₛ-refl ≡.refl
    step-map (exchange [] (_ ∷ _) zs () _ _)
    step-map (exchange (_ ∷ _) [] zs () _ _)
    step-map (exchange (a ∷ []) (b ∷ []) zs _ _ e) =
      Homogeneous.prep (trans (sym (identityʳ (t a))) (trans e (identityʳ (t b)))) (↭ₛ-refl ≡.refl)
    step-map (exchange (_ ∷ _ ∷ _) _ _ _ (s≤s ()) _)
    step-map (exchange (_ ∷ []) (_ ∷ _ ∷ _) _ () _ _)

    linked-map : ∀ {xs ys} → Linked t 1 xs ys → map t xs ↭ₛ map t ys
    linked-map ε       = ↭ₛ-refl ≡.refl
    linked-map (s ◅ l) = Homogeneous.trans (step-map s) (linked-map l)

    Near : List X → List Carrier → Set _
    Near = Pointwise (λ z a → t z ≈ a)

    near-trans : ∀ {zs as bs} → Near zs as → Pointwise _≈_ as bs → Near zs bs
    near-trans []       []       = []
    near-trans (p ∷ ps) (q ∷ qs) = trans p q ∷ near-trans ps qs

    near-map : ∀ xs → Near xs (map t xs)
    near-map []       = []
    near-map (z ∷ xs) = refl ∷ near-map xs

    -- follow a permutation of the embeddings by a chain of the data
    follow : ∀ {as bs} → as ↭ₛ bs → ∀ xs → Near xs as → Σ[ ys ∈ List X ] Near ys bs × Linked t 1 xs ys
    follow (Homogeneous.refl p) xs n = xs , near-trans n p , ε
    follow (Homogeneous.prep e p) (z ∷ xs) (h ∷ n) =
      z ∷ proj₁ rec , trans h e ∷ proj₁ (proj₂ rec) , Chains.linked-++ˡ M t [ z ] (proj₂ (proj₂ rec))
      where rec = follow p xs n
    follow (Homogeneous.swap e f p) (y ∷ z ∷ xs) (h ∷ i ∷ n) =
      z ∷ y ∷ proj₁ rec , trans i f ∷ trans h e ∷ proj₁ (proj₂ rec) ,
      linked-permute (↭.swap y z ↭-refl) ◅◅ Chains.linked-++ˡ M t (z ∷ y ∷ []) (proj₂ (proj₂ rec))
      where rec = follow p xs n
    follow (Homogeneous.trans p q) xs n =
      proj₁ second , proj₁ (proj₂ second) , proj₂ (proj₂ first) ◅◅ proj₂ (proj₂ second)
      where
      first  = follow p xs n
      second = follow q (proj₁ first) (proj₁ (proj₂ first))

    -- equal embeddings, position by position
    replace : ∀ zs ys → Near zs (map t ys) → Linked t 1 zs ys
    replace []       []       []      = ε
    replace (z ∷ zs) (y ∷ ys) (h ∷ n) =
      Chains.linked-one M t zs ≤-refl h ◅◅ Chains.linked-++ˡ M t [ y ] (replace zs ys n)

    to : S.Everywhere M t (Linked t 1) → S.Everywhere M t (λ xs ys → map t xs ↭ₛ map t ys)
    to ev xs ys len e = linked-map (ev xs ys len e)

    from : S.Everywhere M t (λ xs ys → map t xs ↭ₛ map t ys) → S.Everywhere M t (Linked t 1)
    from ev xs ys len e = proj₂ (proj₂ f) ◅◅ replace (proj₁ f) ys (proj₁ (proj₂ f))
      where f = follow (ev xs ys len e) xs (near-map xs)

------------------------------------------------------------------------
-- Independent data with unique roots

module _ (K : CommutativeMonoid c ℓ) {X : Set x} {Θ : Set θ} (L : Θ → X → CommutativeMonoid.Carrier K) where
  open CommutativeMonoid K renaming (ε to 1ᴷ)
  open Base K
  open CommSemigroupProperties commutativeSemigroup using (interchange)

  independent-rooted : S.IndependentRooted K L
  independent-rooted cancel roots = ((posterior , congruent) , cancellative) , closed
    where
    indep        = independent-data K L cancel
    posterior    = proj₁ indep
    congruent    = proj₁ (proj₂ indep)
    cancellative = proj₂ (proj₂ indep)

    pow : ℕ → Carrier → Carrier
    pow = S.power K L

    P : Θ → List X → Carrier
    P θ = pool (L θ)

    pool-copies : ∀ θ k xs → P θ (S.copies k xs) ≈ pow k (P θ xs)
    pool-copies θ zero    xs = refl
    pool-copies θ (suc k) xs =
      trans (Chains.pool-++ K (L θ) xs (S.copies k xs)) (∙-congˡ (pool-copies θ k xs))

    pow-∙ : ∀ k a b → pow k (a ∙ b) ≈ (pow k a ∙ pow k b)
    pow-∙ zero    a b = sym (identityˡ 1ᴷ)
    pow-∙ (suc k) a b = trans (∙-congˡ (pow-∙ k a b)) (interchange _ _ _ _)

    cross : ∀ θ₀ θ₁ k xs ys →
      pow k (P θ₀ xs ∙ P θ₁ ys) ≈ (P θ₀ (S.copies k xs) ∙ P θ₁ (S.copies k ys))
    cross θ₀ θ₁ k xs ys =
      trans (pow-∙ k _ _) (sym (∙-cong (pool-copies θ₀ k xs) (pool-copies θ₁ k ys)))

    closed : S.RootClosed K (E.SameLikelihood K L)
    closed k xs ys _ h θ₀ θ₁ =
      roots k _ _ (trans (cross θ₀ θ₁ (suc k) xs ys)
                  (trans (h θ₀ θ₁) (sym (cross θ₁ θ₀ (suc k) xs ys))))
