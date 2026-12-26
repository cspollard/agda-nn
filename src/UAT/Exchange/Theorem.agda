{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The exchange theorem and its companions, for pooling in any
-- commutative monoid.  Each proof has the type of the same name in
-- UAT.Exchange.Statements.
--
--   linked-theorem         Congruent d, SufficientUpTo d, LinkedAt d n
--                          give SufficientAt n
--   stably-linked-theorem  with Cancellative, StablyLinkedAt is enough
--   smaller-sizes          sufficiency at n gives it below n
--   sharp                  Linked is a posterior relation for which t is
--                          sufficient at n only if LinkedAt d n
--   invariant              an invariant of the small exchanges is
--                          constant on linked sets
--   minimal-congruent, minimal-factors
--                          what a minimal sufficient statistic gives
--   independent-data       independent data are congruent, with no
--                          statistic assumed
--   same-image             only the image of the embedder matters
--   affine-statistic       on a submonoid image the statistic is a
--                          homomorphism of the embedding times a constant
------------------------------------------------------------------------

module UAT.Exchange.Theorem where

open import Algebra.Bundles using (CommutativeMonoid; AbelianGroup)
import Algebra.Properties.CommutativeSemigroup as CommSemigroupProperties
import Algebra.Properties.AbelianGroup as AbelianGroupProperties
open import Data.List.Base using (List; []; _∷_; [_]; _++_; length; map; replicate)
open import Data.List.Properties using (length-++; length-map; length-replicate; map-++)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (m+[n∸m]≡n)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using (Level)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
import Relation.Binary.Construct.Closure.ReflexiveTransitive as Star
import Relation.Binary.PropositionalEquality.Core as ≡
open ≡ using (_≡_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsEquivalence)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

import UAT.Exchange.Base as Base
import UAT.Exchange.Chains as Chains
import UAT.Exchange.Statements as S

private
  variable
    c ℓ c′ ℓ′ x x′ r θ : Level

------------------------------------------------------------------------
-- The theorem

module _ (M : CommutativeMonoid c ℓ) {X : Set x} (t : X → CommutativeMonoid.Carrier M)
         (_~_ : Rel (List X) r) where
  open CommutativeMonoid M renaming (ε to 1ᴹ) using (Carrier; _≈_; _∙_; ∙-congʳ; ∙-congˡ)
  open Base M
  open Chains M t

  private
    step-respects : ∀ {d} → IsPosterior _~_ → Congruent _~_ d → SufficientUpTo t _~_ d →
                    ∀ {xs ys} → Step t d xs ys → xs ~ ys
    step-respects post cong suff (permute p) = IsPosterior.reorder post p
    step-respects post cong suff (exchange as bs zs len le e) =
      cong as bs zs len le (suff (length as) le as bs ≡.refl (≡.sym len) e)

    linked-respects : ∀ {d} → IsPosterior _~_ → Congruent _~_ d → SufficientUpTo t _~_ d →
                      ∀ {xs ys} → Linked t d xs ys → xs ~ ys
    linked-respects post cong suff ε = IsEquivalence.refl (IsPosterior.isEquiv post)
    linked-respects post cong suff (s ◅ l) =
      IsEquivalence.trans (IsPosterior.isEquiv post)
        (step-respects post cong suff s) (linked-respects post cong suff l)

  linked-theorem : S.LinkedTheorem M t _~_
  linked-theorem post cong suff n linked xs ys lx ly e =
    linked-respects post cong suff (linked xs ys lx ly e)

  stably-linked-theorem : S.StablyLinkedTheorem M t _~_
  stably-linked-theorem post cong cancel suff n linked xs ys lx ly e =
    cancel xs ys (proj₁ st) (≡.trans lx (≡.sym ly)) (linked-respects post cong suff (proj₂ st))
    where st = linked xs ys lx ly e

  smaller-sizes : S.SmallerSizes M t _~_
  smaller-sizes x₀ cancel {m} {n} m≤n suff xs ys lx ly e =
    cancel xs ys pad (≡.trans lx (≡.sym ly))
      (suff (xs ++ pad) (ys ++ pad) (size xs lx) (size ys ly)
        (CommutativeMonoid.trans M (pool-++ xs pad)
          (CommutativeMonoid.trans M (∙-congʳ e) (CommutativeMonoid.sym M (pool-++ ys pad)))))
    where
    pad = replicate (n ∸ m) x₀

    size : ∀ zs → length zs ≡ m → length (zs ++ pad) ≡ n
    size zs lz = ≡.trans (length-++ zs)
      (≡.trans (≡.cong₂ _+_ lz (length-replicate (n ∸ m))) (m+[n∸m]≡n m≤n))

------------------------------------------------------------------------
-- Sharpness and invariants

module _ (M : CommutativeMonoid c ℓ) {X : Set x} (t : X → CommutativeMonoid.Carrier M) where
  open CommutativeMonoid M renaming (ε to 1ᴹ) using (Carrier; _≈_; _∙_)
  open Base M
  open Chains M t

  sharp : S.Sharp M t
  sharp d =
      record
        { isEquiv = record { refl = ε ; sym = linked-sym ; trans = _◅◅_ }
        ; reorder = linked-permute
        }
    , (λ k as bs zs _ _ l → linked-++ʳ zs l)
    , (λ n n≤d xs ys lx ly e →
         ≡.subst₂ (Linked t d) (++-[] xs) (++-[] ys)
           (linked-exchange xs ys [] (≡.trans lx (≡.sym ly)) (≡.subst (_≤ d) (≡.sym lx) n≤d) e))
    , (λ n suff → suff)
    where
    ++-[] : (xs : List X) → xs ++ [] ≡ xs
    ++-[] []       = ≡.refl
    ++-[] (x ∷ xs) = ≡.cong (x ∷_) (++-[] xs)

  invariant : (N : CommutativeMonoid c′ ℓ′) (s : X → CommutativeMonoid.Carrier N) → S.Invariant M t N s
  invariant N s {d} small = along
    where
    module N = CommutativeMonoid N
    open Chains N s using () renaming (pool-++ to s-++; pool-↭ to s-↭)
    s-pool = Base.pool N s

    one : ∀ {xs ys} → Step t d xs ys → s-pool xs N.≈ s-pool ys
    one (permute p)                  = s-↭ p
    one (exchange as bs zs len le e) =
      N.trans (s-++ as zs) (N.trans (N.∙-congʳ (small as bs len le e)) (N.sym (s-++ bs zs)))

    along : ∀ {xs ys} → Linked t d xs ys → s-pool xs N.≈ s-pool ys
    along ε       = N.refl
    along (s ◅ l) = N.trans (one s) (along l)

------------------------------------------------------------------------
-- A minimal sufficient statistic

module _ (M : CommutativeMonoid c ℓ) {X : Set x} (t : X → CommutativeMonoid.Carrier M)
         (N : CommutativeMonoid c′ ℓ′) (s : X → CommutativeMonoid.Carrier N) (_~_ : Rel (List X) r) where
  private
    module N = CommutativeMonoid N
    s-pool = Base.pool N s

  open Chains N s using () renaming (pool-++ to s-++)

  minimal-congruent : S.MinimalCongruent M t N s _~_
  minimal-congruent ms = congruent , cancellative
    where
    open S.MinimalSufficient ms

    size : ∀ (as bs zs : List X) → length as ≡ length bs → length (as ++ zs) ≡ length (bs ++ zs)
    size as bs zs len = ≡.trans (length-++ as) (≡.trans (≡.cong (_+ length zs) len) (≡.sym (length-++ bs)))

    congruent : ∀ d → Base.Congruent M _~_ d
    congruent d as bs zs len _ as~bs = sufficient (as ++ zs) (bs ++ zs) (size as bs zs len)
      (N.trans (s-++ as zs) (N.trans (N.∙-congʳ (minimal as bs len as~bs)) (N.sym (s-++ bs zs))))

    cancellative : _ → Base.Cancellative M _~_
    cancellative cancel as bs zs len az~bz = sufficient as bs len
      (cancel (s-pool zs) (s-pool as) (s-pool bs)
        (N.trans (N.comm _ _)
        (N.trans (N.sym (s-++ as zs))
        (N.trans (minimal (as ++ zs) (bs ++ zs) (size as bs zs len) az~bz)
        (N.trans (s-++ bs zs) (N.comm _ _))))))

  minimal-factors : S.MinimalFactors M t N s _~_
  minimal-factors post ms suff n linked xs ys lx ly e =
    S.MinimalSufficient.minimal ms xs ys (≡.trans lx (≡.sym ly))
      (linked-theorem M t _~_ post (proj₁ (minimal-congruent ms) _) suff n linked xs ys lx ly e)

------------------------------------------------------------------------
-- Independent data

module _ (K : CommutativeMonoid c ℓ) {X : Set x} {Θ : Set θ} (L : Θ → X → CommutativeMonoid.Carrier K) where
  open CommutativeMonoid K renaming (ε to 1ᴷ)
  open Base K
  open CommSemigroupProperties commutativeSemigroup using (interchange)
  open SetoidReasoning setoid

  independent-data : S.IndependentData K L
  independent-data cancel = posterior , congruent , cancellative
    where
    P : Θ → List X → Carrier
    P θ = pool (L θ)

    P-++ : ∀ θ xs ys → P θ (xs ++ ys) ≈ (P θ xs ∙ P θ ys)
    P-++ θ = Chains.pool-++ K (L θ)

    P-↭ : ∀ θ {xs ys} → xs ↭ ys → P θ xs ≈ P θ ys
    P-↭ θ = Chains.pool-↭ K (L θ)

    Same = S.SameLikelihood K L

    -- The cross product of two sets with the same data added.
    split : ∀ θ₀ θ₁ as bs zs → (P θ₀ (as ++ zs) ∙ P θ₁ (bs ++ zs)) ≈ ((P θ₀ zs ∙ P θ₁ zs) ∙ (P θ₀ as ∙ P θ₁ bs))
    split θ₀ θ₁ as bs zs =
      trans (∙-cong (P-++ θ₀ as zs) (P-++ θ₁ bs zs))
            (trans (interchange _ _ _ _) (comm _ _))

    posterior : IsPosterior Same
    posterior = record
      { isEquiv = record
        { refl  = λ θ₀ θ₁ → comm _ _
        ; sym   = λ h θ₀ θ₁ → trans (comm _ _) (trans (sym (h θ₀ θ₁)) (comm _ _))
        ; trans = λ {as} {bs} {cs} h k θ₀ θ₁ →
            cancel (P θ₀ bs ∙ P θ₁ bs) (P θ₀ as ∙ P θ₁ cs) (P θ₁ as ∙ P θ₀ cs) (begin
              (P θ₀ bs ∙ P θ₁ bs) ∙ (P θ₀ as ∙ P θ₁ cs)  ≈⟨ ∙-congʳ (comm _ _) ⟩
              (P θ₁ bs ∙ P θ₀ bs) ∙ (P θ₀ as ∙ P θ₁ cs)  ≈⟨ interchange _ _ _ _ ⟩
              (P θ₁ bs ∙ P θ₀ as) ∙ (P θ₀ bs ∙ P θ₁ cs)  ≈⟨ ∙-cong (comm _ _) (k θ₀ θ₁) ⟩
              (P θ₀ as ∙ P θ₁ bs) ∙ (P θ₁ bs ∙ P θ₀ cs)  ≈⟨ ∙-congʳ (h θ₀ θ₁) ⟩
              (P θ₁ as ∙ P θ₀ bs) ∙ (P θ₁ bs ∙ P θ₀ cs)  ≈⟨ ∙-congʳ (comm _ _) ⟩
              (P θ₀ bs ∙ P θ₁ as) ∙ (P θ₁ bs ∙ P θ₀ cs)  ≈⟨ interchange _ _ _ _ ⟩
              (P θ₀ bs ∙ P θ₁ bs) ∙ (P θ₁ as ∙ P θ₀ cs)  ∎)
        }
      ; reorder = λ p θ₀ θ₁ →
          trans (∙-cong (P-↭ θ₀ p) (sym (P-↭ θ₁ p))) (comm _ _)
      }

    congruent : ∀ d → Congruent Same d
    congruent d as bs zs _ _ h θ₀ θ₁ = begin
      P θ₀ (as ++ zs) ∙ P θ₁ (bs ++ zs)          ≈⟨ split θ₀ θ₁ as bs zs ⟩
      (P θ₀ zs ∙ P θ₁ zs) ∙ (P θ₀ as ∙ P θ₁ bs)  ≈⟨ ∙-cong (comm _ _) (h θ₀ θ₁) ⟩
      (P θ₁ zs ∙ P θ₀ zs) ∙ (P θ₁ as ∙ P θ₀ bs)  ≈⟨ split θ₁ θ₀ as bs zs ⟨
      P θ₁ (as ++ zs) ∙ P θ₀ (bs ++ zs)          ∎

    cancellative : Cancellative Same
    cancellative as bs zs _ h θ₀ θ₁ =
      cancel (P θ₀ zs ∙ P θ₁ zs) (P θ₀ as ∙ P θ₁ bs) (P θ₁ as ∙ P θ₀ bs) (begin
        (P θ₀ zs ∙ P θ₁ zs) ∙ (P θ₀ as ∙ P θ₁ bs)  ≈⟨ split θ₀ θ₁ as bs zs ⟨
        P θ₀ (as ++ zs) ∙ P θ₁ (bs ++ zs)          ≈⟨ h θ₀ θ₁ ⟩
        P θ₁ (as ++ zs) ∙ P θ₀ (bs ++ zs)          ≈⟨ split θ₁ θ₀ as bs zs ⟩
        (P θ₁ zs ∙ P θ₀ zs) ∙ (P θ₁ as ∙ P θ₀ bs)  ≈⟨ ∙-congʳ (comm _ _) ⟩
        (P θ₀ zs ∙ P θ₁ zs) ∙ (P θ₁ as ∙ P θ₀ bs)  ∎)

------------------------------------------------------------------------
-- Only the image of the embedder matters

module _ (M : CommutativeMonoid c ℓ) {X : Set x} {X′ : Set x′}
         (t : X → CommutativeMonoid.Carrier M) (t′ : X′ → CommutativeMonoid.Carrier M) where
  open CommutativeMonoid M renaming (ε to 1ᴹ)
  open Base M

  same-image : S.SameImage M t t′
  same-image f g ft gt {d} {n} 1≤d linked′ xs ys lx ly e =
       replace xs
    ◅◅ carry (linked′ (map f xs) (map f ys) (≡.trans (length-map f xs) lx) (≡.trans (length-map f ys) ly)
                      (trans (map-f xs) (trans e (sym (map-f ys)))))
    ◅◅ Chains.linked-sym M t (replace ys)
    where
    map-f : ∀ zs → pool t′ (map f zs) ≈ pool t zs
    map-f []       = refl
    map-f (z ∷ zs) = ∙-cong (ft z) (map-f zs)

    map-g : ∀ zs → pool t (map g zs) ≈ pool t′ zs
    map-g []       = refl
    map-g (z ∷ zs) = ∙-cong (gt z) (map-g zs)

    step-g : ∀ {as bs} → Step t′ d as bs → Step t d (map g as) (map g bs)
    step-g (permute p)                  = permute (map⁺ g p)
    step-g (exchange as bs zs len le h) =
      ≡.subst₂ (Step t d) (≡.sym (map-++ g as zs)) (≡.sym (map-++ g bs zs))
        (exchange (map g as) (map g bs) (map g zs)
          (≡.trans (length-map g as) (≡.trans len (≡.sym (length-map g bs))))
          (≡.subst (_≤ d) (≡.sym (length-map g as)) le)
          (trans (map-g as) (trans h (sym (map-g bs)))))

    carry : ∀ {as bs} → Linked t′ d as bs → Linked t d (map g as) (map g bs)
    carry = Star.gmap (map g) step-g

    replace : ∀ zs → Linked t d zs (map g (map f zs))
    replace []       = ε
    replace (z ∷ zs) =
         Chains.linked-one M t zs 1≤d (sym (trans (gt (f z)) (ft z)))
      ◅◅ Chains.linked-++ˡ M t [ g (f z) ] (replace zs)

------------------------------------------------------------------------
-- The statistic is affine in the embedding

module _ (M : CommutativeMonoid c ℓ) {X : Set x} (t : X → CommutativeMonoid.Carrier M)
         (G : AbelianGroup c′ ℓ′) (s : X → AbelianGroup.Carrier G) where
  private
    module M = CommutativeMonoid M
    module G = AbelianGroup G
    s-pool = Base.pool G.commutativeMonoid s
    t-pool = Base.pool M t

  open CommSemigroupProperties G.commutativeSemigroup using (interchange)
  open AbelianGroupProperties G using (∙-cancelʳ)
  open SetoidReasoning G.setoid

  affine-statistic : S.AffineStatistic M t G s
  affine-statistic ((e , te) , closed) pair = record
    { φ      = φ
    ; b      = s e
    ; φ-cong = λ h → G.∙-congʳ (s-cong h)
    ; φ-unit = λ h → G.trans (G.∙-congʳ (s-cong (M.trans h (M.sym te)))) (G.inverseʳ (s e))
    ; φ-hom  = φ-hom
    ; affine = affine
    ; pooled = pooled
    }
    where
    b⁻¹ = s e G.⁻¹

    φ : X → G.Carrier
    φ x = s x G.∙ b⁻¹

    s-cong : ∀ {x y} → t x M.≈ t y → s x G.≈ s y
    s-cong {x} {y} h = ∙-cancelʳ (s e) (s x) (s y) (pair x e y e (M.∙-congʳ h))

    affine : ∀ x → s x G.≈ (φ x G.∙ s e)
    affine x = G.sym (G.trans (G.assoc _ _ _)
      (G.trans (G.∙-congˡ (G.inverseˡ (s e))) (G.identityʳ (s x))))

    φ-hom : ∀ {x y z} → t z M.≈ (t x M.∙ t y) → φ z G.≈ (φ x G.∙ φ y)
    φ-hom {x} {y} {z} h = begin
      s z G.∙ b⁻¹                        ≈⟨ G.∙-congˡ (G.identityˡ b⁻¹) ⟨
      s z G.∙ (G.ε G.∙ b⁻¹)              ≈⟨ G.∙-congˡ (G.∙-congʳ (G.inverseʳ (s e))) ⟨
      s z G.∙ ((s e G.∙ b⁻¹) G.∙ b⁻¹)    ≈⟨ G.∙-congˡ (G.assoc _ _ _) ⟩
      s z G.∙ (s e G.∙ (b⁻¹ G.∙ b⁻¹))    ≈⟨ G.assoc _ _ _ ⟨
      (s z G.∙ s e) G.∙ (b⁻¹ G.∙ b⁻¹)    ≈⟨ G.∙-congʳ (pair z e x y (M.trans (M.∙-cong h te) (M.identityʳ _))) ⟩
      (s x G.∙ s y) G.∙ (b⁻¹ G.∙ b⁻¹)    ≈⟨ interchange _ _ _ _ ⟩
      φ x G.∙ φ y                        ∎

    total : ∀ xs → Σ[ z ∈ X ] t z M.≈ t-pool xs
    total []       = e , te
    total (x ∷ xs) =
      proj₁ (closed x (proj₁ (total xs))) ,
      M.trans (proj₂ (closed x (proj₁ (total xs)))) (M.∙-congˡ (proj₂ (total xs)))

    pooled : ∀ xs {z} → t z M.≈ t-pool xs →
             s-pool xs G.≈ (φ z G.∙ Base.pool G.commutativeMonoid (λ _ → s e) xs)
    pooled []       h = G.sym (G.trans (G.identityʳ _)
      (G.trans (G.∙-congʳ (s-cong (M.trans h (M.sym te)))) (G.inverseʳ (s e))))
    pooled (x ∷ xs) {z} h = begin
      s x G.∙ s-pool xs                  ≈⟨ G.∙-cong (affine x) (pooled xs (proj₂ (total xs))) ⟩
      (φ x G.∙ s e) G.∙ (φ z′ G.∙ rest)  ≈⟨ interchange _ _ _ _ ⟩
      (φ x G.∙ φ z′) G.∙ (s e G.∙ rest)  ≈⟨ G.∙-congʳ (φ-hom (M.trans h (M.∙-congˡ (M.sym (proj₂ (total xs)))))) ⟨
      φ z G.∙ (s e G.∙ rest)             ∎
      where
      z′ = proj₁ (total xs)
      rest = Base.pool G.commutativeMonoid (λ _ → s e) xs
