{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The embedder half of PAIRS (UAT.Pairs.Embedder) at qbs's signed
-- values, for embedders and statistics with values in vectors
-- Fin m → Sg.  D is a type of data.
--
--   ContainsBox tω l u  every point of Πᵢ [ l i , u i ] is an embedding
--   FillsBox tω l u     and every embedding lies in that box
--   ContinuousOn, ContinuousIn   s is uniformly continuous in tω, with a
--                     modulus: on the data sent into the box, on all data
--   PairSums tω s     sums of two embeddings determine sums of two s
--   JoinedToBox, ChainConnected   connectedness of D as seen through tω,
--                     by chains of small steps (UAT.Pairs.Connected)
--   FromBox tω a b, DatumContinuous   the data are parametrised by a box,
--                     on which the embedder is uniformly continuous
--
--   contains⇒sums     ContainsBox, JoinedToBox and PairSums together:
--                     equal sums of embeddings give equal sums of s, of
--                     any length (UAT.Pairs.Sizes)
--   contains⇒affine   with ContinuousOn too: s x ≃ M · tω x + b, which is
--                     the hypothesis (Affine) of qbs's Inference.PairsTheorem
--   fills⇒joined, connected⇒joined, from-box⇒connected
--                     three ways to have JoinedToBox
--   at, to-diff, from-diff, res-in, ext-in, in-ext   distances and boxes, for
--                     vectors and for the points that extend them
--   dot-continuous, dot-continuous-on   ⟨c, s x⟩ is uniformly continuous
--                     if s is
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Affine (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.List.Base using (tabulate)
open import Data.List.Properties using (length-tabulate)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε)
import Relation.Binary.Construct.Closure.ReflexiveTransitive as Star
open import Relation.Binary.PropositionalEquality.Core using (sym; subst; subst₂)

open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Inference.PairsTheorem using (module PairsTheorem)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁))
  using (Sg; _≃_; _+S_; _*S_; -S_; 0S; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong; -S-cong; +S-comm; *S-cong)
open SgLinAlg signedRing using (Vec; Mat; _≈V_; _·_)
open ExpFamAlg signedRing using (sumV)
open SignedOrderTotal lem₁ using (_<S_)
open PairsTheorem lem₁ using (Affine)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_≤_; ≤-refl; ≤-respˡ-≈; ≤-respʳ-≈; <⇒≤; -‿inverseʳ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; mkWithin)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣-cong; ∣∣≤-lower; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)
open import Upstream.Complete F using (Within-all⇒≈)
open import UAT.Exchange.Base using (pool)
open import UAT.Exchange.Box F L using () renaming (Points to Sums)
open import UAT.Pairs.Embedder F L using (CoversBox; PairSufficient; linear-continuous)
import UAT.Pairs.Connected F L as Points
open import UAT.Pairs.Sizes F L using (pairs-to-lists)

open import Stats.Pairs.Coordinates lem₁ using (ext; res; ext-toℕ; ≡⇒≃; all-fin; Σ-ext)

------------------------------------------------------------------------
-- Statements

infix 4 _≤1/_
_≤1/_ : Sg → ℕ → Set (lsuc 0ℓ)
x ≤1/ n = ∣ x ∣ ≤ 1/[1+ n ]

InBox : ∀ {m} → Vec m → Vec m → Vec m → Set (lsuc 0ℓ)
InBox l u y = ∀ i → y i ∈[ l i , u i ]

module _ {e} {D : Set e} {m : ℕ} (tω : D → Vec m) where

  -- Every point of the box is an embedding.  What the section does off
  -- the box does not matter.
  record ContainsBox (l u : Vec m) : Set (lsuc 0ℓ ⊔ˡ e) where
    field
      section : Vec m → D
      attains : ∀ y → InBox l u y → ∀ i → tω (section y) i ≃ y i

  -- Every embedding lies in the box, and every point of the box is one.
  record FillsBox (l u : Vec m) : Set (lsuc 0ℓ ⊔ˡ e) where
    field
      in-box  : ∀ x → InBox l u (tω x)
      section : Vec m → D
      attains : ∀ y → InBox l u y → ∀ i → tω (section y) i ≃ y i

  ContinuousIn : ∀ {k} → (D → Vec k) → (ℕ → ℕ) → Set (lsuc 0ℓ ⊔ˡ e)
  ContinuousIn s ω = ∀ n x x′ → (∀ i → (tω x i +S -S tω x′ i) ≤1/ ω n) → ∀ j → (s x j +S -S s x′ j) ≤1/ n

  -- The same, asked only of data with embeddings in the box.
  ContinuousOn : (l u : Vec m) → ∀ {k} → (D → Vec k) → (ℕ → ℕ) → Set (lsuc 0ℓ ⊔ˡ e)
  ContinuousOn l u s ω = ∀ n x x′ → InBox l u (tω x) → InBox l u (tω x′) →
    (∀ i → (tω x i +S -S tω x′ i) ≤1/ ω n) → ∀ j → (s x j +S -S s x′ j) ≤1/ n

  PairSums : ∀ {k} → (D → Vec k) → Set (lsuc 0ℓ ⊔ˡ e)
  PairSums s = ∀ x₁ x₂ x₁′ x₂′ → (∀ i → tω x₁ i +S tω x₂ i ≃ tω x₁′ i +S tω x₂′ i) →
    ∀ j → s x₁ j +S s x₂ j ≃ s x₁′ j +S s x₂′ j

  -- A step from x to x′: the embeddings are within w i in coordinate i.
  Near : Vec m → D → D → Set (lsuc 0ℓ)
  Near w x x′ = ∀ i → ∣ tω x i +S -S tω x′ i ∣ ≤ w i

  -- Every datum is joined to one with its embedding in the box, by
  -- finitely many steps no longer than the box is wide.
  JoinedToBox : (l u : Vec m) → Set (lsuc 0ℓ ⊔ˡ e)
  JoinedToBox l u = ∀ x → Σ[ x′ ∈ D ] (InBox l u (tω x′) × Star (Near (λ i → u i +S -S l i)) x x′)

  -- Any two data are joined by finitely many steps of at most 1/(n+1).
  ChainConnected : Set (lsuc 0ℓ ⊔ˡ e)
  ChainConnected = ∀ n x x′ → Star (Near (λ _ → 1/[1+ n ])) x x′

  -- Every datum has the embedding of some datum z, for z in the box
  -- Πₑ [ a e , b e ].
  record FromBox {p : ℕ} (a b : Vec p) : Set (lsuc 0ℓ ⊔ˡ e) where
    field
      datum : ∀ z → InBox a b z → D
      every : ∀ x → Σ[ z ∈ Vec p ] Σ[ z∈ ∈ InBox a b z ] (∀ i → tω (datum z z∈) i ≃ tω x i)

  -- The embedding of datum z is uniformly continuous in z.  (As a
  -- field of the record it makes this module take over 100 s to check.)
  DatumContinuous : ∀ {p} {a b : Vec p} → FromBox a b → (ℕ → ℕ) → Set (lsuc 0ℓ)
  DatumContinuous {p} {a} {b} box ω = ∀ n (z z′ : Vec p) (z∈ : InBox a b z) (z′∈ : InBox a b z′) →
    (∀ i → (z i +S -S z′ i) ≤1/ ω n) → ∀ i → (tω (datum z z∈) i +S -S tω (datum z′ z′∈) i) ≤1/ n
    where open FromBox box

------------------------------------------------------------------------
-- Between vectors and points

-- At the index of i : Fin n an extended vector is the vector.
at : ∀ {n} (v : Vec n) i → ext v (toℕ i) ≃ v i
at v i = ≡⇒≃ (ext-toℕ v i)

to-diff : ∀ {n} (v w : Vec n) i q → ∣ ext v (toℕ i) +S -S ext w (toℕ i) ∣ ≤ q → ∣ v i +S -S w i ∣ ≤ q
to-diff v w i q = ≤-respˡ-≈ (∣∣-cong (+S-cong (at v i) (-S-cong (at w i))))

from-diff : ∀ {n} (v w : Vec n) i q → ∣ v i +S -S w i ∣ ≤ q → ∣ ext v (toℕ i) +S -S ext w (toℕ i) ∣ ≤ q
from-diff v w i q = ≤-respˡ-≈ (∣∣-cong (+S-cong (≃-sym (at v i)) (-S-cong (≃-sym (at w i)))))

res-in : ∀ {n} {l u : Vec n} y → (∀ i → i <ℕ n → y i ∈[ ext l i , ext u i ]) → InBox l u (res y)
res-in {l = l} {u} y y∈ i = subst₂ (λ a b → y (toℕ i) ∈[ a , b ]) (ext-toℕ l i) (ext-toℕ u i) (y∈ (toℕ i) (toℕ<n i))

ext-in : ∀ {n} {l u : Vec n} v → InBox l u v → ∀ i → i <ℕ n → ext v i ∈[ ext l i , ext u i ]
ext-in {l = l} {u} v v∈ = all-fin _ (λ i → subst₂ (λ a b → ext v (toℕ i) ∈[ a , b ])
  (sym (ext-toℕ l i)) (sym (ext-toℕ u i)) (subst (λ t → t ∈[ l i , u i ]) (sym (ext-toℕ v i)) (v∈ i)))

in-ext : ∀ {n} {l u : Vec n} v → (∀ i → i <ℕ n → ext v i ∈[ ext l i , ext u i ]) → InBox l u v
in-ext {l = l} {u} v v∈ i = subst (λ t → t ∈[ l i , u i ]) (ext-toℕ v i) (res-in {l = l} {u} (ext v) v∈ i)

ext-< : ∀ {n} {l u : Vec n} → (∀ i → l i <S u i) → ∀ i → i <ℕ n → ext l i <S ext u i
ext-< {l = l} {u} l<u = all-fin _ (λ i → subst₂ _<S_ (sym (ext-toℕ l i)) (sym (ext-toℕ u i)) (l<u i))

width : ∀ {n} (l u : Vec n) i → ext u (toℕ i) +S -S ext l (toℕ i) ≃ u i +S -S l i
width l u i = +S-cong (at u i) (-S-cong (at l i))

------------------------------------------------------------------------
-- Continuity of ⟨c, s⟩

module _ {e} {D : Set e} {m : ℕ} (tω : D → Vec m) where

  dot-continuous : ∀ {k} (s : D → Vec k) {ω} → ContinuousIn tω s ω → (c : Vec k) →
    Σ[ ω′ ∈ (ℕ → ℕ) ] ContinuousIn tω (λ x (_ : Fin 1) → c · s x) ω′
  dot-continuous {k} s {ω} cont c = proj₁ lin , λ n x x′ close _ →
    ≤-respˡ-≈ (∣∣-cong (+S-cong (dot x) (-S-cong (dot x′))))
      (proj₂ lin n x x′ (all-fin _ (λ i → from-diff (tω x) (tω x′) i 1/[1+ proj₁ lin n ] (close i))))
    where
    ext-continuous : ∀ n x x′ →
      (∀ i → i <ℕ m → ∣ ext (tω x) i +S -S ext (tω x′) i ∣ ≤ 1/[1+ ω n ]) →
      ∀ j → j <ℕ k → ∣ ext (s x) j +S -S ext (s x′) j ∣ ≤ 1/[1+ n ]
    ext-continuous n x x′ close = all-fin _ (λ j → from-diff (s x) (s x′) j 1/[1+ n ]
      (cont n x x′ (λ i → to-diff (tω x) (tω x′) i 1/[1+ ω n ] (close (toℕ i) (toℕ<n i))) j))

    lin = linear-continuous m k (λ x → ext (tω x)) (λ x → ext (s x)) isArchimedean ext-continuous (ext c)

    dot : ∀ x → (Σ[< k ] (λ j → ext c j *S ext (s x) j)) ≃ c · s x
    dot x = ≃-trans (Σ-ext (ext c) (s x)) (SgLinAlg.Σ-cong signedRing k (λ j → *S-cong (at c j) ≃-refl))

module _ {e} {D : Set e} {m : ℕ} (tω : D → Vec m) where

  -- By dot-continuous for the data sent into the box, a type of its own.
  dot-continuous-on : ∀ {l u k} (s : D → Vec k) {ω} → ContinuousOn tω l u s ω → (c : Vec k) →
    Σ[ ω′ ∈ (ℕ → ℕ) ] ContinuousOn tω l u (λ x (_ : Fin 1) → c · s x) ω′
  dot-continuous-on {l} {u} s cont c = proj₁ dot , λ n x x′ x∈ x′∈ → proj₂ dot n (x , x∈) (x′ , x′∈)
    where
    dot = dot-continuous {D = Σ[ x ∈ D ] InBox l u (tω x)} (λ x → tω (proj₁ x)) (λ x → s (proj₁ x))
            (λ n x x′ → cont n (proj₁ x) (proj₁ x′) (proj₂ x) (proj₂ x′)) c

------------------------------------------------------------------------
-- Connectedness

  fills⇒contains : ∀ {l u} → FillsBox tω l u → ContainsBox tω l u
  fills⇒contains box = record { section = section ; attains = attains }
    where open FillsBox box

  fills⇒joined : ∀ {l u} → FillsBox tω l u → JoinedToBox tω l u
  fills⇒joined box x = x , FillsBox.in-box box x , ε

  private
    tωᴾ : D → ℕ → Sg
    tωᴾ x = ext (tω x)

    from-near : ∀ {w w′} → (∀ i → w i ≃ w′ (toℕ i)) → ∀ {x x′} → Near tω w x x′ → Points.Near m tωᴾ w′ x x′
    from-near {w} e {x} {x′} near = all-fin _ (λ i → ≤-respʳ-≈ (e i) (from-diff (tω x) (tω x′) i (w i) (near i)))

    to-near : ∀ {w w′} → (∀ i → w′ (toℕ i) ≃ w i) → ∀ {x x′} → Points.Near m tωᴾ w′ x x′ → Near tω w x x′
    to-near {w′ = w′} e {x} {x′} near i =
      ≤-respʳ-≈ (e i) (to-diff (tω x) (tω x′) i (w′ (toℕ i)) (near (toℕ i) (toℕ<n i)))

  connected⇒joined : ∀ {l u} → (∀ i → l i <S u i) → ContainsBox tω l u → ChainConnected tω → JoinedToBox tω l u
  connected⇒joined {l} {u} l<u box conn x =
    proj₁ found , in-ext (tω (proj₁ found)) (proj₁ (proj₂ found)) ,
    Star.map (to-near (width l u)) (proj₂ (proj₂ found))
    where
    open ContainsBox box

    corner : InBox l u l
    corner i = mk∈ ≤-refl (<⇒≤ (l<u i))

    found = Points.connected⇒joined m tωᴾ isArchimedean (ext-< l<u) (section l)
      (ext-in (tω (section l)) (λ i → mk∈ (≤-respʳ-≈ (≃-sym (attains l corner i)) ≤-refl)
                                          (≤-respˡ-≈ (≃-sym (attains l corner i)) (<⇒≤ (l<u i)))))
      (λ n y y′ → Star.map (from-near (λ _ → ≃-refl)) (conn n y y′)) x

  from-box⇒connected : ∀ {p} {a b : Vec p} (box : FromBox tω a b) {ω} → DatumContinuous tω box ω → ChainConnected tω
  from-box⇒connected {p} {a} {b} box {ω} est n x x′ = Star.map (to-near (λ _ → ≃-refl))
    (Points.from-box⇒connected m tωᴾ isArchimedean {p} {ext a} {ext b} (record
      { datum   = λ z z∈ → datum (res z) (res-in z z∈)
      ; every   = every′
      ; modulus = ω
      ; est     = λ n z z′ z∈ z′∈ close → all-fin _ (λ i →
          from-diff (tω (datum (res z) (res-in z z∈))) (tω (datum (res z′) (res-in z′ z′∈))) i 1/[1+ n ]
            (est n (res z) (res z′) (res-in z z∈) (res-in z′ z′∈) (λ e → close (toℕ e) (toℕ<n e)) i))
      }) n x x′)
    where
    open FromBox box

    -- res (ext z) and z have the same coordinates, but without function
    -- extensionality are not equal; continuity in z identifies the
    -- embeddings of their data.
    again : ∀ z (z∈ : InBox a b z) (z̃∈ : InBox a b (res (ext z))) i → tω (datum (res (ext z)) z̃∈) i ≃ tω (datum z z∈) i
    again z z∈ z̃∈ i = Within-all⇒≈ isArchimedean (λ n → mkWithin
      (∣∣≤-lower (est n _ z z̃∈ z∈ (λ e → ≈0⇒∣∣≤ (gap e) (0≤1/[1+] (ω n))) i))
      (∣∣≤-lower (est n z _ z∈ z̃∈ (λ e → ≈0⇒∣∣≤ (gap′ e) (0≤1/[1+] (ω n))) i)))
      where
      gap : ∀ e → ext z (toℕ e) +S -S z e ≃ 0S
      gap e = ≃-trans (+S-cong (at z e) ≃-refl) (-‿inverseʳ (z e))

      gap′ : ∀ e → z e +S -S ext z (toℕ e) ≃ 0S
      gap′ e = ≃-trans (+S-cong ≃-refl (-S-cong (at z e))) (-‿inverseʳ (z e))

    every′ : ∀ x → Σ[ z ∈ (ℕ → Sg) ] Σ[ z∈ ∈ (∀ i → i <ℕ p → z i ∈[ ext a i , ext b i ]) ]
               (∀ i → i <ℕ m → tωᴾ (datum (res z) (res-in z z∈)) i ≃ tωᴾ x i)
    every′ x = ext z , ext-in z z∈ , all-fin _ (λ i →
      ≃-trans (at (tω (datum (res (ext z)) z̃∈)) i)
      (≃-trans (again z z∈ z̃∈ i) (≃-trans (proj₂ (proj₂ (every x)) i) (≃-sym (at (tω x) i)))))
      where
      z = proj₁ (every x)
      z∈ = proj₁ (proj₂ (every x))
      z̃∈ = res-in {l = a} {b} (ext z) (ext-in z z∈)

------------------------------------------------------------------------
-- Affine on all data

  -- The hypotheses, at points.
  private
    joined-points : ∀ {l u} → JoinedToBox tω l u → Points.JoinedToBox m tωᴾ (ext l) (ext u)
    joined-points {l} {u} joined x = proj₁ (joined x) ,
      ext-in (tω (proj₁ (joined x))) (proj₁ (proj₂ (joined x))) ,
      Star.map (from-near (λ i → ≃-sym (width l u i))) (proj₂ (proj₂ (joined x)))

    attains-points : ∀ {l u} (box : ContainsBox tω l u) y → (∀ i → i <ℕ m → y i ∈[ ext l i , ext u i ]) →
      ∀ i → i <ℕ m → tωᴾ (ContainsBox.section box (res y)) i ≃ y i
    attains-points box y y∈ = all-fin _ (λ i → ≃-trans (at (tω (section (res y))) i) (attains (res y) (res-in y y∈) i))
      where open ContainsBox box

    pairs-points : ∀ {k} (s : D → Vec k) → PairSums tω s → PairSufficient m k tωᴾ (λ x → ext (s x))
    pairs-points s pairs x₁ x₂ x₁′ x₂′ same = all-fin _ (λ j →
      ≃-trans (+S-cong (at (s x₁) j) (at (s x₂) j))
      (≃-trans (pairs x₁ x₂ x₁′ x₂′ (λ i →
          ≃-trans (≃-sym (+S-cong (at (tω x₁) i) (at (tω x₂) i)))
          (≃-trans (same (toℕ i) (toℕ<n i)) (+S-cong (at (tω x₁′) i) (at (tω x₂′) i)))) j)
        (≃-sym (+S-cong (at (s x₁′) j) (at (s x₂′) j)))))

    -- A pool of the list of a family is its sum.
    pool-tabulate : ∀ {k n} (s : D → Vec k) (xs : Fin n → D) j →
      pool (Sums k) (λ x → ext (s x)) (tabulate xs) (toℕ j) ≃ sumV (λ i → s (xs i)) j
    pool-tabulate {n = zero}  s xs j = ≃-refl
    pool-tabulate {n = suc n} s xs j = +S-cong (at (s (xs zero)) j) (pool-tabulate s (λ i → xs (suc i)) j)

  -- Equal sums of embeddings give equal sums of s, of any length, with
  -- no continuity (UAT.Pairs.Sizes).
  contains⇒sums : ∀ {l u} → (∀ i → l i <S u i) → ContainsBox tω l u → JoinedToBox tω l u →
    ∀ {k} (s : D → Vec k) → PairSums tω s → ∀ {N} (xs ys : Fin N → D) →
    sumV (λ i → tω (xs i)) ≈V sumV (λ i → tω (ys i)) → sumV (λ i → s (xs i)) ≈V sumV (λ i → s (ys i))
  contains⇒sums {l} {u} l<u box joined {k} s pairs {N} xs ys equal j =
    ≃-trans (≃-sym (pool-tabulate s xs j))
    (≃-trans (pairs-to-lists m k tωᴾ (λ x → ext (s x)) (ext l) (ext u) (λ i i<m → <⇒≤ (ext-< l<u i i<m))
                cov (joined-points joined) (pairs-points s pairs)
                N (tabulate xs) (tabulate ys) (length-tabulate xs) (length-tabulate ys)
                (all-fin _ (λ i → ≃-trans (pool-tabulate tω xs i)
                                  (≃-trans (equal i) (≃-sym (pool-tabulate tω ys i)))))
                (toℕ j) (toℕ<n j))
             (pool-tabulate s ys j))
    where
    -- With no statistic, CoversBox only says that tω has a section over the box.
    cov : CoversBox m 0 tωᴾ tωᴾ (ext l) (ext u)
    cov = record
      { section    = λ y → ContainsBox.section box (res y)
      ; attains    = attains-points box
      ; modulus    = λ n → n
      ; continuous = λ _ _ _ _ _ _ _ ()
      ; sufficient = λ _ _ _ _ _ _ ()
      }

  contains⇒affine : ∀ {l u} → (∀ i → l i <S u i) → ContainsBox tω l u → JoinedToBox tω l u →
    ∀ {k} (s : D → Vec k) {ω} → ContinuousOn tω l u s ω → PairSums tω s →
    Σ[ M ∈ Mat k m ] Σ[ b ∈ Vec k ] Affine s tω M b
  contains⇒affine {l} {u} l<u box joined {k} s {ω} cont pairs =
    (λ j i → proj₁ aff (toℕ j) (toℕ i)) , (λ j → β (toℕ j)) , λ x j →
    ≃-trans (≃-sym (at (s x) j)) (≃-trans (proj₂ (proj₂ aff) x (toℕ j) (toℕ<n j))
      (≃-trans (+S-cong ≃-refl (Σ-ext (proj₁ aff (toℕ j)) (tω x))) (+S-comm (β (toℕ j)) _)))
    where
    open ContainsBox box

    aff = Points.joined-affine m k tωᴾ (λ x → ext (s x)) isArchimedean (ext l) (ext u) (ext-< l<u)
      (record
        { section    = λ y → section (res y)
        ; attains    = attains-points box
        ; modulus    = ω
        ; continuous = λ n x x′ x∈ x′∈ close → all-fin _ (λ j → from-diff (s x) (s x′) j 1/[1+ n ]
            (cont n x x′ (in-ext (tω x) x∈) (in-ext (tω x′) x′∈)
              (λ i → to-diff (tω x) (tω x′) i 1/[1+ ω n ] (close (toℕ i) (toℕ<n i))) j))
        ; sufficient = pairs-points s pairs
        })
      (joined-points joined)

    β : ℕ → Sg
    β = proj₁ (proj₂ aff)
