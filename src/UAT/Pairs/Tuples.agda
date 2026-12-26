{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- When the embeddings contain no box but the sums of m of them do.  This
-- is so for an embedder with more outputs than the data have dimensions:
-- the curve (x, x²) contains no box, the sums (x + y, x² + y²) do.  Then
-- sufficiency on sets of size 2m gives it at every size.  Nothing is assumed
-- of continuity of the statistic.
--
--   tuple-sum        the sum of the embeddings of an m-tuple of data
--   TuplesLinked     if the tuple sums cover a box and every tuple is joined
--                    to it, two sets of equal size with equal pools are
--                    stably linked by exchanges of at most 2m data
--   TuplesPosterior  so for every posterior relation with a minimal
--                    sufficient sum, sufficient at one size M ≥ 2m gives
--                    every size
--   TuplesConnected  tuples are chain-connected if the data are
--
-- Route: box-linked (UAT.Exchange.Box) with the m-tuples as data.  An
-- exchange of two tuples is one of at most 2m data.  Sets whose size n is no
-- multiple of m get (m − 1) n common data first.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Tuples
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing)
open import Data.List.Base using (List; []; _∷_; _++_; length; replicate)
open import Data.List.Properties using (++-assoc; length-++; length-replicate)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; refl; prep; swap; trans; ↭-refl; ↭-trans; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++⁺; ++⁺ˡ; ++-comm)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; toList)
open import Data.Vec.Properties using (length-toList)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅◅_)
import Relation.Binary.Construct.Closure.ReflexiveTransitive as Star
import Relation.Binary.PropositionalEquality.Core as ≡
open ≡ using (_≡_)
open import Relation.Binary.Structures using (IsEquivalence)

open IsOrderedHeytingField F using (_≤_; +-cong; +-isGroup; isCommutativeRing) renaming (sym to ≈sym; refl to ≈refl)
open import Algebra.Properties.Group (record { isGroup = +-isGroup }) using (∙-cancelˡ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣∣≤-resp-≈)
open import UAT.Base F L using (Point)
open import UAT.Exchange.Base
  using (IsPosterior; SufficientAt; SufficientUpTo; StablyLinkedAt; Step; Linked; permute; exchange; pool)
open import UAT.Exchange.Box F L using (Points; box-linked)
import UAT.Exchange.Chains as Chains
open import UAT.Exchange.Statements using (MinimalSufficient)
open import UAT.Exchange.Theorem using (minimal-congruent; smaller-sizes; stably-linked-theorem)
open import UAT.Pairs.Connected F L using (Near; JoinedToBox; ChainConnected)
open import UAT.Pairs.Embedder F L using (CoversBox)

------------------------------------------------------------------------
-- Statements

module _ {e} {D : Set e} (d : ℕ) (tω : D → Point) (m : ℕ) where

  tuple-sum : Vec D m → Point
  tuple-sum v = pool (Points d) tω (toList v)

  -- The tuple sums cover the box, and every tuple is joined to it.
  record TupleBox (l u : Point) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e) where
    field
      l≤u    : ∀ i → i <ℕ d → l i ≤ u i
      covers : CoversBox d 0 tuple-sum tuple-sum l u
      joined : JoinedToBox d tuple-sum l u

  TuplesLinked : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
  TuplesLinked = 1 ≤ℕ m → ∀ l u → TupleBox l u → ∀ n → StablyLinkedAt (Points d) tω (m ℕ.+ m) n

  TuplesPosterior : ∀ k (tstar : D → Point) r → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ lsuc r)
  TuplesPosterior k tstar r = 1 ≤ℕ m → ∀ l u → TupleBox l u →
    (_~_ : Rel (List D) r) → IsPosterior (Points d) _~_ → MinimalSufficient (Points d) tω (Points k) tstar _~_ →
    ∀ {M} → (m ℕ.+ m) ≤ℕ M → SufficientAt (Points d) tω _~_ M → ∀ n → SufficientAt (Points d) tω _~_ n

  -- One datum at a time.
  TuplesConnected : Set (ℓ₃ ⊔ˡ e)
  TuplesConnected = ChainConnected d tω → ChainConnected d tuple-sum

------------------------------------------------------------------------
-- Proofs

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

module _ {e} {D : Set e} (d : ℕ) (tω : D → Point) (m : ℕ) where
  private
    module P = CommutativeMonoid (Points d)
    open Chains (Points d) tω using (pool-++)

    sums : Vec D m → Point
    sums = tuple-sum d tω m

    -- The data of a list of tuples, and their pool.
    flat : List (Vec D m) → List D
    flat []       = []
    flat (v ∷ vs) = toList v ++ flat vs

    flat-pool : ∀ vs → P._≈_ (pool (Points d) sums vs) (pool (Points d) tω (flat vs))
    flat-pool []       = P.refl
    flat-pool (v ∷ vs) = P.trans (P.∙-congˡ {sums v} (flat-pool vs)) (P.sym (pool-++ (toList v) (flat vs)))

    flat-++ : ∀ vs ws → flat (vs ++ ws) ≡ flat vs ++ flat ws
    flat-++ []       ws = ≡.refl
    flat-++ (v ∷ vs) ws = ≡.trans (≡.cong (toList v ++_) (flat-++ vs ws))
                                  (≡.sym (++-assoc (toList v) (flat vs) (flat ws)))

    flat-length : ∀ vs → length (flat vs) ≡ length vs ℕ.* m
    flat-length []       = ≡.refl
    flat-length (v ∷ vs) = ≡.trans (length-++ (toList v)) (≡.cong₂ ℕ._+_ (length-toList v) (flat-length vs))

    flat-↭ : ∀ {vs ws} → vs ↭ ws → flat vs ↭ flat ws
    flat-↭ refl         = ↭-refl
    flat-↭ (prep v p)   = ++⁺ˡ (toList v) (flat-↭ p)
    flat-↭ (swap v w p) =
      ↭-trans (↭-reflexive (≡.sym (++-assoc (toList v) (toList w) _)))
      (↭-trans (++⁺ (++-comm (toList v) (toList w)) (flat-↭ p))
               (↭-reflexive (++-assoc (toList w) (toList v) _)))
    flat-↭ (trans p q)  = ↭-trans (flat-↭ p) (flat-↭ q)

    -- An exchange of two tuples is one of at most 2m data.
    flat-step : ∀ {as bs} → Step (Points d) sums 2 as bs → Step (Points d) tω (m ℕ.+ m) (flat as) (flat bs)
    flat-step (permute p)                  = permute (flat-↭ p)
    flat-step (exchange as bs zs len le h) =
      ≡.subst₂ (Step (Points d) tω (m ℕ.+ m)) (≡.sym (flat-++ as zs)) (≡.sym (flat-++ bs zs))
        (exchange (flat as) (flat bs) (flat zs)
          (≡.trans (flat-length as) (≡.trans (≡.cong (ℕ._* m) len) (≡.sym (flat-length bs))))
          (≡.subst (_≤ℕ (m ℕ.+ m)) (≡.sym (flat-length as))
            (ℕP.≤-trans (ℕP.*-monoˡ-≤ m le) (ℕP.≤-reflexive (≡.cong (m ℕ.+_) (ℕP.+-identityʳ m)))))
          (P.trans (P.sym (flat-pool as)) (P.trans h (flat-pool bs))))

    take-vec : ∀ k {r} (zs : List D) → length zs ≡ k ℕ.+ r →
               Σ[ v ∈ Vec D k ] Σ[ rest ∈ List D ] (zs ≡ toList v ++ rest × length rest ≡ r)
    take-vec zero    zs       lz = [] , zs , ≡.refl , lz
    take-vec (suc k) []       ()
    take-vec (suc k) (z ∷ zs) lz =
      let v , rest , eq , lr = take-vec k zs (ℕP.suc-injective lz)
      in z ∷ v , rest , ≡.cong (z ∷_) eq , lr

    -- n m data cut into n tuples.
    cut : ∀ n (zs : List D) → length zs ≡ n ℕ.* m →
          Σ[ vs ∈ List (Vec D m) ] (flat vs ≡ zs × length vs ≡ n)
    cut zero    []      lz = [] , ≡.refl , ≡.refl
    cut zero    (_ ∷ _) ()
    cut (suc n) zs      lz =
      let v , rest , eq , lr = take-vec m zs lz
          vs , f , l = cut n rest lr
      in v ∷ vs , ≡.trans (≡.cong (toList v ++_) f) (≡.sym eq) , ≡.cong suc l

    -- Given a datum c, both sets are filled up to n m data.
    padded : 1 ≤ℕ m → ∀ l u → TupleBox d tω m l u → D → ∀ n → StablyLinkedAt (Points d) tω (m ℕ.+ m) n
    padded 1≤m l u box c n xs ys lx ly h = pad ++ flat zs , linked
      where
      open TupleBox box

      pad : List D
      pad = replicate (n ℕ.* m ∸ n) c

      n≤nm : n ≤ℕ n ℕ.* m
      n≤nm = ℕP.≤-trans (ℕP.≤-reflexive (≡.sym (ℕP.*-identityʳ n))) (ℕP.*-monoʳ-≤ n 1≤m)

      size : ∀ ws → length ws ≡ n → length (ws ++ pad) ≡ n ℕ.* m
      size ws lw = ≡.trans (length-++ ws)
        (≡.trans (≡.cong₂ ℕ._+_ lw (length-replicate (n ℕ.* m ∸ n))) (ℕP.m+[n∸m]≡n n≤nm))

      cx = cut n (xs ++ pad) (size xs lx)
      cy = cut n (ys ++ pad) (size ys ly)

      vx vy : List (Vec D m)
      vx = proj₁ cx
      vy = proj₁ cy

      fx : flat vx ≡ xs ++ pad
      fx = proj₁ (proj₂ cx)
      fy : flat vy ≡ ys ++ pad
      fy = proj₁ (proj₂ cy)

      same : P._≈_ (pool (Points d) sums vx) (pool (Points d) sums vy)
      same = P.trans (flat-pool vx)
        (P.trans (P.reflexive (≡.cong (pool (Points d) tω) fx))
        (P.trans (pool-++ xs pad)
        (P.trans (P.∙-congʳ {pool (Points d) tω pad} h)
        (P.trans (P.sym (pool-++ ys pad))
        (P.trans (P.reflexive (≡.cong (pool (Points d) tω) (≡.sym fy))) (P.sym (flat-pool vy)))))))

      stable = box-linked d sums l u l≤u covers joined n vx vy (proj₂ (proj₂ cx)) (proj₂ (proj₂ cy)) same

      zs : List (Vec D m)
      zs = proj₁ stable

      shape : ∀ vs ws → flat vs ≡ ws ++ pad → flat (vs ++ zs) ≡ ws ++ (pad ++ flat zs)
      shape vs ws f = ≡.trans (flat-++ vs zs) (≡.trans (≡.cong (_++ flat zs) f) (++-assoc ws pad (flat zs)))

      linked : Linked (Points d) tω (m ℕ.+ m) (xs ++ (pad ++ flat zs)) (ys ++ (pad ++ flat zs))
      linked = ≡.subst₂ (Linked (Points d) tω (m ℕ.+ m)) (shape vx xs fx) (shape vy ys fy)
        (Star.gmap flat flat-step (proj₂ stable))

  tuples-linked : TuplesLinked d tω m
  tuples-linked 1≤m l u box zero    []      []      _  _  _ = [] , ε
  tuples-linked 1≤m l u box zero    (_ ∷ _) _       () _  _
  tuples-linked 1≤m l u box zero    []      (_ ∷ _) _  () _
  tuples-linked 1≤m l u box (suc n) []      _       () _  _
  tuples-linked 1≤m l u box (suc n) (c ∷ xs) ys lx ly h = padded 1≤m l u box c (suc n) (c ∷ xs) ys lx ly h

  tuples-posterior : ∀ k (tstar : D → Point) r → TuplesPosterior d tω m k tstar r
  tuples-posterior k tstar r 1≤m l u box _~_ post ms {M} m≤M suff n =
    stably-linked-theorem (Points d) tω _~_ post (proj₁ mc (m ℕ.+ m)) cancel up-to n (tuples-linked 1≤m l u box n)
    where
    mc = minimal-congruent (Points d) tω (Points k) tstar _~_ ms

    cancel = proj₂ mc (λ x y z p i h → ∙-cancelˡ (x i) (y i) (z i) (p i h))

    -- The smaller sizes, by adding copies of one datum of the set.
    up-to : SufficientUpTo (Points d) tω _~_ (m ℕ.+ m)
    up-to zero    _  []      []      _  _  _ = IsEquivalence.refl (IsPosterior.isEquiv post)
    up-to zero    _  (_ ∷ _) _       () _  _
    up-to zero    _  []      (_ ∷ _) _  () _
    up-to (suc j) _  []      _       () _  _
    up-to (suc j) le (x ∷ xs) ys lx ly eq =
      smaller-sizes (Points d) tω _~_ x cancel (ℕP.≤-trans le m≤M) suff (x ∷ xs) ys lx ly eq

  tuples-connected : TuplesConnected d tω m
  tuples-connected conn n = walk m
    where
    near : ∀ k → Vec D k → Vec D k → Set ℓ₃
    near k = Near d (λ v → pool (Points d) tω (toList v)) (λ _ → 1/[1+ n ])

    walk : ∀ k (v w : Vec D k) → Star (near k) v w
    walk zero    []      []      = ε
    walk (suc k) (x ∷ v) (y ∷ w) =
         Star.gmap (_∷ v) (λ {x} {x′} h i i<d →
           ∣∣≤-resp-≈ (≈sym (solve 3 (λ a b s → (a :+ s) :- (b :+ s) := a :- b) ≈refl
             (tω x i) (tω x′ i) (pool (Points d) tω (toList v) i))) (h i i<d)) (conn n x y)
      ◅◅ Star.gmap (y ∷_) (λ {v} {v′} h i i<d →
           ∣∣≤-resp-≈ (≈sym (solve 3 (λ a s t → (a :+ s) :- (a :+ t) := s :- t) ≈refl
             (tω y i) (pool (Points d) tω (toList v) i) (pool (Points d) tω (toList v′) i))) (h i i<d)) (walk k v w)
