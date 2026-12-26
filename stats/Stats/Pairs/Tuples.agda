{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The PAIRS theorem when the embeddings contain no box but the sums of m
-- of them do.  Each proof has the type of the same name in
-- Stats.Pairs.TupleStatements:
--
--   tuple-pairs        sufficient at one size M ≥ 2m is sufficient at every
--                      size, if the data are chain-connected
--   tuple-one-prior    the same from one proper prior
--   network-tuples     the box for a deep network, from a right inverse of
--                      its Jacobians at m interior inputs side by side
--   network-tuple-pairs   so the conclusion of tuple-pairs for a network
--
--   tuple-sums         tuple-pairs for any relation "equal sums of s" that
--                      holds at size M (also for Stats.Pairs.Marginal)
--   fold-sum           the sum of φ over the m blocks of a point is the sum
--                      map (also for Stats.Pairs.Parabola)
--
-- Route.  As joined-pairs-theorem₂ (Stats.Pairs.Theorem): for two
-- parameters take c = η(θ₀) − η(θ₁) and the statistic ⟨c, tstar⟩, and
-- the relation "equal pools of it".  Sufficiency at size M gives it for
-- that relation, and UAT.Pairs.Tuples (tuples-posterior) gives it at every
-- size.  The box of a network is that of the sum map (UAT.Pairs.Fold) of
-- the network at m inputs.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Tuples (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.List.Base using (List; []; _∷_; length; tabulate)
open import Data.List.Properties using (length-tabulate)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _+_; _*_; s≤s; z≤n) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
import Data.Vec.Base as V
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star)
import Relation.Binary.Construct.Closure.ReflexiveTransitive as Star
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; subst₂)
import Relation.Binary.PropositionalEquality.Core as ≡

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; -S_; 0S; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong)
open SgLinAlg signedRing using (Vec; _≈V_; _·_)
open ExpFamAlg signedRing using (sumV; ·-sumV)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open PosteriorContrast lem₁
  using (Δη; same⇒Δη; Δη⇒same; pairPrior; contrast⇒posterior; posterior⇒contrast)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (<⇒≤) renaming (reflexive to ≈reflexive)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Continuity F L using (network-uc)
open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Exchange.Base using (SufficientAt; pool)
open import UAT.Exchange.Box F L using () renaming (Points to Sums)
open import UAT.Net.Deep F L using (Deep)
import UAT.Pairs.Connected F L as Points
open import UAT.Pairs.Embedder F L using (CoversBox)
open import UAT.Pairs.Fold F L using (fold; shift; block)
open import UAT.Pairs.Network F L using (Interior; SumImage; sum-image)
open import UAT.Pairs.Sizes F L using (SamePool; same-posterior; same-minimal)
open import UAT.Pairs.Tuples F L using (tuples-posterior; tuples-connected)
  renaming (TupleBox to PointBox; tuple-sum to point-sum)
open import Upstream.Continuity.Box F L using (ucᴮ-resp)

open import Stats.Complete lem₁ using (signed-complete)
open import Stats.Pairs.Affine lem₁
  using (InBox; ContainsBox; ChainConnected; _≤1/_; at; from-diff; res-in; ext-in; ext-<; pool-tabulate;
         from-box⇒connected)
open import Stats.Pairs.Coordinates lem₁ using (ext; res; ext-toℕ; all-fin)
open import Stats.Pairs.Corollaries lem₁ using (one-prior)
open import Stats.Pairs.CorollaryStatements lem₁ using (EverySize)
open import Stats.Pairs.Network lem₁ using (Input; embed; inputs-from-box; inputs-continuous)
open import Stats.Pairs.TupleStatements lem₁

private
  to-tabulate : ∀ {a} {X : Set a} {n} (f : Fin n → X) → V.toList (V.tabulate f) ≡ tabulate f
  to-tabulate {n = zero}  f = refl
  to-tabulate {n = suc n} f = cong (f zero ∷_) (to-tabulate (λ i → f (suc i)))

  -- A list of n data as a family.
  family : ∀ {a} {X : Set a} n (zs : List X) → length zs ≡ n → Fin n → X
  family zero    _        _  ()
  family (suc n) []       () _
  family (suc n) (z ∷ zs) _  zero    = z
  family (suc n) (z ∷ zs) lz (suc i) = family n zs (ℕP.suc-injective lz) i

  tabulate-family : ∀ {a} {X : Set a} n (zs : List X) (lz : length zs ≡ n) → tabulate (family n zs lz) ≡ zs
  tabulate-family zero    []       _  = refl
  tabulate-family zero    (_ ∷ _)  ()
  tabulate-family (suc n) []       ()
  tabulate-family (suc n) (z ∷ zs) lz = cong (z ∷_) (tabulate-family n zs (ℕP.suc-injective lz))

------------------------------------------------------------------------
-- The theorem

module _ {e} {D : Set e} {n : ℕ} (m : ℕ) (tω : D → Vec n) where

  private
    tωᴾ : D → Point
    tωᴾ x = ext (tω x)

    -- The box and the connectedness, at points.
    module AtPoints {l u : Vec n} (l<u : ∀ i → l i <S u i) (box : ContainsBox (tuple-sum m tω) l u)
                    (conn : ChainConnected tω) where

      section : Point → V.Vec D m
      section y = V.tabulate (ContainsBox.section box (res y))

      sum-at : ∀ (f : Fin m → D) i → point-sum n tωᴾ m (V.tabulate f) (toℕ i) ≃ tuple-sum m tω f i
      sum-at f i = ≃-trans (≈reflexive (cong (λ zs → pool (Sums n) tωᴾ zs (toℕ i)) (to-tabulate f)))
                           (pool-tabulate tω tω f i)

      covers : CoversBox n 0 (point-sum n tωᴾ m) (point-sum n tωᴾ m) (ext l) (ext u)
      covers = record
        { section    = section
        ; attains    = λ y y∈ → all-fin _ (λ i → ≃-trans (sum-at (ContainsBox.section box (res y)) i)
                                               (ContainsBox.attains box (res y) (res-in y y∈) i))
        ; modulus    = λ j → j
        ; continuous = λ _ _ _ _ _ _ _ ()
        ; sufficient = λ _ _ _ _ _ _ ()
        }

      near-points : ∀ j (y y′ : D) → (∀ i → (tω y i +S -S tω y′ i) ≤1/ j) →
                    Points.Near n tωᴾ (λ _ → 1/[1+ j ]) y y′
      near-points j y y′ near = all-fin (λ i → (ext (tω y) i +S -S ext (tω y′) i) ≤1/ j)
        (λ i → from-diff (tω y) (tω y′) i 1/[1+ j ] (near i))

      connected : Points.ChainConnected n tωᴾ
      connected j x x′ = Star.map (λ {y} {y′} → near-points j y y′) (conn j x x′)

      point-box : PointBox n tωᴾ m (ext l) (ext u)
      point-box = record
        { l≤u    = λ i i<n → <⇒≤ (ext-< l<u i i<n)
        ; covers = covers
        ; joined = Points.covers-connected⇒joined n 0 (point-sum n tωᴾ m) (point-sum n tωᴾ m) isArchimedean
                     (ext l) (ext u) (ext-< l<u) covers (tuples-connected n tωᴾ m connected)
        }

  -- If equal sums of tω give equal sums of s at one size M ≥ 2m, they do so
  -- at every size.  (Also for Stats.Pairs.Marginal.)
  tuple-sums : 1 ≤ m → TupleBox m tω → ChainConnected tω → ∀ {j} (s : D → Vec j) {M} → m + m ≤ M →
    (∀ (f g : Fin M → D) → sumV (λ i → tω (f i)) ≈V sumV (λ i → tω (g i)) →
       sumV (λ i → s (f i)) ≈V sumV (λ i → s (g i))) →
    ∀ N (xs ys : Fin N → D) → sumV (λ i → tω (xs i)) ≈V sumV (λ i → tω (ys i)) →
    sumV (λ i → s (xs i)) ≈V sumV (λ i → s (ys i))
  tuple-sums 1≤m (l , u , l<u , box) conn {j} s {M} m≤M suff N xs ys equal k =
    ≃-trans (≃-sym (pool-tabulate tω s xs k)) (≃-trans
      (tuples-posterior n tωᴾ m j sᴾ _ 1≤m (ext l) (ext u) (AtPoints.point-box l<u box conn)
        (SamePool n j tωᴾ sᴾ) (same-posterior n j tωᴾ sᴾ) (same-minimal n j tωᴾ sᴾ) {M} m≤M at-M N
        (tabulate xs) (tabulate ys) (length-tabulate xs) (length-tabulate ys)
        (all-fin _ (λ i → ≃-trans (pool-tabulate tω tω xs i)
                          (≃-trans (equal i) (≃-sym (pool-tabulate tω tω ys i))))) (toℕ k) (toℕ<n k))
      (pool-tabulate tω s ys k))
    where
    sᴾ : D → Point
    sᴾ x = ext (s x)

    at-M : SufficientAt (Sums n) tωᴾ (SamePool n j tωᴾ sᴾ) M
    at-M as bs la lb same = all-fin _ pooled
      where
      f g : Fin M → D
      f = family M as la
      g = family M bs lb

      sums : sumV (λ i → tω (f i)) ≈V sumV (λ i → tω (g i))
      sums i = ≃-trans (≃-sym (pool-tabulate tω tω f i))
        (≃-trans (≈reflexive (cong (λ zs → pool (Sums n) tωᴾ zs (toℕ i)) (tabulate-family M as la)))
        (≃-trans (same (toℕ i) (toℕ<n i))
        (≃-trans (≈reflexive (cong (λ zs → pool (Sums n) tωᴾ zs (toℕ i)) (≡.sym (tabulate-family M bs lb))))
                 (pool-tabulate tω tω g i))))

      pooled : ∀ k → pool (Sums j) sᴾ as (toℕ k) ≃ pool (Sums j) sᴾ bs (toℕ k)
      pooled k = ≃-trans (≈reflexive (cong (λ zs → pool (Sums j) sᴾ zs (toℕ k)) (≡.sym (tabulate-family M as la))))
        (≃-trans (pool-tabulate tω s f k)
        (≃-trans (suff f g sums k)
        (≃-trans (≃-sym (pool-tabulate tω s g k))
                 (≈reflexive (cong (λ zs → pool (Sums j) sᴾ zs (toℕ k)) (tabulate-family M bs lb))))))

  tuple-pairs : TuplePairs m tω
  tuple-pairs 1≤m box conn {Θ} {k} η A-stat finη finA tstar {M} m≤M suff N xs ys equal =
    contrast⇒posterior {Θ} η A-stat finη finA t t′ (Δη⇒same {Θ} η A-stat finη finA t t′ contrast)
    where
    t t′ : Fin N → Vec k
    t i = tstar (xs i)
    t′ i = tstar (ys i)

    module _ (θ₀ θ₁ : _) where

      c : Vec k
      c = Δη {Θ} η A-stat finη finA θ₀ θ₁

      -- The values of ⟨c, tstar⟩, as vectors of length 1.
      along : D → Vec 1
      along x _ = c · tstar x

      along-sum : ∀ {K} (zs : Fin K → D) → sumV (λ i → along (zs i)) zero ≃ c · sumV (λ i → tstar (zs i))
      along-sum zs = ≃-sym (·-sumV c (λ i → tstar (zs i)))

      -- Sufficiency at size M, for ⟨c, tstar⟩.
      at-M : ∀ (f g : Fin M → D) → sumV (λ i → tω (f i)) ≈V sumV (λ i → tω (g i)) →
             sumV (λ i → along (f i)) ≈V sumV (λ i → along (g i))
      at-M f g sums zero = ≃-trans (along-sum f) (≃-trans
        (same⇒Δη {Θ} η A-stat finη finA (λ i → tstar (f i)) (λ i → tstar (g i))
          (posterior⇒contrast {Θ} η A-stat finη finA (λ i → tstar (f i)) (λ i → tstar (g i))
            (λ φ₀ φ₁ → suff f g sums (pairPrior {Θ} φ₀ φ₁))) θ₀ θ₁)
        (≃-sym (along-sum g)))

      contrast : c · sumV t ≃ c · sumV t′
      contrast = ≃-trans (≃-sym (along-sum xs))
        (≃-trans (tuple-sums 1≤m box conn along {M} m≤M at-M N xs ys equal zero) (along-sum ys))

  tuple-one-prior : TupleOnePrior m tω
  tuple-one-prior 1≤m box conn {Θ} η A-stat finη finA tstar {M} m≤M μ proper suff =
    tuple-pairs 1≤m box conn {Θ} η A-stat finη finA tstar {M} m≤M
      (one-prior {Θ} η A-stat finη finA tstar tω μ M proper suff)

------------------------------------------------------------------------
-- The sum of the values over the m blocks of s is the sum map.

fold-sum : ∀ {p d} (φ : Point → Point) K (g : Fin K → Vec d) (s : Point) j →
           (∀ i → g i j ≃ φ (block p (toℕ i) s) (toℕ j)) → sumV g j ≃ fold K p φ s (toℕ j)
fold-sum         φ zero    g s j h = ≃-refl
fold-sum {p} {d} φ (suc K) g s j h =
  +S-cong (h zero) (fold-sum {p} {d} φ K (λ i → g (suc i)) (shift p s) j (λ i → h (suc i)))

------------------------------------------------------------------------
-- Networks

module _ {p D d : ℕ} (N : Deep p D d) {a b : Vec p} (σ : Sg → Sg) (m : ℕ) where

  private
    φ : Point → Point
    φ = ⟦ N ⟧ᵈ⟨ σ ⟩

  network-tuples : NetworkTuples N {a} {b} σ m
  network-tuples uc x₀ inside τ slopes {R} inverse =
    res l , res u , (λ j → l<u (toℕ j) (toℕ<n j)) , record { section = data-of ; attains = attains-all }
    where
    interior : ∀ i → i <ℕ m → Interior p (ext a) (ext b) (ext (x₀ i))
    interior i i<m = all-fin _ (λ e → subst₂ _<S_ (≡.sym (ext-toℕ a e)) (≡.sym (ext-toℕ (x₀ i) e))
                                            (proj₁ (inside i i<m e)) ,
                                      subst₂ _<S_ (≡.sym (ext-toℕ (x₀ i) e)) (≡.sym (ext-toℕ b e))
                                            (proj₂ (inside i i<m e)))

    image : SumImage m p (ext a) (ext b) d φ
    image = sum-image isArchimedean signed-complete N {σ} m {ext a} {ext b} (λ i → ext (x₀ i)) interior τ slopes {R} inverse

    open SumImage image

    data-of : Vec d → Fin m → Input a b
    data-of y i = res (block p (toℕ i) (section (ext y))) ,
                  res-in (block p (toℕ i) (section (ext y))) (inputs (ext y) (toℕ i) (toℕ<n i))

    at-datum : ∀ y i j → embed φ (data-of y i) j ≃ φ (block p (toℕ i) (section (ext y))) (toℕ j)
    at-datum y i j = ucᴮ-resp isArchimedean (network-uc isArchimedean uc N (ext a) (ext b) (toℕ j) (toℕ<n j))
      (ext-in (proj₁ (data-of y i)) (proj₂ (data-of y i))) (inputs (ext y) (toℕ i) (toℕ<n i))
      (all-fin _ (λ e → at (proj₁ (data-of y i)) e))

    attains-all : ∀ y → InBox (res l) (res u) y → ∀ j → tuple-sum m (embed {a = a} {b} {d} φ) (data-of y) j ≃ y j
    attains-all y y∈ j = ≃-trans (fold-sum {p} {d} φ m (λ i → embed φ (data-of y i)) (section (ext y)) j
                                   (λ i → at-datum y i j))
      (≃-trans (attains (ext y) y-in (toℕ j) (toℕ<n j)) (at y j))
      where
      y-in : _∈ᴮ[_,_] {d} (ext y) l u
      y-in = all-fin _ (λ i → ≡.subst (λ t → t ∈[ l (toℕ i) , u (toℕ i) ]) (≡.sym (ext-toℕ y i)) (y∈ i))

  network-tuple-pairs : NetworkTuplePairs N {a} {b} σ m
  network-tuple-pairs uc 1≤m box {Θ} η A-stat finη finA tstar {M} m≤M suff =
    tuple-pairs m net 1≤m box connected {Θ} η A-stat finη finA tstar {M} m≤M suff
    where
    net : Input a b → Vec d
    net = embed ⟦ N ⟧ᵈ⟨ σ ⟩

    net-uc = network-uc isArchimedean uc N (ext a) (ext b)

    connected = from-box⇒connected net (inputs-from-box net-uc) (inputs-continuous net-uc)
