{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Affine from sums (B24a): if equal sums of tω give equal sums of s at
-- every size, then s = A tω + b.  The proof has the type AffineFromSums of
-- Stats.Pairs.TheoremOneStatements.
--
-- Route.  Write T v and S v for the sums of tω and s over an m-set v.
-- For m-sets x, x′ and p, q sent into the box with T p − T q = K (T x − T x′),
-- the data sets "K copies of x′, then p" and "K copies of x, then q" have
-- equal sums of tω, so K (S x − S x′) = S p − S q and ∣S x − S x′∣ ≤ 2B/K.
-- Such p, q exist if x and x′ are close enough, so S is uniformly
-- continuous in T.  Then contains⇒affine (Stats.Pairs.Affine), with the
-- m-sets as the data: a chain of m-sets changes one datum at a time.  The
-- constant set (x , … , x) then gives m s x = m A tω x + b′ for every x.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AffineFromSums (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; s≤s)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
import Relation.Binary.Construct.Closure.ReflexiveTransitive as Star

open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁))
  using (Sg; _≃_; _+S_; _*S_; -S_; 0S; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong; -S-cong; *S-cong)
open SgLinAlg signedRing using (Vec; Mat; _≈V_; _·_)
open ExpFamAlg signedRing using (sumV; ·-sumV)
open SignedOrderTotal lem₁ using (_<S_)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (≤-respˡ-≈; ≤-respʳ-≈; -‿inverseʳ; +-identityˡ; +-identityʳ; +-assoc)
  renaming (_≤_ to _≤F_)
open import Data.Real.Abstract.Field.Properties F using (-‿involutive)
open import Data.Real.Abstract.Archimedean F using (fromℕ; fromℕ-zero; fromℕ-suc)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣-cong; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; _:*_; :-_; _:=_; con)
open import Data.Integer.Base using (+_)

open import UAT.Pairs.SumsArithmetic F L
  using (times-cancel; gap; step; fits; point; point-∈; apart; crossing; moved; total; total-shrink)

open import Stats.Pairs.Affine lem₁
  using (InBox; ContainsBox; ContinuousOn; PairSums; JoinedToBox; ChainConnected; Near; contains⇒affine)
open import Stats.Pairs.MarginalStatements lem₁ using (SumsDetermine)
open import Stats.Pairs.TheoremOneStatements lem₁ using (AffineFromSums)
open import Stats.Pairs.TupleStatements lem₁ using (tuple-sum)

private
  in-resp : ∀ {y z a b : Sg} → y ≃ z → y ∈[ a , b ] → z ∈[ a , b ]
  in-resp e (mk∈ lower upper) = mk∈ (≤-respʳ-≈ e lower) (≤-respˡ-≈ e upper)

------------------------------------------------------------------------
-- A constant data set

private
  sum-constant : ∀ {n} m (w : Vec n) i → sumV (λ (_ : Fin m) → w) i ≃ fromℕ m *S w i
  sum-constant zero    w i = ≃-sym (≃-trans (*S-cong fromℕ-zero ≃-refl) (solve 1 (λ x → con (+ 0) :* x := con (+ 0)) ≃-refl (w i)))
  sum-constant (suc m) w i = ≃-trans (+S-cong ≃-refl (sum-constant m w i))
    (≃-trans (solve 2 (λ k x → x :+ k :* x := (con (+ 1) :+ (con (+ 0) :+ k)) :* x) ≃-refl (fromℕ m) (w i))
      (*S-cong (≃-sym (≃-trans (fromℕ-suc m) (+S-cong ≃-refl (≃-sym (+-identityˡ _))))) ≃-refl))

------------------------------------------------------------------------
-- Data sets put together

module _ {e} {D : Set e} where

  cons : ∀ {k} → D → (Fin k → D) → Fin (suc k) → D
  cons a f zero    = a
  cons a f (suc i) = f i

  append : ∀ {m n} → (Fin m → D) → (Fin n → D) → Fin (m + n) → D
  append {zero}  f g i       = g i
  append {suc m} f g zero    = f zero
  append {suc m} f g (suc i) = append (λ i → f (suc i)) g i

  size : ℕ → ℕ → ℕ
  size m zero    = m
  size m (suc K) = m + size m K

  -- K copies of f, then p
  copies : ∀ {m} K → (Fin m → D) → (Fin m → D) → Fin (size m K) → D
  copies zero    f p = p
  copies (suc K) f p = append f (copies K f p)

  module _ {n} (t : D → Vec n) where

    sum-append : ∀ {m k} (f : Fin m → D) (g : Fin k → D) i →
      sumV (λ a → t (append f g a)) i ≃ sumV (λ a → t (f a)) i +S sumV (λ a → t (g a)) i
    sum-append {zero}  f g i = ≃-sym (+-identityˡ _)
    sum-append {suc m} f g i = ≃-trans (+S-cong ≃-refl (sum-append (λ a → f (suc a)) g i)) (≃-sym (+-assoc _ _ _))

    sum-copies : ∀ {m} K (f p : Fin m → D) i →
      sumV (λ a → t (copies K f p a)) i ≃ (fromℕ K *S sumV (λ a → t (f a)) i) +S sumV (λ a → t (p a)) i
    sum-copies zero    f p i = ≃-sym (≃-trans (+S-cong (*S-cong fromℕ-zero ≃-refl) ≃-refl)
      (solve 2 (λ x y → con (+ 0) :* x :+ y := y) ≃-refl _ _))
    sum-copies (suc K) f p i = ≃-trans (sum-append f (copies K f p) i)
      (≃-trans (+S-cong ≃-refl (sum-copies K f p i))
      (≃-trans (solve 3 (λ k x y → x :+ (k :* x :+ y) := (con (+ 1) :+ (con (+ 0) :+ k)) :* x :+ y) ≃-refl (fromℕ K)
                  (sumV (λ a → t (f a)) i) (sumV (λ a → t (p a)) i))
        (+S-cong (*S-cong (≃-sym (≃-trans (fromℕ-suc K) (+S-cong ≃-refl (≃-sym (+-identityˡ _))))) ≃-refl) ≃-refl)))

------------------------------------------------------------------------
-- The theorem

module _ {e} {D : Set e} {n j : ℕ} (m′ : ℕ) (tω : D → Vec n) (s : D → Vec j)
  (l u : Vec n) (l<u : ∀ i → l i <S u i) (box : ContainsBox (tuple-sum (suc m′) tω) l u)
  (conn : ChainConnected tω) (sums : SumsDetermine tω s) (B : ℕ)
  (bounded : ∀ (v : Fin (suc m′) → D) → InBox l u (tuple-sum (suc m′) tω v) →
     ∀ i → ∣ tuple-sum (suc m′) s v i ∣ ≤F fromℕ B) where

  private
    m = suc m′

    T : (Fin m → D) → Vec n
    T = tuple-sum m tω

    U : (Fin m → D) → Vec j
    U = tuple-sum m s

    open ContainsBox box

    -- the modulus of U in T
    module Modulus (k₀ : ℕ) where

      k = proj₁ (gap B k₀)
      K = fromℕ (suc k)

      ω : ℕ
      ω = total (λ i → proj₁ (fits isArchimedean (l<u i) k))

      close⇒close : ∀ x x′ → (∀ i → ∣ T x i +S -S T x′ i ∣ ≤F 1/[1+ ω ]) →
        ∀ a → ∣ U x a +S -S U x′ a ∣ ≤F 1/[1+ k₀ ]
      close⇒close x x′ close a = proj₂ (gap B k₀) (U x a +S -S U x′ a) (U p a) (U q a)
        (moved K (U x′ a) (U x a) (U p a) (U q a) equal) (bounded p p∈ a) (bounded q q∈ a)
        where
        δ ev : Vec n
        δ i = T x i +S -S T x′ i
        ev i = K *S δ i

        width : ∀ i → (ev i ≤F (u i +S -S l i)) × ((-S ev i) ≤F (u i +S -S l i))
        width i = proj₂ (fits isArchimedean (l<u i) k) (δ i)
          (total-shrink (λ i → proj₁ (fits isArchimedean (l<u i) k)) i (close i))

        yp yq : Vec n
        yp i = point (l i) (u i) (ev i)
        yq i = point (l i) (u i) (-S ev i)

        yp∈ : InBox l u yp
        yp∈ i = point-∈ (proj₁ (width i)) (proj₂ (width i))

        yq∈ : InBox l u yq
        yq∈ i = point-∈ (proj₂ (width i)) (≤-respˡ-≈ (≃-sym (-‿involutive (ev i))) (proj₁ (width i)))

        p q : Fin m → D
        p = section yp
        q = section yq

        p∈ : InBox l u (T p)
        p∈ i = in-resp (≃-sym (attains yp yp∈ i)) (yp∈ i)

        q∈ : InBox l u (T q)
        q∈ i = in-resp (≃-sym (attains yq yq∈ i)) (yq∈ i)

        same : sumV (λ a → tω (copies (suc k) x′ p a)) ≈V sumV (λ a → tω (copies (suc k) x q a))
        same i = ≃-trans (sum-copies tω (suc k) x′ p i)
          (≃-trans (crossing K (T x′ i) (T x i) (T p i) (T q i)
              (≃-trans (+S-cong (attains yp yp∈ i) (-S-cong (attains yq yq∈ i))) (apart (l i) (u i) (ev i))))
            (≃-sym (sum-copies tω (suc k) x q i)))

        equal : (K *S U x′ a) +S U p a ≃ (K *S U x a) +S U q a
        equal = ≃-trans (≃-sym (sum-copies s (suc k) x′ p a))
          (≃-trans (sums _ (copies (suc k) x′ p) (copies (suc k) x q) same a) (sum-copies s (suc k) x q a))

    continuous : ContinuousOn T l u U (λ k₀ → Modulus.ω k₀)
    continuous k₀ x x′ _ _ close = Modulus.close⇒close k₀ x x′ close

    pairs : PairSums T U
    pairs x₁ x₂ x₁′ x₂′ same a = ≃-trans (≃-sym (sum-append s x₁ x₂ a))
      (≃-trans (sums _ (append x₁ x₂) (append x₁′ x₂′) (λ i →
          ≃-trans (sum-append tω x₁ x₂ i) (≃-trans (same i) (≃-sym (sum-append tω x₁′ x₂′ i)))) a)
        (sum-append s x₁′ x₂′ a))

    -- one datum of an m-set is changed at a time
    fine : ℕ
    fine = total (λ i → proj₁ (step isArchimedean (l<u i)))

    short : ∀ i {z} → z ≤F 1/[1+ fine ] → z ≤F (u i +S -S l i)
    short i h = IsOrderedHeytingField.≤-trans F
      (total-shrink (λ i → proj₁ (step isArchimedean (l<u i))) i h) (proj₂ (step isArchimedean (l<u i)))

    nothing-moved : ∀ i {a b : Sg} → a ≃ b → ∣ a +S -S b ∣ ≤F (u i +S -S l i)
    nothing-moved i {a} {b} eq = short i (≈0⇒∣∣≤ (≃-trans (+S-cong eq ≃-refl) (-‿inverseʳ b)) (0≤1/[1+] fine))

    w : Vec n
    w i = u i +S -S l i

    join : ∀ k (f g : Fin k → D) → Σ[ f′ ∈ (Fin k → D) ]
      ((∀ i → sumV (λ a → tω (f′ a)) i ≃ sumV (λ a → tω (g a)) i) ×
       Star (λ x y → ∀ i → ∣ sumV (λ a → tω (x a)) i +S -S sumV (λ a → tω (y a)) i ∣ ≤F w i) f f′)
    join zero    f g = f , (λ i → ≃-refl) , ε
    join (suc k) f g = cons (g zero) (proj₁ rest) , (λ i → +S-cong ≃-refl (proj₁ (proj₂ rest) i)) ,
      (start ◅ (first ◅◅ others))
      where
      tf tg : Fin k → D
      tf a = f (suc a)
      tg a = g (suc a)

      rest = join k tf tg

      start : ∀ i → ∣ sumV (λ a → tω (f a)) i +S -S sumV (λ a → tω (cons (f zero) tf a)) i ∣ ≤F w i
      start i = nothing-moved i ≃-refl

      first = Star.gmap (λ d → cons d tf) (λ {y} {y′} near i →
          ≤-respˡ-≈ (∣∣-cong (≃-sym (solve 3 (λ a b c → (a :+ c) :+ (:- (b :+ c)) := a :+ (:- b)) ≃-refl
                        (tω y i) (tω y′ i) (sumV (λ a → tω (tf a)) i))))
            (short i (near i)))
        (conn fine (f zero) (g zero))

      others = Star.gmap (cons (g zero)) (λ {x} {y} near i →
          ≤-respˡ-≈ (∣∣-cong (≃-sym (solve 3 (λ a b c → (c :+ a) :+ (:- (c :+ b)) := a :+ (:- b)) ≃-refl
                        (sumV (λ a → tω (x a)) i) (sumV (λ a → tω (y a)) i) (tω (g zero) i))))
            (near i))
        (proj₂ (proj₂ rest))

    corner : InBox l u l
    corner i = mk∈ (IsOrderedHeytingField.≤-refl F) (IsOrderedHeytingField.<⇒≤ F (l<u i))

    centre : Fin m → D
    centre = section l

    joined : JoinedToBox T l u
    joined x = proj₁ there ,
      (λ i → in-resp (≃-sym (≃-trans (proj₁ (proj₂ there) i) (attains l corner i))) (corner i)) ,
      proj₂ (proj₂ there)
      where there = join m x centre

    x₀ : D
    x₀ = centre zero

  affine-from-sums : Σ[ W ∈ Mat j n ] Σ[ b ∈ Vec j ] (∀ x → s x ≈V (λ a → (W a · tω x) +S b a))
  affine-from-sums = W , (λ a → s x₀ a +S -S (W a · tω x₀)) , per-datum
    where
    found = contains⇒affine T l<u box joined U continuous pairs
    W = proj₁ found
    b′ = proj₁ (proj₂ found)

    rest : D → Vec j
    rest x a = s x a +S -S (W a · tω x)

    times : ∀ x a → fromℕ m *S rest x a ≃ b′ a
    times x a = ≃-trans
      (solve 3 (λ k y z → k :* (y :+ (:- z)) := k :* y :+ (:- (k :* z))) ≃-refl (fromℕ m) (s x a) (W a · tω x))
      (≃-trans (+S-cong at-constant ≃-refl)
        (solve 2 (λ y c → (y :+ c) :+ (:- y) := c) ≃-refl (fromℕ m *S (W a · tω x)) (b′ a)))
      where
      v : Fin m → D
      v _ = x

      linear : W a · T v ≃ fromℕ m *S (W a · tω x)
      linear = ≃-trans (·-sumV (W a) (λ (_ : Fin m) → tω x)) (sum-constant m (λ (_ : Fin 1) → W a · tω x) zero)

      at-constant : fromℕ m *S s x a ≃ (fromℕ m *S (W a · tω x)) +S b′ a
      at-constant = ≃-trans (≃-sym (sum-constant m (s x) a))
        (≃-trans (proj₂ (proj₂ found) v a) (+S-cong linear ≃-refl))

    per-datum : ∀ x → s x ≈V (λ a → (W a · tω x) +S (s x₀ a +S -S (W a · tω x₀)))
    per-datum x a = ≃-trans (solve 2 (λ y z → y := z :+ (y :+ (:- z))) ≃-refl (s x a) (W a · tω x))
      (+S-cong ≃-refl (times-cancel m′ (≃-trans (times x a) (≃-sym (times x₀ a)))))

module _ {e} {D : Set e} {n j : ℕ} (m : ℕ) (tω : D → Vec n) (s : D → Vec j) where

  abstract
    affine-from-sums-statement : AffineFromSums m tω s
    affine-from-sums-statement = go m
      where
      go : ∀ m → AffineFromSums m tω s
      go zero    ()
      go (suc m′) _ (l , u , l<u , box) conn sums (B , bounded) =
        affine-from-sums m′ tω s l u l<u box conn sums B bounded
