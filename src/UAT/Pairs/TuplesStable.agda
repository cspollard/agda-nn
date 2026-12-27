{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Approximate PAIRS for training sets of size M ≥ 2m (UAT.md,
-- "Approximation quality under PAIRS training", step B6), in scalar
-- form.  Needed when the embeddings contain no box but the sums of m of
-- them do.
--
-- D is a type of data with no structure, tω : D → Aᵏ the embedder with
-- k = 1 + d′ outputs, f : D → A a scalar function (later a
-- log-likelihood ratio), and m = 1 + m′.  A tuple v is m data; its
-- embedding is the sum tuple-sum v and its value the sum tuple-value v
-- of f.
--
-- Hypotheses of the theorems:
--   * the tuple sums fill a box l < u, with a section;
--   * tuple-value is bounded on the tuples whose sum lies in the box;
--   * every tuple is joined to the box by steps of at most its widths;
--   * data sets of size M ≥ 2m with equal pools have sums of f within δ.
--
--   tuple-transfer   the step from the constant tuple to x, for any
--                    presentation of the tuple problem
--   TupleDefect      then pairs of tuples have defect δ
--   TupleJoined      f is within ((2k − 1) + j (4k − 1)) δ / m of
--                    a + ⟨ w , tω x ⟩ at every datum x, where j is the
--                    number of steps from the constant tuple (x , … , x)
--   TupleStable      so within ((2k − 1) + J (4k − 1)) δ / m at every
--                    datum, if J bounds these numbers
--   TupleEverySize   and the defect at every size N is at most twice N
--                    times that
--   HeadDefectAt     a head within η on all sets of size M gives the
--                    defect 2η at size M
--
-- a and w are explicit: the intercept and slope of the tuple problem
-- (UAT.Pairs.StableStatements), the intercept divided by m.  Only the
-- chains from the constant tuples enter the constant.
--
-- Route.  Sets of size 2m are filled up to size M with copies of one
-- datum, which changes no difference of sums.  Then the existing theorem
-- (joined-stable, UAT.Pairs.StableChain) applies with the tuples as data.
-- At the constant tuple its residual is m times the residual at x.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.TuplesStable
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; _++_; length; replicate)
open import Data.List.Properties using (length-++; length-replicate)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; toList) renaming (replicate to constant)
open import Data.Vec.Properties using (length-toList)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-zero; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-resp-≈; ∣∣-cong; ∣-∣-tri; ∣x-y∣≈∣y-x∣; ∣x*y∣≈∣x∣*∣y∣; 0≤⇒∣x∣≈x)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ-cong<; Σ-*ˡ; Σ-split)

open import UAT.Base F L using (Point)
open import UAT.Exchange.Base using (pool)
open import UAT.Exchange.Box F L using (Points)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.StableStatements F L
open import UAT.Pairs.StableBox F L using (0≤η)
open import UAT.Pairs.StableChain F L using (joined-stable)
open import UAT.Pairs.StableDefect F L using (affine-defect)
open import UAT.Pairs.Tuples F L using (tuple-sum)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Statements

-- The sum of g over a list, and over a tuple.
sum : ∀ {e} {D : Set e} → (D → A) → List D → A
sum g []       = 0#
sum g (x ∷ xs) = g x + sum g xs

tuple-value : ∀ {e} {D : Set e} {m} → (D → A) → Vec D m → A
tuple-value g v = sum g (toList v)

module _ (d′ : ℕ) where

  -- ((2k − 1) + J (4k − 1)) δ, and that divided by m = 1 + m′.
  chainEps : ℕ → A → A
  chainEps J δ = fromℕ ((2 ℕ.* d′ ℕ.+ 1) ℕ.+ J ℕ.* (4 ℕ.* d′ ℕ.+ 3)) * δ

  tupleEps : (m′ J : ℕ) → A → A
  tupleEps m′ J δ = chainEps J δ * 1/[1+ m′ ]

  module _ {e} {D : Set e} (tω : D → Point) (f : D → A) (m′ : ℕ) where

    private
      d m : ℕ
      d = suc d′
      m = suc m′

      tsum : Vec D m → Point
      tsum = tuple-sum d tω m

      tval : Vec D m → A
      tval = tuple-value f

    TupleDefect : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
    TupleDefect = ∀ M δ → (m ℕ.+ m) ≤ℕ M → Defect d tω f M δ → Defect d tsum tval 2 δ

    -- A head within η of the sum of f on every set of size M.
    record HeadAt (M : ℕ) (η : A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e) where
      field
        head       : Point → A
        head-resp  : ∀ z z′ → (∀ i → i <ℕ d → z i ≈ z′ i) → head z ≈ head z′
        head-close : ∀ (xs : ℕ → D) →
          ∣ (Σ[< M ] (λ n → f (xs n))) - head (λ i → Σ[< M ] (λ n → tω (xs n) i)) ∣ ≤ η

    HeadDefectAt : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
    HeadDefectAt = ∀ M η → HeadAt M η → Defect d tω f M (η + η)

    module _ (l u : Point) (l<u : ∀ i → i <ℕ d → l i < u i) (fill : Filled d′ tsum tval l u) where

      single-intercept : A
      single-intercept = intercept d′ tsum tval l u l<u fill * 1/[1+ m′ ]

      single-slope : Point
      single-slope = slope d′ tsum tval l u l<u fill

      -- The number of steps from the constant tuple at x.
      steps-at : JoinedToBox d tsum l u → D → ℕ
      steps-at joined x = steps (proj₂ (proj₂ (joined (constant m x))))

      -- What all the conclusions assume.
      record Hypotheses (M : ℕ) (δ : A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e) where
        field
          large   : (m ℕ.+ m) ≤ℕ M
          defect  : Defect d tω f M δ
          bounded : A
          bound   : ∀ v → InBox d′ tsum tval l u v → ∣ tval v ∣ ≤ bounded
          joined  : JoinedToBox d tsum l u

      TupleJoined : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
      TupleJoined = IsArchimedean → ∀ M δ (h : Hypotheses M δ) x →
        ∣ residual d tω f single-intercept single-slope x ∣
          ≤ tupleEps m′ (steps-at (Hypotheses.joined h) x) δ

      TupleStable : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
      TupleStable = IsArchimedean → ∀ M δ (h : Hypotheses M δ) J →
        (∀ x → steps-at (Hypotheses.joined h) x ≤ℕ J) →
        ∀ x → ∣ residual d tω f single-intercept single-slope x ∣ ≤ tupleEps m′ J δ

      TupleEverySize : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
      TupleEverySize = IsArchimedean → ∀ M δ (h : Hypotheses M δ) J →
        (∀ x → steps-at (Hypotheses.joined h) x ≤ℕ J) →
        ∀ N → Defect d tω f N (fromℕ N * (tupleEps m′ J δ + tupleEps m′ J δ))

------------------------------------------------------------------------
-- Proofs

-- With m = 1 the constant is that of UAT.Pairs.StableStatements.
tupleEps-one : ∀ d′ J δ → tupleEps d′ 0 J δ ≈ chainEps d′ J δ
tupleEps-one d′ J δ = trans (*-cong refl unit) (*-identityʳ _)
  where
  unit : 1/[1+ 0 ] ≈ 1#
  unit = trans (sym (*-identityˡ _))
    (trans (*-cong (sym (trans (+-cong refl fromℕ-zero) (+-identityʳ 1#))) refl) (1/[1+]-inverse 0))

private
  fromℕ-suc : ∀ n e → (fromℕ (suc n) * e) ≈ (e + (fromℕ n * e))
  fromℕ-suc n e = trans (distribʳ e _ (fromℕ n)) (+-cong (*-identityˡ e) refl)

private
  -- A list as a sequence, with x₀ past its end.
  nth : ∀ {e} {D : Set e} → D → List D → ℕ → D
  nth x₀ []       _       = x₀
  nth x₀ (x ∷ xs) zero    = x
  nth x₀ (x ∷ xs) (suc i) = nth x₀ xs i

module _ {e} {D : Set e} (g : D → A) where

  sum-++ : ∀ xs ys → sum g (xs ++ ys) ≈ (sum g xs + sum g ys)
  sum-++ []       ys = sym (+-identityˡ _)
  sum-++ (x ∷ xs) ys = trans (+-cong refl (sum-++ xs ys)) (sym (+-assoc _ _ _))

  -- m copies of x.
  sum-constant : ∀ m x → tuple-value g (constant m x) ≈ (fromℕ m * g x)
  sum-constant zero    x = sym (trans (*-cong fromℕ-zero refl) (zeroˡ _))
  sum-constant (suc m) x = trans (+-cong refl (sum-constant m x)) (sym (fromℕ-suc m (g x)))

  sum-nth : ∀ x₀ xs n → length xs ≡ n → (Σ[< n ] (λ i → g (nth x₀ xs i))) ≈ sum g xs
  sum-nth x₀ []       zero    _  = refl
  sum-nth x₀ []       (suc n) ()
  sum-nth x₀ (x ∷ xs) zero    ()
  sum-nth x₀ (x ∷ xs) (suc n) ln =
    trans (Σ-split (λ i → g (nth x₀ (x ∷ xs) i)) 1 n)
          (+-cong (+-identityˡ (g x)) (sum-nth x₀ xs n (ℕP.suc-injective ln)))

module _ (d′ : ℕ) {e} {D : Set e} (tω : D → Point) (f : D → A) (m′ : ℕ) where

  private
    d m : ℕ
    d = suc d′
    m = suc m′

    tsum : Vec D m → Point
    tsum = tuple-sum d tω m

    tval : Vec D m → A
    tval = tuple-value f

  pool-sum : ∀ zs i → pool (Points d) tω zs i ≈ sum (λ x → tω x i) zs
  pool-sum []       i = refl
  pool-sum (x ∷ zs) i = +-cong refl (pool-sum zs i)

  tuple-defect : TupleDefect d′ tω f m′
  tuple-defect M δ large defect X Y same = ∣∣≤-resp-≈ (sym cancelled) (defect (long X) (long Y) pools)
    where
    two : ∀ (h : ℕ → A) → (Σ[< 2 ] h) ≈ (h 0 + h 1)
    two h = +-cong (+-identityˡ (h 0)) refl

    x₀ : D
    x₀ = first (X 0)
      where
      first : Vec D m → D
      first (x ∷ _) = x

    rest : ℕ
    rest = M ∸ (m ℕ.+ m)

    pad : List D
    pad = replicate rest x₀

    list : (ℕ → Vec D m) → List D
    list Z = (toList (Z 0) ++ toList (Z 1)) ++ pad

    long : (ℕ → Vec D m) → ℕ → D
    long Z = nth x₀ (list Z)

    size : ∀ Z → length (list Z) ≡ M
    size Z = ≡.trans (length-++ (toList (Z 0) ++ toList (Z 1)))
      (≡.trans (≡.cong₂ ℕ._+_ (≡.trans (length-++ (toList (Z 0)))
                                  (≡.cong₂ ℕ._+_ (length-toList (Z 0)) (length-toList (Z 1))))
                           (length-replicate rest))
               (ℕP.m+[n∸m]≡n large))

    split : ∀ (g : D → A) Z → (Σ[< M ] (λ n → g (long Z n))) ≈
            ((Σ[< 2 ] (λ n → tuple-value g (Z n))) + sum g pad)
    split g Z =
      trans (sum-nth g x₀ (list Z) M (size Z))
      (trans (sum-++ g (toList (Z 0) ++ toList (Z 1)) pad)
             (+-cong (trans (sum-++ g (toList (Z 0)) (toList (Z 1))) (sym (two (λ n → tuple-value g (Z n))))) refl))

    pools : ∀ i → i <ℕ d → (Σ[< M ] (λ n → tω (long X n) i)) ≈ (Σ[< M ] (λ n → tω (long Y n) i))
    pools i i<d = trans (split (λ x → tω x i) X)
      (trans (+-cong (trans (two (λ n → tuple-value (λ x → tω x i) (X n)))
                     (trans (+-cong (sym (pool-sum (toList (X 0)) i)) (sym (pool-sum (toList (X 1)) i)))
                     (trans (sym (two (λ n → tsum (X n) i)))
                     (trans (same i i<d)
                     (trans (two (λ n → tsum (Y n) i))
                     (trans (+-cong (pool-sum (toList (Y 0)) i) (pool-sum (toList (Y 1)) i))
                            (sym (two (λ n → tuple-value (λ x → tω x i) (Y n))))))))))
                     refl)
             (sym (split (λ x → tω x i) Y)))

    cancelled : ((Σ[< 2 ] (λ n → tval (X n))) - (Σ[< 2 ] (λ n → tval (Y n)))) ≈
                ((Σ[< M ] (λ n → f (long X n))) - (Σ[< M ] (λ n → f (long Y n))))
    cancelled = sym (trans (+-cong (split f X) (-‿cong (split f Y)))
      (solve 3 (λ p q c → (p :+ c) :- (q :+ c) := p :- q) refl
             (Σ[< 2 ] (λ n → tval (X n))) (Σ[< 2 ] (λ n → tval (Y n))) (sum f pad)))

  head-defect-at : HeadDefectAt d′ tω f m′
  head-defect-at M η trained xs ys equal = ∣-∣-tri close-x close-y
    where
    open HeadAt trained

    z : (ℕ → D) → Point
    z w i = Σ[< M ] (λ n → tω (w n) i)

    close-x : ∣ (Σ[< M ] (λ n → f (xs n))) - head (z xs) ∣ ≤ η
    close-x = head-close xs

    close-y : ∣ head (z xs) - (Σ[< M ] (λ n → f (ys n))) ∣ ≤ η
    close-y = ∣∣≤-resp-≈ (+-cong (head-resp (z ys) (z xs) (λ i i<d → sym (equal i i<d))) refl)
      (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (Σ[< M ] (λ n → f (ys n))) (head (z ys))) (head-close ys))

  -- The residual at x is the residual at the constant tuple, divided by m.
  tuple-divide : ∀ (c : A) (w : Point) x ε →
    ∣ tval (constant m x) - (c + (Σ[< d ] (λ i → w i * tsum (constant m x) i))) ∣ ≤ ε →
    ∣ residual d tω f (c * 1/[1+ m′ ]) w x ∣ ≤ (ε * 1/[1+ m′ ])
  tuple-divide c w x ε close =
    ≤-respˡ-≈ (sym scaled) (*-mono-≤-nonneg (0≤1/[1+] m′) close)
    where
    h M̄ S : A
    h = 1/[1+ m′ ]
    M̄ = fromℕ m
    S = Σ[< d ] (λ i → w i * tω x i)

    R r : A
    R = tval (constant m x) - (c + (Σ[< d ] (λ i → w i * tsum (constant m x) i)))
    r = residual d tω f (c * h) w x

    unit : (M̄ * h) ≈ 1#
    unit = 1/[1+]-inverse m′

    at-sum : (Σ[< d ] (λ i → w i * tsum (constant m x) i)) ≈ (M̄ * S)
    at-sum = trans (Σ-cong d (λ i → trans (*-cong refl (trans (pool-sum (toList (constant m x)) i)
                                                             (sum-constant (λ z → tω z i) m x)))
                                 (solve 3 (λ p q t → p :* (q :* t) := q :* (p :* t)) refl (w i) M̄ (tω x i))))
                   (Σ-*ˡ M̄ (λ i → w i * tω x i) d)

    times : R ≈ (M̄ * r)
    times = trans (+-cong (sum-constant f m x) (-‿cong (+-cong (sym (trans (*-cong refl unit) (*-identityʳ c))) at-sum)))
      (solve 5 (λ M̄ p c h S → M̄ :* p :- (c :* (M̄ :* h) :+ M̄ :* S) := M̄ :* (p :- (c :* h :+ S))) refl
             M̄ (f x) c h S)

    back : r ≈ (R * h)
    back = sym (trans (*-cong times refl)
      (trans (solve 3 (λ M̄ r h → (M̄ :* r) :* h := r :* (M̄ :* h)) refl M̄ r h)
             (trans (*-cong refl unit) (*-identityʳ r))))

    scaled : ∣ r ∣ ≈ (∣ R ∣ * h)
    scaled = trans (∣∣-cong back)
      (trans (∣x*y∣≈∣x∣*∣y∣ R h) (*-cong refl (0≤⇒∣x∣≈x (0≤1/[1+] m′))))

  -- The same for any presentation of the tuple problem, with data D′,
  -- value f′, embedding t′ and rep x the constant tuple at x.  (Stated
  -- here, over an abstract field, for Stats.Pairs.TuplesTrained: at the
  -- values of qbs Agda is very slow to compare these terms.)
  tuple-transfer : ∀ {e′} {D′ : Set e′} (t′ : D′ → Point) (f′ : D′ → A) (rep : D → D′) →
    (∀ x → f′ (rep x) ≈ tval (constant m x)) →
    (∀ x i → i <ℕ d → t′ (rep x) i ≈ tsum (constant m x) i) →
    ∀ (c : A) (w : Point) J η x → ∣ residual d t′ f′ c w (rep x) ∣ ≤ chainEps d′ J η →
    ∣ residual d tω f (c * 1/[1+ m′ ]) w x ∣ ≤ tupleEps d′ m′ J η
  tuple-transfer t′ f′ rep values embeds c w J η x close =
    tuple-divide c w x (chainEps d′ J η)
      (∣∣≤-resp-≈ (+-cong (values x) (-‿cong (+-cong refl
        (Σ-cong< d (λ i i<d → *-cong refl (embeds x i i<d)))))) close)

  module _ (l u : Point) (l<u : ∀ i → i <ℕ d → l i < u i) (fill : Filled d′ tsum tval l u) where

    private
      c : A
      c = intercept d′ tsum tval l u l<u fill

      w : Point
      w = slope d′ tsum tval l u l<u fill

    tuple-joined : TupleJoined d′ tω f m′ l u l<u fill
    tuple-joined arch M δ h x = tuple-divide c w x _
      (joined-stable d′ tsum tval l u l<u fill arch δ (tuple-defect M δ large defect) bounded bound joined
        (constant m x))
      where open Hypotheses h

    tuple-stable : TupleStable d′ tω f m′ l u l<u fill
    tuple-stable arch M δ h J short x =
      ≤-trans (tuple-joined arch M δ h x)
        (*-mono-≤-nonneg (0≤1/[1+] m′) (*-mono-≤-nonneg nonneg
          (fromℕ-mono-≤ (ℕP.+-monoʳ-≤ (2 ℕ.* d′ ℕ.+ 1) (ℕP.*-monoˡ-≤ (4 ℕ.* d′ ℕ.+ 3) (short x))))))
      where
      open Hypotheses h

      nonneg : 0# ≤ δ
      nonneg = 0≤η d′ tsum tval l u l<u fill arch δ (tuple-defect M δ large defect) bounded bound

    tuple-every-size : TupleEverySize d′ tω f m′ l u l<u fill
    tuple-every-size arch M δ h J short =
      affine-defect d tω f (tupleEps d′ m′ J δ)
        ( single-intercept d′ tω f m′ l u l<u fill , single-slope d′ tω f m′ l u l<u fill
        , tuple-stable arch M δ h J short )
