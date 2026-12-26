{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An example of the PAIRS theorem whose embeddings contain no box.  The
-- data are the inputs in [ −2 , 2 ] and the embedder is x ↦ (x , x²),
-- which is also the statistic.  This is the statistic of a Gaussian
-- with unknown mean and variance; the Gaussian family itself is not
-- treated here (the families are those of Stats.Pairs.Theorem, on any
-- parameter space).
--
--   parabola-no-box     the image contains no box with l i < u i: two
--                       points of a box with the same x have two x²
--   parabola-box        sums of two embeddings contain one, by the sum map
--                       at 0 and 1, whose Jacobians side by side are
--                       (1 1; 0 2)
--   parabola-connected  the data are chain-connected
--   parabola-theorem    so sufficiency on sets of size 4, which holds,
--                       gives it at every size (Stats.Pairs.Tuples)
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Parabola (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Core using (Op₁; Op₂)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary.Negation.Core using (¬_)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

------------------------------------------------------------------------
-- The arithmetic, over an abstract field (at the signed values the ring
-- solver would compare cuts)

private
  module Arithmetic
    {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
    {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
    (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
    (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

    open IsOrderedHeytingField F
    open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
    open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; IsCauchyComplete)
    open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈; module _∈[_,_])
    open import Data.Real.Abstract.Field.Abs F L
      using (∣_∣; ∣∣≤-intro; ∣∣≤-resp-≈; ∣+∣≤; ∣*∣≤; ∣x-y∣≈∣y-x∣; ≈0⇒∣∣≤; 0≤*0≤)
    open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]-half; 1/[1+]≤1)
    open import Data.Real.Abstract.Field.Properties F
      using (-‿anti-<; -‿anti-≤; +-mono-≤-≤; x≤x+y; 0<+0<; *-mono-≤-nonneg)
    open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)
    open import UAT.Base F L using (Point; Close; _∈ᴮ[_,_])
    open import UAT.Pairs.Fold F L using (fold; beside; block; fold-box)
    open import UAT.Pairs.Network F L using (SumImage)
    open import UAT.Pairs.Newton F L using (RightInverse; BoxNear)
    open import UAT.Pairs.Strict F L using (Matrix; StrictDerivative; ball-inside)

    private
      CR : CommutativeRing a ℓ
      CR = record { isCommutativeRing = isCommutativeRing }

    open import Data.Real.Abstract.Solver.Ring CR

    two : A
    two = 1# + 1#

    0<two : 0# < two
    0<two = 0<+0< 0<1 0<1

    -2<2 : (- two) < two
    -2<2 = <-trans (<-respʳ-≈ (solve 0 (:- con (+ 0) := con (+ 0)) refl) (-‿anti-< 0<two)) 0<two

    1≤two : 1# ≤ two
    1≤two = x≤x+y (<⇒≤ 0<1)

    lo hi : Point
    lo _ = - two
    hi _ = two

    -- The embedder at points: the coordinate 0 is x, the others are x².
    φ : Point → Point
    φ z zero    = z 0
    φ z (suc _) = z 0 * z 0

    -- Its derivative at t.
    J : A → Matrix
    J t zero    _ = 1#
    J t (suc _) _ = t + t

    half-close : ∀ n {x} → x ≤ 1/[1+ n ⊗ 1 ] → x ≤ 1/[1+ n ]
    half-close n x≤ = ≤-trans x≤ (≤-respʳ-≈ (1/[1+]-half n) (x≤x+y (0≤1/[1+] (n ⊗ 1))))

    private
      first : ∀ x y → ((x - y) - (0# + (1# * (x - y)))) ≈ 0#
      first = solve 2 (λ x y → (x :- y) :- (con (+ 0) :+ (con (+ 1) :* (x :- y))) := con (+ 0)) refl

      second : ∀ x y t → ((x - y) * ((x - t) + (y - t))) ≈ (((x * x) - (y * y)) - (0# + ((t + t) * (x - y))))
      second = solve 3 (λ x y t → (x :- y) :* ((x :- t) :+ (y :- t))
                                  := ((x :* x) :- (y :* y)) :- (con (+ 0) :+ ((t :+ t) :* (x :- y)))) refl

    strict : ∀ {t} z → z 0 ≈ t → StrictDerivative 1 2 φ (J t) z
    strict {t} z z≈ = record { ω = λ n → n ⊗ 1 ; est = est }
      where
      est : ∀ n x y s → Close 1 1/[1+ n ⊗ 1 ] z x → Close 1 1/[1+ n ⊗ 1 ] z y → 0# ≤ s → Close 1 s x y →
            ∀ j → j <ℕ 2 →
            ∣ (φ x j - φ y j) - (Σ[< 1 ] (λ i → J t j i * (x i - y i))) ∣ ≤ (1/[1+ n ] * s)
      est n x y s x∈ y∈ 0≤s close zero    _ = ≈0⇒∣∣≤ (first (x 0) (y 0)) (0≤*0≤ (0≤1/[1+] n) 0≤s)
      est n x y s x∈ y∈ 0≤s close (suc _) _ =
        ∣∣≤-resp-≈ (second (x 0) (y 0) t)
          (≤-respʳ-≈ (trans (*-cong refl (1/[1+]-half n)) (*-comm s 1/[1+ n ]))
            (∣*∣≤ (close 0 (s≤s z≤n)) (∣+∣≤ (near x∈) (near y∈))))
        where
        near : ∀ {w} → Close 1 1/[1+ n ⊗ 1 ] z w → ∣ w 0 - t ∣ ≤ 1/[1+ n ⊗ 1 ]
        near w∈ = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ t _) (∣∣≤-resp-≈ (+-cong z≈ refl) (w∈ 0 (s≤s z≤n)))

    -- The points 0 and 1, one after the other.
    base : Point
    base zero    = 0#
    base (suc _) = 1#

    Js : ℕ → Matrix
    Js zero    = J 0#
    Js (suc _) = J 1#

    derivs : ∀ i → i <ℕ 2 → StrictDerivative 1 2 φ (Js i) (block 1 i base)
    derivs zero          _ = strict base refl
    derivs (suc zero)    _ = strict (block 1 1 base) refl
    derivs (suc (suc _)) (s≤s (s≤s ()))

    private
      h : A
      h = 1/[1+ 1 ]

      2h : (h + h) ≈ 1#
      2h = trans (solve 1 (λ t → t :+ t := (con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* t) refl h) (1/[1+]-inverse 1)

    -- The inverse (1 −½; 0 ½) of (1 1; 0 2).
    R : Matrix
    R zero    zero    = 1#
    R zero    (suc _) = - h
    R (suc _) zero    = 0#
    R (suc _) (suc _) = h

    inverse : RightInverse 2 2 (beside 2 1 Js) R
    inverse zero       zero          _ _ =
      solve 0 ((con (+ 0) :+ con (+ 1) :* con (+ 1)) :+ con (+ 1) :* con (+ 0) := con (+ 1)) refl
    inverse zero       (suc zero)    _ _ =
      solve 1 (λ e → (con (+ 0) :+ con (+ 1) :* (:- e)) :+ con (+ 1) :* e := con (+ 0)) refl h
    inverse (suc zero) zero          _ _ =
      solve 0 ((con (+ 0) :+ (con (+ 0) :+ con (+ 0)) :* con (+ 1)) :+ (con (+ 1) :+ con (+ 1)) :* con (+ 0)
               := con (+ 0)) refl
    inverse (suc zero) (suc zero)    _ _ =
      trans (solve 1 (λ e → (con (+ 0) :+ (con (+ 0) :+ con (+ 0)) :* (:- e)) :+ (con (+ 1) :+ con (+ 1)) :* e
                            := e :+ e) refl h) 2h
    inverse (suc (suc _)) _          (s≤s (s≤s ())) _
    inverse _          (suc (suc _)) _ (s≤s (s≤s ()))

    image : IsArchimedean → IsCauchyComplete → SumImage 2 1 lo hi 2 φ
    image arch CC = record
      { l = B.l ; u = B.u ; l<u = B.l<u ; section = B.section ; inputs = inputs ; attains = B.attains }
      where
      module B = BoxNear (fold-box arch CC 2 {1} {2} {φ} {Js} {R} {base} derivs inverse 0)

      -- A value within 1 of 0 or of 1 is in [ −2 , 2 ].
      small : 1/[1+ 0 ] ≤ 1#
      small = 1/[1+]≤1 0

      about0 : ∀ {v} → ∣ 0# - v ∣ ≤ 1/[1+ 0 ] → v ∈[ - two , two ]
      about0 = ball-inside
        (≤-respʳ-≈ (solve 1 (λ e → e := con (+ 0) :- (:- e)) refl two) (≤-trans small 1≤two))
        (≤-respʳ-≈ (solve 1 (λ e → e := e :- con (+ 0)) refl two) (≤-trans small 1≤two))

      about1 : ∀ {v} → ∣ 1# - v ∣ ≤ 1/[1+ 0 ] → v ∈[ - two , two ]
      about1 = ball-inside
        (≤-trans small (≤-respʳ-≈ (solve 1 (λ e → e :+ (e :+ e) := e :- (:- (e :+ e))) refl 1#)
          (x≤x+y (<⇒≤ 0<two))))
        (≤-respʳ-≈ (solve 1 (λ e → e := (e :+ e) :- e) refl 1#) small)

      inputs : ∀ y i → i <ℕ 2 → _∈ᴮ[_,_] {1} (block 1 i (B.section y)) lo hi
      inputs y zero          _ zero    _ = about0 (B.near y 0 (s≤s z≤n))
      inputs y (suc zero)    _ zero    _ = about1 (B.near y 1 (s≤s (s≤s z≤n)))
      inputs y zero          _ (suc _) (s≤s ())
      inputs y (suc zero)    _ (suc _) (s≤s ())
      inputs y (suc (suc _)) (s≤s (s≤s ())) _ _

    -- Sums and squares are continuous on [ −2 , 2 ].
    square-close : ∀ n {z z′} → z ∈[ - two , two ] → z′ ∈[ - two , two ] → ∣ z - z′ ∣ ≤ 1/[1+ (n ⊗ 1) ⊗ 1 ] →
                   ∣ (z * z) - (z′ * z′) ∣ ≤ 1/[1+ n ]
    square-close n {z} {z′} z∈ z′∈ close =
      ∣∣≤-resp-≈ (solve 2 (λ x y → (x :- y) :* (x :+ y) := (x :* x) :- (y :* y)) refl z z′)
        (≤-respʳ-≈ four (∣*∣≤ close (∣+∣≤ (bounded z∈) (bounded z′∈))))
      where
      r : A
      r = 1/[1+ (n ⊗ 1) ⊗ 1 ]

      bounded : ∀ {w} → w ∈[ - two , two ] → ∣ w ∣ ≤ two
      bounded w∈ = ∣∣≤-intro (_∈[_,_].hi w∈)
        (≤-respʳ-≈ (solve 1 (λ e → :- (:- e) := e) refl two) (-‿anti-≤ (_∈[_,_].lo w∈)))

      -- 4 r = 1/(n+1)
      four : (r * (two + two)) ≈ 1/[1+ n ]
      four = trans (solve 1 (λ r → r :* ((con (+ 1) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1)))
                                   := (r :+ r) :+ (r :+ r)) refl r)
             (trans (+-cong (1/[1+]-half (n ⊗ 1)) (1/[1+]-half (n ⊗ 1))) (1/[1+]-half n))

    linear-close : ∀ n {x} → x ≤ 1/[1+ (n ⊗ 1) ⊗ 1 ] → x ≤ 1/[1+ n ]
    linear-close n x≤ = half-close n (half-close (n ⊗ 1) x≤)

    -- A value between equal ends.
    apart : ∀ {x x′ a b c} → x ≈ a → x′ ≈ a → (x * x) ≈ b → (x′ * x′) ≈ c → b < c → ⊥
    apart x≈ x′≈ xx x′x′ b<c = irrefl (trans (sym xx) (trans (*-cong (trans x≈ (sym x′≈)) (trans x≈ (sym x′≈))) x′x′))
                                      b<c

------------------------------------------------------------------------
-- The example

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _*S_; _+S_; -S_; 1S; signedRing; ≃-refl; ≃-trans)
open SgLinAlg signedRing using (Vec)
open SignedOrderTotal lem₁ using (_<S_)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to Fˢ; isPseudoOrderedLattice to Lˢ)
open import Data.Real.Abstract.Derivative.Base Fˢ Lˢ using (mk∈; module _∈[_,_])
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField Fˢ using (<⇒≤; ≤-refl)
open import Data.Real.Abstract.Field.Modulus Fˢ using (_⊗_)
open import UAT.Base Fˢ Lˢ using (_∈ᴮ[_,_])
open import UAT.Pairs.Fold Fˢ Lˢ using (fold; block)
open import UAT.Pairs.Network Fˢ Lˢ using (module SumImage)

open import Stats.Complete lem₁ using (signed-complete)
open import Stats.Pairs.Affine lem₁
  using (InBox; ContainsBox; ChainConnected; FromBox; DatumContinuous; at; from-box⇒connected)
open import Stats.Pairs.Coordinates lem₁ using (ext; res)
open import Stats.Pairs.Example lem₁ using (sums-sufficient)
open import Stats.Pairs.CorollaryStatements lem₁ using (EverySize)
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox; tuple-sum)
open import Stats.Pairs.Tuples lem₁ using (tuple-pairs; fold-sum)

private
  module Ar = Arithmetic Fˢ Lˢ

  pair : Sg → Sg → Vec 2
  pair x y zero    = x
  pair x y (suc _) = y

-- The interval [ −2 , 2 ] of data.
lo₁ hi₁ : Vec 1
lo₁ _ = -S (1S +S 1S)
hi₁ _ = 1S +S 1S

Interval : Set (lsuc 0ℓ)
Interval = Σ[ v ∈ Vec 1 ] InBox lo₁ hi₁ v

parabola : Interval → Vec 2
parabola (v , _) = pair (v zero) (v zero *S v zero)

------------------------------------------------------------------------
-- Statements

ParabolaNoBox : Set (lsuc 0ℓ)
ParabolaNoBox = ¬ (Σ[ l ∈ Vec 2 ] Σ[ u ∈ Vec 2 ] (∀ i → l i <S u i) × ContainsBox parabola l u)

ParabolaBox : Set (lsuc 0ℓ)
ParabolaBox = TupleBox 2 parabola

ParabolaConnected : Set (lsuc 0ℓ)
ParabolaConnected = ChainConnected parabola

ParabolaTheorem : Set (lsuc (lsuc 0ℓ))
ParabolaTheorem = ∀ {Θ : QBS S} (η : Fin 2 → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) →
  EverySize {Θ} η A-stat finη finA parabola parabola

------------------------------------------------------------------------
-- Proofs

parabola-no-box : ParabolaNoBox
parabola-no-box (l , u , l<u , box) =
  Ar.apart (attains l low zero) (attains y′ high zero) (attains l low (suc zero)) (attains y′ high (suc zero))
           (l<u (suc zero))
  where
  open ContainsBox box

  y′ : Vec 2
  y′ = pair (l zero) (u (suc zero))

  low : InBox l u l
  low i = mk∈ ≤-refl (<⇒≤ (l<u i))

  high : InBox l u y′
  high zero       = low zero
  high (suc zero) = mk∈ (<⇒≤ (l<u (suc zero))) ≤-refl

private
  -- The embedder at a point.  (With the point a variable this is cheap to
  -- check; at the section of parabola-box it takes over 40 s.)
  parabola-at : ∀ (z : ℕ → Sg) (z∈ : InBox lo₁ hi₁ (λ _ → z 0)) j → parabola ((λ _ → z 0) , z∈) j ≃ Ar.φ z (toℕ j)
  parabola-at z z∈ zero       = ≃-refl
  parabola-at z z∈ (suc zero) = ≃-refl

-- The sum map at 0 and 1 takes a point near (0 , 1) to the sum of the two
-- embeddings.
parabola-box : ParabolaBox
parabola-box = res I.l , res I.u , (λ j → I.l<u (toℕ j) (toℕ<n j)) , record { section = data-of ; attains = attains }
  where
  module I = SumImage (Ar.image isArchimedean signed-complete)

  data-of : Vec 2 → Fin 2 → Interval
  data-of y i = (λ _ → block 1 (toℕ i) (I.section (ext y)) 0) ,
                λ _ → I.inputs (ext y) (toℕ i) (toℕ<n i) 0 (s≤s z≤n)

  attains : ∀ y → InBox (res I.l) (res I.u) y → ∀ j → tuple-sum 2 parabola (data-of y) j ≃ y j
  attains y y∈ j = ≃-trans (fold-sum {1} {2} Ar.φ 2 (λ i → parabola (data-of y i)) (I.section (ext y)) j (hit j))
                           (≃-trans (I.attains (ext y) y-in (toℕ j) (toℕ<n j)) (at y j))
    where
    y-in : _∈ᴮ[_,_] {2} (ext y) I.l I.u
    y-in zero          _ = y∈ zero
    y-in (suc zero)    _ = y∈ (suc zero)
    y-in (suc (suc _)) (s≤s (s≤s ()))

    hit : ∀ j i → parabola (data-of y i) j ≃ Ar.φ (block 1 (toℕ i) (I.section (ext y))) (toℕ j)
    hit j i = parabola-at (block 1 (toℕ i) (I.section (ext y)))
                          (λ _ → I.inputs (ext y) (toℕ i) (toℕ<n i) 0 (s≤s z≤n)) j

parabola-connected : ParabolaConnected
parabola-connected = from-box⇒connected parabola data-box {λ n → (n ⊗ 1) ⊗ 1} est
  where
  data-box : FromBox parabola lo₁ hi₁
  data-box = record { datum = _,_ ; every = λ x → proj₁ x , proj₂ x , λ _ → ≃-refl }

  est : DatumContinuous parabola data-box (λ n → (n ⊗ 1) ⊗ 1)
  est n z z′ z∈ z′∈ close zero       = Ar.linear-close n (close zero)
  est n z z′ z∈ z′∈ close (suc zero) = Ar.square-close n (z∈ zero) (z′∈ zero) (close zero)

-- Sufficiency at size 4 = 2 · 2 holds, as at every size.
parabola-theorem : ParabolaTheorem
parabola-theorem {Θ} η A-stat finη finA =
  tuple-pairs 2 parabola (s≤s z≤n) parabola-box parabola-connected {Θ} η A-stat finη finA parabola {4} ℕP.≤-refl
    (λ xs ys equal → sums-sufficient {Θ} η A-stat finη finA (λ i → parabola (xs i)) (λ i → parabola (ys i)) equal)
