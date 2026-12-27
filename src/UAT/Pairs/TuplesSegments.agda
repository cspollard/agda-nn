{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Chains of pairs of data whose inputs lie in [ −2 , 2 ] and whose
-- embedding is that of x ↦ (x , x²), summed (for the instance
-- Stats.Pairs.TuplesExample of the approximate PAIRS theorem for
-- training sets of size M ≥ 2m).
--
--   node, node-in            the K + 1 steps of a segment, which stay
--                            in [ −2 , 2 ]
--   linear-step, square-step a step changes x and x² by at most 16/(K+1)
--   Chains.Walk.chain        every pair of data is joined to every pair
--                            by exactly K + 3 steps of at most the
--                            given widths, with K depending on the
--                            widths only
--   joined-to-box            so every pair is joined to one sent into a
--                            box, in a number of steps that is the same
--                            for all pairs
--
-- Route.  Both data move along their segments together.  K is such that
-- 32/(K+1) is at most both widths (the Archimedean property).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.TuplesSegments
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Function.Bundles using (module Equivalence)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F hiding (zero)
open import UAT.Base F L using (Point)
open import UAT.Pairs.Connected F L using (Near; JoinedToBox)
open import UAT.Pairs.StableStatements F L using (steps)
open import Upstream.Continuity.Box F L using (common-ℕ)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-zero; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈; module _∈[_,_])
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-intro; ∣∣≤-resp-≈; ∣+∣≤; ∣-∣≤; ∣*∣≤; 0≤*0≤; ≤⇒0≤-; 0≤-⇒≤; 0≤⇒∣x∣≈x)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]-half; 1/[1+]-anti; small-ℕ)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; +-mono-≤-≤; -‿anti-≤; x<y⇔0<y-x)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

two : A
two = 1# + 1#

all-two : ∀ {p} (P : ℕ → Set p) → P 0 → P 1 → ∀ i → i <ℕ 2 → P i
all-two P p₀ p₁ zero          _ = p₀
all-two P p₀ p₁ (suc zero)    _ = p₁
all-two P p₀ p₁ (suc (suc _)) (s≤s (s≤s ()))

private
  nonneg-+ : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x + y)
  nonneg-+ 0≤x 0≤y = ≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤-≤ 0≤x 0≤y)

  convex : ∀ {t p q} → 0# ≤ t → 0# ≤ (1# - t) → 0# ≤ p → 0# ≤ q → 0# ≤ (((1# - t) * p) + (t * q))
  convex 0≤t 0≤s 0≤p 0≤q = nonneg-+ (0≤*0≤ 0≤s 0≤p) (0≤*0≤ 0≤t 0≤q)

-- The i-th of K + 1 steps from x to y.
node : ℕ → A → A → ℕ → A
node K x y i = x + ((fromℕ i * 1/[1+ K ]) * (y - x))

node-start : ∀ K x y → node K x y 0 ≈ x
node-start K x y = trans (+-cong refl (trans (*-cong (trans (*-cong fromℕ-zero refl) (zeroˡ _)) refl) (zeroˡ _)))
                         (+-identityʳ x)

node-end : ∀ K x y → node K x y (suc K) ≈ y
node-end K x y = trans (+-cong refl (trans (*-cong (1/[1+]-inverse K) refl) (*-identityˡ _)))
                       (solve 2 (λ x y → x :+ (y :- x) := y) refl x y)

node-in : ∀ K {x y} i → i ≤ℕ suc K → x ∈[ - two , two ] → y ∈[ - two , two ] →
          node K x y i ∈[ - two , two ]
node-in K {x} {y} i i≤ x∈ y∈ = mk∈
  (0≤-⇒≤ (≤-respʳ-≈ (solve 4 (λ x y t l → (con (+ 1) :- t) :* (x :- l) :+ t :* (y :- l)
                                         := (x :+ t :* (y :- x)) :- l) refl x y t (- two))
            (convex 0≤t 0≤s (≤⇒0≤- (_∈[_,_].lo x∈)) (≤⇒0≤- (_∈[_,_].lo y∈)))))
  (0≤-⇒≤ (≤-respʳ-≈ (solve 4 (λ x y t u → (con (+ 1) :- t) :* (u :- x) :+ t :* (u :- y)
                                         := u :- (x :+ t :* (y :- x))) refl x y t two)
            (convex 0≤t 0≤s (≤⇒0≤- (_∈[_,_].hi x∈)) (≤⇒0≤- (_∈[_,_].hi y∈)))))
  where
  t : A
  t = fromℕ i * 1/[1+ K ]

  0≤t : 0# ≤ t
  0≤t = 0≤*0≤ (0≤fromℕ i) (0≤1/[1+] K)

  0≤s : 0# ≤ (1# - t)
  0≤s = ≤⇒0≤- (≤-respʳ-≈ (1/[1+]-inverse K) (*-mono-≤-nonneg (0≤1/[1+] K) (fromℕ-mono-≤ i≤)))

private
  bounded : ∀ {w} → w ∈[ - two , two ] → ∣ w ∣ ≤ two
  bounded w∈ = ∣∣≤-intro (_∈[_,_].hi w∈)
    (≤-respʳ-≈ (solve 1 (λ e → :- (:- e) := e) refl two) (-‿anti-≤ (_∈[_,_].lo w∈)))

  four : A
  four = two + two

-- A step changes x by at most 4 h and x² by at most 16 h.
module _ (K : ℕ) {x y : A} (x∈ : x ∈[ - two , two ]) (y∈ : y ∈[ - two , two ])
         (i : ℕ) (i< : suc i ≤ℕ suc K) where

  private
    h z z′ : A
    h = 1/[1+ K ]
    z = node K x y i
    z′ = node K x y (suc i)

    0≤four : 0# ≤ four
    0≤four = nonneg-+ 0≤two 0≤two
      where
      0≤two : 0# ≤ two
      0≤two = nonneg-+ (<⇒≤ 0<1) (<⇒≤ 0<1)

    step : ∣ z - z′ ∣ ≤ (h * four)
    step = ∣∣≤-resp-≈ (sym difference)
      (∣*∣≤ (≤-reflexive-abs (0≤1/[1+] K)) (∣-∣≤ (bounded x∈) (bounded y∈)))
      where
      ≤-reflexive-abs : ∀ {w} → 0# ≤ w → ∣ w ∣ ≤ w
      ≤-reflexive-abs 0≤w = ≤-respˡ-≈ (sym (0≤⇒∣x∣≈x 0≤w)) (≤-reflexive refl)

      next : fromℕ (suc i) ≈ (1# + fromℕ i)
      next = refl

      difference : (z - z′) ≈ (h * (x - y))
      difference = trans (+-cong refl (-‿cong (+-cong refl (*-cong (*-cong next refl) refl))))
        (solve 4 (λ x y n h → (x :+ (n :* h) :* (y :- x)) :- (x :+ ((con (+ 1) :+ n) :* h) :* (y :- x))
                              := h :* (x :- y)) refl x y (fromℕ i) h)

    within : ∀ j → j ≤ℕ suc K → ∣ node K x y j ∣ ≤ two
    within j j≤ = bounded (node-in K j j≤ x∈ y∈)

    sixteen : A
    sixteen = (h * four) * four

  linear-step : ∣ z - z′ ∣ ≤ sixteen
  linear-step = ≤-trans step (≤-respˡ-≈ (*-identityʳ _) (*-mono-≤-pos one≤four))
    where
    0≤h4 : 0# ≤ (h * four)
    0≤h4 = 0≤*0≤ (0≤1/[1+] K) 0≤four

    one≤four : 1# ≤ four
    one≤four = ≤-respˡ-≈ (solve 1 (λ e → e :+ con (+ 0) := e) refl 1#)
      (≤-respʳ-≈ (solve 1 (λ e → e :+ (e :+ (e :+ e)) := (e :+ e) :+ (e :+ e)) refl 1#)
        (+-mono-≤-≤ ≤-refl (nonneg-+ (<⇒≤ 0<1) (nonneg-+ (<⇒≤ 0<1) (<⇒≤ 0<1)))))

    *-mono-≤-pos : ∀ {s t} → s ≤ t → ((h * four) * s) ≤ ((h * four) * t)
    *-mono-≤-pos {s} {t} s≤t = ≤-respˡ-≈ (*-comm s _) (≤-respʳ-≈ (*-comm t _) (*-mono-≤-nonneg 0≤h4 s≤t))

  square-step : ∣ (z * z) - (z′ * z′) ∣ ≤ sixteen
  square-step = ∣∣≤-resp-≈ (solve 2 (λ x y → (x :- y) :* (x :+ y) := (x :* x) :- (y :* y)) refl z z′)
    (∣*∣≤ step (∣+∣≤ (within i (ℕP.<⇒≤ i<)) (within (suc i) i<)))

-- K such that 32 h ≤ 1/[1+ n ].
fine : ℕ → ℕ
fine n = ((((n ⊗ 1) ⊗ 1) ⊗ 1) ⊗ 1) ⊗ 1

fine-enough : ∀ n → let s = (1/[1+ fine n ] * (two + two)) * (two + two) in (s + s) ≈ 1/[1+ n ]
fine-enough n =
  trans (solve 1 (λ r → let four = (con (+ 1) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1))
                            d t = t :+ t
                        in (r :* four) :* four :+ (r :* four) :* four := d (d (d (d (d r))))) refl
           1/[1+ fine n ])
  (trans (double (double (double (double (1/[1+]-half (((( n ⊗ 1) ⊗ 1) ⊗ 1) ⊗ 1))))))
  (trans (double (double (double (1/[1+]-half ((( n ⊗ 1) ⊗ 1) ⊗ 1)))))
  (trans (double (double (1/[1+]-half (( n ⊗ 1) ⊗ 1))))
  (trans (double (1/[1+]-half (n ⊗ 1)))
         (1/[1+]-half n)))))
  where
  double : ∀ {s t} → s ≈ t → (s + s) ≈ (t + t)
  double p = +-cong p p

-- Both of two sums change by no more than the two parts together.
pair-close : ∀ {p q p′ q′ s} → ∣ p - p′ ∣ ≤ s → ∣ q - q′ ∣ ≤ s →
             ∣ (p + (q + 0#)) - (p′ + (q′ + 0#)) ∣ ≤ (s + s)
pair-close {p} {q} {p′} {q′} a≤ b≤ = ∣∣≤-resp-≈
  (solve 4 (λ p q p′ q′ → (p :- p′) :+ (q :- q′) := (p :+ (q :+ con (+ 0))) :- (p′ :+ (q′ :+ con (+ 0))))
     refl p q p′ q′)
  (∣+∣≤ a≤ b≤)

-- Equal ends are within any width.
same-close : ∀ {s t w} → s ≈ t → 0# ≤ w → ∣ s - t ∣ ≤ w
same-close {s} {t} s≈t 0≤w = ∣∣≤-intro
  (≤-respˡ-≈ (sym zero-diff) 0≤w)
  (≤-respˡ-≈ (sym (trans (-‿cong zero-diff) (solve 0 (:- con (+ 0) := con (+ 0)) refl))) 0≤w)
  where
  zero-diff : (s - t) ≈ 0#
  zero-diff = trans (+-cong s≈t refl) (-‿inverseʳ t)

----------------------------------------------------------------------
-- Chains: every pair of data is joined to every pair in the same
-- number of steps.  value x is the input of the datum x, datum the
-- datum at a point of [ −2 , 2 ], and t the embedding of a pair.

module Chains {e} {D : Set e} (value : D → A) (inside : ∀ x → value x ∈[ - two , two ])
  (datum : ∀ z → z ∈[ - two , two ] → D) (value-datum : ∀ z z∈ → value (datum z z∈) ≈ z)
  (t : Vec D 2 → Point) (width : ℕ → A) (0<width : ∀ i → i <ℕ 2 → 0# < width i) (arch : IsArchimedean)
  (t-is : ∀ x y → (t (x ∷ y ∷ []) 0 ≈ (value x + (value y + 0#)))
                × (t (x ∷ y ∷ []) 1 ≈ ((value x * value x) + ((value y * value y) + 0#)))) where

  private
    embedding : Vec D 2 → Fin 2 → A
    embedding v j = t v (toℕ j)

    short : Σ[ n ∈ ℕ ] (∀ i → i <ℕ 2 → 1/[1+ n ] ≤ width i)
    short = common-ℕ 2 (λ i m≤n h → ≤-trans (1/[1+]-anti m≤n) h) (λ i i<2 → small-ℕ arch (0<width i i<2))

  K : ℕ
  K = fine (proj₁ short)

  private
    Step : Vec D 2 → Vec D 2 → Set ℓ₃
    Step = Near 2 t width

    by-coordinate : ∀ v v′ → (∀ j → ∣ embedding v j - embedding v′ j ∣ ≤ width (toℕ j)) → Step v v′
    by-coordinate v v′ h = all-two (λ i → ∣ t v i - t v′ i ∣ ≤ width i) (h zero) (h (suc zero))

    unmoved : ∀ v v′ → (∀ j → embedding v j ≈ embedding v′ j) → Step v v′
    unmoved v v′ h = by-coordinate v v′ (λ j →
      same-close (h j) (≤-trans (0≤1/[1+] (proj₁ short)) (proj₂ short (toℕ j) (toℕ<n j))))

  module Walk (a b c d : D) where

    private
      along : (x y : D) → ∀ i → i ≤ℕ suc K → D
      along x y i i≤ = datum (node K (value x) (value y) i) (node-in K i i≤ (inside x) (inside y))

      at-node : ∀ x y i i≤ → value (along x y i i≤) ≈ node K (value x) (value y) i
      at-node x y i i≤ = value-datum _ _

      pairAt : ∀ i → i ≤ℕ suc K → Vec D 2
      pairAt i i≤ = along a c i i≤ ∷ along b d i i≤ ∷ []

      next : ∀ i (p : i ≤ℕ suc K) (q : suc i ≤ℕ suc K) → Step (pairAt i p) (pairAt (suc i) q)
      next i p q = by-coordinate _ _ close
        where
        fits : ∀ j → (((1/[1+ K ] * (two + two)) * (two + two)) +
                      ((1/[1+ K ] * (two + two)) * (two + two))) ≤ width (toℕ j)
        fits j = ≤-respˡ-≈ (sym (fine-enough (proj₁ short))) (proj₂ short (toℕ j) (toℕ<n j))

        x-step : ∀ x y → ∣ value (along x y i p) - value (along x y (suc i) q) ∣
                         ≤ ((1/[1+ K ] * (two + two)) * (two + two))
        x-step x y = ∣∣≤-resp-≈ (sym (+-cong (at-node x y i p) (-‿cong (at-node x y (suc i) q))))
                       (linear-step K (inside x) (inside y) i q)

        s-step : ∀ x y → ∣ (value (along x y i p) * value (along x y i p))
                           - (value (along x y (suc i) q) * value (along x y (suc i) q)) ∣
                         ≤ ((1/[1+ K ] * (two + two)) * (two + two))
        s-step x y = ∣∣≤-resp-≈
          (sym (+-cong (*-cong (at-node x y i p) (at-node x y i p))
                       (-‿cong (*-cong (at-node x y (suc i) q) (at-node x y (suc i) q)))))
          (square-step K (inside x) (inside y) i q)

        close : ∀ j → ∣ embedding (pairAt i p) j - embedding (pairAt (suc i) q) j ∣ ≤ width (toℕ j)
        close zero = ∣∣≤-resp-≈ (sym (+-cong (proj₁ (t-is _ _)) (-‿cong (proj₁ (t-is _ _)))))
          (≤-trans (pair-close (x-step a c) (x-step b d)) (fits zero))
        close (suc zero) = ∣∣≤-resp-≈ (sym (+-cong (proj₂ (t-is _ _)) (-‿cong (proj₂ (t-is _ _)))))
          (≤-trans (pair-close (s-step a c) (s-step b d)) (fits (suc zero)))

      le : ∀ i r → i ℕ.+ r ≡ suc K → i ≤ℕ suc K
      le i r eq = ≡.subst (i ≤ℕ_) eq (ℕP.m≤m+n i r)

      -- Equal values give equal embeddings.
      same : ∀ (p q p′ q′ : D) → value p ≈ value p′ → value q ≈ value q′ →
             ∀ j → embedding (p ∷ q ∷ []) j ≈ embedding (p′ ∷ q′ ∷ []) j
      same p q p′ q′ x y zero       = trans (proj₁ (t-is p q))
        (trans (+-cong x (+-cong y refl)) (sym (proj₁ (t-is p′ q′))))
      same p q p′ q′ x y (suc zero) = trans (proj₂ (t-is p q))
        (trans (+-cong (*-cong x x) (+-cong (*-cong y y) refl)) (sym (proj₂ (t-is p′ q′))))

      -- The last r steps, and the step onto (c , d).
      go : ∀ r i (eq : i ℕ.+ r ≡ suc K) →
           Σ[ chain ∈ Star Step (pairAt i (le i r eq)) (c ∷ d ∷ []) ] steps chain ≡ suc r
      go zero i eq = unmoved _ _ (same _ _ c d (end c a) (end d b)) ◅ ε , ≡.refl
        where
        end : ∀ y x → value (along x y i (le i 0 eq)) ≈ value y
        end y x = trans (at-node x y i (le i 0 eq)) (trans (reflexive (≡.cong (node K (value x) (value y)) (≡.trans (≡.sym (ℕP.+-identityʳ i)) eq)))
                        (node-end K (value x) (value y)))
      go (suc r) i eq =
        let eq′ = ≡.trans (≡.sym (ℕP.+-suc i r)) eq
            rest , count = go r (suc i) eq′
        in next i (le i (suc r) eq) (le (suc i) r eq′) ◅ rest , ≡.cong suc count

    chain : Σ[ p ∈ Star Step (a ∷ b ∷ []) (c ∷ d ∷ []) ] steps p ≡ suc (suc (suc K))
    chain =
      let p , count = go (suc K) 0 ≡.refl
      in unmoved _ _ (same a b _ _ (sym (trans (at-node a c 0 ℕ.z≤n) (node-start K (value a) (value c))))
                                   (sym (trans (at-node b d 0 ℕ.z≤n) (node-start K (value b) (value d))))) ◅ p ,
         ≡.cong suc count

----------------------------------------------------------------------
-- The same with a box: if the pair (c , d) is sent into the box, every
-- pair is joined to it within a number of steps that is the same for all.

joined-to-box : ∀ {e} {D : Set e} (value : D → A) (inside : ∀ x → value x ∈[ - two , two ])
  (datum : ∀ z → z ∈[ - two , two ] → D) (value-datum : ∀ z z∈ → value (datum z z∈) ≈ z)
  (t : Vec D 2 → Point) →
  (∀ x y → (t (x ∷ y ∷ []) 0 ≈ (value x + (value y + 0#)))
         × (t (x ∷ y ∷ []) 1 ≈ ((value x * value x) + ((value y * value y) + 0#)))) →
  IsArchimedean → (l u : Point) → (∀ i → i <ℕ 2 → l i < u i) →
  (c d : D) → (∀ i → i <ℕ 2 → t (c ∷ d ∷ []) i ∈[ l i , u i ]) →
  Σ[ J ∈ ℕ ] Σ[ joined ∈ JoinedToBox 2 t l u ] (∀ v → steps (proj₂ (proj₂ (joined v))) ≤ℕ J)
joined-to-box value inside datum value-datum t t-is arch l u l<u c d cd∈ =
  suc (suc (suc C.K)) , joined , short
  where
  module C = Chains value inside datum value-datum t (λ i → u i - l i)
    (λ i i<2 → Equivalence.to x<y⇔0<y-x (l<u i i<2)) arch t-is

  joined : JoinedToBox 2 t l u
  joined (a ∷ b ∷ []) = c ∷ d ∷ [] , cd∈ , proj₁ (C.Walk.chain a b c d)

  short : ∀ v → steps (proj₂ (proj₂ (joined v))) ≤ℕ suc (suc (suc C.K))
  short (a ∷ b ∷ []) = ℕP.≤-reflexive (proj₂ (C.Walk.chain a b c d))
