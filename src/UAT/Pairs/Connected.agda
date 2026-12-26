{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The embedder half of PAIRS when the image of the embedder is not a
-- box but only contains one, as for a trained network in general.
-- UAT.Pairs.Embedder makes tstar affine in tω on the data sent into
-- the box; here chains of small steps carry this to all data.
--
-- D is a type of data with no structure, and "connected" is meant as
-- seen through tω: a step joins two data whose embeddings are close,
-- and a chain is a finite sequence of steps.
--
--   Near w x x′       ∣ tω x i − tω x′ i ∣ ≤ w i for every i < d
--   JoinedToBox l u   every datum is joined by a chain to one sent into
--                     the box, by steps of at most the widths u i − l i
--   ChainConnected    any two data are joined, by steps of at most
--                     1/[1+ n ], for every n
--   connected⇒joined  so ChainConnected gives JoinedToBox
--
--   joined-affine           CoversBox and JoinedToBox ⇒ IsAffine
--   joined-sum-sufficient   and so sufficiency at every size N
--
--   FromBox p l₀ u₀     the data are parametrised by a box in Aᵖ, on which
--                     the embedder is uniformly continuous
--   from-box⇒connected      then D is chain-connected
--   box-data-affine, box-data-sum-sufficient   the conclusions for it
--   Inputs p l₀ u₀, network-affine   the case of a network φ : Aᵖ → Aᵈ on
--                     the box of its inputs
--
-- Equal sums alone, with tstar not affine, need no continuity on the box
-- either (UAT.Pairs.Sizes).
--
-- Some connectedness is needed.  For the data [0, 1] ∪ {10} with tω x = x
-- the image contains a box, but two sums x₁ + x₂ ≈ x₁′ + x₂′ have the
-- datum 10 equally often, so the pair condition leaves tstar 10 free.
--
-- Route.  Let tstar = β + M · tω on the data sent into the box.  If the
-- embeddings of x, x′ differ by at most the widths of the box, two of
-- its points c₁, c₂ have the same difference (they lie symmetrically
-- about the midpoint), so tω x + c₂ = tω x′ + c₁.  By sufficiency on pairs
-- tstar − M · tω takes the same value at x and x′ (small-step), and so
-- along a chain, at whose end it is β.  No continuity of tstar is needed
-- off the box.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Connected
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
import Relation.Binary.Construct.Closure.ReflexiveTransitive as Star

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-lower; ∣∣≤-upper; ≈0⇒∣∣≤; ≤⇒0≤-; 0≤-⇒≤)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+]; 1/[1+]-anti; small-ℕ)
open import Data.Real.Abstract.Field.Properties F using (x<y⇔0<y-x; *-mono-≤-nonneg)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-+)

open import UAT.Base F L using (Point; _∈ᴮ[_,_]; Close; IsUniformlyContinuousᴮ)
open import Upstream.Continuity.Box F L
  using (common-ℕ; ucᴮ-common; gridᴮ; gridᴮ-start; gridᴮ-end; gridᴮ-∈; gridᴮ-fine)
open import UAT.Pairs.Embedder F L
  using (CoversBox; IsAffine; SumSufficient; section-in-box; embedder-affine-on-box; affine⇒sum-sufficient)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  ½ : A
  ½ = 1/[1+ 1 ]

  2½ : (½ + ½) ≈ 1#
  2½ = trans (solve 1 (λ t → t :+ t := (con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* t) refl ½)
             (1/[1+]-inverse 1)

  halve : ∀ t → ((t + t) * ½) ≈ t
  halve t = trans (solve 2 (λ t h → (t :+ t) :* h := t :* (h :+ h)) refl t ½)
                  (trans (*-cong refl 2½) (*-identityʳ t))

  -- A point at most half a width from the midpoint of [ l , u ].
  centred : ∀ {l u e} → e ≤ (u - l) → (- e) ≤ (u - l) → ((l + u) + e) * ½ ∈[ l , u ]
  centred {l} {u} {e} e≤ -e≤ = mk∈
    (≤-respˡ-≈ (halve l) (*-mono-≤-nonneg (0≤1/[1+] 1) (0≤-⇒≤
      (≤-respʳ-≈ (solve 3 (λ l u e → (u :- l) :- (:- e) := ((l :+ u) :+ e) :- (l :+ l)) refl l u e) (≤⇒0≤- -e≤)))))
    (≤-respʳ-≈ (halve u) (*-mono-≤-nonneg (0≤1/[1+] 1) (0≤-⇒≤
      (≤-respʳ-≈ (solve 3 (λ l u e → (u :- l) :- e := (u :+ u) :- ((l :+ u) :+ e)) refl l u e) (≤⇒0≤- e≤)))))

  -- Two points symmetric about the midpoint, at the distance y − x.
  balance : ∀ x y s → (x + ((s + (y - x)) * ½)) ≈ (y + ((s + (x - y)) * ½))
  balance x y s =
    trans (solve 4 (λ x y s h → x :+ (s :+ (y :- x)) :* h := (x :+ (s :+ (x :- y)) :* h) :+ ((y :- x) :+ (y :- x)) :* h)
                 refl x y s ½)
    (trans (+-cong refl (halve (y - x)))
           (solve 4 (λ x y s h → (x :+ (s :+ (x :- y)) :* h) :+ (y :- x) := y :+ (s :+ (x :- y)) :* h)
                  refl x y s ½))

  -- t + (β + Q) = t′ + (β + P) and A + Q = B + P give t − A = t′ − B.
  cancel : ∀ {t t′ β P Q A B} → (t + (β + Q)) ≈ (t′ + (β + P)) → (A + Q) ≈ (B + P) → (t - A) ≈ (t′ - B)
  cancel {t} {t′} {β} {P} {Q} {A} {B} e e′ =
    trans (solve 4 (λ t β Q A → t :- A := (t :+ (β :+ Q)) :- (β :+ (A :+ Q))) refl t β Q A)
    (trans (+-cong e (-‿cong (+-cong refl e′)))
           (solve 4 (λ t β P B → (t :+ (β :+ P)) :- (β :+ (B :+ P)) := t :- B) refl t′ β P B))

------------------------------------------------------------------------
-- Steps and chains

module _ {e} {D : Set e} (d : ℕ) (tω : D → Point) where

  -- The embeddings of x and x′ are within w i in the coordinate i < d.
  Near : Point → D → D → Set ℓ₃
  Near w x x′ = ∀ i → i <ℕ d → ∣ tω x i - tω x′ i ∣ ≤ w i

  -- Every datum is joined to one with its embedding in the box, by
  -- finitely many steps no longer than the box is wide.
  JoinedToBox : (l u : Point) → Set (ℓ₃ ⊔ˡ e)
  JoinedToBox l u = ∀ x → Σ[ x′ ∈ D ] (_∈ᴮ[_,_] {d} (tω x′) l u × Star (Near (λ i → u i - l i)) x x′)

  -- Any two data are joined by finitely many steps of at most 1/[1+ n ].
  ChainConnected : Set (ℓ₃ ⊔ˡ e)
  ChainConnected = ∀ n x x′ → Star (Near (λ _ → 1/[1+ n ])) x x′

  -- If all embeddings lie in the box there is nothing to join.
  in-box⇒joined : ∀ {l u} → (∀ x → _∈ᴮ[_,_] {d} (tω x) l u) → JoinedToBox l u
  in-box⇒joined in-box x = x , in-box x , ε

  -- A step no longer than any side of the box exists, and the midpoint
  -- of the box is an embedding.
  connected⇒joined : IsArchimedean → ∀ {l u} → (∀ i → i <ℕ d → l i < u i) → (c : D) →
    _∈ᴮ[_,_] {d} (tω c) l u → ChainConnected → JoinedToBox l u
  connected⇒joined arch {l} {u} l<u c c∈ conn x =
    c , c∈ , Star.map (λ near i i<d → ≤-trans (near i i<d) (proj₂ short i i<d)) (conn (proj₁ short) x c)
    where
    short : Σ[ n ∈ ℕ ] (∀ i → i <ℕ d → 1/[1+ n ] ≤ (u i - l i))
    short = common-ℕ d (λ i m≤n h → ≤-trans (1/[1+]-anti m≤n) h)
                       (λ i i<d → small-ℕ arch (Equivalence.to x<y⇔0<y-x (l<u i i<d)))

  --------------------------------------------------------------------
  -- Data parametrised by a box

  -- Every datum has the embedding of some datum z, z in the box
  -- Πₑ<p [ l₀ e , u₀ e ] of Aᵖ, and the embedding of datum z is uniformly
  -- continuous in z.
  record FromBox (p : ℕ) (l₀ u₀ : Point) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e) where
    field
      datum   : ∀ z → _∈ᴮ[_,_] {p} z l₀ u₀ → D
      every   : ∀ x → Σ[ z ∈ Point ] Σ[ z∈ ∈ _∈ᴮ[_,_] {p} z l₀ u₀ ] (∀ i → i <ℕ d → tω (datum z z∈) i ≈ tω x i)
      modulus : ℕ → ℕ
      est     : ∀ n z z′ z∈ z′∈ → Close p 1/[1+ modulus n ] z z′ → Close d 1/[1+ n ] (tω (datum z z∈)) (tω (datum z′ z′∈))

  -- The segment from z to z′, cut finely enough.
  from-box⇒connected : IsArchimedean → ∀ {p l₀ u₀} → FromBox p l₀ u₀ → ChainConnected
  from-box⇒connected arch {p} {l₀} {u₀} box n x x′ =
    (λ i i<d → same n (sym (proj₂ (proj₂ (every x)) i i<d)))
      ◅ (first ◅ walk (suc K) ℕP.≤-refl)
      ◅◅ (last ◅ (λ i i<d → same n (proj₂ (proj₂ (every x′)) i i<d)) ◅ ε)
    where
    open FromBox box

    same : ∀ m {s t} → s ≈ t → ∣ s - t ∣ ≤ 1/[1+ m ]
    same m {s} {t} s≈t = ≈0⇒∣∣≤ (trans (+-cong s≈t refl) (-‿inverseʳ t)) (0≤1/[1+] m)

    z z′ : Point
    z  = proj₁ (every x)
    z′ = proj₁ (every x′)

    z∈ = proj₁ (proj₂ (every x))
    z′∈ = proj₁ (proj₂ (every x′))

    fine = gridᴮ-fine arch p l₀ u₀ (modulus n)

    K : ℕ
    K = proj₁ fine

    at : ∀ j → j ℕ.≤ suc K → D
    at j j≤ = datum (gridᴮ K z z′ j) (gridᴮ-∈ K j≤ z∈ z′∈)

    first : Near (λ _ → 1/[1+ n ]) (datum z z∈) (at 0 ℕ.z≤n)
    first = est n _ _ z∈ _ (λ i _ → same (modulus n) (sym (gridᴮ-start K z z′ i)))

    last : Near (λ _ → 1/[1+ n ]) (at (suc K) ℕP.≤-refl) (datum z′ z′∈)
    last = est n _ _ _ z′∈ (λ i _ → same (modulus n) (gridᴮ-end K z z′ i))

    walk : ∀ j j≤ → Star (Near (λ _ → 1/[1+ n ])) (at 0 ℕ.z≤n) (at j j≤)
    walk zero    ℕ.z≤n = ε
    walk (suc j) j<    = walk j (ℕP.<⇒≤ j<) ◅◅ (est n _ _ _ _ (proj₂ fine z z′ z∈ z′∈ j) ◅ ε)

------------------------------------------------------------------------
-- Affine on all data

module _ {e} {D : Set e} (d k : ℕ) (tω tstar : D → Point) where

  -- tstar − M · tω does not change along a step.
  small-step : ∀ {l u} → CoversBox d k tω tstar l u → (M : ℕ → ℕ → A) (β : ℕ → A) →
    (∀ x → _∈ᴮ[_,_] {d} (tω x) l u → ∀ j → j <ℕ k → tstar x j ≈ (β j + (Σ[< d ] (λ i → M j i * tω x i)))) →
    ∀ x x′ → Near d tω (λ i → u i - l i) x x′ → ∀ j → j <ℕ k →
    (tstar x j - (Σ[< d ] (λ i → M j i * tω x i))) ≈ (tstar x′ j - (Σ[< d ] (λ i → M j i * tω x′ i)))
  small-step {l} {u} cov M β aff x x′ near j j<k = cancel
    (trans (+-cong refl (sym (aff y₂ (hits c₂ c₂∈) j j<k)))
    (trans (sufficient x y₂ x′ y₁ equal j j<k)
           (+-cong refl (aff y₁ (hits c₁ c₁∈) j j<k))))
    (trans (sym (Σ-+ (λ i → M j i * tω x i) (λ i → M j i * tω y₂ i) d))
    (trans (Σ-cong< d (λ i i<d →
              trans (sym (distribˡ (M j i) (tω x i) (tω y₂ i)))
              (trans (*-cong refl (equal i i<d)) (distribˡ (M j i) (tω x′ i) (tω y₁ i)))))
           (Σ-+ (λ i → M j i * tω x′ i) (λ i → M j i * tω y₁ i) d)))
    where
    open CoversBox cov

    -- c₂ − c₁ = tω x′ − tω x.
    c₁ c₂ : Point
    c₁ i = ((l i + u i) + (tω x i - tω x′ i)) * ½
    c₂ i = ((l i + u i) + (tω x′ i - tω x i)) * ½

    flip : ∀ s t → (- (s - t)) ≈ (t - s)
    flip = solve 2 (λ s t → :- (s :- t) := t :- s) refl

    c₁∈ : _∈ᴮ[_,_] {d} c₁ l u
    c₁∈ i i<d = centred (∣∣≤-lower (near i i<d)) (∣∣≤-upper (near i i<d))

    c₂∈ : _∈ᴮ[_,_] {d} c₂ l u
    c₂∈ i i<d = centred (≤-respˡ-≈ (flip (tω x i) (tω x′ i)) (∣∣≤-upper (near i i<d)))
                        (≤-respˡ-≈ (sym (flip (tω x′ i) (tω x i))) (∣∣≤-lower (near i i<d)))

    hits : ∀ y → _∈ᴮ[_,_] {d} y l u → _∈ᴮ[_,_] {d} (tω (section y)) l u
    hits = section-in-box d k tω tstar cov

    y₁ y₂ : D
    y₁ = section c₁
    y₂ = section c₂

    equal : ∀ i → i <ℕ d → (tω x i + tω y₂ i) ≈ (tω x′ i + tω y₁ i)
    equal i i<d = trans (+-cong refl (attains c₂ c₂∈ i i<d))
                  (trans (balance (tω x i) (tω x′ i) (l i + u i))
                         (+-cong refl (sym (attains c₁ c₁∈ i i<d))))

  joined-affine : IsArchimedean → ∀ l u → (∀ i → i <ℕ d → l i < u i) →
    CoversBox d k tω tstar l u → JoinedToBox d tω l u → IsAffine d k tω tstar
  joined-affine arch l u l<u cov joined = M , β , λ x j j<k →
    trans (solve 2 (λ t s → t := (t :- s) :+ s) refl (tstar x j) (Mt x j))
    (+-cong (trans (along (proj₂ (proj₂ (joined x))) j j<k) (end x j j<k)) refl)
    where
    aff = embedder-affine-on-box d k tω tstar arch l u l<u cov

    M : ℕ → ℕ → A
    M = proj₁ aff

    β : ℕ → A
    β = proj₁ (proj₂ aff)

    Mt : D → ℕ → A
    Mt x j = Σ[< d ] (λ i → M j i * tω x i)

    along : ∀ {x x′} → Star (Near d tω (λ i → u i - l i)) x x′ → ∀ j → j <ℕ k →
            (tstar x j - Mt x j) ≈ (tstar x′ j - Mt x′ j)
    along ε j j<k = refl
    along {x} (_◅_ {j = y} near chain) j j<k =
      trans (small-step cov M β (proj₂ (proj₂ aff)) x y near j j<k) (along chain j j<k)

    end : ∀ x j → j <ℕ k → (tstar (proj₁ (joined x)) j - Mt (proj₁ (joined x)) j) ≈ β j
    end x j j<k = trans (+-cong (proj₂ (proj₂ aff) (proj₁ (joined x)) (proj₁ (proj₂ (joined x))) j j<k) refl)
                        (solve 2 (λ b s → (b :+ s) :- s := b) refl (β j) (Mt (proj₁ (joined x)) j))

  joined-sum-sufficient : IsArchimedean → ∀ l u → (∀ i → i <ℕ d → l i < u i) →
    CoversBox d k tω tstar l u → JoinedToBox d tω l u → SumSufficient d k tω tstar
  joined-sum-sufficient arch l u l<u cov joined =
    affine⇒sum-sufficient d k tω tstar (joined-affine arch l u l<u cov joined)

  -- The section at the lower corner is a datum sent into the box.
  covers-connected⇒joined : IsArchimedean → ∀ l u → (∀ i → i <ℕ d → l i < u i) →
    CoversBox d k tω tstar l u → ChainConnected d tω → JoinedToBox d tω l u
  covers-connected⇒joined arch l u l<u cov = connected⇒joined d tω arch l<u (CoversBox.section cov l)
    (section-in-box d k tω tstar cov l (λ i i<d → mk∈ ≤-refl (<⇒≤ (l<u i i<d))))

  box-data-affine : IsArchimedean → ∀ l u → (∀ i → i <ℕ d → l i < u i) → CoversBox d k tω tstar l u →
    ∀ {p l₀ u₀} → FromBox d tω p l₀ u₀ → IsAffine d k tω tstar
  box-data-affine arch l u l<u cov box = joined-affine arch l u l<u cov
    (covers-connected⇒joined arch l u l<u cov (from-box⇒connected d tω arch box))

  box-data-sum-sufficient : IsArchimedean → ∀ l u → (∀ i → i <ℕ d → l i < u i) → CoversBox d k tω tstar l u →
    ∀ {p l₀ u₀} → FromBox d tω p l₀ u₀ → SumSufficient d k tω tstar
  box-data-sum-sufficient arch l u l<u cov box =
    affine⇒sum-sufficient d k tω tstar (box-data-affine arch l u l<u cov box)

------------------------------------------------------------------------
-- A network on a box of inputs

Inputs : ℕ → Point → Point → Set (a ⊔ˡ ℓ₃)
Inputs p l₀ u₀ = Σ[ z ∈ Point ] _∈ᴮ[_,_] {p} z l₀ u₀

module _ (p : ℕ) (l₀ u₀ : Point) (d : ℕ) (φ : Point → Point)
         (φ-uc : ∀ i → i <ℕ d → IsUniformlyContinuousᴮ p l₀ u₀ (λ z → φ z i)) where

  inputs-from-box : FromBox {D = Inputs p l₀ u₀} d (λ x → φ (proj₁ x)) p l₀ u₀
  inputs-from-box = record
    { datum   = _,_
    ; every   = λ x → proj₁ x , proj₂ x , λ i i<d → refl
    ; modulus = proj₁ common
    ; est     = λ n z z′ z∈ z′∈ → proj₂ common n z z′ z∈ z′∈
    }
    where common = ucᴮ-common d φ φ-uc

  network-affine : IsArchimedean → ∀ k (tstar : Inputs p l₀ u₀ → Point) l u → (∀ i → i <ℕ d → l i < u i) →
    CoversBox d k (λ x → φ (proj₁ x)) tstar l u → IsAffine d k (λ x → φ (proj₁ x)) tstar
  network-affine arch k tstar l u l<u cov =
    box-data-affine d k (λ x → φ (proj₁ x)) tstar arch l u l<u cov inputs-from-box
