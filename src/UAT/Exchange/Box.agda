{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sums in Aᵈ: exchanges of pairs stably link any two sets with equal
-- sums, when the embeddings cover a box and every datum is joined to
-- the box by small steps.  Nothing is assumed of continuity, the
-- Archimedean property, completeness or a total order.
--
--   Points d        (Aᵈ, +, 0): pointwise addition, equality on i < d
--   box-linked      StablyLinkedAt (Points d) tω 2 n, for every n
--   box-sufficient  so a congruent, cancellative posterior relation for
--                   which tω is sufficient up to 2 has it sufficient at
--                   every size
--   forget          the box hypothesis CoversBox d k tω tstar asks
--                   things of a statistic tstar; with k = 0 it only says
--                   that tω has a section over the box
--
-- The box and the chains are those of UAT.Pairs.Embedder and
-- UAT.Pairs.Connected.
--
-- Route.  Let c be the midpoint of the box.
--   (i)   A step x → x′ of a chain gives (x , c₂) → (x′ , c₁) with c₁,
--         c₂ in the box, so with box data added every datum is replaced
--         by one sent into the box.
--   (ii)  (y , c) → (m , m), m the midpoint.  Repeating k times turns y
--         and 2ᵏ − 1 copies of c into 2ᵏ copies of c + (y − c)/2ᵏ.
--   (iii) With 2ᵏ ≥ N, one copy from each of the N data can be merged by
--         (c + v , c + w) → (c + v + w , c) without leaving the box.
--         The result depends only on the sum of the data.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Exchange.Box
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing; CommutativeMonoid)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; length; map; replicate)
open import Data.List.Properties using (++-assoc; length-++)
open import Data.List.Relation.Binary.Permutation.Propositional using (prep; swap; ↭-refl; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (shift; ++-comm; ++⁺ˡ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
import Relation.Binary.PropositionalEquality.Core as ≡
open ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L using (∣∣≤-lower; ∣∣≤-upper; ≤⇒0≤-; 0≤-⇒≤)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; +-mono-≤)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Pairs.Embedder F L using (CoversBox; section-in-box)
open import UAT.Pairs.Connected F L using (Near; JoinedToBox)

import UAT.Exchange.Base as Base
import UAT.Exchange.Chains as Chains
open import UAT.Exchange.Theorem using (stably-linked-theorem)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The monoid

Points : ℕ → CommutativeMonoid a ℓ
Points d = record
  { Carrier = Point
  ; _≈_     = λ x y → ∀ i → i <ℕ d → x i ≈ y i
  ; _∙_     = λ x y i → x i + y i
  ; ε       = λ _ → 0#
  ; isCommutativeMonoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record
          { isEquivalence = record
            { refl  = λ _ _ → refl
            ; sym   = λ p i h → sym (p i h)
            ; trans = λ p q i h → trans (p i h) (q i h)
            }
          ; ∙-cong = λ p q i h → +-cong (p i h) (q i h)
          }
        ; assoc = λ x y z i _ → +-assoc (x i) (y i) (z i)
        }
      ; identity = (λ x i _ → +-identityˡ (x i)) , (λ x i _ → +-identityʳ (x i))
      }
    ; comm = λ x y i _ → +-comm (x i) (y i)
    }
  }

------------------------------------------------------------------------
-- Scalars

private
  ½ : A
  ½ = 1/[1+ 1 ]

  2½ : (½ + ½) ≈ 1#
  2½ = trans (solve 1 (λ t → t :+ t := (con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* t) refl ½)
             (1/[1+]-inverse 1)

  ⋆2½ : ∀ t → (t * (½ + ½)) ≈ t
  ⋆2½ t = trans (*-cong refl 2½) (*-identityʳ t)

  halve : ∀ t → ((t + t) * ½) ≈ t
  halve t = trans (solve 2 (λ t h → (t :+ t) :* h := t :* (h :+ h)) refl t ½) (⋆2½ t)

  add≤ : ∀ {x y z w} → x ≤ y → z ≤ w → (x + z) ≤ (y + w)
  add≤ {x} {y} {z} {w} p q =
    ≤-trans (+-mono-≤ z p) (≤-respˡ-≈ (+-comm z y) (≤-respʳ-≈ (+-comm w y) (+-mono-≤ y q)))

  -- The midpoint of two points of [ l , u ] is in it.
  mid∈ : ∀ {l u y z} → y ∈[ l , u ] → z ∈[ l , u ] → ((y + z) * ½) ∈[ l , u ]
  mid∈ {l} {u} y∈ z∈ = mk∈
    (≤-respˡ-≈ (halve l) (*-mono-≤-nonneg (0≤1/[1+] 1) (add≤ (_∈[_,_].lo y∈) (_∈[_,_].lo z∈))))
    (≤-respʳ-≈ (halve u) (*-mono-≤-nonneg (0≤1/[1+] 1) (add≤ (_∈[_,_].hi y∈) (_∈[_,_].hi z∈))))

  -- A point at most half a width from the midpoint of [ l , u ].
  centred : ∀ {l u e} → e ≤ (u - l) → (- e) ≤ (u - l) → (((l + u) + e) * ½) ∈[ l , u ]
  centred {l} {u} {e} e≤ -e≤ = mk∈
    (≤-respˡ-≈ (halve l) (*-mono-≤-nonneg (0≤1/[1+] 1) below))
    (≤-respʳ-≈ (halve u) (*-mono-≤-nonneg (0≤1/[1+] 1) above))
    where
    below : (l + l) ≤ ((l + u) + e)
    below = ≤-respˡ-≈ (solve 2 (λ l e → l :+ (:- e :+ (l :+ e)) := l :+ l) refl l e)
              (≤-respʳ-≈ (solve 3 (λ l u e → l :+ ((u :- l) :+ (l :+ e)) := (l :+ u) :+ e) refl l u e)
                 (add≤ ≤-refl (+-mono-≤ (l + e) -e≤)))

    above : ((l + u) + e) ≤ (u + u)
    above = ≤-respˡ-≈ (+-comm e (l + u))
              (≤-respʳ-≈ (solve 2 (λ l u → (u :- l) :+ (l :+ u) := u :+ u) refl l u)
                 (+-mono-≤ (l + u) e≤))

  -- Two points symmetric about the midpoint, at the distance y − x.
  balance : ∀ x y s → (x + ((s + (y - x)) * ½)) ≈ (y + ((s + (x - y)) * ½))
  balance x y s =
    trans (solve 4 (λ x y s h → x :+ (s :+ (y :- x)) :* h := (x :+ (s :+ (x :- y)) :* h) :+ (y :- x) :* (h :+ h))
                 refl x y s ½)
    (trans (+-cong refl (⋆2½ (y - x)))
           (solve 4 (λ x y s h → (x :+ (s :+ (x :- y)) :* h) :+ (y :- x) := y :+ (s :+ (x :- y)) :* h)
                  refl x y s ½))

  -- 2ᵏ = suc (r k)
  r : ℕ → ℕ
  r zero    = 0
  r (suc k) = r k ℕ.+ suc (r k)

  k≤r : ∀ k → k ℕ.≤ r k
  k≤r zero    = ℕ.z≤n
  k≤r (suc k) = ℕP.≤-trans (ℕ.s≤s (k≤r k)) (ℕP.m≤n+m (suc (r k)) (r k))

  -- 1/2ᵏ
  ½^ : ℕ → A
  ½^ zero    = 1#
  ½^ (suc k) = ½^ k * ½

  0≤½^ : ∀ k → 0# ≤ ½^ k
  0≤½^ zero    = ≤-respʳ-≈ 2½ (≤-respˡ-≈ (+-identityˡ 0#) (add≤ (0≤1/[1+] 1) (0≤1/[1+] 1)))
  0≤½^ (suc k) = ≤-respˡ-≈ (zeroˡ ½) (*-mono-≤-nonneg (0≤1/[1+] 1) (0≤½^ k))

  times : ℕ → A → A
  times zero    x = 0#
  times (suc n) x = x + times n x

  times-cong : ∀ n {x y} → x ≈ y → times n x ≈ times n y
  times-cong zero    e = refl
  times-cong (suc n) e = +-cong e (times-cong n e)

  times-+ : ∀ m n x → times (m ℕ.+ n) x ≈ (times m x + times n x)
  times-+ zero    n x = sym (+-identityˡ _)
  times-+ (suc m) n x = trans (+-cong refl (times-+ m n x)) (sym (+-assoc _ _ _))

  times-add : ∀ n x y → times n (x + y) ≈ (times n x + times n y)
  times-add zero    x y = sym (+-identityˡ _)
  times-add (suc n) x y = trans (+-cong refl (times-add n x y))
    (solve 4 (λ x y s t → (x :+ y) :+ (s :+ t) := (x :+ s) :+ (y :+ t)) refl x y (times n x) (times n y))

  times-* : ∀ n h x → times n (h * x) ≈ (times n x * h)
  times-* zero    h x = sym (zeroˡ h)
  times-* (suc n) h x = trans (+-cong refl (times-* n h x))
    (solve 3 (λ h x s → h :* x :+ s :* h := (x :+ s) :* h) refl h x (times n x))

  times-nonneg : ∀ n {x} → 0# ≤ x → 0# ≤ times n x
  times-nonneg zero    p = ≤-refl
  times-nonneg (suc n) p = ≤-respˡ-≈ (+-identityˡ 0#) (add≤ p (times-nonneg n p))

  times-mono : ∀ {m n x} → 0# ≤ x → m ℕ.≤ n → times m x ≤ times n x
  times-mono {n = n} p ℕ.z≤n       = times-nonneg n p
  times-mono         p (ℕ.s≤s m≤n) = add≤ ≤-refl (times-mono p m≤n)

  -- 2ᵏ · 1/2ᵏ = 1
  times-½^ : ∀ k → times (suc (r k)) (½^ k) ≈ 1#
  times-½^ zero    = +-identityʳ 1#
  times-½^ (suc k) =
    trans (times-+ (suc (r k)) (suc (r k)) (½^ (suc k)))
    (trans (sym (times-add (suc (r k)) (½^ (suc k)) (½^ (suc k))))
    (trans (times-cong (suc (r k)) (trans (sym (distribˡ (½^ k) ½ ½)) (⋆2½ (½^ k))))
           (times-½^ k)))

------------------------------------------------------------------------
-- Forgetting the statistic

forget : ∀ {e} {D : Set e} {d k} {tω tstar : D → Point} {l u} →
         CoversBox d k tω tstar l u → CoversBox d 0 tω tω l u
forget cov = record
  { section    = CoversBox.section cov
  ; attains    = CoversBox.attains cov
  ; modulus    = λ n → n
  ; continuous = λ _ _ _ _ _ _ _ ()
  ; sufficient = λ _ _ _ _ _ _ ()
  }

------------------------------------------------------------------------
-- Statements

module _ {e} {D : Set e} (d : ℕ) (tω : D → Point) where
  open Base (Points d)

  BoxLinked : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e)
  BoxLinked = ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → CoversBox d 0 tω tω l u → JoinedToBox d tω l u →
              ∀ n → StablyLinkedAt tω 2 n

  BoxSufficient : ∀ s → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ e ⊔ˡ lsuc s)
  BoxSufficient s = ∀ l u → (∀ i → i <ℕ d → l i ≤ u i) → CoversBox d 0 tω tω l u → JoinedToBox d tω l u →
                    (_~_ : Rel (List D) s) → IsPosterior _~_ → Congruent _~_ 2 → Cancellative _~_ →
                    SufficientUpTo tω _~_ 2 → ∀ n → SufficientAt tω _~_ n

------------------------------------------------------------------------
-- Proofs

module Proof {e} {D : Set e} (d : ℕ) (tω : D → Point) (l u : Point)
         (l≤u : ∀ i → i <ℕ d → l i ≤ u i)
         (cov : CoversBox d 0 tω tω l u)
         (joined : JoinedToBox d tω l u) where

  open CoversBox cov using (section; attains)
  open Base (Points d)
  open Chains (Points d) tω
  private
    module P = CommutativeMonoid (Points d)

    1≤2 : 1 ℕ.≤ 2
    1≤2 = ℕ.s≤s ℕ.z≤n

    2≤2 : 2 ℕ.≤ 2
    2≤2 = ℕ.s≤s (ℕ.s≤s ℕ.z≤n)

    InBox : Point → Set ℓ₃
    InBox y = _∈ᴮ[_,_] {d} y l u

    Boxed : D → Set ℓ₃
    Boxed x = InBox (tω x)

    hits : ∀ y → InBox y → Boxed (section y)
    hits = section-in-box d 0 tω tω cov

    -- A single exchange of two data for two others.
    pair : ∀ x y z w rest → (∀ i → i <ℕ d → (tω x i + tω y i) ≈ (tω z i + tω w i)) →
           Linked tω 2 (x ∷ y ∷ rest) (z ∷ w ∷ rest)
    pair x y z w rest h = linked-exchange (x ∷ y ∷ []) (z ∷ w ∷ []) rest ≡.refl 2≤2
      (λ i i<d → trans (+-cong refl (+-identityʳ _)) (trans (h i i<d) (sym (+-cong refl (+-identityʳ _)))))

    one : ∀ x y rest → (∀ i → i <ℕ d → tω x i ≈ tω y i) → Linked tω 2 (x ∷ rest) (y ∷ rest)
    one x y rest h = linked-one rest 1≤2 h

    c : Point
    c i = (l i + u i) * ½

    l∈ : InBox l
    l∈ i i<d = mk∈ ≤-refl (l≤u i i<d)

    u∈ : InBox u
    u∈ i i<d = mk∈ (l≤u i i<d) ≤-refl

    c∈ : InBox c
    c∈ i i<d = mid∈ (l∈ i i<d) (u∈ i i<d)

    C : D
    C = section c

    C-at : ∀ i → i <ℕ d → tω C i ≈ c i
    C-at = attains c c∈

    C∈ : Boxed C
    C∈ = hits c c∈

    --------------------------------------------------------------------
    -- (i) Into the box

    flip : ∀ s t → (- (s - t)) ≈ (t - s)
    flip = solve 2 (λ s t → :- (s :- t) := t :- s) refl

    reduce : ∀ {x x″} → Star (Near d tω (λ i → u i - l i)) x x″ →
             Σ[ P ∈ List D ] Σ[ Q ∈ List D ]
               (All Boxed P × All Boxed Q × length P ≡ length Q × Linked tω 2 (x ∷ P) (x″ ∷ Q))
    reduce ε = [] , [] , [] , [] , ≡.refl , ε
    reduce {x} {x″} (_◅_ {j = y} near chain) =
      let P , Q , P∈ , Q∈ , len , lnk = reduce chain
      in s₂ ∷ P , Q ++ [ s₁ ] , hits c₂ c₂∈ ∷ P∈ , ++⁺ Q∈ (hits c₁ c₁∈ ∷ [])
       , ≡.trans (≡.cong suc len) (≡.trans (≡.sym (ℕP.+-comm (length Q) 1)) (≡.sym (length-++ Q)))
       , pair x s₂ y s₁ P equal
         ◅◅ linked-permute (prep y (↭-sym (++-comm P [ s₁ ])))
         ◅◅ linked-++ʳ [ s₁ ] lnk
      where
      c₁ c₂ : Point
      c₁ i = ((l i + u i) + (tω x i - tω y i)) * ½
      c₂ i = ((l i + u i) + (tω y i - tω x i)) * ½

      c₁∈ : InBox c₁
      c₁∈ i i<d = centred (∣∣≤-lower (near i i<d)) (∣∣≤-upper (near i i<d))

      c₂∈ : InBox c₂
      c₂∈ i i<d = centred (≤-respˡ-≈ (flip (tω x i) (tω y i)) (∣∣≤-upper (near i i<d)))
                          (≤-respˡ-≈ (sym (flip (tω y i) (tω x i))) (∣∣≤-lower (near i i<d)))

      s₁ s₂ : D
      s₁ = section c₁
      s₂ = section c₂

      equal : ∀ i → i <ℕ d → (tω x i + tω s₂ i) ≈ (tω y i + tω s₁ i)
      equal i i<d = trans (+-cong refl (attains c₂ c₂∈ i i<d))
                    (trans (balance (tω x i) (tω y i) (l i + u i))
                           (+-cong refl (sym (attains c₁ c₁∈ i i<d))))

    boxify : ∀ xs → Σ[ P ∈ List D ] Σ[ X ∈ List D ]
               (All Boxed P × All Boxed X × length X ≡ length xs ℕ.+ length P × Linked tω 2 (xs ++ P) X)
    boxify []       = [] , [] , [] , [] , ≡.refl , ε
    boxify (x ∷ xs) =
      let x″ , x″∈ , chain = joined x
          P₁ , Q₁ , P∈ , Q∈ , len , lnk = reduce chain
          P₂ , X₂ , P₂∈ , X∈ , len₂ , lnk₂ = boxify xs
      in P₁ ++ P₂ , (x″ ∷ Q₁) ++ X₂ , ++⁺ P∈ P₂∈ , x″∈ ∷ ++⁺ Q∈ X∈
       , ≡.cong suc (size P₁ Q₁ P₂ X₂ len len₂)
       , linked-permute (middle↭ [ x ] xs P₁ P₂) ◅◅ linked-++ lnk lnk₂
      where
      open +-*-Solver using () renaming (solve to nsolve; _:+_ to _⊞_; _:=_ to _⊜_)
      size : ∀ (P₁ Q₁ P₂ X₂ : List D) → length P₁ ≡ length Q₁ → length X₂ ≡ length xs ℕ.+ length P₂ →
             length (Q₁ ++ X₂) ≡ length xs ℕ.+ length (P₁ ++ P₂)
      size P₁ Q₁ P₂ X₂ len len₂ =
        ≡.trans (length-++ Q₁)
        (≡.trans (≡.cong₂ ℕ._+_ (≡.sym len) len₂)
        (≡.trans (nsolve 3 (λ p n q → p ⊞ (n ⊞ q) ⊜ n ⊞ (p ⊞ q)) ≡.refl (length P₁) (length xs) (length P₂))
                 (≡.cong (length xs ℕ.+_) (≡.sym (length-++ P₁)))))

    --------------------------------------------------------------------
    -- (ii) Halving towards the midpoint

    H : D → ℕ → D
    H x zero    = x
    H x (suc k) = section (λ i → (tω (H x k) i + c i) * ½)

    H-spec : ∀ x → Boxed x → ∀ k →
             Boxed (H x k) × (∀ i → i <ℕ d → (tω (H x k) i - c i) ≈ ((tω x i - c i) * ½^ k))
    H-spec x x∈ zero    = x∈ , λ i _ → sym (*-identityʳ _)
    H-spec x x∈ (suc k) = hits m m∈ , λ i i<d →
      trans (+-cong (attains m m∈ i i<d) refl)
      (trans (+-cong refl (-‿cong (sym (⋆2½ (c i)))))
      (trans (solve 3 (λ t c h → (t :+ c) :* h :- c :* (h :+ h) := (t :- c) :* h) refl (tω (H x k) i) (c i) ½)
      (trans (*-cong (proj₂ ih i i<d) refl) (*-assoc _ _ _))))
      where
      ih = H-spec x x∈ k
      m : Point
      m i = (tω (H x k) i + c i) * ½
      m∈ : InBox m
      m∈ i i<d = mid∈ (proj₁ ih i i<d) (c∈ i i<d)

    -- (y , c) → (m , m), in one halving step.
    midpoint : ∀ x → Boxed x → ∀ k i → i <ℕ d →
               (tω (H x k) i + tω C i) ≈ (tω (H x (suc k)) i + tω (H x (suc k)) i)
    midpoint x x∈ k i i<d =
      sym (trans (+-cong at at) (trans (sym (distribˡ _ ½ ½)) (trans (⋆2½ _) (+-cong refl (sym (C-at i i<d))))))
      where
      m∈ : InBox (λ i → (tω (H x k) i + c i) * ½)
      m∈ i i<d = mid∈ (proj₁ (H-spec x x∈ k) i i<d) (c∈ i i<d)
      at : tω (H x (suc k)) i ≈ ((tω (H x k) i + c i) * ½)
      at = attains _ m∈ i i<d

    pairs : ∀ x y z → (∀ i → i <ℕ d → (tω x i + tω y i) ≈ (tω z i + tω z i)) → ∀ n →
            Linked tω 2 (replicate n x ++ replicate n y) (replicate n z ++ replicate n z)
    pairs x y z h zero    = ε
    pairs x y z h (suc n) =
         linked-permute (prep x (shift y (replicate n x) (replicate n y)))
      ◅◅ pair x y z z (replicate n x ++ replicate n y) h
      ◅◅ linked-++ˡ (z ∷ z ∷ []) (pairs x y z h n)
      ◅◅ linked-permute (prep z (↭-sym (shift z (replicate n z) (replicate n z))))

    single : ∀ x → Boxed x → ∀ k → Linked tω 2 (x ∷ replicate (r k) C) (replicate (suc (r k)) (H x k))
    single x x∈ zero    = ε
    single x x∈ (suc k) =
         linked-≡ (≡.cong (x ∷_) (replicate-+ (r k) (suc (r k)) C))
      ◅◅ linked-++ʳ (replicate (suc (r k)) C) (single x x∈ k)
      ◅◅ pairs (H x k) C (H x (suc k)) (midpoint x x∈ k) (suc (r k))
      ◅◅ linked-≡ (≡.sym (replicate-+ (suc (r k)) (suc (r k)) (H x (suc k))))

    copies-[] : ∀ m → copies m [] ≡ []
    copies-[] zero    = ≡.refl
    copies-[] (suc m) = copies-[] m

    many : ∀ k xs → All Boxed xs →
           Linked tω 2 (xs ++ replicate (length xs ℕ.* r k) C) (copies (suc (r k)) (map (λ x → H x k) xs))
    many k []       []         = linked-≡ (≡.sym (copies-[] (suc (r k))))
    many k (x ∷ xs) (x∈ ∷ xs∈) =
         linked-≡ (≡.cong ((x ∷ xs) ++_) (replicate-+ (r k) (length xs ℕ.* r k) C))
      ◅◅ linked-permute (middle↭ [ x ] xs (replicate (r k) C) (replicate (length xs ℕ.* r k) C))
      ◅◅ linked-++ (single x x∈ k) (many k xs xs∈)
      ◅◅ linked-permute (copies-∷ (suc (r k)) (H x k) (map (λ x → H x k) xs))

    --------------------------------------------------------------------
    -- (iii) Merging

    -- The sum of the displacements from the midpoint.
    S : ℕ → List D → Point
    S k []       i = 0#
    S k (x ∷ xs) i = (tω (H x k) i - c i) + S k xs i

    half : Point
    half i = u i - c i

    0≤half : ∀ i → i <ℕ d → 0# ≤ half i
    0≤half i i<d = ≤⇒0≤- (_∈[_,_].hi (c∈ i i<d))

    lower : ∀ i → (l i - c i) ≈ (- half i)
    lower i =
      trans (solve 3 (λ l u h → l :- (l :+ u) :* h := (:- (u :- (l :+ u) :* h)) :+ ((l :+ u) :- (l :+ u) :* (h :+ h)))
                   refl (l i) (u i) ½)
      (trans (+-cong refl (trans (+-cong refl (-‿cong (⋆2½ _))) (-‿inverseʳ _))) (+-identityʳ _))

    -- Small k j w: w is within j times half the width over 2ᵏ.
    Small : ℕ → ℕ → Point → Set ℓ₃
    Small k j w = ∀ i → i <ℕ d → ((- times j (half i * ½^ k)) ≤ w i) × (w i ≤ times j (half i * ½^ k))

    S-small : ∀ k xs → All Boxed xs → Small k (length xs) (S k xs)
    S-small k []       []         i i<d = ≤-respˡ-≈ (solve 0 (con (+ 0) := :- con (+ 0)) refl) ≤-refl , ≤-refl
    S-small k (x ∷ xs) (x∈ ∷ xs∈) i i<d =
        ≤-respˡ-≈ (solve 2 (λ h s → (:- h) :+ (:- s) := :- (h :+ s)) refl _ _)
          (add≤ below (proj₁ (S-small k xs xs∈ i i<d)))
      , add≤ above (proj₂ (S-small k xs xs∈ i i<d))
      where
      w≈ : (tω (H x k) i - c i) ≈ ((tω x i - c i) * ½^ k)
      w≈ = proj₂ (H-spec x x∈ k) i i<d

      above : (tω (H x k) i - c i) ≤ (half i * ½^ k)
      above = ≤-respˡ-≈ (sym w≈) (*-mono-≤-nonneg (0≤½^ k) (+-mono-≤ (- c i) (_∈[_,_].hi (x∈ i i<d))))

      below : (- (half i * ½^ k)) ≤ (tω (H x k) i - c i)
      below = ≤-respˡ-≈ (trans (*-cong (lower i) refl)
                               (solve 2 (λ h e → (:- h) :* e := :- (h :* e)) refl (half i) (½^ k)))
                (≤-respʳ-≈ (sym w≈)
                  (*-mono-≤-nonneg (0≤½^ k) (+-mono-≤ (- c i) (_∈[_,_].lo (x∈ i i<d)))))

    merged : ℕ → List D → Point
    merged k xs i = c i + S k xs i

    merged∈ : ∀ k xs → All Boxed xs → length xs ℕ.≤ suc (r k) → InBox (merged k xs)
    merged∈ k xs xs∈ le i i<d = mk∈
      (≤-respˡ-≈ (trans (+-cong refl (sym (lower i))) (solve 2 (λ c l → c :+ (l :- c) := l) refl (c i) (l i)))
        (add≤ ≤-refl (≤-trans neg (proj₁ small))))
      (≤-respʳ-≈ (solve 2 (λ c u → c :+ (u :- c) := u) refl (c i) (u i))
        (add≤ ≤-refl (≤-trans (proj₂ small) bound)))
      where
      small = S-small k xs xs∈ i i<d

      bound : times (length xs) (half i * ½^ k) ≤ half i
      bound = ≤-respˡ-≈ (sym (times-* (length xs) (half i) (½^ k)))
                (≤-respʳ-≈ (*-identityˡ (half i))
                  (*-mono-≤-nonneg (0≤half i i<d)
                    (≤-respʳ-≈ (times-½^ k) (times-mono (0≤½^ k) le))))

      neg : (- half i) ≤ (- times (length xs) (half i * ½^ k))
      neg = 0≤-⇒≤ (≤-respʳ-≈ (solve 2 (λ h t → h :- t := (:- t) :- (:- h)) refl (half i) _) (≤⇒0≤- bound))

    merge : ∀ k xs → All Boxed xs → length xs ℕ.≤ suc (r k) →
            Linked tω 2 (C ∷ map (λ x → H x k) xs) (section (merged k xs) ∷ replicate (length xs) C)
    merge k [] [] le = one C (section (merged k [])) [] λ i i<d →
      trans (C-at i i<d) (sym (trans (attains _ (merged∈ k [] [] le) i i<d) (+-identityʳ _)))
    merge k (x ∷ xs) (x∈ ∷ xs∈) le =
         linked-permute (swap C (H x k) ↭-refl)
      ◅◅ linked-++ˡ [ H x k ] (merge k xs xs∈ le′)
      ◅◅ pair (H x k) (section (merged k xs)) (section (merged k (x ∷ xs))) C (replicate (length xs) C) equal
      where
      le′ : length xs ℕ.≤ suc (r k)
      le′ = ℕP.≤-trans (ℕP.n≤1+n _) le

      equal : ∀ i → i <ℕ d → (tω (H x k) i + tω (section (merged k xs)) i)
                             ≈ (tω (section (merged k (x ∷ xs))) i + tω C i)
      equal i i<d =
        trans (+-cong refl (attains _ (merged∈ k xs xs∈ le′) i i<d))
        (trans (solve 3 (λ t c s → t :+ (c :+ s) := (c :+ ((t :- c) :+ s)) :+ c) refl (tω (H x k) i) (c i) (S k xs i))
               (sym (+-cong (attains _ (merged∈ k (x ∷ xs) (x∈ ∷ xs∈) le) i i<d) (C-at i i<d))))

    -- The merged point depends only on the number of data and their sum.
    S-pool : ∀ k xs → All Boxed xs → ∀ i → i <ℕ d →
             S k xs i ≈ ((pool tω xs i - times (length xs) (c i)) * ½^ k)
    S-pool k []       []         i i<d =
      solve 1 (λ e → con (+ 0) := (con (+ 0) :- con (+ 0)) :* e) refl (½^ k)
    S-pool k (x ∷ xs) (x∈ ∷ xs∈) i i<d =
      trans (+-cong (proj₂ (H-spec x x∈ k) i i<d) (S-pool k xs xs∈ i i<d))
            (solve 5 (λ t c p s e → (t :- c) :* e :+ (p :- s) :* e := ((t :+ p) :- (c :+ s)) :* e)
                   refl (tω x i) (c i) (pool tω xs i) (times (length xs) (c i)) (½^ k))

    boxed-lists : ∀ xs ys → All Boxed xs → All Boxed ys → length xs ≡ length ys →
                  (∀ i → i <ℕ d → pool tω xs i ≈ pool tω ys i) → Stably 2 xs ys
    boxed-lists xs ys xs∈ ys∈ len same =
      pad , to xs xs∈ ≡.refl ◅◅ linked-copies m (one _ _ (replicate n C) meet) ◅◅ linked-sym (to ys ys∈ (≡.sym len))
      where
      n = length xs
      m = suc (r n)

      pad : List D
      pad = replicate (n ℕ.* r n) C ++ replicate m C

      n≤m : n ℕ.≤ m
      n≤m = ℕP.m≤n⇒m≤1+n (k≤r n)

      le : ∀ zs → length zs ≡ n → length zs ℕ.≤ m
      le zs lz = ℕP.≤-trans (ℕP.≤-reflexive lz) n≤m

      to : ∀ zs → All Boxed zs → length zs ≡ n →
           Linked tω 2 (zs ++ pad) (copies m (section (merged n zs) ∷ replicate n C))
      to zs zs∈ lz =
           linked-≡ (≡.sym (++-assoc zs (replicate (n ℕ.* r n) C) (replicate m C)))
        ◅◅ linked-++ʳ (replicate m C)
             (≡.subst (λ j → Linked tω 2 (zs ++ replicate (j ℕ.* r n) C) (copies m (map (λ x → H x n) zs)))
                      lz (many n zs zs∈))
        ◅◅ linked-permute (++-comm (copies m (map (λ x → H x n) zs)) (replicate m C))
        ◅◅ linked-permute (copies-∷ m C (map (λ x → H x n) zs))
        ◅◅ linked-copies m
             (≡.subst (λ j → Linked tω 2 (C ∷ map (λ x → H x n) zs) (section (merged n zs) ∷ replicate j C))
                      lz (merge n zs zs∈ (le zs lz)))

      meet : ∀ i → i <ℕ d → tω (section (merged n xs)) i ≈ tω (section (merged n ys)) i
      meet i i<d =
        trans (attains _ (merged∈ n xs xs∈ (le xs ≡.refl)) i i<d)
        (trans (+-cong refl
                 (trans (S-pool n xs xs∈ i i<d)
                 (trans (*-cong (+-cong (same i i<d)
                                        (-‿cong (reflexive (≡.cong (λ j → times j (c i)) len)))) refl)
                        (sym (S-pool n ys ys∈ i i<d)))))
               (sym (attains _ (merged∈ n ys ys∈ (le ys (≡.sym len))) i i<d)))

  linked-at : ∀ n → StablyLinkedAt tω 2 n
  linked-at n xs ys lx ly h =
    stably-cancel (P ++ P′)
      (stably-trans (stably left) (stably-trans middle (stably-sym (stably right))))
    where
    bx = boxify xs
    by = boxify ys
    P  = proj₁ bx
    X  = proj₁ (proj₂ bx)
    P′ = proj₁ by
    Y  = proj₁ (proj₂ by)
    P∈ = proj₁ (proj₂ (proj₂ bx))
    P′∈ = proj₁ (proj₂ (proj₂ by))
    X∈ = proj₁ (proj₂ (proj₂ (proj₂ bx)))
    Y∈ = proj₁ (proj₂ (proj₂ (proj₂ by)))
    lX = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ bx))))
    lY = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ by))))
    cX = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ bx))))
    cY = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ by))))

    left : Linked tω 2 (xs ++ (P ++ P′)) (X ++ P′)
    left = linked-≡ (≡.sym (++-assoc xs P P′)) ◅◅ linked-++ʳ P′ cX

    right : Linked tω 2 (ys ++ (P ++ P′)) (Y ++ P)
    right = linked-permute (++⁺ˡ ys (++-comm P P′))
         ◅◅ linked-≡ (≡.sym (++-assoc ys P′ P))
         ◅◅ linked-++ʳ P cY

    size : length (X ++ P′) ≡ length (Y ++ P)
    size = ≡.trans (length-++ X)
      (≡.trans (≡.cong (ℕ._+ length P′) (≡.trans lX (≡.cong (ℕ._+ length P) (≡.trans lx (≡.sym ly)))))
      (≡.trans (nsolve 3 (λ n p q → (n ⊞ p) ⊞ q ⊜ (n ⊞ q) ⊞ p) ≡.refl (length ys) (length P) (length P′))
      (≡.trans (≡.cong (ℕ._+ length P) (≡.sym lY)) (≡.sym (length-++ Y)))))
      where open +-*-Solver using () renaming (solve to nsolve; _:+_ to _⊞_; _:=_ to _⊜_)

    same : P._≈_ (pool tω (X ++ P′)) (pool tω (Y ++ P))
    same = P.trans (P.sym (linked-pool left))
      (P.trans (pool-++ xs (P ++ P′))
      (P.trans (P.∙-cong h (pool-↭ (++-comm P P′)))
      (P.trans (P.sym (pool-++ ys (P′ ++ P)))
      (P.trans (pool-↭ (++⁺ˡ ys (++-comm P′ P))) (linked-pool right)))))

    middle : Stably 2 (X ++ P′) (Y ++ P)
    middle = boxed-lists (X ++ P′) (Y ++ P) (++⁺ X∈ P′∈) (++⁺ Y∈ P∈) size same

box-linked : ∀ {e} {D : Set e} (d : ℕ) (tω : D → Point) → BoxLinked d tω
box-linked d tω = Proof.linked-at d tω

box-sufficient : ∀ {e s} {D : Set e} (d : ℕ) (tω : D → Point) → BoxSufficient d tω s
box-sufficient d tω l u l≤u cov joined _~_ post cong cancel suff n =
  stably-linked-theorem (Points d) tω _~_ post cong cancel suff n (box-linked d tω l u l≤u cov joined n)
