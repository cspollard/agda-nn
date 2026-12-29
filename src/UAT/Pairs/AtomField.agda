{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The points of UAT.Pairs.AtomArithmetic in an ordered Heyting field
-- (UAT.md, B24d): 0, 1/4, 3/4 and, for n ≥ 0, a point
-- (3 (numerator n) + 1) / 3ⁿ⁺¹ of level n + 1.
--
--   atom-bounds    they lie in [0, 1]
--   atom-sums      sums of two points determine the pair
--   atom-inj       and one point is determined
--   atom-dense     with the numerators chosen here they are dense in [0, 1]
--   thirds         1/4 + 1/4 + 1/4 = 0 + 0 + 3/4, but the sums of the
--   thirds-squares squares differ
--   close-squares  sums of two squares are continuous on [0, 1]
--   atoms          the above as one record
--
-- The level n + 1 aims at i / 2ᵏ, where split n = (k , i) runs through all
-- i < 2ᵏ in turn, so k ≤ n and the point is within 1/3ⁿ of its aim.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.AtomField
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; 0<fromℕ-suc; fromℕ-+; fromℕ-mono-≤; fromℕ-zero; fromℕ-suc)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣-cong; ∣∣≤-intro; ∣∣≤-mono; ∣∣≤-resp-≈; ∣*∣≤; ∣+∣≤; ≤⇒0≤-; 0≤-⇒≤)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; fromℕ-*; 0≤1/[1+]; 1/[1+]-⊗)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; +-mono-≤; +-mono-≤-≤; +-mono-≤-<; 0≤+0<)

open import UAT.Pairs.AtomArithmetic

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Fractions p / (d + 1)

frac : ℕ → ℕ → A
frac p d = fromℕ p * 1/[1+ d ]

private
  unit : ∀ d t → ((fromℕ (suc d) * t) * 1/[1+ d ]) ≈ t
  unit d t = trans (solve 3 (λ f t i → (f :* t) :* i := (f :* i) :* t) refl (fromℕ (suc d)) t 1/[1+ d ])
                   (trans (*-cong (1/[1+]-inverse d) refl) (*-identityˡ t))

  scale≤ : ∀ {c x y} → 0# ≤ c → x ≤ y → (x * c) ≤ (y * c)
  scale≤ = *-mono-≤-nonneg

clear : ∀ p d → (fromℕ (suc d) * frac p d) ≈ fromℕ p
clear p d = trans (solve 3 (λ f p i → f :* (p :* i) := (f :* i) :* p) refl (fromℕ (suc d)) (fromℕ p) 1/[1+ d ])
                  (trans (*-cong (1/[1+]-inverse d) refl) (*-identityˡ (fromℕ p)))

frac-≤ : ∀ p d p′ d′ → p ℕ.* suc d′ ℕ.≤ p′ ℕ.* suc d → frac p d ≤ frac p′ d′
frac-≤ p d p′ d′ h = ≤-respˡ-≈ left (≤-respʳ-≈ right
  (scale≤ (0≤1/[1+] d′) (scale≤ (0≤1/[1+] d) (fromℕ-mono-≤ h))))
  where
  left : ((fromℕ (p ℕ.* suc d′) * 1/[1+ d ]) * 1/[1+ d′ ]) ≈ frac p d
  left = trans (*-cong (trans (*-cong (fromℕ-* p (suc d′)) refl)
      (solve 3 (λ p f i → (p :* f) :* i := (p :* i) :* f) refl (fromℕ p) (fromℕ (suc d′)) 1/[1+ d ])) refl)
    (trans (*-assoc _ _ _) (trans (*-cong refl (1/[1+]-inverse d′)) (*-identityʳ _)))
  right : ((fromℕ (p′ ℕ.* suc d) * 1/[1+ d ]) * 1/[1+ d′ ]) ≈ frac p′ d′
  right = *-cong (trans (*-cong (fromℕ-* p′ (suc d)) refl)
    (trans (*-assoc _ _ _) (trans (*-cong refl (1/[1+]-inverse d)) (*-identityʳ _)))) refl

frac-+ : ∀ p q d → frac (p ℕ.+ q) d ≈ (frac p d + frac q d)
frac-+ p q d = trans (*-cong (fromℕ-+ p q) refl) (distribʳ _ _ _)

fromℕ-< : ∀ {m n} → suc m ℕ.≤ n → fromℕ m < fromℕ n
fromℕ-< {m} {n} h = <-≤-trans (<-respʳ-≈ (sym (fromℕ-suc m))
    (<-respˡ-≈ (+-identityˡ (fromℕ m)) (+-mono-< (fromℕ m) 0<1)))
  (fromℕ-mono-≤ h)

fromℕ-inj : ∀ m n → fromℕ m ≈ fromℕ n → m ≡ n
fromℕ-inj m n e = split (ℕP.<-cmp m n)
  where
  split : _ → m ≡ n
  split (tri< lt _ _) = ⊥-elim (irrefl e (fromℕ-< lt))
  split (tri≈ _ eq _) = eq
  split (tri> _ _ gt) = ⊥-elim (irrefl (sym e) (fromℕ-< gt))

------------------------------------------------------------------------
-- The numerators

private
  two : ℕ → ℕ
  two k = 2 ℕ.^ k

  three : ℕ → ℕ
  three n = 3 ℕ.^ n

  suc-pred : ∀ b n → Σ[ K ∈ ℕ ] suc b ℕ.^ n ≡ suc K
  suc-pred b zero = 0 , ≡.refl
  suc-pred b (suc n) = let K , e = suc-pred b n in K ℕ.+ b ℕ.* suc K , ≡.cong (suc b ℕ.*_) e

  pred2 pred3 : ℕ → ℕ
  pred2 k = proj₁ (suc-pred 1 k)
  pred3 n = proj₁ (suc-pred 2 n)

  two≡ : ∀ k → two k ≡ suc (pred2 k)
  two≡ k = proj₂ (suc-pred 1 k)

  three≡ : ∀ n → three n ≡ suc (pred3 n)
  three≡ n = proj₂ (suc-pred 2 n)

  choose : ∀ k i → Dec (suc i ℕ.< two k) → ℕ × ℕ
  choose k i (yes _) = k , suc i
  choose k i (no _)  = suc k , 0

  next : ℕ × ℕ → ℕ × ℕ
  next p = choose (proj₁ p) (proj₂ p) (suc (proj₂ p) ℕP.<? two (proj₁ p))

  split : ℕ → ℕ × ℕ
  split zero    = 0 , 0
  split (suc n) = next (split n)

  0<two : ∀ k → 0 ℕ.< two k
  0<two k = ≡.subst (0 ℕ.<_) (≡.sym (two≡ k)) (s≤s z≤n)

  choose-< : ∀ k i d → proj₂ (choose k i d) ℕ.< two (proj₁ (choose k i d))
  choose-< k i (yes lt) = lt
  choose-< k i (no _)   = 0<two (suc k)

  split-< : ∀ n → proj₂ (split n) ℕ.< two (proj₁ (split n))
  split-< zero    = s≤s z≤n
  split-< (suc n) = choose-< (proj₁ (split n)) (proj₂ (split n))
    (suc (proj₂ (split n)) ℕP.<? two (proj₁ (split n)))

  next-yes : ∀ k i → suc i ℕ.< two k → next (k , i) ≡ (k , suc i)
  next-yes k i lt = pick (suc i ℕP.<? two k)
    where
    pick : (d : Dec (suc i ℕ.< two k)) → choose k i d ≡ (k , suc i)
    pick (yes _) = ≡.refl
    pick (no h)  = ⊥-elim (h lt)

  next-no : ∀ k i → two k ≡ suc i → next (k , i) ≡ (suc k , 0)
  next-no k i last = pick (suc i ℕP.<? two k)
    where
    pick : (d : Dec (suc i ℕ.< two k)) → choose k i d ≡ (suc k , 0)
    pick (yes lt) = ⊥-elim (ℕP.<-irrefl (≡.sym last) lt)
    pick (no _)   = ≡.refl

  -- every i < 2ᵏ has its turn, at some n ≥ k
  reach : ∀ k i → i ℕ.< two k → Σ[ n ∈ ℕ ] (split n ≡ (k , i) × k ℕ.≤ n)
  reach zero zero _ = 0 , ≡.refl , z≤n
  reach zero (suc i) (s≤s ())
  reach (suc k) zero _ =
    let n , e , le = reach k (pred2 k) (ℕP.≤-reflexive (≡.sym (two≡ k)))
    in suc n , ≡.trans (≡.cong next e) (next-no k (pred2 k) (two≡ k)) , s≤s le
  reach (suc k) (suc i) lt =
    let n , e , le = reach (suc k) i (ℕP.<-trans (ℕP.n<1+n i) lt)
    in suc n , ≡.trans (≡.cong next e) (next-yes (suc k) i lt) , ℕP.m≤n⇒m≤1+n le

  -- the floor of a / (d + 1)
  floor : ∀ a d → Σ[ q ∈ ℕ ] (q ℕ.* suc d ℕ.≤ a × a ℕ.< suc q ℕ.* suc d)
  floor zero d = 0 , z≤n , s≤s z≤n
  floor (suc a) d = let q , lo , hi = floor a d in step q lo hi (ℕP.m≤n⇒m<n∨m≡n hi)
    where
    step : ∀ q → q ℕ.* suc d ℕ.≤ a → a ℕ.< suc q ℕ.* suc d →
      (suc a ℕ.< suc q ℕ.* suc d) ⊎ (suc a ≡ suc q ℕ.* suc d) →
      Σ[ q′ ∈ ℕ ] (q′ ℕ.* suc d ℕ.≤ suc a × suc a ℕ.< suc q′ ℕ.* suc d)
    step q lo _ (inj₁ lt) = q , ℕP.m≤n⇒m≤1+n lo , lt
    step q _ _ (inj₂ eq) = suc q , ℕP.≤-reflexive (≡.sym eq) ,
      ≡.subst (ℕ._< suc (suc q) ℕ.* suc d) (≡.sym eq) (ℕP.+-monoˡ-≤ (suc q ℕ.* suc d) (s≤s (z≤n {d})))

numerator : ℕ → ℕ
numerator n = proj₁ (floor (proj₂ (split n) ℕ.* three n) (pred2 (proj₁ (split n))))

private
  times< : ∀ i D T → i ℕ.< D → i ℕ.* suc T ℕ.< suc T ℕ.* D
  times< i D T lt = ℕP.≤-trans (ℕP.+-monoˡ-≤ (i ℕ.* suc T) (s≤s (z≤n {T})))
    (≡.subst (suc i ℕ.* suc T ℕ.≤_) (ℕP.*-comm D (suc T)) (ℕP.*-monoˡ-≤ (suc T) lt))

  cancel< : ∀ q t d → q ℕ.* d ℕ.< t ℕ.* d → q ℕ.< t
  cancel< q t d lt = decide (q ℕP.<? t)
    where
    decide : Dec (q ℕ.< t) → q ℕ.< t
    decide (yes h) = h
    decide (no h) = ⊥-elim (ℕP.<-irrefl ≡.refl (ℕP.<-≤-trans lt (ℕP.*-monoˡ-≤ d (ℕP.≮⇒≥ h))))

  numerator-< : ∀ n → numerator n ℕ.< three n
  numerator-< n = cancel< (numerator n) (three n) (suc d)
    (ℕP.≤-<-trans (proj₁ (proj₂ found)) (≡.subst (λ T → i ℕ.* T ℕ.< T ℕ.* suc d) (≡.sym (three≡ n))
      (times< i (suc d) (pred3 n) (≡.subst (i ℕ.<_) (two≡ (proj₁ (split n))) (split-< n)))))
    where
    d = pred2 (proj₁ (split n))
    i = proj₂ (split n)
    found = floor (i ℕ.* three n) d

------------------------------------------------------------------------
-- The points

private
  num : Ix → ℕ
  num = top numerator

  den : Ix → ℕ
  den x = 3 ℕ.+ 4 ℕ.* pred3 (level x)

  suc-den : ∀ x → suc (den x) ≡ 4 ℕ.* three (level x)
  suc-den x = ≡.trans (solve-ℕ (pred3 (level x))) (≡.cong (4 ℕ.*_) (≡.sym (three≡ (level x))))
    where
    open +-*-Solver using () renaming (solve to s; _:=_ to _::=_; _:+_ to _⊕_; _:*_ to _⊛_; con to κ)
    solve-ℕ : ∀ p → suc (3 ℕ.+ 4 ℕ.* p) ≡ 4 ℕ.* suc p
    solve-ℕ = s 1 (λ p → κ 1 ⊕ (κ 3 ⊕ κ 4 ⊛ p) ::= κ 4 ⊛ (κ 1 ⊕ p)) ≡.refl

atom : Ix → A
atom x = frac (num x) (den x)

private
  num≤ : ∀ x → num x ℕ.≤ suc (den x)
  num≤ z0 = z≤n
  num≤ q1 = s≤s z≤n
  num≤ q3 = s≤s (s≤s (s≤s z≤n))
  num≤ (lv n) = ≡.subst (num (lv n) ℕ.≤_) (≡.sym (suc-den (lv n))) (ℕP.*-monoʳ-≤ 4
    (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-comm (3 ℕ.* numerator n) 1))
      (ℕP.≤-trans (ℕP.+-monoˡ-≤ (3 ℕ.* numerator n) {1} {3} (s≤s z≤n))
        (ℕP.≤-trans (ℕP.≤-reflexive (≡.sym (ℕP.*-suc 3 (numerator n)))) (ℕP.*-monoʳ-≤ 3 (numerator-< n))))))

  frac-zero : ∀ d → frac 0 d ≈ 0#
  frac-zero d = trans (*-cong fromℕ-zero refl) (zeroˡ _)

atom-bounds : ∀ x → (0# ≤ atom x) × (atom x ≤ 1#)
atom-bounds x = ≤-respˡ-≈ (frac-zero 0) (frac-≤ 0 0 (num x) (den x) z≤n) ,
  ≤-respʳ-≈ (1/[1+]-inverse 0) (frac-≤ (num x) (den x) 1 0
    (≡.subst₂ ℕ._≤_ (≡.sym (ℕP.*-identityʳ (num x))) (≡.sym (ℕP.*-identityˡ (suc (den x)))) (num≤ x)))

private
  scaled-up : ∀ N x → level x ℕ.≤ N → (fromℕ (4 ℕ.* three N) * atom x) ≈ fromℕ (scaled numerator N x)
  scaled-up N x le = trans (*-cong (trans (reflexive (≡.cong fromℕ factor)) (fromℕ-* (suc (den x)) r)) refl)
    (trans (solve 3 (λ f g t → (f :* g) :* t := g :* (f :* t)) refl (fromℕ (suc (den x))) (fromℕ r) (atom x))
    (trans (*-cong refl (clear (num x) (den x)))
    (trans (*-comm _ _) (sym (fromℕ-* (num x) r)))))
    where
    r = three (N ℕ.∸ level x)
    factor : 4 ℕ.* three N ≡ suc (den x) ℕ.* r
    factor = ≡.trans (≡.cong (λ k → 4 ℕ.* three k) (≡.sym (ℕP.m+[n∸m]≡n le)))
      (≡.trans (≡.cong (4 ℕ.*_) (ℕP.^-distribˡ-+-* 3 (level x) (N ℕ.∸ level x)))
      (≡.trans (≡.sym (ℕP.*-assoc 4 (three (level x)) r)) (≡.cong (ℕ._* r) (≡.sym (suc-den x)))))

atom-sums : ∀ a b c d → (atom a + atom b) ≈ (atom c + atom d) → ((a ≡ c) × (b ≡ d)) ⊎ ((a ≡ d) × (b ≡ c))
atom-sums a b c d e = scaled-sums numerator a b c d (fromℕ-inj _ _ counted)
  where
  N = (level a ℕ.⊔ level b) ℕ.⊔ (level c ℕ.⊔ level d)
  K = fromℕ (4 ℕ.* three N)

  both : ∀ x y → level x ℕ.≤ N → level y ℕ.≤ N →
    fromℕ (scaled numerator N x ℕ.+ scaled numerator N y) ≈ (K * (atom x + atom y))
  both x y hx hy = trans (fromℕ-+ (scaled numerator N x) (scaled numerator N y)) (trans (+-cong (sym (scaled-up N x hx)) (sym (scaled-up N y hy)))
    (sym (distribˡ K (atom x) (atom y))))

  l₁ = ℕP.m≤m⊔n (level a ℕ.⊔ level b) (level c ℕ.⊔ level d)
  l₂ = ℕP.m≤n⊔m (level a ℕ.⊔ level b) (level c ℕ.⊔ level d)

  counted : fromℕ (scaled numerator N a ℕ.+ scaled numerator N b) ≈ fromℕ (scaled numerator N c ℕ.+ scaled numerator N d)
  counted = trans (both a b (ℕP.≤-trans (ℕP.m≤m⊔n _ (level b)) l₁) (ℕP.≤-trans (ℕP.m≤n⊔m (level a) _) l₁))
    (trans (*-cong refl e) (sym (both c d (ℕP.≤-trans (ℕP.m≤m⊔n _ (level d)) l₂)
      (ℕP.≤-trans (ℕP.m≤n⊔m (level c) _) l₂))))

atom-inj : ∀ x y → atom x ≈ atom y → x ≡ y
atom-inj x y e = pick (atom-sums x x y y (+-cong e e))
  where
  pick : ((x ≡ y) × (x ≡ y)) ⊎ ((x ≡ y) × (x ≡ y)) → x ≡ y
  pick (inj₁ p) = proj₁ p
  pick (inj₂ p) = proj₁ p

------------------------------------------------------------------------
-- Density

private
  frac-< : ∀ p q d → suc p ℕ.≤ q → frac p d < frac q d
  frac-< p q d h = *-mono-<-pos (0<1/[1+] d) (fromℕ-< h)
    where open import Data.Real.Abstract.Field.Properties F using (*-mono-<-pos)

  -- a point of the grid i / (K + 1) below x, and within two steps of it
  Below : ℕ → A → Set _
  Below K x = Σ[ i ∈ ℕ ] (i ℕ.≤ K × frac i K ≤ x × x ≤ frac (suc (suc i)) K)

  grid : ∀ K x → 0# ≤ x → x ≤ 1# → Below K x
  grid K x 0≤x x≤1 = finish (go K ℕP.≤-refl)
    where
    whole : frac (suc K) K ≈ 1#
    whole = 1/[1+]-inverse K

    step : ∀ j → frac (suc j) K < frac (suc (suc j)) K
    step j = frac-< (suc j) (suc (suc j)) K ℕP.≤-refl

    go : ∀ j → j ℕ.≤ K → Below K x ⊎ (frac (suc j) K < x)
    go zero _ = first (cotrans (step 0) x)
      where
      first : (frac 1 K < x) ⊎ (x < frac 2 K) → Below K x ⊎ (frac 1 K < x)
      first (inj₁ h) = inj₂ h
      first (inj₂ h) = inj₁ (0 , z≤n , ≤-respˡ-≈ (sym (frac-zero K)) 0≤x , <⇒≤ h)
    go (suc j) le = more (go j (ℕP.≤-trans (ℕP.n≤1+n j) le))
      where
      more : Below K x ⊎ (frac (suc j) K < x) → Below K x ⊎ (frac (suc (suc j)) K < x)
      more (inj₁ found) = inj₁ found
      more (inj₂ low) = next-cell (cotrans (step (suc j)) x)
        where
        next-cell : (frac (suc (suc j)) K < x) ⊎ (x < frac (suc (suc (suc j))) K) → _
        next-cell (inj₁ h) = inj₂ h
        next-cell (inj₂ h) = inj₁ (suc j , le , <⇒≤ low , <⇒≤ h)

    finish : Below K x ⊎ (frac (suc K) K < x) → Below K x
    finish (inj₁ found) = found
    finish (inj₂ above) = ⊥-elim (x≤1 (<-respˡ-≈ whole above))

  k<two : ∀ k → k ℕ.< two k
  k<two zero = s≤s z≤n
  k<two (suc k) = ℕP.≤-trans (s≤s (k<two k)) (ℕP.≤-trans (ℕP.+-monoˡ-≤ (two k) (0<two k))
    (ℕP.≤-reflexive (≡.cong (two k ℕ.+_) (≡.sym (ℕP.+-identityʳ (two k))))))

  add : ∀ {w x y z} → w ≤ x → y ≤ z → (w + y) ≤ (x + z)
  add {w} {x} {y} {z} p q = ≤-trans (+-mono-≤ y p)
    (≤-respˡ-≈ (+-comm y x) (≤-respʳ-≈ (+-comm z x) (+-mono-≤ x q)))

  -- y ≤ x + c gives y − x ≤ c
  minus≤ : ∀ {x y c} → y ≤ (x + c) → (y + (- x)) ≤ c
  minus≤ {x} {y} {c} h = ≤-respʳ-≈ (solve 2 (λ x c → (x :+ c) :+ :- x := c) refl x c) (+-mono-≤ (- x) h)

atom-dense : ∀ x → 0# ≤ x → x ≤ 1# → ∀ p → Σ[ y ∈ Ix ] ∣ atom y + (- x) ∣ ≤ 1/[1+ p ]
atom-dense x 0≤x x≤1 p = lv n , ∣∣≤-mono (∣∣≤-intro upper lower) three-K
  where
  k = 3 ℕ.* suc p
  K = pred2 k

  found = grid K x 0≤x x≤1
  i = proj₁ found

  i<two : i ℕ.< two k
  i<two = ≡.subst (i ℕ.<_) (≡.sym (two≡ k)) (s≤s (proj₁ (proj₂ found)))

  turn = reach k i i<two
  n = proj₁ turn
  m = numerator n
  T = pred3 n

  at-split : ∀ {q} → split n ≡ q → numerator n ≡ proj₁ (floor (proj₂ q ℕ.* three n) (pred2 (proj₁ q)))
  at-split ≡.refl = ≡.refl

  cell = floor (i ℕ.* three n) K

  m≡ : m ≡ proj₁ cell
  m≡ = at-split (proj₁ (proj₂ turn))

  lo : m ℕ.* suc K ℕ.≤ i ℕ.* suc T
  lo = ≡.subst₂ (λ a b → a ℕ.* suc K ℕ.≤ i ℕ.* b) (≡.sym m≡) (three≡ n) (proj₁ (proj₂ cell))

  hi : i ℕ.* suc T ℕ.≤ suc m ℕ.* suc K
  hi = ℕP.<⇒≤ (≡.subst₂ (λ a b → i ℕ.* b ℕ.< suc a ℕ.* suc K) (≡.sym m≡) (three≡ n) (proj₂ (proj₂ cell)))

  -- the level and the grid point lie in one cell of width 1 / 3ⁿ
  s≡ : suc (den (lv n)) ≡ suc T ℕ.* 12
  s≡ = ≡.trans (suc-den (lv n)) (≡.trans (≡.cong (λ t → 4 ℕ.* (3 ℕ.* t)) (three≡ n))
    (arith (suc T)))
    where
    open +-*-Solver using () renaming (solve to s; _:=_ to _::=_; _:*_ to _⊛_; con to κ)
    arith : ∀ t → 4 ℕ.* (3 ℕ.* t) ≡ t ℕ.* 12
    arith = s 1 (λ t → κ 4 ⊛ (κ 3 ⊛ t) ::= t ⊛ κ 12) ≡.refl

  twelve : ∀ j → num (lv n) ℕ.≤ j ℕ.* 12 → j ℕ.* suc (den (lv n)) ≡ (j ℕ.* 12) ℕ.* suc T
  twelve j _ = ≡.trans (≡.cong (j ℕ.*_) s≡) (arith j (suc T))
    where
    open +-*-Solver using () renaming (solve to s; _:=_ to _::=_; _:*_ to _⊛_; con to κ)
    arith : ∀ j t → j ℕ.* (t ℕ.* 12) ≡ (j ℕ.* 12) ℕ.* t
    arith = s 2 (λ j t → j ⊛ (t ⊛ κ 12) ::= (j ⊛ κ 12) ⊛ t) ≡.refl

  num-lo : m ℕ.* 12 ℕ.≤ num (lv n)
  num-lo = ℕP.≤-trans (ℕP.m≤m+n (m ℕ.* 12) 4) (ℕP.≤-reflexive (arith m))
    where
    open +-*-Solver using () renaming (solve to s; _:=_ to _::=_; _:+_ to _⊕_; _:*_ to _⊛_; con to κ)
    arith : ∀ m → m ℕ.* 12 ℕ.+ 4 ≡ 4 ℕ.* (3 ℕ.* m ℕ.+ 1)
    arith = s 1 (λ m → m ⊛ κ 12 ⊕ κ 4 ::= κ 4 ⊛ (κ 3 ⊛ m ⊕ κ 1)) ≡.refl

  num-hi : num (lv n) ℕ.≤ suc m ℕ.* 12
  num-hi = ℕP.≤-trans (ℕP.m≤m+n (num (lv n)) 8) (ℕP.≤-reflexive (arith m))
    where
    open +-*-Solver using () renaming (solve to s; _:=_ to _::=_; _:+_ to _⊕_; _:*_ to _⊛_; con to κ)
    arith : ∀ m → 4 ℕ.* (3 ℕ.* m ℕ.+ 1) ℕ.+ 8 ≡ suc m ℕ.* 12
    arith = s 1 (λ m → κ 4 ⊛ (κ 3 ⊛ m ⊕ κ 1) ⊕ κ 8 ::= (κ 1 ⊕ m) ⊛ κ 12) ≡.refl

  atom≤ : atom (lv n) ≤ frac (suc m) T
  atom≤ = frac-≤ (num (lv n)) (den (lv n)) (suc m) T
    (ℕP.≤-trans (ℕP.*-monoˡ-≤ (suc T) num-hi) (ℕP.≤-reflexive (≡.sym (twelve (suc m) num-hi))))

  ≤atom : frac m T ≤ atom (lv n)
  ≤atom = frac-≤ m T (num (lv n)) (den (lv n))
    (ℕP.≤-trans (ℕP.≤-reflexive (≡.trans (≡.cong (m ℕ.*_) s≡) (arith m (suc T)))) (ℕP.*-monoˡ-≤ (suc T) num-lo))
    where
    open +-*-Solver using () renaming (solve to s; _:=_ to _::=_; _:*_ to _⊛_; con to κ)
    arith : ∀ j t → j ℕ.* (t ℕ.* 12) ≡ (j ℕ.* 12) ℕ.* t
    arith = s 2 (λ j t → j ⊛ (t ⊛ κ 12) ::= (j ⊛ κ 12) ⊛ t) ≡.refl

  grid≤ : frac i K ≤ frac (suc m) T
  grid≤ = frac-≤ i K (suc m) T hi

  ≤grid : frac m T ≤ frac i K
  ≤grid = frac-≤ m T i K lo

  narrow : frac 1 T ≤ frac 1 K
  narrow = frac-≤ 1 T 1 K (≡.subst₂ (λ a b → 1 ℕ.* a ℕ.≤ 1 ℕ.* b) (two≡ k) (three≡ n)
    (ℕP.*-monoʳ-≤ 1 (ℕP.≤-trans (ℕP.^-monoˡ-≤ k {2} {3} (s≤s (s≤s z≤n))) (ℕP.^-monoʳ-≤ 3 (proj₂ (proj₂ turn))))))

  wide : ∀ {u v} → frac m T ≤ u → v ≤ frac (suc m) T → v ≤ (u + frac 1 K)
  wide {u} {v} below above = ≤-trans above (≤-respˡ-≈ (sym (trans (reflexive (≡.cong (λ j → frac j T) (ℕP.+-comm 1 m)))
    (frac-+ m 1 T))) (add below narrow))

  upper : (atom (lv n) + (- x)) ≤ frac 3 K
  upper = ≤-trans (minus≤ (≤-trans (wide ≤grid atom≤) (add (proj₁ (proj₂ (proj₂ found))) ≤-refl)))
    (frac-≤ 1 K 3 K (ℕP.*-monoˡ-≤ (suc K) {1} {3} (s≤s z≤n)))

  lower : (- (atom (lv n) + (- x))) ≤ frac 3 K
  lower = ≤-respˡ-≈ (solve 2 (λ a x → x :+ :- a := :- (a :+ :- x)) refl (atom (lv n)) x)
    (minus≤ (≤-trans (proj₂ (proj₂ (proj₂ found))) (≤-respˡ-≈ (sym (frac-+ 2 i K))
      (≤-trans (add ≤-refl (wide ≤atom grid≤)) (≤-reflexive (trans
        (solve 3 (λ two a one → two :+ (a :+ one) := a :+ (two :+ one)) refl (frac 2 K) (atom (lv n)) (frac 1 K))
        (+-cong refl (sym (frac-+ 2 1 K)))))))))

  three-K : frac 3 K ≤ 1/[1+ p ]
  three-K = ≤-respʳ-≈ (trans (*-cong (trans (fromℕ-suc 0) (trans (+-cong refl fromℕ-zero) (+-identityʳ 1#))) refl)
      (*-identityˡ _))
    (frac-≤ 3 K 1 p (≡.subst (3 ℕ.* suc p ℕ.≤_) (≡.trans (two≡ k) (≡.sym (ℕP.*-identityˡ (suc K))))
      (ℕP.<⇒≤ (k<two k))))

------------------------------------------------------------------------
-- 1/4 + 1/4 + 1/4 = 0 + 0 + 3/4

-- at variables, so that who uses them need not unfold the fractions
thirds : ∀ x y z → x ≡ q1 → y ≡ z0 → z ≡ q3 → (atom x + (atom x + (atom x + 0#))) ≈ (atom y + (atom y + (atom z + 0#)))
thirds _ _ _ ≡.refl ≡.refl ≡.refl = trans (+-cong refl (+-cong refl (+-identityʳ _))) (trans (+-cong refl (sym (frac-+ 1 1 3)))
  (trans (sym (frac-+ 1 2 3)) (sym (trans (+-cong (frac-zero 3) (+-cong (frac-zero 3) (+-identityʳ _)))
    (trans (+-identityˡ _) (+-identityˡ _))))))

thirds-squares : ∀ x y z → x ≡ q1 → y ≡ z0 → z ≡ q3 →
  ((atom x * atom x) + ((atom x * atom x) + ((atom x * atom x) + 0#)))
  ≈ ((atom y * atom y) + ((atom y * atom y) + ((atom z * atom z) + 0#))) → ⊥
thirds-squares _ _ _ ≡.refl ≡.refl ≡.refl e = differ (fromℕ-inj 3 9 counted)
  where
  differ : 3 ≡ 9 → ⊥
  differ ()

  f = fromℕ 4

  expand : ∀ u v w → ((f * f) * ((u * u) + ((v * v) + ((w * w) + 0#))))
    ≈ (((f * u) * (f * u)) + (((f * v) * (f * v)) + (((f * w) * (f * w)) + 0#)))
  expand u v w = solve 4 (λ f u v w → (f :* f) :* ((u :* u) :+ ((v :* v) :+ ((w :* w) :+ con (+ 0)))) :=
    ((f :* u) :* (f :* u)) :+ (((f :* v) :* (f :* v)) :+ (((f :* w) :* (f :* w)) :+ con (+ 0)))) refl f u v w

  square : ∀ p → ((f * frac p 3) * (f * frac p 3)) ≈ fromℕ (p ℕ.* p)
  square p = trans (*-cong (clear p 3) (clear p 3)) (sym (fromℕ-* p p))

  total : ∀ p q r → ((f * f) * ((frac p 3 * frac p 3) + ((frac q 3 * frac q 3) + ((frac r 3 * frac r 3) + 0#))))
    ≈ fromℕ (p ℕ.* p ℕ.+ (q ℕ.* q ℕ.+ (r ℕ.* r ℕ.+ 0)))
  total p q r = trans (expand _ _ _) (trans (+-cong (square p) (+-cong (square q) (+-cong (square r) (sym fromℕ-zero))))
    (sym (trans (fromℕ-+ (p ℕ.* p) _) (+-cong refl (trans (fromℕ-+ (q ℕ.* q) _)
      (+-cong refl (fromℕ-+ (r ℕ.* r) 0)))))))

  counted : fromℕ 3 ≈ fromℕ 9
  counted = trans (sym (total 1 1 1)) (trans (*-cong refl e) (total 0 0 3))

------------------------------------------------------------------------
-- Sums of two squares

close-squares : ∀ x₁ x₂ y₁ y₂ → (0# ≤ x₁ × x₁ ≤ 1#) → (0# ≤ x₂ × x₂ ≤ 1#) →
  (0# ≤ y₁ × y₁ ≤ 1#) → (0# ≤ y₂ × y₂ ≤ 1#) → ∀ p →
  ∣ y₁ + (- x₁) ∣ ≤ 1/[1+ p ⊗ 3 ] → ∣ y₂ + (- x₂) ∣ ≤ 1/[1+ p ⊗ 3 ] →
  ∣ ((y₁ * y₁) + ((y₂ * y₂) + 0#)) + (- ((x₁ * x₁) + ((x₂ * x₂) + 0#))) ∣ ≤ 1/[1+ p ]
close-squares x₁ x₂ y₁ y₂ bx₁ bx₂ by₁ by₂ p d₁ d₂ =
  ∣∣≤-resp-≈ (sym (solve 4 (λ a b c d → ((c :* c) :+ ((d :* d) :+ con (+ 0))) :+
       :- ((a :* a) :+ ((b :* b) :+ con (+ 0))) :=
       ((c :+ :- a) :* (c :+ a)) :+ ((d :+ :- b) :* (d :+ b))) refl x₁ x₂ y₁ y₂))
    (≤-respʳ-≈ four (∣+∣≤ (∣*∣≤ d₁ (both bx₁ by₁)) (∣*∣≤ d₂ (both bx₂ by₂))))
  where
  δ = 1/[1+ p ⊗ 3 ]

  both : ∀ {x y} → (0# ≤ x × x ≤ 1#) → (0# ≤ y × y ≤ 1#) → ∣ y + x ∣ ≤ (1# + 1#)
  both {x} {y} (0≤x , x≤1) (0≤y , y≤1) = ∣∣≤-intro (add y≤1 x≤1)
    (≤-trans (≤-respʳ-≈ neg-zero (neg≤ (≤-respˡ-≈ (+-identityˡ 0#) (add 0≤y 0≤x))))
      (≤-respˡ-≈ (+-identityˡ 0#) (add 0≤1 0≤1)))
    where
    0≤1 : 0# ≤ 1#
    0≤1 = <⇒≤ 0<1
    neg-zero : (- 0#) ≈ 0#
    neg-zero = trans (sym (+-identityˡ _)) (-‿inverseʳ 0#)
    neg≤ : ∀ {a b} → a ≤ b → (- b) ≤ (- a)
    neg≤ {a} {b} h = ≤-respˡ-≈ (solve 2 (λ a b → a :+ :- (a :+ b) := :- b) refl a b)
      (≤-respʳ-≈ (solve 2 (λ a b → b :+ :- (a :+ b) := :- a) refl a b) (+-mono-≤ (- (a + b)) h))

  four : ((δ * (1# + 1#)) + (δ * (1# + 1#))) ≈ 1/[1+ p ]
  four = trans (solve 1 (λ d → (d :* (con (+ 1) :+ con (+ 1))) :+ (d :* (con (+ 1) :+ con (+ 1))) :=
      (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ con (+ 0))))) :* d) refl δ)
    (trans (*-cong (sym count) refl) (1/[1+]-⊗ p 3))
    where
    count : fromℕ 4 ≈ (1# + (1# + (1# + (1# + 0#))))
    count = trans (fromℕ-suc 3) (+-cong refl (trans (fromℕ-suc 2) (+-cong refl
      (trans (fromℕ-suc 1) (+-cong refl (trans (fromℕ-suc 0) (+-cong refl fromℕ-zero)))))))

------------------------------------------------------------------------
-- All of it as one record.  At a particular field, ask for the record:
-- comparing the types one by one can unfold the fractions for minutes.

record Atoms : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    point : Ix → A
    point-bounds : ∀ i → (0# ≤ point i) × (point i ≤ 1#)
    point-sums : ∀ i j k l → (point i + point j) ≈ (point k + point l) → ((i ≡ k) × (j ≡ l)) ⊎ ((i ≡ l) × (j ≡ k))
    point-inj : ∀ i j → point i ≈ point j → i ≡ j
    point-dense : ∀ x → 0# ≤ x → x ≤ 1# → ∀ p → Σ[ i ∈ Ix ] ∣ point i + (- x) ∣ ≤ 1/[1+ p ]
    point-thirds : ∀ i j k → i ≡ q1 → j ≡ z0 → k ≡ q3 →
      (point i + (point i + (point i + 0#))) ≈ (point j + (point j + (point k + 0#)))
    point-thirds-squares : ∀ i j k → i ≡ q1 → j ≡ z0 → k ≡ q3 →
      ((point i * point i) + ((point i * point i) + ((point i * point i) + 0#)))
      ≈ ((point j * point j) + ((point j * point j) + ((point k * point k) + 0#))) → ⊥

atoms : Atoms
atoms = record
  { point = atom
  ; point-bounds = atom-bounds
  ; point-sums = atom-sums
  ; point-inj = atom-inj
  ; point-dense = atom-dense
  ; point-thirds = thirds
  ; point-thirds-squares = thirds-squares
  }
