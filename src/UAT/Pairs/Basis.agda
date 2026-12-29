{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- No fixed basis is good for every model: the proof of
-- UAT.Pairs.BasisStatements.NoBasis (step B25b, UAT.md).
--
-- Take k + 2 points of the grid.  The k + 1 functions 1, φ j have a
-- linear dependence c on them.  T takes the value t where c > 0 and −t
-- elsewhere (UAT.Pairs.BasisHat), so that the sum of c (T − head) is
-- t times the sum of ∣ c ∣, whatever the head.  Hence the head is off by
-- t at one of the points, and by N t on N copies of it.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Basis
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n; _^_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; fromℕ-zero; 0≤fromℕ; 0<fromℕ-suc)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; 0<⇒#0; _⁻¹[_]; ⁻¹-inverse; *-mono-<-pos; -‿anti-≤)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-cong<; Σ-zero; Σ--; Σ-+; Σ-*ˡ; Σ-*ʳ; Σ-swap; Σ-mono<; Σ-single≤; Σ-const; Σ-nonneg)
open IsPseudoOrderedLattice L using (x≤x⊔y)
open import UAT.Base F L using (Point)
open import Upstream.Field.Kernel F L using (search; kernel; Solution)
open import UAT.Pairs.BasisStatements F L
open import UAT.Pairs.BasisHat F L
import Data.Real.Abstract.Solver.Ring

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; _:-_; :-_; _:=_)

noBasis : NoBasis
noBasis dec k d g t 0<t mesh big φ =
  T , T-lipschitz , beats , spans
  where
  open Grid g d t 0<t mesh

  M : ℕ
  M = suc k

  matrix : ℕ → ℕ → A
  matrix zero    n = 1#
  matrix (suc j) n = φ j (point n)

  solution : Solution M matrix
  solution = kernel dec M matrix

  c : ℕ → A
  c = proj₁ solution

  one : ℕ
  one = proj₁ (proj₁ (proj₂ solution))

  one< : one ℕ.< suc M
  one< = proj₁ (proj₂ (proj₁ (proj₂ solution)))

  c-one : c one ≈ 1#
  c-one = proj₂ (proj₂ (proj₁ (proj₂ solution)))

  equations : ∀ i → i ℕ.< M → (Σ[< suc M ] (λ n → matrix i n * c n)) ≈ 0#
  equations = proj₂ (proj₂ solution)

  Σc≈0 : (Σ[< suc M ] c) ≈ 0#
  Σc≈0 = trans (Σ-cong (suc M) (λ n → sym (*-identityˡ (c n)))) (equations 0 (s≤s z≤n))

  -- the values: the sign of c, times t
  value : ∀ x → (x ≤ 0#) ⊎ (0# < x) → A
  value x (inj₁ _) = - t
  value x (inj₂ _) = t

  v : ℕ → A
  v n = value (c n) (dec (c n) 0#)

  -t≤t : (- t) ≤ t
  -t≤t = ≤-trans (≤-respʳ-≈ -0≈0 (-‿anti-≤ 0≤t)) 0≤t

  value≤ : ∀ x s → value x s ≤ t
  value≤ x (inj₁ _) = -t≤t
  value≤ x (inj₂ _) = ≤-refl

  ≤value : ∀ x s → (- t) ≤ value x s
  ≤value x (inj₁ _) = ≤-refl
  ≤value x (inj₂ _) = -t≤t

  value-abs : ∀ x s → (x * value x s) ≈ (t * ∣ x ∣)
  value-abs x (inj₁ x≤0) = trans (solve 2 (λ x t → x :* (:- t) := t :* (:- x)) refl x t)
    (*-cong refl (sym abs-neg))
    where
    x≤-x : x ≤ (- x)
    x≤-x = ≤-trans x≤0 (≤-respˡ-≈ (-‿inverseʳ x) (≤-respʳ-≈ (+-identityˡ (- x)) (+-mono-≤ (- x) x≤0)))
    abs-neg : ∣ x ∣ ≈ (- x)
    abs-neg = ≤-antisym (∣∣≤-intro x≤-x ≤-refl) (-x≤∣x∣ x)
  value-abs x (inj₂ 0<x) = trans (*-comm x t) (*-cong refl (sym abs-pos))
    where
    0≤x : 0# ≤ x
    0≤x = <⇒≤ 0<x
    -x≤x : (- x) ≤ x
    -x≤x = ≤-trans (≤-respˡ-≈ (+-identityˡ (- x)) (≤-respʳ-≈ (-‿inverseʳ x) (+-mono-≤ (- x) 0≤x))) 0≤x
    abs-pos : ∣ x ∣ ≈ x
    abs-pos = ≤-antisym (∣∣≤-intro ≤-refl -x≤x) (x≤∣x∣ x)

  M< : M ℕ.< suc g ^ d
  M< = big

  open Hat M M< v (λ n → value≤ (c n) (dec (c n) 0#)) (λ n → ≤value (c n) (dec (c n) 0#))

  S : A
  S = Σ[< suc M ] (λ n → ∣ c n ∣)

  1≤S : 1# ≤ S
  1≤S = ≤-trans (≤-respˡ-≈ c-one (x≤∣x∣ (c one)))
    (Σ-single≤ (suc M) one (λ n _ → 0≤∣x∣ (c n)) one<)

  0<S : 0# < S
  0<S = <-≤-trans 0<1 1≤S

  -- every head is off by t at one of the points
  off : ∀ (b : A) (w : ℕ → A) →
        Σ[ n ∈ ℕ ] (n ℕ.< suc M × t ≤ ∣ v n - (b + (Σ[< k ] (λ j → w j * φ j (point n)))) ∣)
  off b w = choose (search (λ n → dec t ∣ e n ∣) (suc M))
    where
    head : ℕ → A
    head n = Σ[< k ] (λ j → w j * φ j (point n))
    e : ℕ → A
    e n = v n - (b + head n)

    head-orth : (Σ[< suc M ] (λ n → c n * head n)) ≈ 0#
    head-orth = trans (Σ-cong (suc M) (λ n → sym (Σ-*ˡ (c n) (λ j → w j * φ j (point n)) k)))
      (trans (Σ-swap (λ n j → c n * (w j * φ j (point n))) (suc M) k)
      (trans (Σ-cong< k (λ j j<k → trans
          (Σ-cong (suc M) (λ n → solve 3 (λ c w p → c :* (w :* p) := w :* (p :* c)) refl (c n) (w j) (φ j (point n))))
          (trans (Σ-*ˡ (w j) (λ n → φ j (point n) * c n) (suc M))
            (trans (*-cong refl (equations (suc j) (s≤s j<k))) (zeroʳ (w j))))))
        (Σ-zero k)))

    pairing : (Σ[< suc M ] (λ n → c n * e n)) ≈ (t * S)
    pairing = trans
      (Σ-cong (suc M) (λ n → solve 4 (λ c v b h → c :* (v :- (b :+ h)) := (c :* v) :- ((b :* c) :+ (c :* h))) refl
         (c n) (v n) b (head n)))
      (trans (Σ-- (λ n → c n * v n) (λ n → (b * c n) + (c n * head n)) (suc M))
      (trans (+-cong
          (trans (Σ-cong (suc M) (λ n → value-abs (c n) (dec (c n) 0#)))
                 (Σ-*ˡ t (λ n → ∣ c n ∣) (suc M)))
          (-‿cong (trans (Σ-+ (λ n → b * c n) (λ n → c n * head n) (suc M))
            (trans (+-cong (trans (Σ-*ˡ b c (suc M)) (trans (*-cong refl Σc≈0) (zeroʳ b))) head-orth)
                   (+-identityˡ 0#)))))
        (trans (+-cong refl -0≈0) (+-identityʳ (t * S)))))

    small : (∀ n → n ℕ.< suc M → ∣ e n ∣ < t) → t ≤ ∣ e 0 ∣
    small all = ⊥-elim (tS≤ (*-mono-<-pos 0<S m<t))
      where
      m : A
      m = most (λ n → ∣ e n ∣) M
      m<t : m < t
      m<t = most-< (λ n → ∣ e n ∣) M (λ n n≤ → all n (s≤s n≤))
      tS≤ : (t * S) ≤ (m * S)
      tS≤ = ≤-respˡ-≈ pairing (≤-respʳ-≈ (Σ-*ˡ m (λ n → ∣ c n ∣) (suc M))
        (Σ-mono< (suc M) (λ n n< → ≤-respʳ-≈ (*-comm ∣ c n ∣ m)
          (∣∣≤-lower (∣*∣≤ ≤-refl (≤-most (λ i → ∣ e i ∣) M n (ℕ.s≤s⁻¹ n<)))))))

    choose : (Σ[ n ∈ ℕ ] (n ℕ.< suc M × t ≤ ∣ e n ∣)) ⊎ (∀ n → n ℕ.< suc M → ∣ e n ∣ < t) →
             Σ[ n ∈ ℕ ] (n ℕ.< suc M × t ≤ ∣ e n ∣)
    choose (inj₁ found) = found
    choose (inj₂ all)   = 0 , s≤s z≤n , small all

  beats : Beats k d T φ t
  beats b w zero = (λ _ → point 0) , (λ _ _ → point-cube 0) ,
    ≤-respˡ-≈ (sym (trans (*-cong fromℕ-zero refl) (zeroˡ t))) (0≤∣x∣ _)
  beats b w N@(suc N′) = (λ _ → point n) , (λ _ _ → point-cube n) , bound
    where
    N# : fromℕ N # 0#
    N# = 0<⇒#0 (0<fromℕ-suc N′)
    b′ : A
    b′ = b * (fromℕ N ⁻¹[ N# ])
    found : Σ[ n ∈ ℕ ] (n ℕ.< suc M × t ≤ ∣ v n - (b′ + (Σ[< k ] (λ j → w j * φ j (point n)))) ∣)
    found = off b′ w
    n : ℕ
    n = proj₁ found
    H : A
    H = Σ[< k ] (λ j → w j * φ j (point n))
    E : A
    E = (Σ[< N ] (λ _ → T (point n))) - (b + (Σ[< k ] (λ j → w j * (Σ[< N ] (λ _ → φ j (point n))))))
    Nb′ : (fromℕ N * b′) ≈ b
    Nb′ = trans (solve 3 (λ x b u → x :* (b :* u) := b :* (x :* u)) refl (fromℕ N) b (fromℕ N ⁻¹[ N# ]))
      (trans (*-cong refl (⁻¹-inverse N#)) (*-identityʳ b))
    pool : (Σ[< k ] (λ j → w j * (Σ[< N ] (λ _ → φ j (point n))))) ≈ (fromℕ N * H)
    pool = trans (Σ-cong k (λ j → trans (*-cong refl (Σ-const N (φ j (point n))))
              (solve 3 (λ w x p → w :* (x :* p) := x :* (w :* p)) refl (w j) (fromℕ N) (φ j (point n)))))
      (Σ-*ˡ (fromℕ N) (λ j → w j * φ j (point n)) k)
    total : (fromℕ N * (v n - (b′ + H))) ≈ E
    total = trans (solve 4 (λ x v b h → x :* (v :- (b :+ h)) := (x :* v) :- ((x :* b) :+ (x :* h))) refl
                     (fromℕ N) (v n) b′ H)
      (+-cong (sym (trans (Σ-const N (T (point n))) (*-cong refl (T-point n (ℕ.s≤s⁻¹ (proj₁ (proj₂ found)))))))
              (-‿cong (+-cong Nb′ (sym pool))))
    bound : (fromℕ N * t) ≤ ∣ E ∣
    bound = ≤-respʳ-≈ (trans (nonneg-*∣∣ (0≤fromℕ N) (v n - (b′ + H))) (∣∣-cong total))
      (*-mono-≤ˡ (0≤fromℕ N) (proj₂ (proj₂ found)))

  -- c takes both signs
  spans : Spans d T t
  spans = point one , point low , point-cube one , point-cube low ,
    trans (T-point one (ℕ.s≤s⁻¹ one<)) (v-one (dec (c one) 0#)) ,
    trans (T-point low (ℕ.s≤s⁻¹ (proj₁ (proj₂ negative)))) (v-low (dec (c low) 0#))
    where
    0<c-one : 0# < c one
    0<c-one = <-respʳ-≈ (sym c-one) 0<1
    v-one : ∀ s → value (c one) s ≈ t
    v-one (inj₁ le) = ⊥-elim (le 0<c-one)
    v-one (inj₂ _)  = refl
    all-pos : (∀ n → n ℕ.< suc M → 0# < c n) → Σ[ n ∈ ℕ ] (n ℕ.< suc M × c n ≤ 0#)
    all-pos pos = ⊥-elim (c-one≤0 0<c-one)
      where
      nonneg : ∀ n → n ℕ.< suc M → 0# ≤ c n
      nonneg n n< = <⇒≤ (pos n n<)
      c-one≤0 : c one ≤ 0#
      c-one≤0 = ≤-respʳ-≈ Σc≈0 (Σ-single≤ (suc M) one nonneg one<)
    pick : (Σ[ n ∈ ℕ ] (n ℕ.< suc M × c n ≤ 0#)) ⊎ (∀ n → n ℕ.< suc M → 0# < c n) →
           Σ[ n ∈ ℕ ] (n ℕ.< suc M × c n ≤ 0#)
    pick (inj₁ found) = found
    pick (inj₂ pos)   = all-pos pos
    negative : Σ[ n ∈ ℕ ] (n ℕ.< suc M × c n ≤ 0#)
    negative = pick (search (λ n → dec (c n) 0#) (suc M))
    low : ℕ
    low = proj₁ negative
    v-low : ∀ s → value (c low) s ≈ (- t)
    v-low (inj₁ _)   = refl
    v-low (inj₂ 0<x) = ⊥-elim (proj₂ (proj₂ negative) 0<x)
