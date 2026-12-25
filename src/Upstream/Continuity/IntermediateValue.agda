{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Continuity and
-- Data.Real.Abstract.Inverse.Approx (UPSTREAM.md).  Same parameters as the
-- target modules.
--
--   uc-cong      a uniformly continuous function on [ l , u ] takes ≈ values
--                at points of [ l , u ] that are ≈ (Archimedean)
--   uc-restrict  it is uniformly continuous on every [ l′ , u′ ] inside
--   uc-negate    and so is its negation
--
--   TotalOrder   ∀ x y → (x ≤ y) ⊎ (y ≤ x).  Not provable constructively;
--                always an argument
--   total-ivt    with a total order, in an Archimedean Cauchy-complete field,
--                the exact intermediate value theorem needs uniform
--                continuity only: f l ≤ c ≤ f u gives x ∈ [ l , u ] with
--                f x ≈ c.  (agda-reals' Inverse.exact-ivt needs strict
--                increase instead; Inverse.Approx gives ∣ f x − c ∣ small.)
--   total-ivt⁻   the same for f u ≤ c ≤ f l
--
-- Bisection keeps [ p n , q n ] ⊆ [ l , u ] of width (u − l) 2⁻ⁿ with
-- f (p n) ≤ c ≤ f (q n), deciding at the midpoint.  The p n converge, and by
-- continuity the limit solves the equation.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Continuity.IntermediateValue
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; IsCauchyComplete)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-resp-≈; ∣∣≤-lower; ∣∣≤-upper; ∣∣≤-intro; ∣-∣-tri; ∣x-y∣≈∣y-x∣; ∣-x∣≈∣x∣; ∣∣-cong;
         ≈0⇒∣∣≤; *-mono-≤ˡ; 0≤*0≤; ≤⇒0≤-; 0≤-⇒≤)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]≤1; bound-ℕ)
open import Data.Real.Abstract.Field.Properties F using (0≤+0≤; x≤x+y; +-mono-≤; +-mono-≤ˡ; -‿anti-≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Inverse.Approx F L using (idx; half; 0≤half; half+half; half-idx; 1/[1+0]≈1)
open import Data.Real.Abstract.Series.Convergence F L using (arch-≤)
open import Upstream.Complete F using (Within-all⇒≈)
open import Data.Real.Abstract.Complete F using (mkWithin)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import Upstream.Series.Geometric F L using (halves; halves≤; geometric-limit)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Uniform continuity

uc-cong : IsArchimedean → ∀ {l u f} → IsUniformlyContinuous l u f →
          ∀ {x y} → x ∈[ l , u ] → y ∈[ l , u ] → x ≈ y → f x ≈ f y
uc-cong arch {f = f} uc {x} {y} x∈ y∈ x≈y = Within-all⇒≈ arch (λ n → mkWithin (∣∣≤-lower (close n))
  (≤-respˡ-≈ (solve 2 (λ a b → :- (a :- b) := b :- a) refl (f x) (f y)) (∣∣≤-upper (close n))))
  where
  open IsUniformlyContinuous uc

  close : ∀ n → ∣ f x - f y ∣ ≤ 1/[1+ n ]
  close n = est n x y x∈ y∈ (≈0⇒∣∣≤ (trans (+-cong x≈y refl) (-‿inverseʳ y)) (0≤1/[1+] (ω n)))

uc-restrict : ∀ {l u l′ u′ f} → l ≤ l′ → u′ ≤ u → IsUniformlyContinuous l u f → IsUniformlyContinuous l′ u′ f
uc-restrict l≤ ≤u uc = record
  { ω   = ω
  ; est = λ n x y x∈ y∈ → est n x y (inside x∈) (inside y∈)
  }
  where
  open IsUniformlyContinuous uc

  inside : ∀ {x} → x ∈[ _ , _ ] → x ∈[ _ , _ ]
  inside x∈ = mk∈ (≤-trans l≤ (_∈[_,_].lo x∈)) (≤-trans (_∈[_,_].hi x∈) ≤u)

uc-negate : ∀ {l u f} → IsUniformlyContinuous l u f → IsUniformlyContinuous l u (λ x → - f x)
uc-negate {f = f} uc = record
  { ω   = ω
  ; est = λ n x y x∈ y∈ close → ∣∣≤-resp-≈ (solve 2 (λ a b → :- (a :- b) := (:- a) :- (:- b)) refl (f x) (f y))
            (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ _)) (est n x y x∈ y∈ close))
  }
  where open IsUniformlyContinuous uc

------------------------------------------------------------------------
-- Exact intermediate values

TotalOrder : Set (a ⊔ˡ ℓ₃)
TotalOrder = ∀ x y → (x ≤ y) ⊎ (y ≤ x)

private
  half≤1 : half ≤ 1#
  half≤1 = 1/[1+]≤1 1

  half*-nonneg : ∀ {d} → 0# ≤ d → 0# ≤ (half * d)
  half*-nonneg h = 0≤*0≤ 0≤half h

  -- x ≤ x + d for 0 ≤ d
  grow : ∀ {x y d} → 0# ≤ d → (x + d) ≈ y → x ≤ y
  grow 0≤d e = ≤-respʳ-≈ e (x≤x+y 0≤d)

private
  -- Two sequences in [ l , u ] that close in on each other geometrically,
  -- with f below c on one and above c on the other: the common limit solves
  -- f x ≈ c.  Kept apart from the bisection, whose terms are large.
  module Squeeze {l u : A} {f : A → A} (uc : IsUniformlyContinuous l u f) {c C : A} (0≤C : 0# ≤ C)
    (arch : IsArchimedean)
    (p q : ℕ → A) (p∈ : ∀ n → p n ∈[ l , u ]) (q∈ : ∀ n → q n ∈[ l , u ])
    (moved : ∀ n → ∣ p (suc n) - p n ∣ ≤ (C * halves n)) (width : ∀ n → ∣ p n - q n ∣ ≤ (C * halves n))
    (fp : ∀ n → f (p n) ≤ c) (fq : ∀ n → c ≤ f (q n))
    (x : A) (near : ∀ n → ∣ p n - x ∣ ≤ ((C + C) * halves n)) where

    D E : A
    D = C + C
    E = D + C

    0≤E : 0# ≤ E
    0≤E = 0≤+0≤ (0≤+0≤ 0≤C 0≤C) 0≤C

    0≤halves : ∀ n → 0# ≤ halves n
    0≤halves n = 0≤1/[1+] (idx n)

    B : ℕ
    B = proj₁ (bound-ℕ arch E)

    small : ∀ k → (E * halves (k ⊗ B)) ≤ 1/[1+ k ]
    small k = ≤-trans (*-mono-≤ˡ 0≤E (halves≤ (k ⊗ B))) (*1/[1+]-⊗≤ B k (proj₂ (bound-ℕ arch E)))

    D≤E : ∀ n → (D * halves n) ≤ (E * halves n)
    D≤E n = ≤-respʳ-≈ (sym (distribʳ (halves n) D C)) (x≤x+y (0≤*0≤ 0≤C (0≤halves n)))

    xp : ∀ n → ∣ x - p n ∣ ≤ (D * halves n)
    xp n = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (p n) x) (near n)

    p-close : ∀ k → ∣ x - p (k ⊗ B) ∣ ≤ 1/[1+ k ]
    p-close k = ≤-trans (xp (k ⊗ B)) (≤-trans (D≤E (k ⊗ B)) (small k))

    q-close : ∀ k → ∣ x - q (k ⊗ B) ∣ ≤ 1/[1+ k ]
    q-close k = ≤-trans (≤-respʳ-≈ (sym (distribʳ (halves (k ⊗ B)) D C)) (∣-∣-tri (xp (k ⊗ B)) (width (k ⊗ B))))
                        (small k)

    l≤x : l ≤ x
    l≤x = arch-≤ arch (λ k → ≤-trans (_∈[_,_].lo (p∈ (k ⊗ B)))
      (≤-respˡ-≈ (solve 2 (λ p x → x :+ (p :- x) := p) refl (p (k ⊗ B)) x)
        (+-mono-≤ˡ x (∣∣≤-lower (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ x (p (k ⊗ B))) (p-close k))))))

    x≤u : x ≤ u
    x≤u = arch-≤ arch (λ k → ≤-trans
      (≤-respˡ-≈ (solve 2 (λ p x → p :+ (x :- p) := x) refl (p (k ⊗ B)) x)
        (+-mono-≤ˡ (p (k ⊗ B)) (∣∣≤-lower (p-close k))))
      (+-mono-≤ 1/[1+ k ] (_∈[_,_].hi (p∈ (k ⊗ B)))))

    x∈ : x ∈[ l , u ]
    x∈ = mk∈ l≤x x≤u

    open IsUniformlyContinuous uc

    fx≤c : f x ≤ c
    fx≤c = arch-≤ arch (λ e → ≤-trans
      (≤-respˡ-≈ (solve 2 (λ a b → b :+ (a :- b) := a) refl (f x) (f (p (ω e ⊗ B))))
        (+-mono-≤ˡ (f (p (ω e ⊗ B))) (∣∣≤-lower (est e x (p (ω e ⊗ B)) x∈ (p∈ (ω e ⊗ B)) (p-close (ω e))))))
      (+-mono-≤ 1/[1+ e ] (fp (ω e ⊗ B))))

    c≤fx : c ≤ f x
    c≤fx = arch-≤ arch (λ e → ≤-trans (fq (ω e ⊗ B))
      (≤-respˡ-≈ (solve 2 (λ a b → a :+ (b :- a) := b) refl (f x) (f (q (ω e ⊗ B))))
        (+-mono-≤ˡ (f x) (∣∣≤-lower (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (f x) (f (q (ω e ⊗ B))))
          (est e x (q (ω e ⊗ B)) x∈ (q∈ (ω e ⊗ B)) (q-close (ω e))))))))

    solves : x ∈[ l , u ] × (f x ≈ c)
    solves = x∈ , ≤-antisym (λ c<fx → fx≤c c<fx) (λ fx<c → c≤fx fx<c)

module Bisection (arch : IsArchimedean) (CC : IsCauchyComplete) (total : TotalOrder)
  {l u : A} {f : A → A} (uc : IsUniformlyContinuous l u f) (l≤u : l ≤ u)
  {c : A} (fl≤c : f l ≤ c) (c≤fu : c ≤ f u) where

  private
    C : A
    C = u - l

    0≤C : 0# ≤ C
    0≤C = ≤⇒0≤- l≤u

    0≤halves : ∀ n → 0# ≤ halves n
    0≤halves n = 0≤1/[1+] (idx n)

  record Stage (n : ℕ) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
    field
      p q : A
      l≤p : l ≤ p
      q≤u : q ≤ u
      wid : (q - p) ≈ (C * halves n)
      fp  : f p ≤ c
      fq  : c ≤ f q

    0≤wid : 0# ≤ (q - p)
    0≤wid = ≤-respʳ-≈ (sym wid) (0≤*0≤ 0≤C (0≤halves n))

    p≤q : p ≤ q
    p≤q = 0≤-⇒≤ 0≤wid

  start : Stage 0
  start = record
    { p = l ; q = u ; l≤p = ≤-refl ; q≤u = ≤-refl
    ; wid = sym (trans (*-cong refl 1/[1+0]≈1) (*-identityʳ C))
    ; fp = fl≤c ; fq = c≤fu
    }

  private
    module Step {n} (S : Stage n) where
      open Stage S

      δ m : A
      δ = half * (q - p)
      m = p + δ

      0≤δ : 0# ≤ δ
      0≤δ = half*-nonneg 0≤wid

      δ+δ : (δ + δ) ≈ (q - p)
      δ+δ = trans (solve 2 (λ h d → h :* d :+ h :* d := (h :+ h) :* d) refl half (q - p))
                  (trans (*-cong half+half refl) (*-identityˡ _))

      m+δ : (m + δ) ≈ q
      m+δ = trans (+-assoc p δ δ) (trans (+-cong refl δ+δ) (solve 2 (λ p q → p :+ (q :- p) := q) refl p q))

      p≤m : p ≤ m
      p≤m = x≤x+y 0≤δ

      m≤q : m ≤ q
      m≤q = grow 0≤δ m+δ

      width : δ ≈ (C * halves (suc n))
      width = trans (*-cong refl wid)
        (trans (solve 3 (λ h C x → h :* (C :* x) := C :* (h :* x)) refl half C (halves n))
               (*-cong refl (half-idx n)))

      lower : c ≤ f m → Stage (suc n)
      lower c≤ = record
        { p = p ; q = m ; l≤p = l≤p ; q≤u = ≤-trans m≤q q≤u
        ; wid = trans (solve 2 (λ p d → (p :+ d) :- p := d) refl p δ) width
        ; fp = fp ; fq = c≤
        }

      upper : f m ≤ c → Stage (suc n)
      upper ≤c = record
        { p = m ; q = q ; l≤p = ≤-trans l≤p p≤m ; q≤u = q≤u
        ; wid = trans (+-cong (sym m+δ) refl) (trans (solve 2 (λ m d → (m :+ d) :- m := d) refl m δ) width)
        ; fp = ≤c ; fq = fq
        }

      next : Stage (suc n)
      next = [ upper , lower ]′ (total (f m) c)

      -- The left end moves by at most half the width.
      moved : ∀ (d : (f m ≤ c) ⊎ (c ≤ f m)) →
              ∣ Stage.p ([ upper , lower ]′ d) - p ∣ ≤ (C * halves n)
      moved (inj₁ _) = ∣∣≤-resp-≈ (solve 2 (λ p d → d := (p :+ d) :- p) refl p δ)
        (∣∣≤-intro (≤-respʳ-≈ (trans δ+δ wid) (x≤x+y 0≤δ))
                   (≤-trans (-‿anti-≤ 0≤δ) (≤-respˡ-≈ (solve 0 (con (+ 0) := :- con (+ 0)) refl)
                                                      (0≤*0≤ 0≤C (0≤halves n)))))
      moved (inj₂ _) = ≈0⇒∣∣≤ (-‿inverseʳ p) (0≤*0≤ 0≤C (0≤halves n))

  stage : ∀ n → Stage n
  stage zero    = start
  stage (suc n) = Step.next (stage n)

  private
    p q : ℕ → A
    p n = Stage.p (stage n)
    q n = Stage.q (stage n)

    p∈ : ∀ n → p n ∈[ l , u ]
    p∈ n = mk∈ (Stage.l≤p (stage n)) (≤-trans (Stage.p≤q (stage n)) (Stage.q≤u (stage n)))

    q∈ : ∀ n → q n ∈[ l , u ]
    q∈ n = mk∈ (≤-trans (Stage.l≤p (stage n)) (Stage.p≤q (stage n))) (Stage.q≤u (stage n))

    moved : ∀ n → ∣ p (suc n) - p n ∣ ≤ (C * halves n)
    moved n = Step.moved (stage n) (total (f (Step.m (stage n))) c)

    width : ∀ n → ∣ p n - q n ∣ ≤ (C * halves n)
    width n = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (q n) (p n))
      (∣∣≤-intro (≤-reflexive (Stage.wid (stage n)))
                 (≤-trans (-‿anti-≤ (Stage.0≤wid (stage n)))
                          (≤-respˡ-≈ (solve 0 (con (+ 0) := :- con (+ 0)) refl) (0≤*0≤ 0≤C (0≤halves n)))))

  solution : Σ[ x ∈ A ] (x ∈[ l , u ] × (f x ≈ c))
  solution = proj₁ limit , Squeeze.solves uc 0≤C arch p q p∈ q∈ moved width
               (λ n → Stage.fp (stage n)) (λ n → Stage.fq (stage n)) (proj₁ limit) (proj₂ limit)
    where limit = geometric-limit arch CC p {C} 0≤C moved

total-ivt : IsArchimedean → IsCauchyComplete → TotalOrder → ∀ {l u f} → IsUniformlyContinuous l u f → l ≤ u →
            ∀ {c} → f l ≤ c → c ≤ f u → Σ[ x ∈ A ] (x ∈[ l , u ] × (f x ≈ c))
total-ivt arch CC total uc l≤u fl≤c c≤fu = Bisection.solution arch CC total uc l≤u fl≤c c≤fu

total-ivt⁻ : IsArchimedean → IsCauchyComplete → TotalOrder → ∀ {l u f} → IsUniformlyContinuous l u f → l ≤ u →
             ∀ {c} → f u ≤ c → c ≤ f l → Σ[ x ∈ A ] (x ∈[ l , u ] × (f x ≈ c))
total-ivt⁻ arch CC total {f = f} uc l≤u {c} fu≤c c≤fl =
  proj₁ negated , proj₁ (proj₂ negated) ,
  trans (sym (double (f (proj₁ negated)))) (trans (-‿cong (proj₂ (proj₂ negated))) (double c))
  where
  negated = total-ivt arch CC total (uc-negate uc) l≤u (-‿anti-≤ c≤fl) (-‿anti-≤ fu≤c)

  double : ∀ y → (- (- y)) ≈ y
  double = solve 1 (λ y → :- (:- y) := y) refl
