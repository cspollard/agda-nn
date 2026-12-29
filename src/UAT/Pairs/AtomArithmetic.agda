{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Points of [0,1] whose sums of two determine the pair, over ℕ (UAT.md,
-- B24d).  The points are 0, 1/4, 3/4 and, for n ≥ 0, one point
-- (3 (m n) + 1) / 3ⁿ⁺¹ for each level n + 1; m is any sequence.  Over the
-- common denominator 4 · 3ᴺ the numerator of a point is scaled m N.
--
--   scaled-inj   the numerators determine the point
--   scaled-sums  sums of two numerators determine the two points
--
-- Route: the highest level that occurs is the only numerator that 3 does
-- not divide, so it occurs equally often on both sides; at level 0 the
-- sums of two of 0, 1, 3 are distinct.
------------------------------------------------------------------------

module UAT.Pairs.AtomArithmetic where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (all?) renaming (_≟_ to _≟F_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _⊔_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (_≟_; +-comm; +-suc; +-identityʳ; *-cancelˡ-≡; +-cancelˡ-≡; *-assoc; *-comm; suc-injective; ≤-refl; ≤-trans; ≤-pred; m≤m⊔n; m≤n⊔m; ⊔-sel; ≤-reflexive)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; _×-dec_; _⊎-dec_; _→-dec_; from-yes)

open +-*-Solver using (solve; _:=_; _:+_; _:*_; con)

-- the points
data Ix : Set where
  z0 q1 q3 : Ix
  lv : ℕ → Ix

level : Ix → ℕ
level z0     = 0
level q1     = 0
level q3     = 0
level (lv n) = suc n

module _ (m : ℕ → ℕ) where

  -- the numerator over 4 · 3^(level)
  top : Ix → ℕ
  top z0     = 0
  top q1     = 1
  top q3     = 3
  top (lv n) = 4 * (3 * m n + 1)

  scaled : ℕ → Ix → ℕ
  scaled N x = top x * 3 ^ (N ∸ level x)

  private
    low : Fin 3 → Ix
    low zero             = z0
    low (suc zero)       = q1
    low (suc (suc zero)) = q3

    w : Fin 3 → ℕ
    w zero             = 0
    w (suc zero)       = 1
    w (suc (suc zero)) = 3

    is-low : ∀ x → level x ≤ 0 → Σ[ f ∈ Fin 3 ] x ≡ low f
    is-low z0 _ = zero , refl
    is-low q1 _ = suc zero , refl
    is-low q3 _ = suc (suc zero) , refl
    is-low (lv n) ()

    scaled-low : ∀ f → scaled 0 (low f) ≡ w f
    scaled-low zero             = refl
    scaled-low (suc zero)       = refl
    scaled-low (suc (suc zero)) = refl

    low-inj : ∀ f g → w f ≡ w g → f ≡ g
    low-inj = from-yes (all? (λ f → all? (λ g → (w f ≟ w g) →-dec (f ≟F g))))

    low-sums : ∀ a b c d → w a + w b ≡ w c + w d → ((a ≡ c) × (b ≡ d)) ⊎ ((a ≡ d) × (b ≡ c))
    low-sums = from-yes (all? (λ a → all? (λ b → all? (λ c → all? (λ d → (w a + w b ≟ w c + w d) →-dec
      (((a ≟F c) ×-dec (b ≟F d)) ⊎-dec ((a ≟F d) ×-dec (b ≟F c))))))))

    -- the remainder modulo 3
    remainder : ∀ u v {r s} → r ≤ 2 → s ≤ 2 → 3 * u + r ≡ 3 * v + s → r ≡ s
    remainder zero    zero    _ _ e = e
    remainder zero    (suc v) {r} {s} r≤ _ e = ⊥-elim (big r≤ (trans e (cong (_+ s) (three v))))
      where
      three : ∀ v → 3 * suc v ≡ 3 + 3 * v
      three = solve 1 (λ v → con 3 :* (con 1 :+ v) := con 3 :+ con 3 :* v) refl
      big : ∀ {r t} → r ≤ 2 → r ≡ 3 + t → ⊥
      big (s≤s (s≤s ())) refl
      big z≤n ()
    remainder (suc u) zero    {r} {s} _ s≤ e = ⊥-elim (big s≤ (trans (sym e) (cong (_+ r) (three u))))
      where
      three : ∀ u → 3 * suc u ≡ 3 + 3 * u
      three = solve 1 (λ u → con 3 :* (con 1 :+ u) := con 3 :+ con 3 :* u) refl
      big : ∀ {r t} → r ≤ 2 → r ≡ 3 + t → ⊥
      big (s≤s (s≤s ())) refl
      big z≤n ()
    remainder (suc u) (suc v) {r} {s} r≤ s≤ e = remainder u v r≤ s≤
      (suc-injective (suc-injective (suc-injective (trans (sym (step u r)) (trans e (step v s))))))
      where
      step : ∀ u r → 3 * suc u + r ≡ 3 + (3 * u + r)
      step = solve 2 (λ u r → con 3 :* (con 1 :+ u) :+ r := con 3 :+ (con 3 :* u :+ r)) refl

    -- at level suc n a point is lv n, or its numerator is 3 times that at level n
    data At (n : ℕ) (x : Ix) : Set where
      high  : x ≡ lv n → At n x
      below : x ≢ lv n → level x ≤ n → scaled (suc n) x ≡ 3 * scaled n x → At n x

    times : ∀ a b → a * (3 * b) ≡ 3 * (a * b)
    times a b = solve 2 (λ a b → a :* (con 3 :* b) := con 3 :* (a :* b)) refl a b

    deeper : ∀ n k → k ≤ n → 3 ^ (suc n ∸ k) ≡ 3 * 3 ^ (n ∸ k)
    deeper n zero _ = refl
    deeper (suc n) (suc k) (s≤s le) = deeper n k le

    lower : ∀ n x → x ≢ lv n → level x ≤ n → At n x
    lower n x ne le = below ne le (trans (cong (top x *_) (deeper n (level x) le)) (times (top x) _))

    strict : ∀ k n → k ≤ n → k ≢ n → suc k ≤ n
    strict zero zero _ ne = ⊥-elim (ne refl)
    strict zero (suc n) _ _ = s≤s z≤n
    strict (suc k) (suc n) (s≤s le) ne = s≤s (strict k n le (λ e → ne (cong suc e)))

    at : ∀ n x → level x ≤ suc n → At n x
    at n z0 _ = lower n z0 (λ ()) z≤n
    at n q1 _ = lower n q1 (λ ()) z≤n
    at n q3 _ = lower n q3 (λ ()) z≤n
    at n (lv k) (s≤s le) = split (k ≟ n)
      where
      split : Dec (k ≡ n) → At n (lv k)
      split (yes e) = high (cong lv e)
      split (no ne) = lower n (lv k) (λ { refl → ne refl }) (strict k n le ne)

    top-scaled : ∀ n → scaled (suc n) (lv n) ≡ 3 * (4 * m n + 1) + 1
    top-scaled n = trans (cong (λ k → top (lv n) * 3 ^ k) (zero-diff n))
      (solve 1 (λ a → con 4 :* (con 3 :* a :+ con 1) :* con 1 := con 3 :* (con 4 :* a :+ con 1) :+ con 1) refl (m n))
      where
      zero-diff : ∀ n → n ∸ n ≡ 0
      zero-diff zero = refl
      zero-diff (suc n) = zero-diff n

    -- the count of lv n, and the rest
    count : ∀ {n x} → At n x → ℕ
    count (high _)      = 1
    count (below _ _ _) = 0

    rest : ∀ {n x} → At n x → ℕ
    rest {n} (high _)                = 4 * m n + 1
    rest {n} {x} (below _ _ _)       = scaled n x

    value : ∀ {n x} (h : At n x) → scaled (suc n) x ≡ 3 * rest h + count h
    value {n} (high refl) = top-scaled n
    value (below _ _ e) = trans e (sym (+-identityʳ _))

    count≤1 : ∀ {n x} (h : At n x) → count h ≤ 1
    count≤1 (high _)      = ≤-refl
    count≤1 (below _ _ _) = z≤n

    counts≤2 : ∀ {n x y} (h : At n x) (k : At n y) → count h + count k ≤ 2
    counts≤2 (high _)      (high _)      = ≤-refl
    counts≤2 (high _)      (below _ _ _) = s≤s z≤n
    counts≤2 (below _ _ _) (high _)      = s≤s z≤n
    counts≤2 (below _ _ _) (below _ _ _) = z≤n

  scaled-inj : ∀ N x y → level x ≤ N → level y ≤ N → scaled N x ≡ scaled N y → x ≡ y
  scaled-inj zero x y lx ly e =
    let f , ex = is-low x lx
        g , ey = is-low y ly
        same = low-inj f g (trans (sym (scaled-low f)) (trans (cong (scaled 0) (sym ex))
                 (trans e (trans (cong (scaled 0) ey) (scaled-low g)))))
    in trans ex (trans (cong low same) (sym ey))
  scaled-inj (suc n) x y lx ly e = go (at n x lx) (at n y ly)
    where
    counts : (h : At n x) (k : At n y) → count h ≡ count k
    counts h k = remainder (rest h) (rest k) (≤-trans (count≤1 h) (s≤s z≤n)) (≤-trans (count≤1 k) (s≤s z≤n))
      (trans (sym (value h)) (trans e (value k)))

    go : At n x → At n y → x ≡ y
    go (high ex) (high ey) = trans ex (sym ey)
    go h@(high _) k@(below _ _ _) = ⊥-elim (one≢zero (counts h k))
      where
      one≢zero : 1 ≡ 0 → ⊥
      one≢zero ()
    go h@(below _ _ _) k@(high _) = ⊥-elim (zero≢one (counts h k))
      where
      zero≢one : 0 ≡ 1 → ⊥
      zero≢one ()
    go (below _ lx′ ex) (below _ ly′ ey) =
      scaled-inj n x y lx′ ly′ (*-cancelˡ-≡ (scaled n x) (scaled n y) 3 (trans (sym ex) (trans e ey)))

  private
    Same : Ix → Ix → Ix → Ix → Set
    Same a b c d = ((a ≡ c) × (b ≡ d)) ⊎ ((a ≡ d) × (b ≡ c))

    sums-zero : ∀ a b c d → level a ≤ 0 → level b ≤ 0 → level c ≤ 0 → level d ≤ 0 →
      scaled 0 a + scaled 0 b ≡ scaled 0 c + scaled 0 d → Same a b c d
    sums-zero a b c d la lb lc ld e =
      let f , ea = is-low a la
          g , eb = is-low b lb
          h , ec = is-low c lc
          i , ed = is-low d ld
          value-of : ∀ x f → x ≡ low f → scaled 0 x ≡ w f
          value-of x f ex = trans (cong (scaled 0) ex) (scaled-low f)
          table = low-sums f g h i (trans (sym (cong₂ _+_ (value-of a f ea) (value-of b g eb)))
                    (trans e (cong₂ _+_ (value-of c h ec) (value-of d i ed))))
          back : ∀ {x y f g} → x ≡ low f → y ≡ low g → f ≡ g → x ≡ y
          back ex ey same = trans ex (trans (cong low same) (sym ey))
      in pick (λ p → back ea ec (proj₁ p) , back eb ed (proj₂ p))
              (λ p → back ea ed (proj₁ p) , back eb ec (proj₂ p)) table
      where
      pick : ∀ {P Q R T : Set} → (P → R) → (Q → T) → P ⊎ Q → R ⊎ T
      pick f g (inj₁ p) = inj₁ (f p)
      pick f g (inj₂ q) = inj₂ (g q)

    up : ∀ {k n} → k ≤ n → k ≤ suc n
    up z≤n = z≤n
    up (s≤s le) = s≤s (up le)

    -- one point of each side is the same: the other two numerators agree
    other : ∀ N x y u v → x ≡ u → scaled N x + scaled N y ≡ scaled N u + scaled N v → scaled N y ≡ scaled N v
    other N x y u v refl e = +-cancelˡ-≡ (scaled N x) (scaled N y) (scaled N v) e

    swap : ∀ N x y → scaled N x + scaled N y ≡ scaled N y + scaled N x
    swap N x y = +-comm (scaled N x) (scaled N y)

    -- at level suc n, where lv n does occur
    sums-suc : ∀ n a b c d (ha : At n a) (hb : At n b) (hc : At n c) (hd : At n d) →
      count ha + count hb ≡ count hc + count hd →
      (a ≡ lv n) ⊎ (b ≡ lv n) ⊎ (c ≡ lv n) ⊎ (d ≡ lv n) →
      scaled (suc n) a + scaled (suc n) b ≡ scaled (suc n) c + scaled (suc n) d → Same a b c d
    sums-suc n a b c d (high ea) (high eb) (high ec) (high ed) _ _ _ = inj₁ (trans ea (sym ec) , trans eb (sym ed))
    sums-suc n a b c d (high ea) (below _ lb _) (high ec) (below _ ld _) _ _ e =
      let ac = trans ea (sym ec)
      in inj₁ (ac , scaled-inj (suc n) b d (up lb) (up ld) (other (suc n) a b c d ac e))
    sums-suc n a b c d (high ea) (below _ lb _) (below _ lc _) (high ed) _ _ e =
      let ad = trans ea (sym ed)
      in inj₂ (ad , scaled-inj (suc n) b c (up lb) (up lc) (other (suc n) a b d c ad (trans e (swap (suc n) c d))))
    sums-suc n a b c d (below _ la _) (high eb) (high ec) (below _ ld _) _ _ e =
      let bc = trans eb (sym ec)
      in inj₂ (scaled-inj (suc n) a d (up la) (up ld) (other (suc n) b a c d bc (trans (swap (suc n) b a) e)) , bc)
    sums-suc n a b c d (below _ la _) (high eb) (below _ lc _) (high ed) _ _ e =
      let bd = trans eb (sym ed)
      in inj₁ (scaled-inj (suc n) a c (up la) (up lc)
                (other (suc n) b a d c bd (trans (swap (suc n) b a) (trans e (swap (suc n) c d)))) , bd)
    sums-suc n a b c d (below na _ _) (below nb _ _) (below nc _ _) (below nd _ _) _ (inj₁ x) _ = ⊥-elim (na x)
    sums-suc n a b c d (below na _ _) (below nb _ _) (below nc _ _) (below nd _ _) _ (inj₂ (inj₁ x)) _ = ⊥-elim (nb x)
    sums-suc n a b c d (below na _ _) (below nb _ _) (below nc _ _) (below nd _ _) _ (inj₂ (inj₂ (inj₁ x))) _ = ⊥-elim (nc x)
    sums-suc n a b c d (below na _ _) (below nb _ _) (below nc _ _) (below nd _ _) _ (inj₂ (inj₂ (inj₂ x))) _ = ⊥-elim (nd x)
    sums-suc n a b c d (high _) (high _) (high _) (below _ _ _) () _ _
    sums-suc n a b c d (high _) (high _) (below _ _ _) (high _) () _ _
    sums-suc n a b c d (high _) (high _) (below _ _ _) (below _ _ _) () _ _
    sums-suc n a b c d (high _) (below _ _ _) (high _) (high _) () _ _
    sums-suc n a b c d (high _) (below _ _ _) (below _ _ _) (below _ _ _) () _ _
    sums-suc n a b c d (below _ _ _) (high _) (high _) (high _) () _ _
    sums-suc n a b c d (below _ _ _) (high _) (below _ _ _) (below _ _ _) () _ _
    sums-suc n a b c d (below _ _ _) (below _ _ _) (high _) (high _) () _ _
    sums-suc n a b c d (below _ _ _) (below _ _ _) (high _) (below _ _ _) () _ _
    sums-suc n a b c d (below _ _ _) (below _ _ _) (below _ _ _) (high _) () _ _


  scaled-sums : ∀ a b c d → let N = (level a ⊔ level b) ⊔ (level c ⊔ level d) in
    scaled N a + scaled N b ≡ scaled N c + scaled N d → ((a ≡ c) × (b ≡ d)) ⊎ ((a ≡ d) × (b ≡ c))
  scaled-sums a b c d = go _ refl
    where
    l₁ = level a ⊔ level b
    l₂ = level c ⊔ level d

    go : ∀ N → l₁ ⊔ l₂ ≡ N → scaled N a + scaled N b ≡ scaled N c + scaled N d → Same a b c d
    go N top≡ = at-level N (subst (l₁ ≤_) top≡ (m≤m⊔n l₁ l₂)) (subst (l₂ ≤_) top≡ (m≤n⊔m l₁ l₂)) top≡
      where
      at-level : ∀ N → l₁ ≤ N → l₂ ≤ N → l₁ ⊔ l₂ ≡ N →
        scaled N a + scaled N b ≡ scaled N c + scaled N d → Same a b c d
      at-level zero h₁ h₂ _ e = sums-zero a b c d
        (≤-trans (m≤m⊔n _ (level b)) h₁) (≤-trans (m≤n⊔m (level a) _) h₁)
        (≤-trans (m≤m⊔n _ (level d)) h₂) (≤-trans (m≤n⊔m (level c) _) h₂) e
      at-level (suc n) h₁ h₂ is-top e = sums-suc n a b c d ha hb hc hd counts occurs e
        where
        ha = at n a (≤-trans (m≤m⊔n _ (level b)) h₁)
        hb = at n b (≤-trans (m≤n⊔m (level a) _) h₁)
        hc = at n c (≤-trans (m≤m⊔n _ (level d)) h₂)
        hd = at n d (≤-trans (m≤n⊔m (level c) _) h₂)

        collect : ∀ u p v q → (3 * u + p) + (3 * v + q) ≡ 3 * (u + v) + (p + q)
        collect = solve 4 (λ u p v q → (con 3 :* u :+ p) :+ (con 3 :* v :+ q) :=
          con 3 :* (u :+ v) :+ (p :+ q)) refl

        counts : count ha + count hb ≡ count hc + count hd
        counts = remainder (rest ha + rest hb) (rest hc + rest hd) (counts≤2 ha hb) (counts≤2 hc hd)
          (trans (sym (collect (rest ha) (count ha) (rest hb) (count hb)))
            (trans (sym (cong₂ _+_ (value ha) (value hb))) (trans e (trans (cong₂ _+_ (value hc) (value hd))
              (collect (rest hc) (count hc) (rest hd) (count hd))))))

        occurs : (a ≡ lv n) ⊎ (b ≡ lv n) ⊎ (c ≡ lv n) ⊎ (d ≡ lv n)
        occurs = pick (⊔-sel l₁ l₂)
          where
          is : ∀ z → level z ≡ suc n → z ≡ lv n
          is (lv k) refl = refl

          either : ∀ x y → level x ⊔ level y ≡ suc n → (x ≡ lv n) ⊎ (y ≡ lv n)
          either x y s = choose (⊔-sel (level x) (level y))
            where
            choose : (level x ⊔ level y ≡ level x) ⊎ (level x ⊔ level y ≡ level y) → (x ≡ lv n) ⊎ (y ≡ lv n)
            choose (inj₁ t) = inj₁ (is x (trans (sym t) s))
            choose (inj₂ t) = inj₂ (is y (trans (sym t) s))

          pick : (l₁ ⊔ l₂ ≡ l₁) ⊎ (l₁ ⊔ l₂ ≡ l₂) → (a ≡ lv n) ⊎ (b ≡ lv n) ⊎ (c ≡ lv n) ⊎ (d ≡ lv n)
          pick (inj₁ s) = left (either a b (trans (sym s) is-top))
            where
            left : (a ≡ lv n) ⊎ (b ≡ lv n) → (a ≡ lv n) ⊎ (b ≡ lv n) ⊎ (c ≡ lv n) ⊎ (d ≡ lv n)
            left (inj₁ x) = inj₁ x
            left (inj₂ x) = inj₂ (inj₁ x)
          pick (inj₂ s) = right (either c d (trans (sym s) is-top))
            where
            right : (c ≡ lv n) ⊎ (d ≡ lv n) → (a ≡ lv n) ⊎ (b ≡ lv n) ⊎ (c ≡ lv n) ⊎ (d ≡ lv n)
            right (inj₁ x) = inj₂ (inj₂ (inj₁ x))
            right (inj₂ x) = inj₂ (inj₂ (inj₂ x))
