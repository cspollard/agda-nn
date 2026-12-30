{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- UAT.Pairs.CurvedHead applies to a head that is not affine where the data
-- are, so that nothing there is vacuous.
--
-- The model is that of AnyHeadExample: four truths, one datum a sign with mean
-- c = 1, 0, 0 or −1.  The head is the average sign clipped from above at ½.
-- It is within (x − c)² of a tangent at each centre, with slope 0 at 1 (the
-- head is constant above ½) and 1 at 0 and −1.  The clipping acts: at the
-- centre 1 and, from the other centres, at the datum 1.  Then
--
--   curved      Curved with K = 1
--   two-data    ToLimit at M = 2, with no hypothesis left about the head
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.CurvedHeadExample
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (lift)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Complete F using (1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; ∣∣≤-resp-≈; ≤⇒0≤-; -0≈0)
open import Data.Real.Abstract.Field.Properties F using (square-nonneg; +-mono-≤; -‿anti-≤; -‿involutive)
open import Data.Real.Abstract.Lattice.Properties L using (x≤y⇒x⊓y≈x; y≤x⇒x⊓y≈y)
open import Data.Real.Abstract.Order.Properties using (≤⊎>-¬¬; ¬¬-≤)
import Data.Real.Abstract.Solver.Ring

open IsPseudoOrderedLattice L using (⊓-cong)

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.Floor F L using (0≤+)
open import UAT.Pairs.ScalingSizes F L using (≤-addʳ)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (finite-law)
open import UAT.Pairs.SizeTransferExample F L using (example-law; sign₁; i₂)
open import UAT.Pairs.AnyHeadExample F L using (datum; sign; clipped)
open import UAT.Pairs.SmoothHeadStatements F L using (centre; limit; Weights)
open import UAT.Pairs.CurvedHeadStatements F L
open import UAT.Pairs.CurvedHead F L using (to-limit)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; con; _:+_; _:*_; :-_; _:=_)

private
  Π : Expectation (Fin 4)
  Π = proj₁ (finite-law 4 example-law)

  0≤i₂ : 0# ≤ i₂
  0≤i₂ = <⇒≤ (0<1/[1+] 1)

  halves : (i₂ + i₂) ≈ 1#
  halves = trans (sym (trans (distribʳ i₂ 1# 1#) (+-cong (*-identityˡ i₂) (*-identityˡ i₂))))
    (trans (*-cong (+-cong refl (sym (+-identityʳ 1#))) refl) (1/[1+]-inverse 1))

head : (Fin 1 → A) → A
head x = x zero ⊓ i₂

private
  mid : Fin 4 → Fin 1 → A
  mid = centre Π sign₁ datum 1 sign head

  slope : Fin 4 → Fin 1 → A
  slope zero    _ = 0#
  slope (suc _) _ = 1#

  at-one : ∀ j → mid zero j ≈ 1#
  at-one _ = solve 0 (let o = con (+ 1); n = con (+ 0) in o :* o :+ (n :* (:- o) :+ n) := o) refl

  at-half : ∀ i → (i ≈ i₂) → ((i * 1#) + ((i * (- 1#)) + 0#)) ≈ 0#
  at-half i _ = solve 1 (λ i → let o = con (+ 1); n = con (+ 0) in i :* o :+ (i :* (:- o) :+ n) := n) refl i

  at-zero₁ : ∀ j → mid (suc zero) j ≈ 0#
  at-zero₁ _ = at-half i₂ refl

  at-zero₂ : ∀ j → mid (suc (suc zero)) j ≈ 0#
  at-zero₂ _ = at-half i₂ refl

  at-minus : ∀ j → mid (suc (suc (suc zero))) j ≈ (- 1#)
  at-minus _ = solve 0 (let o = con (+ 1); n = con (+ 0) in n :* o :+ (o :* (:- o) :+ n) := :- o) refl

  -- the head at the centres
  one-clipped : (1# ⊓ i₂) ≈ i₂
  one-clipped = y≤x⇒x⊓y≈y (≤-respʳ-≈ halves (≤-addʳ i₂ 0≤i₂))

  zero-kept : (0# ⊓ i₂) ≈ 0#
  zero-kept = x≤y⇒x⊓y≈x 0≤i₂

  minus-kept : ((- 1#) ⊓ i₂) ≈ (- 1#)
  minus-kept = x≤y⇒x⊓y≈x (≤-trans (≤-respʳ-≈ -0≈0 (-‿anti-≤ (<⇒≤ 0<1))) 0≤i₂)

  -- a remainder −g with 0 ≤ g ≤ q is within q
  within : ∀ {e g q} → e ≈ (- g) → 0# ≤ g → (g + 0#) ≤ q → 0# ≤ q → ∣ e ∣ ≤ q
  within {e} {g} {q} eq 0≤g g≤q 0≤q = ∣∣≤-intro (≤-trans (≤-respˡ-≈ (sym eq) neg) 0≤q)
    (≤-respˡ-≈ (trans (sym (-‿involutive g)) (-‿cong (sym eq))) (≤-respˡ-≈ (+-identityʳ g) g≤q))
    where
    neg : (- g) ≤ 0#
    neg = ≤-respˡ-≈ (+-identityˡ _) (≤-respʳ-≈ (-‿inverseʳ g) (+-mono-≤ (- g) 0≤g))

  -- g ≤ q, shown by q = g + (two squares and a nonnegative rest)
  under : ∀ {g q p w z} → 0# ≤ z → (q ≈ (g + ((p * p) + ((w * w) + z)))) → (g + 0#) ≤ q
  under {g} {q} {p} {w} 0≤z eq = ≤-respˡ-≈ (sym (+-identityʳ g))
    (≤-respʳ-≈ (sym eq) (≤-addʳ g (0≤+ (square-nonneg p) (0≤+ (square-nonneg w) 0≤z))))

  square₁ : ∀ d → 0# ≤ ((d * d) + 0#)
  square₁ d = ≤-respʳ-≈ (sym (+-identityʳ _)) (square-nonneg d)

  -- the clipped head, on either side of ½
  split-at : ∀ X {c P} → (X ≤ i₂ → P ≤ c) → (i₂ < X → P ≤ c) → P ≤ c
  split-at X {c} {P} low high = ¬¬-≤ isPseudoOrder (≤⊎>-¬¬ isPseudoOrder X i₂) side
    where
    side : X ≤ i₂ ⊎ i₂ < X → P ≤ c
    side (inj₁ le) = low le
    side (inj₂ lt) = high lt

  -- the remainder, with the values of the centre, of the head there and of the slope put in
  remainder : ∀ {v v′ c c′ t t′ s s′} X → v ≈ v′ → c ≈ c′ → t ≈ t′ → s ≈ s′ →
    ((v′ - t′) - ((s′ * (X - c′)) + 0#)) ≈ ((v - t) - ((s * (X - c)) + 0#))
  remainder X ev ec et es = sym (+-cong (+-cong ev (-‿cong et)) (-‿cong (+-cong (*-cong es (+-cong refl (-‿cong ec))) refl)))

  dist : ∀ {c c′} X → c ≈ c′ → ((1# * (((X - c′) * (X - c′)) + 0#))) ≈ (1# * (((X - c) * (X - c)) + 0#))
  dist X e = let e′ = +-cong refl (-‿cong (sym e)) in *-cong refl (+-cong (*-cong e′ e′) refl)

  tangent-at : ∀ X c t s {c′ t′ s′} → c ≈ c′ → t ≈ t′ → s ≈ s′ →
    ∣ ((X ⊓ i₂) - t′) - ((s′ * (X - c′)) + 0#) ∣ ≤ (1# * (((X - c′) * (X - c′)) + 0#)) →
    ∣ ((X ⊓ i₂) - t) - ((s * (X - c)) + 0#) ∣ ≤ (1# * (((X - c) * (X - c)) + 0#))
  tangent-at X c t s ec et es bound = ≤-respʳ-≈ (dist X ec) (∣∣≤-resp-≈ (remainder X refl ec et es) bound)

  one-times : ∀ q → q ≈ (1# * q)
  one-times q = sym (*-identityˡ q)

  -- at the centre 1: the head is constant above ½
  near-one : ∀ X → ∣ ((X ⊓ i₂) - i₂) - ((0# * (X - 1#)) + 0#) ∣ ≤ (1# * (((X - 1#) * (X - 1#)) + 0#))
  near-one X = split-at X low high
    where
    d : A
    d = X - 1#
    q≥0 : 0# ≤ (1# * ((d * d) + 0#))
    q≥0 = ≤-respʳ-≈ (one-times _) (square₁ d)
    flat : ∀ v → ((v - i₂) - ((0# * d) + 0#)) ≈ (v - i₂)
    flat v = solve 3 (λ v i d → (v :+ (:- i)) :+ (:- (con (+ 0) :* d :+ con (+ 0))) := v :+ (:- i)) refl v i₂ d
    low : X ≤ i₂ → _
    low le = within {g = i₂ - X}
      (trans (+-cong (+-cong (x≤y⇒x⊓y≈x le) refl) refl) (trans (flat X) (solve 2 (λ x i → x :+ (:- i) := :- (i :+ (:- x))) refl X i₂)))
      (≤⇒0≤- le) (under {p = d + i₂} {w = i₂} {z = 0#} ≤-refl eq) q≥0
      where
      -- (d + i)² + i² = d² + (2 i) d + (2 i) i, and 2 i = 1
      eq : (1# * ((d * d) + 0#)) ≈ ((i₂ - X) + (((d + i₂) * (d + i₂)) + ((i₂ * i₂) + 0#)))
      eq = sym (trans (+-cong (+-cong refl (-‿cong (x-is))) refl)
        (trans (solve 2 (λ d i → (i :+ (:- (d :+ (i :+ i)))) :+ ((d :+ i) :* (d :+ i) :+ (i :* i :+ con (+ 0))) :=
                  d :* d :+ ((i :+ i) :+ (:- con (+ 1))) :* (d :+ i)) refl d i₂)
          (trans (+-cong refl (trans (*-cong (trans (+-cong halves refl) (-‿inverseʳ 1#)) refl) (zeroˡ _)))
            (trans (+-identityʳ _) (trans (sym (+-identityʳ _)) (one-times _))))))
        where
        x-is : X ≈ (d + (i₂ + i₂))
        x-is = trans (solve 2 (λ x o → x := (x :+ (:- o)) :+ o) refl X 1#) (+-cong refl (sym halves))
    high : i₂ < X → _
    high lt = within {g = 0#}
      (trans (+-cong (+-cong (y≤x⇒x⊓y≈y (<⇒≤ lt)) refl) refl) (trans (flat i₂) (trans (-‿inverseʳ i₂) (trans (sym (-‿inverseʳ 0#)) (+-identityˡ _)))))
      ≤-refl (≤-respˡ-≈ (sym (+-identityʳ 0#)) q≥0) q≥0

  -- at the centres 0 and −1 the tangent is the line x, and the head is below it above ½
  clip-line : ∀ X c t → (t - c) ≈ 0# → (X ≤ i₂ → 0# ≤ (1# * (((X - c) * (X - c)) + 0#))) →
    (i₂ < X → ((X - i₂) + 0#) ≤ (1# * (((X - c) * (X - c)) + 0#))) →
    ∣ ((X ⊓ i₂) - t) - ((1# * (X - c)) + 0#) ∣ ≤ (1# * (((X - c) * (X - c)) + 0#))
  clip-line X c t tc q≥0 above = split-at X low high
    where
    line : ∀ v → ((v - t) - ((1# * (X - c)) + 0#)) ≈ (v - X)
    line v = trans (solve 4 (λ v x c t → (v :+ (:- t)) :+ (:- (con (+ 1) :* (x :+ (:- c)) :+ con (+ 0))) :=
        (v :+ (:- x)) :+ (:- (t :+ (:- c)))) refl v X c t)
      (trans (+-cong refl (trans (-‿cong tc) (trans (sym (+-identityˡ _)) (-‿inverseʳ 0#)))) (+-identityʳ _))
    low : X ≤ i₂ → _
    low le = within {g = 0#}
      (trans (+-cong (+-cong (x≤y⇒x⊓y≈x le) refl) refl) (trans (line X) (trans (-‿inverseʳ X) (trans (sym (-‿inverseʳ 0#)) (+-identityˡ _)))))
      ≤-refl (≤-respˡ-≈ (sym (+-identityʳ 0#)) (q≥0 le)) (q≥0 le)
    high : i₂ < X → _
    high lt = within {g = X - i₂}
      (trans (+-cong (+-cong (y≤x⇒x⊓y≈y (<⇒≤ lt)) refl) refl) (trans (line i₂) (solve 2 (λ x i → i :+ (:- x) := :- (x :+ (:- i))) refl X i₂)))
      (≤⇒0≤- (<⇒≤ lt)) (above lt) (≤-trans (≤⇒0≤- (<⇒≤ lt)) (≤-respˡ-≈ (+-identityʳ _) (above lt)))

  near-zero : ∀ X → ∣ ((X ⊓ i₂) - 0#) - ((1# * (X - 0#)) + 0#) ∣ ≤ (1# * (((X - 0#) * (X - 0#)) + 0#))
  near-zero X = clip-line X 0# 0# (-‿inverseʳ 0#) (λ _ → ≤-respʳ-≈ (one-times _) (square₁ _))
    (λ _ → under {p = X - i₂} {w = i₂} {z = 0#} ≤-refl eq)
    where
    eq : (1# * (((X - 0#) * (X - 0#)) + 0#)) ≈ ((X - i₂) + (((X - i₂) * (X - i₂)) + ((i₂ * i₂) + 0#)))
    eq = trans (*-identityˡ _) (trans (+-identityʳ _) (trans (*-cong x-0 x-0) (sym
      (trans (solve 2 (λ x i → (x :+ (:- i)) :+ ((x :+ (:- i)) :* (x :+ (:- i)) :+ (i :* i :+ con (+ 0))) :=
                x :* x :+ ((i :+ i) :+ (:- con (+ 1))) :* (i :+ (:- x))) refl X i₂)
        (trans (+-cong refl (trans (*-cong (trans (+-cong halves refl) (-‿inverseʳ 1#)) refl) (zeroˡ _))) (+-identityʳ _))))))
      where
      x-0 : (X - 0#) ≈ X
      x-0 = trans (+-cong refl (trans (sym (+-identityˡ _)) (-‿inverseʳ 0#))) (+-identityʳ X)

  near-minus : ∀ X → ∣ ((X ⊓ i₂) - (- 1#)) - ((1# * (X - (- 1#))) + 0#) ∣ ≤ (1# * (((X - (- 1#)) * (X - (- 1#))) + 0#))
  near-minus X = clip-line X (- 1#) (- 1#) (-‿inverseʳ _) (λ _ → ≤-respʳ-≈ (one-times _) (square₁ _))
    (λ _ → under {p = X + i₂} {w = i₂} {z = 1#} (<⇒≤ 0<1) eq)
    where
    eq : (1# * (((X - (- 1#)) * (X - (- 1#))) + 0#)) ≈ ((X - i₂) + (((X + i₂) * (X + i₂)) + ((i₂ * i₂) + 1#)))
    eq = trans (*-identityˡ _) (trans (+-identityʳ _) (trans (*-cong x+1 x+1) (sym
      (trans (solve 2 (λ x i → let o = con (+ 1) in (x :+ (:- i)) :+ ((x :+ i) :* (x :+ i) :+ (i :* i :+ o)) :=
                (x :+ o) :* (x :+ o) :+ ((i :+ i) :+ (:- o)) :* (x :+ i)) refl X i₂)
        (trans (+-cong refl (trans (*-cong (trans (+-cong halves refl) (-‿inverseʳ 1#)) refl) (zeroˡ _))) (+-identityʳ _))))))
      where
      x+1 : (X - (- 1#)) ≈ (X + 1#)
      x+1 = +-cong refl (-‿involutive 1#)

  cap : ∀ {y z} → y ≈ z → (y ⊓ i₂) ≈ (z ⊓ i₂)
  cap e = ⊓-cong e refl

  tangent : ∀ ω x → ∣ (head x - head (mid ω)) - total 1 (λ j → slope ω j * (x j - mid ω j)) ∣ ≤
    (1# * total 1 (λ j → (x j - mid ω j) * (x j - mid ω j)))
  tangent zero x = tangent-at (x zero) (mid zero zero) (head (mid zero)) 0# (at-one zero)
    (trans (cap (at-one zero)) one-clipped) refl (near-one (x zero))
  tangent (suc zero) x = tangent-at (x zero) (mid (suc zero) zero) (head (mid (suc zero))) 1# (at-zero₁ zero)
    (trans (cap (at-zero₁ zero)) zero-kept) refl (near-zero (x zero))
  tangent (suc (suc zero)) x = tangent-at (x zero) (mid (suc (suc zero)) zero) (head (mid (suc (suc zero)))) 1# (at-zero₂ zero)
    (trans (cap (at-zero₂ zero)) zero-kept) refl (near-zero (x zero))
  tangent (suc (suc (suc zero))) x = tangent-at (x zero) (mid (suc (suc (suc zero))) zero) (head (mid (suc (suc (suc zero))))) 1# (at-minus zero)
    (trans (cap (at-minus zero)) minus-kept) refl (near-minus (x zero))

curved : Curved Π sign₁ datum 1 sign head 1#
curved = record
  { slope = slope ; tangent = tangent ; 0≤K = <⇒≤ 0<1 ; ok-W = lift _ ; ok-bias = λ _ _ → lift _ }

-- the limit from two data, at weight r = 1
two-data : limit Π sign₁ datum 1 sign head ≤
  (((1# + 1#) * bias Π sign₁ datum 1 sign head 2 i₂) + ((1# + 1#) * bend Π sign₁ datum 1 sign head 1# i₂))
two-data = to-limit Π sign₁ datum 1 sign head 1# 1# (clipped i₂) curved 2 i₂ (trans (*-comm _ _) (1/[1+]-inverse 1)) 1# 1#
  (record { 0≤r = <⇒≤ 0<1 ; 0≤r′ = <⇒≤ 0<1 ; inverse = *-identityˡ 1# })
