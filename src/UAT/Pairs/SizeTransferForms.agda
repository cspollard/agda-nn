{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The quadratic forms behind UAT.Pairs.SizeTransfer.
--
-- A direction z = (x , y) has a score S z = along x T + along y U and a
-- prior precision P z w.  On pairs (f , h) of a function of a datum and
-- a direction, E f h g j = N ⟨f , g⟩ + P h j is a symmetric bilinear
-- form that is not negative, and B z w = E (S z) z (S w) w is the
-- precision after N data: after N x y = B z z.  So a posterior variance
-- is sup 2 c·z − B z z, and:
--
--   peak        2 E a b − E b b ≤ E a a, as E (b − a) (b − a) ≥ 0.  Every
--               upper bound on a value is a case of this
--   variance-at a z* with c·z = B z* z for all z gives the variance
--   stationary  and conversely, the maximiser z* of a variance has this
--               property: along z* + t h the value is v + 2 t ℓ − t² B h h
--               with ℓ = c·h − B z* h, and a t of the sign of ℓ, small
--               enough (ℓ / (1 + B h h)), would be above v unless ℓ = 0
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.SizeTransferForms
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ; +-mono-≤-≤; 0<+0≤;
  0<⇒#0; 0<⇒0<⁻¹; _⁻¹[_]; ⁻¹-inverse; <0⇒0<-)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law; Matrix; Symmetric; Nonnegative; form)
open import UAT.Pairs.FloorStatements F L
open import UAT.Pairs.Floor F L
open import UAT.Pairs.ScalingSizes F L using (total-swap)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; con; _:+_; _:*_; :-_; _:=_)
open import Algebra.Properties.Ring (CommutativeRing.ring CR) using (-‿involutive)

------------------------------------------------------------------------
-- Order

≤-by : ∀ {x y d} → 0# ≤ d → (x + d) ≈ y → x ≤ y
≤-by {x} h e = ≤-respˡ-≈ (+-identityʳ x) (≤-respʳ-≈ e (+-mono-≤ˡ x h))

0≤- : ∀ {x y} → x ≤ y → 0# ≤ (y - x)
0≤- {x} h = ≤-respˡ-≈ (-‿inverseʳ x) (+-mono-≤ (- x) h)
  where open import Data.Real.Abstract.Field.Properties F using (+-mono-≤)

------------------------------------------------------------------------
-- A quadratic function of t that is nowhere positive has no linear term

private
  not-positive : ∀ ℓv q → 0# ≤ q → (∀ t → (((t + t) * ℓv) + (- ((t * t) * q))) ≤ 0#) → 0# < ℓv → ⊥
  not-positive ℓv q 0≤q h 0<ℓ = h t (<-respʳ-≈ (sym value) 0<value)
    where
    k i t : A
    k = 1# + q
    0<k : 0# < k
    0<k = 0<+0≤ 0<1 0≤q
    i = k ⁻¹[ 0<⇒#0 0<k ]
    t = ℓv * i
    tk≈ℓ : (t * k) ≈ ℓv
    tk≈ℓ = trans (*-assoc ℓv i k)
      (trans (*-cong refl (trans (*-comm i k) (⁻¹-inverse (0<⇒#0 0<k)))) (*-identityʳ _))
    0<t : 0# < t
    0<t = *-pos 0<ℓ (0<⇒0<⁻¹ 0<k (0<⇒#0 0<k))
    value : (((t + t) * ℓv) + (- ((t * t) * q))) ≈ ((t * t) * ((1# + 1#) + q))
    value = trans (+-cong (*-cong refl (sym tk≈ℓ)) refl)
      (solve 3 (λ t q one → ((t :+ t) :* (t :* (one :+ q))) :+ (:- ((t :* t) :* q))
        := (t :* t) :* ((one :+ one) :+ q)) refl t q 1#)
    0<value : 0# < ((t * t) * ((1# + 1#) + q))
    0<value = *-pos (*-pos 0<t 0<t) (0<+0≤ (0<+0≤ 0<1 (<⇒≤ 0<1)) 0≤q)

no-linear : ∀ ℓv q → 0# ≤ q → (∀ t → (((t + t) * ℓv) + (- ((t * t) * q))) ≤ 0#) → ℓv ≈ 0#
no-linear ℓv q 0≤q h = ≤-antisym
  (λ 0<ℓ → not-positive ℓv q 0≤q h 0<ℓ)
  (λ ℓ<0 → not-positive (- ℓv) q 0≤q flip (<0⇒0<- ℓ<0))
  where
  flip : ∀ t → (((t + t) * (- ℓv)) + (- ((t * t) * q))) ≤ 0#
  flip t = ≤-respˡ-≈ (solve 3 (λ t l q →
      (((:- t) :+ (:- t)) :* l) :+ (:- (((:- t) :* (:- t)) :* q))
      := ((t :+ t) :* (:- l)) :+ (:- ((t :* t) :* q))) refl t ℓv q) (h (- t))

------------------------------------------------------------------------
-- The forms

module Forms {R : ℕ} (law : Law R) (k n : ℕ) (Hθ : Matrix k) (Hψ : Matrix n)
  (symθ : Symmetric k Hθ) (symψ : Symmetric n Hψ) (posθ : Nonnegative k Hθ) (posψ : Nonnegative n Hψ)
  (T : Fin k → Fin R → A) (U : Fin n → Fin R → A) where

  open Law law using (mean)

  D : Set a
  D = (Fin k → A) × (Fin n → A)

  comb : A → D → A → D → D
  comb α (x , y) β (x′ , y′) = (λ i → (α * x i) + (β * x′ i)) , (λ j → (α * y j) + (β * y′ j))

  combᶠ : A → (Fin R → A) → A → (Fin R → A) → Fin R → A
  combᶠ α f β g r = (α * f r) + (β * g r)

  dot : (Fin k → A) → D → A
  dot c z = total k (λ i → c i * proj₁ z i)

  S : D → Fin R → A
  S z r = along law (proj₁ z) T r + along law (proj₂ z) U r

  P : D → D → A
  P z w = form k Hθ (proj₁ z) (proj₁ w) + form n Hψ (proj₂ z) (proj₂ w)

  -- linearity

  private
    form-comb : ∀ p (H : Matrix p) x α u β w →
      form p H x (λ i → (α * u i) + (β * w i)) ≈ ((α * form p H x u) + (β * form p H x w))
    form-comb p H x α u β w = trans (total-cong p (λ i → trans (total-cong p (λ j →
        solve 6 (λ h α u β w x → (x :* h) :* (α :* u :+ β :* w) := α :* ((x :* h) :* u) :+ β :* ((x :* h) :* w))
          refl (H i j) α (u j) β (w j) (x i)))
      (trans (total-+ p _ _) (+-cong (total-*ˡ p α _) (total-*ˡ p β _)))))
      (trans (total-+ p _ _) (+-cong (total-*ˡ p α _) (total-*ˡ p β _)))

    form-sym : ∀ p (H : Matrix p) → Symmetric p H → ∀ x y → form p H x y ≈ form p H y x
    form-sym p H Hs x y = trans (total-swap p p (λ i j → (x i * H i j) * y j))
      (total-cong p (λ i → total-cong p (λ j → trans (*-cong (*-cong refl (Hs j i)) refl)
        (solve 3 (λ x h y → (x :* h) :* y := (y :* h) :* x) refl (x j) (H i j) (y i)))))

    along-comb : ∀ {m} (V : Fin m → Fin R → A) α x β u r →
      along law (λ i → (α * x i) + (β * u i)) V r ≈ ((α * along law x V r) + (β * along law u V r))
    along-comb {m} V α x β u r = trans (total-cong m (λ i →
        solve 5 (λ α x β u v → (α :* x :+ β :* u) :* v := α :* (x :* v) :+ β :* (u :* v)) refl α (x i) β (u i) (V i r)))
      (trans (total-+ m _ _) (+-cong (total-*ˡ m α _) (total-*ˡ m β _)))

  S-comb : ∀ α z β w r → S (comb α z β w) r ≈ combᶠ α (S z) β (S w) r
  S-comb α z β w r = trans (+-cong (along-comb T α (proj₁ z) β (proj₁ w) r) (along-comb U α (proj₂ z) β (proj₂ w) r))
    (solve 6 (λ α β a b c d → (α :* a :+ β :* b) :+ (α :* c :+ β :* d) := α :* (a :+ c) :+ β :* (b :+ d)) refl
      α β (along law (proj₁ z) T r) (along law (proj₁ w) T r) (along law (proj₂ z) U r) (along law (proj₂ w) U r))

  P-comb : ∀ z α u β w → P z (comb α u β w) ≈ ((α * P z u) + (β * P z w))
  P-comb z α u β w = trans (+-cong (form-comb k Hθ _ α _ β _) (form-comb n Hψ _ α _ β _))
    (solve 6 (λ α β a b c d → (α :* a :+ β :* b) :+ (α :* c :+ β :* d) := α :* (a :+ c) :+ β :* (b :+ d)) refl
      α β (form k Hθ (proj₁ z) (proj₁ u)) (form k Hθ (proj₁ z) (proj₁ w))
      (form n Hψ (proj₂ z) (proj₂ u)) (form n Hψ (proj₂ z) (proj₂ w)))

  P-sym : ∀ z w → P z w ≈ P w z
  P-sym z w = +-cong (form-sym k Hθ symθ _ _) (form-sym n Hψ symψ _ _)

  0≤P : ∀ z → 0# ≤ P z z
  0≤P z = 0≤+ (posθ _) (posψ _)

  dot-comb : ∀ c α z β w → dot c (comb α z β w) ≈ ((α * dot c z) + (β * dot c w))
  dot-comb c α z β w = trans (total-cong k (λ i →
      solve 5 (λ c α x β u → c :* (α :* x :+ β :* u) := α :* (c :* x) :+ β :* (c :* u)) refl
        (c i) α (proj₁ z i) β (proj₁ w i)))
    (trans (total-+ k _ _) (+-cong (total-*ˡ k α _) (total-*ˡ k β _)))

  -- the form on pairs

  E : ℕ → (Fin R → A) → D → (Fin R → A) → D → A
  E N f h g j = (fromℕ N * inner law f g) + P h j

  E-sym : ∀ N f h g j → E N f h g j ≈ E N g j f h
  E-sym N f h g j = +-cong (*-cong refl (mean-cong law (λ r → *-comm _ _))) (P-sym h j)

  0≤E : ∀ N f h → 0# ≤ E N f h f h
  0≤E N f h = 0≤+ (0≤* (0≤fromℕ N) (energy-nonneg law f)) (0≤P h)

  E-congʳ : ∀ N f h {g g′} j → (∀ r → g r ≈ g′ r) → E N f h g j ≈ E N f h g′ j
  E-congʳ N f h j e = +-cong (*-cong refl (mean-cong law (λ r → *-cong refl (e r)))) refl

  E-combʳ : ∀ N f h α g j β g′ j′ →
    E N f h (combᶠ α g β g′) (comb α j β j′) ≈ ((α * E N f h g j) + (β * E N f h g′ j′))
  E-combʳ N f h α g j β g′ j′ = trans (+-cong (*-cong refl (trans
        (mean-cong law (λ r → solve 5 (λ x α y β z → x :* (α :* y :+ β :* z) := α :* (x :* y) :+ β :* (x :* z)) refl
          (f r) α (g r) β (g′ r)))
        (trans (mean-+ law _ _) (+-cong (mean-*ˡ law α _) (mean-*ˡ law β _)))))
      (P-comb h α j β j′))
    (solve 7 (λ N α β a b c d → N :* (α :* a :+ β :* b) :+ (α :* c :+ β :* d)
        := α :* (N :* a :+ c) :+ β :* (N :* b :+ d)) refl
      (fromℕ N) α β (inner law f g) (inner law f g′) (P h j) (P h j′))

  E-comb : ∀ N α f h β g j → let H = combᶠ α f β g ; J = comb α h β j in
    E N H J H J ≈ (((α * α) * E N f h f h) + (((β * β) * E N g j g j) + (((α * β) * E N f h g j) + ((α * β) * E N f h g j))))
  E-comb N α f h β g j = trans (E-combʳ N H J α f h β g j)
    (trans (+-cong (*-cong refl (trans (E-sym N H J f h) (E-combʳ N f h α f h β g j)))
                   (*-cong refl (trans (E-sym N H J g j) (trans (E-combʳ N g j α f h β g j)
                      (+-cong (*-cong refl (E-sym N g j f h)) refl)))))
      (solve 5 (λ α β a b m → α :* (α :* a :+ β :* m) :+ β :* (α :* m :+ β :* b)
          := (α :* α) :* a :+ ((β :* β) :* b :+ ((α :* β) :* m :+ (α :* β) :* m))) refl
        α β (E N f h f h) (E N g j g j) (E N f h g j)))
    where
    H = combᶠ α f β g
    J = comb α h β j

  -- the difference g − f
  E-sub : ∀ N g j f h → let H = combᶠ 1# g (- 1#) f ; J = comb 1# j (- 1#) h in
    (E N H J H J + (E N f h g j + E N f h g j)) ≈ (E N g j g j + E N f h f h)
  E-sub N g j f h = trans (+-cong (trans (E-comb N 1# g j (- 1#) f h)
      (+-cong (*-cong refl refl) (+-cong (*-cong refl refl) (+-cong (*-cong refl (E-sym N g j f h)) (*-cong refl (E-sym N g j f h))))))
    refl) (eq (E N g j g j) (E N f h f h) (E N f h g j))
    where
    eq : ∀ G H m → ((((1# * 1#) * G) + ((((- 1#) * (- 1#)) * H) + (((1# * (- 1#)) * m) + ((1# * (- 1#)) * m)))) + (m + m)) ≈ (G + H)
    eq G H m = trans (+-cong (+-cong (trans (*-cong (*-identityˡ 1#) refl) (*-identityˡ G))
        (+-cong (trans (*-cong neg² refl) (*-identityˡ H))
          (+-cong (trans (*-cong (*-identityˡ _) refl) (-1* m)) (trans (*-cong (*-identityˡ _) refl) (-1* m))))) refl)
      (solve 3 (λ G H m → (G :+ (H :+ ((:- m) :+ (:- m)))) :+ (m :+ m) := G :+ H) refl G H m)
      where
      neg² : ((- 1#) * (- 1#)) ≈ 1#
      neg² = trans (-1* (- 1#)) (-‿involutive 1#)

  peak : ∀ N f h g j → ((E N f h g j + E N f h g j) - E N g j g j) ≤ E N f h f h
  peak N f h g j = ≤-by (0≤E N _ (comb 1# j (- 1#) h)) (trans (+-cong refl refl)
    (trans (solve 4 (λ m G H X → ((m :+ m) :+ (:- G)) :+ X := (X :+ (m :+ m)) :+ (:- G)) refl
        (E N f h g j) (E N g j g j) (E N f h f h) _)
      (trans (+-cong (E-sub N g j f h) refl)
        (solve 2 (λ G H → (G :+ H) :+ (:- G) := H) refl (E N g j g j) (E N f h f h)))))

  -- the precision after N data

  B : ℕ → D → D → A
  B N z w = E N (S z) z (S w) w

  after≈B : ∀ N x y → after law k n Hθ Hψ T U N x y ≈ B N (x , y) (x , y)
  after≈B N x y = +-comm _ _

  B-sym : ∀ N z w → B N z w ≈ B N w z
  B-sym N z w = E-sym N (S z) z (S w) w

  B-combʳ : ∀ N z α u β w → B N z (comb α u β w) ≈ ((α * B N z u) + (β * B N z w))
  B-combʳ N z α u β w = trans (E-congʳ N (S z) z (comb α u β w) (S-comb α u β w))
    (E-combʳ N (S z) z α (S u) u β (S w) w)

  B-comb : ∀ N α z β w → B N (comb α z β w) (comb α z β w) ≈
    (((α * α) * B N z z) + (((β * β) * B N w w) + (((α * β) * B N z w) + ((α * β) * B N z w))))
  B-comb N α z β w = trans (trans (B-combʳ N (comb α z β w) α z β w)
      (+-cong (*-cong refl (trans (B-sym N _ z) (B-combʳ N z α z β w)))
              (*-cong refl (trans (B-sym N _ w) (trans (B-combʳ N w α z β w) (+-cong (*-cong refl (B-sym N w z)) refl))))))
    (solve 5 (λ α β a b m → α :* (α :* a :+ β :* m) :+ β :* (α :* m :+ β :* b)
        := (α :* α) :* a :+ ((β :* β) :* b :+ ((α :* β) :* m :+ (α :* β) :* m))) refl
      α β (B N z z) (B N w w) (B N z w))

  value : ℕ → (Fin k → A) → D → A
  value N c z = (dot c z + dot c z) - after law k n Hθ Hψ T U N (proj₁ z) (proj₂ z)

  -- if c·z = B z* z for every z, the variance is at z*
  variance-at : ∀ N c z₀ → (∀ z → dot c z ≈ B N z₀ z) →
    Variance law k n (after law k n Hθ Hψ T U N) c (B N z₀ z₀)
  variance-at N c z₀ lin =
    (λ x y → ≤-respˡ-≈ (sym (eq (x , y))) (peak N (S z₀) z₀ (S (x , y)) (x , y))) ,
    proj₁ z₀ , proj₂ z₀ , trans (eq z₀) (solve 1 (λ b → (b :+ b) :+ (:- b) := b) refl (B N z₀ z₀))
    where
    eq : ∀ z → value N c z ≈ ((B N z₀ z + B N z₀ z) - B N z z)
    eq z = +-cong (+-cong (lin z) (lin z)) (-‿cong (after≈B N _ _))

  module Stationary (N : ℕ) (c : Fin k → A) (v : A)
    (var : Variance law k n (after law k n Hθ Hψ T U N) c v) where

    point : D
    point = proj₁ (proj₂ var) , proj₁ (proj₂ (proj₂ var))

    private
      at : value N c point ≈ v
      at = proj₂ (proj₂ (proj₂ var))

    lin : ∀ h → dot c h ≈ B N point h
    lin h = x-y≈0 (no-linear (dot c h - B N point h) (B N h h) (0≤E N (S h) h) bound)
      where
      x-y≈0 : ∀ {x y} → (x - y) ≈ 0# → x ≈ y
      x-y≈0 {x} {y} e = trans (solve 2 (λ x y → x := (x :+ (:- y)) :+ y) refl x y) (trans (+-cong e refl) (+-identityˡ y))
      bound : ∀ t → (((t + t) * (dot c h - B N point h)) + (- ((t * t) * B N h h))) ≤ 0#
      bound t 0<d = proj₁ var (proj₁ z) (proj₂ z) (<-respˡ-≈ (+-identityʳ v)
          (<-respʳ-≈ (sym moved) (<-respˡ-≈ (+-comm 0# v) (<-respʳ-≈ (+-comm _ v) (+-mono-< v 0<d)))))
        where
        z : D
        z = comb 1# point t h
        d : A
        d = ((t + t) * (dot c h - B N point h)) + (- ((t * t) * B N h h))
        dz : dot c z ≈ (dot c point + (t * dot c h))
        dz = trans (dot-comb c 1# point t h) (+-cong (*-identityˡ _) refl)
        Bz : B N z z ≈ (B N point point + (((t * t) * B N h h) + ((t * B N point h) + (t * B N point h))))
        Bz = trans (B-comb N 1# point t h)
          (+-cong (trans (*-cong (*-identityˡ 1#) refl) (*-identityˡ _))
            (+-cong refl (+-cong (*-cong (*-identityˡ t) refl) (*-cong (*-identityˡ t) refl))))
        moved : value N c z ≈ (v + d)
        moved = trans (+-cong (+-cong dz dz) (-‿cong (trans (after≈B N _ _) Bz)))
          (trans (solve 6 (λ t a b p m q → ((a :+ t :* b) :+ (a :+ t :* b)) :+ (:- (p :+ ((t :* t) :* q :+ (t :* m :+ t :* m))))
                := ((a :+ a) :+ (:- p)) :+ ((t :+ t) :* (b :+ (:- m)) :+ (:- ((t :* t) :* q)))) refl
              t (dot c point) (dot c h) (B N point point) (B N point h) (B N h h))
            (+-cong (trans (+-cong refl (-‿cong (sym (after≈B N _ _)))) at) refl))

    val : v ≈ B N point point
    val = trans (sym at) (trans (+-cong (+-cong (lin point) (lin point)) (-‿cong (after≈B N _ _)))
      (solve 1 (λ b → (b :+ b) :+ (:- b) := b) refl (B N point point)))

  ----------------------------------------------------------------------
  -- Differences

  sub : (Fin R → A) → (Fin R → A) → Fin R → A
  sub f g = combᶠ 1# f (- 1#) g

  _⊖_ : D → D → D
  z ⊖ w = comb 1# z (- 1#) w

  private
    P-cong : ∀ {z z′ w w′} → (∀ i → proj₁ z i ≈ proj₁ z′ i) → (∀ j → proj₂ z j ≈ proj₂ z′ j) →
      (∀ i → proj₁ w i ≈ proj₁ w′ i) → (∀ j → proj₂ w j ≈ proj₂ w′ j) → P z w ≈ P z′ w′
    P-cong a b c d = +-cong
      (total-cong k (λ i → total-cong k (λ j → *-cong (*-cong (a i) refl) (c j))))
      (total-cong n (λ i → total-cong n (λ j → *-cong (*-cong (b i) refl) (d j))))

    E-cong : ∀ N {f f′ h h′} → (∀ r → f r ≈ f′ r) → (∀ i → proj₁ h i ≈ proj₁ h′ i) →
      (∀ j → proj₂ h j ≈ proj₂ h′ j) → E N f h f h ≈ E N f′ h′ f′ h′
    E-cong N e a b = +-cong (*-cong refl (mean-cong law (λ r → *-cong (e r) (e r)))) (P-cong a b a b)

    chain : ∀ x y z → ((1# * x) + ((- 1#) * z)) ≈
      ((1# * ((1# * x) + ((- 1#) * y))) + (1# * ((1# * y) + ((- 1#) * z))))
    chain x y z = solve 3 (λ x y z →
      con (+ 1) :* x :+ (:- con (+ 1)) :* z
      := con (+ 1) :* (con (+ 1) :* x :+ (:- con (+ 1)) :* y) :+ con (+ 1) :* (con (+ 1) :* y :+ (:- con (+ 1)) :* z))
      refl x y z

  -- if E (g , j) (f , h) is E (f , h) (f , h), the norm of the difference is the difference of the norms
  sub-norm : ∀ N g j f h {t v} → E N g j g j ≈ t → E N f h f h ≈ v → E N g j f h ≈ v →
    E N (sub g f) (j ⊖ h) (sub g f) (j ⊖ h) ≈ (t - v)
  sub-norm N g j f h {t} {v} et ev ec = trans (solve 2 (λ X v → X := (X :+ (v :+ v)) :+ (:- (v :+ v))) refl _ v)
    (trans (+-cong (trans (+-cong refl (sym (+-cong c′ c′))) (trans (E-sub N g j f h) (+-cong et ev))) refl)
      (solve 2 (λ t v → (t :+ v) :+ (:- (v :+ v)) := t :+ (:- v)) refl t v))
    where
    c′ : E N f h g j ≈ v
    c′ = trans (E-sym N f h g j) ec

  -- ‖a + b‖ ≤ (1 + s) ‖b‖ + (1 + s′) ‖a‖, for s s′ = 1
  private
    young : ∀ N f h g j s s′ → 0# ≤ s′ → (s * s′) ≈ 1# →
      let H = combᶠ 1# f 1# g ; J = comb 1# h 1# j in
      E N H J H J ≤ (((1# + s) * E N g j g j) + ((1# + s′) * E N f h f h))
    young N f h g j s s′ 0≤s′ ss′ = ≤-by (0≤* 0≤s′ (0≤E N (combᶠ 1# f (- s) g) (comb 1# h (- s) j)))
      (trans (+-cong
          (trans (E-comb N 1# f h 1# g j) (solve 3 (λ A′ B′ M →
              (con (+ 1) :* con (+ 1)) :* A′ :+ ((con (+ 1) :* con (+ 1)) :* B′
                :+ ((con (+ 1) :* con (+ 1)) :* M :+ (con (+ 1) :* con (+ 1)) :* M))
              := A′ :+ (B′ :+ (M :+ M))) refl X Y M))
          (*-cong refl (trans (E-comb N 1# f h (- s) g j) (solve 4 (λ s A′ B′ M →
              (con (+ 1) :* con (+ 1)) :* A′ :+ (((:- s) :* (:- s)) :* B′
                :+ ((con (+ 1) :* (:- s)) :* M :+ (con (+ 1) :* (:- s)) :* M))
              := A′ :+ ((s :* s) :* B′ :+ (:- (s :* (M :+ M))))) refl s X Y M))))
        (trans (solve 5 (λ s s′ A′ B′ M →
              (A′ :+ (B′ :+ (M :+ M))) :+ s′ :* (A′ :+ ((s :* s) :* B′ :+ (:- (s :* (M :+ M)))))
              := (A′ :+ s′ :* A′) :+ (B′ :+ (s :* s′) :* (s :* B′)) :+ ((M :+ M) :+ (:- ((s :* s′) :* (M :+ M)))))
              refl s s′ X Y M)
          (trans (+-cong (+-cong refl (+-cong refl (trans (*-cong ss′ refl) (*-identityˡ _))))
                   (+-cong refl (-‿cong (trans (*-cong ss′ refl) (*-identityˡ _)))))
            (trans (+-cong refl (-‿inverseʳ _)) (trans (+-identityʳ _)
              (solve 4 (λ s s′ A′ B′ → (A′ :+ s′ :* A′) :+ (B′ :+ s :* B′)
                  := (con (+ 1) :+ s) :* B′ :+ (con (+ 1) :+ s′) :* A′) refl s s′ X Y))))))
      where
      X Y M : A
      X = E N f h f h
      Y = E N g j g j
      M = E N f h g j

  triangle : ∀ N f₁ h₁ f₂ h₂ f₃ h₃ s s′ → 0# ≤ s′ → (s * s′) ≈ 1# →
    E N (sub f₁ f₃) (h₁ ⊖ h₃) (sub f₁ f₃) (h₁ ⊖ h₃) ≤
    (((1# + s) * E N (sub f₂ f₃) (h₂ ⊖ h₃) (sub f₂ f₃) (h₂ ⊖ h₃)) +
     ((1# + s′) * E N (sub f₁ f₂) (h₁ ⊖ h₂) (sub f₁ f₂) (h₁ ⊖ h₂)))
  triangle N f₁ h₁ f₂ h₂ f₃ h₃ s s′ 0≤s′ ss′ = ≤-respˡ-≈
    (sym (E-cong N (λ r → chain (f₁ r) (f₂ r) (f₃ r)) (λ i → chain _ (proj₁ h₂ i) _) (λ j → chain _ (proj₂ h₂ j) _)))
    (young N (sub f₁ f₂) (h₁ ⊖ h₂) (sub f₂ f₃) (h₂ ⊖ h₃) s s′ 0≤s′ ss′)
