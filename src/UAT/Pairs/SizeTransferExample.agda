{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A model to which UAT.Pairs.SizeTransfer applies, so that nothing there
-- is vacuous, and in which the embedder does lose something and the sizes
-- do mismatch.
--
-- A datum is one of four points, with weights ¼, on which a and b are the
-- four pairs of signs.  The scores are T = a and U = a + b, the one output
-- is φ = a, so T̂ = Û = a, and the prior is flat on θ and of precision 1 on
-- ψ.  Then the energy of the score in (x , y) is (x + y)² + y², and that
-- of its fit (x + y)².  At m = 1 and N = 2 (λ = ½), with c = 1:
--
--   vm = 3/2,  um = 2,  vN = 5/6,  uN = 3/2,  w = 7/8,
--   free = 2,  known = 1
--
-- so um − vm = ½ and w − vN = 1/24 = i₂³ i₃, where i₂ = ½ and i₃ = ⅓, and
--
--   size-transfer (s = s′ = 1)   3/2 ≤ 5/6 + 2 · 1/24 + 2 · ½
--   mismatch-quarter             4 · 1/24 ≤ 1
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.SizeTransferExample
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Properties F using (square-nonneg)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law; Matrix; form)
open import UAT.Pairs.FloorStatements F L
open import UAT.Pairs.Floor F L using (mean-zero)
open import UAT.Pairs.SizeTransferStatements F L
open import UAT.Pairs.SizeTransferForms F L
open import UAT.Pairs.SizeTransfer F L
open import UAT.Pairs.SizeTransferLoss F L using (mismatch-quarter)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; con; _:+_; _:*_; :-_; _:=_)

i₂ i₃ two three four : A
i₂ = 1/[1+ 1 ]
i₃ = 1/[1+ 2 ]
two = 1# + 1#
three = two + 1#
four = two + two

private
  two-i₂ : (two * i₂) ≈ 1#
  two-i₂ = trans (*-cong (+-cong refl (sym (+-identityʳ 1#))) refl) (1/[1+]-inverse 1)

  three-i₃ : (three * i₃) ≈ 1#
  three-i₃ = trans (*-cong (trans (+-assoc 1# 1# 1#) (+-cong refl (+-cong refl (sym (+-identityʳ 1#))))) refl)
    (1/[1+]-inverse 2)

  fromℕ1 : fromℕ 1 ≈ 1#
  fromℕ1 = +-identityʳ 1#

  fromℕ2 : fromℕ 2 ≈ two
  fromℕ2 = +-cong refl (+-identityʳ 1#)

------------------------------------------------------------------------
-- The law and the model

sign₁ sign₂ : Fin 4 → A
sign₁ zero                = 1#
sign₁ (suc zero)          = 1#
sign₁ (suc (suc _))       = - 1#
sign₂ zero                = 1#
sign₂ (suc zero)          = - 1#
sign₂ (suc (suc zero))    = 1#
sign₂ (suc (suc (suc _))) = - 1#

private
  w¼ : A
  w¼ = i₂ * i₂

  ¼-four : (w¼ * four) ≈ 1#
  ¼-four = trans (*-cong refl (sym (trans (distribʳ two 1# 1#) (+-cong (*-identityˡ _) (*-identityˡ _)))))
    (trans (solve 2 (λ i t → (i :* i) :* (t :* t) := (t :* i) :* (t :* i)) refl i₂ two)
      (trans (*-cong two-i₂ two-i₂) (*-identityˡ 1#)))

  0≤i₂ : 0# ≤ i₂
  0≤i₂ = <⇒≤ (0<1/[1+] 1)

example-law : Law 4
example-law = record
  { weight = λ _ → w¼
  ; positive = λ _ → square-nonneg i₂
  ; one = trans (solve 1 (λ w → w :+ (w :+ (w :+ (w :+ con (+ 0)))) := w :* ((con (+ 1) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1))))
      refl w¼) ¼-four
  }

open Law example-law using (mean)

private
  φ : Fin 1 → Fin 4 → A
  φ _ = sign₁

  T T̂ U Û : Fin 1 → Fin 4 → A
  T _ = sign₁
  U _ r = sign₁ r + sign₂ r
  T̂ _ = sign₁
  Û _ = sign₁

  Pθ Pψ H₀ : Matrix 1
  Pθ _ _ = 0#
  Pψ _ _ = 1#
  H₀ _ _ = 0#

  form₁ : ∀ h x y → form 1 (λ _ _ → h) x y ≈ ((x zero * h) * y zero)
  form₁ h x y = trans (+-identityʳ _) (+-identityʳ _)

  θ-zero : ∀ x y → form 1 Pθ x y ≈ 0#
  θ-zero x y = trans (form₁ 0# x y) (trans (*-cong (zeroʳ _) refl) (zeroˡ _))

  posθ : ∀ x → 0# ≤ form 1 Pθ x x
  posθ x = ≤-reflexive (sym (θ-zero x x))

  posψ : ∀ x → 0# ≤ form 1 Pψ x x
  posψ x = ≤-respʳ-≈ (sym (trans (form₁ 1# x x) (*-cong (*-identityʳ _) refl))) (square-nonneg (x zero))

  pos₀ : ∀ x → 0# ≤ form 1 H₀ x x
  pos₀ x = ≤-reflexive (sym (trans (form₁ 0# x x) (trans (*-cong (zeroʳ _) refl) (zeroˡ _))))

  -- the mean of a product of two functions that vanishes on the four points as a ring identity
  orthogonal : (f g : Fin 4 → A) → (∀ r → (f r * g r) ≈ (sign₁ r * sign₂ r)) → mean (λ r → f r * g r) ≈ 0#
  orthogonal f g h = trans
    (+-cong (*-cong refl (h zero)) (+-cong (*-cong refl (h (suc zero)))
      (+-cong (*-cong refl (h (suc (suc zero)))) (+-cong (*-cong refl (h (suc (suc (suc zero))))) refl))))
    (solve 2 (λ w o → w :* (o :* o) :+ (w :* (o :* (:- o)) :+ (w :* ((:- o) :* o) :+ (w :* ((:- o) :* (:- o)) :+ con (+ 0)))) 
        := con (+ 0)) refl w¼ 1#)

  fitted : (V V̂ : Fin 1 → Fin 4 → A) → (∀ r → V̂ zero r ≈ sign₁ r) →
    (∀ r → (sign₁ r * (V zero r - V̂ zero r)) ≈ (sign₁ r * sign₂ r)) ⊎ (∀ r → (V zero r - V̂ zero r) ≈ 0#) →
    Fitted example-law φ V V̂
  fitted V V̂ hat h = record
    { weight = λ _ _ → 1#
    ; linear = λ { zero r → trans (hat r) (sym (trans (+-identityʳ _) (*-identityˡ _))) }
    ; normal = λ { zero zero → normal₀ h }
    }
    where
    normal₀ : (∀ r → (sign₁ r * (V zero r - V̂ zero r)) ≈ (sign₁ r * sign₂ r)) ⊎ (∀ r → (V zero r - V̂ zero r) ≈ 0#) → mean (λ r → sign₁ r * (V zero r - V̂ zero r)) ≈ 0#
    normal₀ (inj₁ e) = orthogonal sign₁ (λ r → V zero r - V̂ zero r) e
    normal₀ (inj₂ e) = mean-zero example-law (λ r → trans (*-cong refl (e r)) (zeroʳ (sign₁ r)))

  fitT : Fitted example-law φ T T̂
  fitT = fitted T T̂ (λ _ → refl) (inj₂ (λ r → -‿inverseʳ _))

  fitU : Fitted example-law φ U Û
  fitU = fitted U Û (λ _ → refl) (inj₁ (λ r → *-cong refl
    (solve 2 (λ a b → (a :+ b) :+ (:- a) := b) refl (sign₁ r) (sign₂ r))))

example-model : Model example-law 1 1 φ
example-model = record
  { Pθ = Pθ ; Pψ = Pψ ; symθ = λ _ _ → refl ; symψ = λ _ _ → refl ; posθ = posθ ; posψ = posψ
  ; T = T ; T̂ = T̂ ; U = U ; Û = Û ; fitT = fitT ; fitU = fitU }

------------------------------------------------------------------------
-- The variances: each is at a point z₀ with c·z = B z₀ z

private
  module Full = Forms example-law 1 1 Pθ Pψ (λ _ _ → refl) (λ _ _ → refl) posθ posψ T U
  module Pool = Forms example-law 1 1 Pθ Pψ (λ _ _ → refl) (λ _ _ → refl) posθ posψ T̂ Û
  module Flat = Forms example-law 1 1 Pθ H₀ (λ _ _ → refl) (λ _ _ → refl) posθ pos₀ T U

  c : Fin 1 → A
  c _ = 1#

  pt : A → A → Full.D
  pt x y = (λ _ → x) , (λ _ → y)

  dot-is : ∀ z → Full.dot c z ≈ proj₁ z zero
  dot-is z = trans (+-identityʳ _) (*-identityˡ _)

  -- the mean of S z₀ S z, for the scores of the data and of the pool
  inner-full : ∀ x₀ y₀ x y → mean (λ r → Full.S (pt x₀ y₀) r * Full.S ((λ _ → x) , (λ _ → y)) r) ≈
    (((x₀ + y₀) * (x + y)) + (y₀ * y))
  inner-full x₀ y₀ x y = trans
    (solve 5 (λ w x₀ y₀ x y →
      let o = con (+ 1)
          s = λ x y a b → (x :* a :+ con (+ 0)) :+ (y :* (a :+ b) :+ con (+ 0))
          t = λ a b → w :* (s x₀ y₀ a b :* s x y a b)
      in t o o :+ (t o (:- o) :+ (t (:- o) o :+ (t (:- o) (:- o) :+ con (+ 0))))
         := (w :* ((o :+ o) :+ (o :+ o))) :* (((x₀ :+ y₀) :* (x :+ y)) :+ (y₀ :* y)))
      refl w¼ x₀ y₀ x y)
    (trans (*-cong ¼-four refl) (*-identityˡ _))

  inner-pool : ∀ x₀ y₀ x y → mean (λ r → Pool.S (pt x₀ y₀) r * Pool.S ((λ _ → x) , (λ _ → y)) r) ≈
    ((x₀ + y₀) * (x + y))
  inner-pool x₀ y₀ x y = trans
    (solve 5 (λ w x₀ y₀ x y →
      let o = con (+ 1)
          s = λ x y a → (x :* a :+ con (+ 0)) :+ (y :* a :+ con (+ 0))
          t = λ a → w :* (s x₀ y₀ a :* s x y a)
      in t o :+ (t o :+ (t (:- o) :+ (t (:- o) :+ con (+ 0))))
         := (w :* ((o :+ o) :+ (o :+ o))) :* ((x₀ :+ y₀) :* (x :+ y)))
      refl w¼ x₀ y₀ x y)
    (trans (*-cong ¼-four refl) (*-identityˡ _))

  θψ : ∀ x₀ y₀ x y → (form 1 Pθ (λ _ → x₀) x + form 1 Pψ (λ _ → y₀) y) ≈ (y₀ * y zero)
  θψ x₀ y₀ x y = trans (+-cong (θ-zero (λ _ → x₀) x) (trans (form₁ 1# (λ _ → y₀) y) (*-cong (*-identityʳ _) refl)))
    (+-identityˡ _)

  variance-value : ∀ {Q v v′} → v ≈ v′ → Variance example-law 1 1 Q c v → Variance example-law 1 1 Q c v′
  variance-value e (bound , x , y , at) = (λ x′ y′ → ≤-respʳ-≈ e (bound x′ y′)) , x , y , trans at e

  variance-full : ∀ N n x₀ y₀ → fromℕ N ≈ n → (n * (x₀ + y₀)) ≈ 1# → ((1# + (n * y₀)) + y₀) ≈ 0# →
    Variance example-law 1 1 (after example-law 1 1 Pθ Pψ T U N) c x₀
  variance-full N n x₀ y₀ en e₁ e₂ = variance-value
    (trans (sym (lin (pt x₀ y₀))) (dot-is (pt x₀ y₀))) (Full.variance-at N c (pt x₀ y₀) lin)
    where
    lin : ∀ z → Full.dot c z ≈ Full.B N (pt x₀ y₀) z
    lin z = trans (dot-is z) (sym (trans (+-cong (*-cong en (inner-full x₀ y₀ x y)) (θψ x₀ y₀ (proj₁ z) (proj₂ z)))
      (trans (solve 5 (λ n x₀ y₀ x y → n :* (((x₀ :+ y₀) :* (x :+ y)) :+ (y₀ :* y)) :+ y₀ :* y
            := x :* (n :* (x₀ :+ y₀)) :+ y :* (n :* (x₀ :+ y₀) :+ (n :* y₀ :+ y₀))) refl n x₀ y₀ x y)
        (trans (+-cong (trans (*-cong refl e₁) (*-identityʳ x))
            (trans (*-cong refl (trans (+-cong e₁ refl) (trans (sym (+-assoc _ _ _)) e₂))) (zeroʳ y)))
          (+-identityʳ x)))))
      where
      x = proj₁ z zero
      y = proj₂ z zero

  variance-pool : ∀ N n x₀ y₀ → fromℕ N ≈ n → (n * (x₀ + y₀)) ≈ 1# → (1# + y₀) ≈ 0# →
    Variance example-law 1 1 (after example-law 1 1 Pθ Pψ T̂ Û N) c x₀
  variance-pool N n x₀ y₀ en e₁ e₂ = variance-value
    (trans (sym (lin (pt x₀ y₀))) (dot-is (pt x₀ y₀))) (Pool.variance-at N c (pt x₀ y₀) lin)
    where
    lin : ∀ z → Pool.dot c z ≈ Pool.B N (pt x₀ y₀) z
    lin z = trans (dot-is z) (sym (trans (+-cong (*-cong en (inner-pool x₀ y₀ x y)) (θψ x₀ y₀ (proj₁ z) (proj₂ z)))
      (trans (solve 5 (λ n x₀ y₀ x y → n :* ((x₀ :+ y₀) :* (x :+ y)) :+ y₀ :* y
            := x :* (n :* (x₀ :+ y₀)) :+ y :* (n :* (x₀ :+ y₀) :+ y₀)) refl n x₀ y₀ x y)
        (trans (+-cong (trans (*-cong refl e₁) (*-identityʳ x))
            (trans (*-cong refl (trans (+-cong e₁ refl) e₂)) (zeroʳ y)))
          (+-identityʳ x)))))
      where
      x = proj₁ z zero
      y = proj₂ z zero

  -- m = 1: (3/2 , −½); N = 2: (5/6 , −⅓); the pool: (2 , −1) and (3/2 , −1)
  full₁ : ((1# + i₂) + (- i₂)) ≈ 1#
  full₁ = solve 2 (λ o i → (o :+ i) :+ (:- i) := o) refl 1# i₂

  cancel : ∀ i → (two * i) ≈ 1# → ((1# + (1# * (- i))) + (- i)) ≈ 0#
  cancel i h = trans (+-cong (+-cong refl (*-identityˡ _)) refl)
    (trans (solve 2 (λ o i → (o :+ (:- i)) :+ (:- i) := o :+ (:- ((con (+ 1) :+ con (+ 1)) :* i))) refl 1# i)
      (trans (+-cong refl (-‿cong h)) (-‿inverseʳ 1#)))

  full₂ : (two * ((i₂ + i₃) + (- i₃))) ≈ 1#
  full₂ = trans (*-cong refl (solve 2 (λ i j → (i :+ j) :+ (:- j) := i) refl i₂ i₃)) two-i₂

  full₂′ : ((1# + (two * (- i₃))) + (- i₃)) ≈ 0#
  full₂′ = trans (solve 2 (λ o j → (o :+ (con (+ 1) :+ con (+ 1)) :* (:- j)) :+ (:- j)
          := o :+ (:- (((con (+ 1) :+ con (+ 1)) :+ con (+ 1)) :* j))) refl 1# i₃)
    (trans (+-cong refl (-‿cong three-i₃)) (-‿inverseʳ 1#))

  two-one : (two + (- 1#)) ≈ 1#
  two-one = solve 1 (λ o → (o :+ o) :+ (:- o) := o) refl 1#

vm : Variance example-law 1 1 (Model.full example-model 1) c (1# + i₂)
vm = variance-full 1 1# (1# + i₂) (- i₂) fromℕ1 (trans (*-identityˡ _) full₁) (cancel i₂ two-i₂)

vN : Variance example-law 1 1 (Model.full example-model 2) c (i₂ + i₃)
vN = variance-full 2 two (i₂ + i₃) (- i₃) fromℕ2 full₂ full₂′

um : Variance example-law 1 1 (Model.pooled example-model 1) c two
um = variance-pool 1 1# two (- 1#) fromℕ1 (trans (*-identityˡ _) two-one) (-‿inverseʳ 1#)

uN : Variance example-law 1 1 (Model.pooled example-model 2) c (1# + i₂)
uN = variance-pool 2 two (i₂ + 1#) (- 1#) fromℕ2
  (trans (*-cong refl (solve 2 (λ i o → (i :+ o) :+ (:- o) := i) refl i₂ 1#)) two-i₂) (-‿inverseʳ 1#)
  |> variance-value (+-comm i₂ 1#)
  where
  open import Function.Base using (_|>_)

free : Free example-law 1 1 φ example-model 1 c two
free = (λ x y → ≤-respˡ-≈ (+-cong refl (-‿cong (sym (same x y)))) (proj₁ base x y)) ,
  proj₁ (proj₂ base) , proj₁ (proj₂ (proj₂ base)) ,
  trans (+-cong refl (-‿cong (same (proj₁ (proj₂ base)) (proj₁ (proj₂ (proj₂ base)))))) (proj₂ (proj₂ (proj₂ base)))
  where
  zero-form : ∀ y → form 1 H₀ y y ≈ 0#
  zero-form y = trans (form₁ 0# y y) (trans (*-cong (zeroʳ _) refl) (zeroˡ _))
  same : ∀ x y → (form 1 Pθ x x + (fromℕ 1 * energy example-law (toward example-law 1 1 φ example-model x y))) ≈
    after example-law 1 1 Pθ H₀ T U 1 x y
  same x y = +-cong (sym (trans (+-cong refl (zero-form y)) (+-identityʳ _))) refl
  lin : ∀ z → Flat.dot c z ≈ Flat.B 1 (pt two (- 1#)) z
  lin z = trans (dot-is z) (sym (trans (+-cong (*-cong fromℕ1 (inner-full two (- 1#) x y))
        (trans (+-cong (θ-zero (λ _ → two) (proj₁ z)) (trans (form₁ 0# (λ _ → - 1#) (proj₂ z))
          (trans (*-cong (zeroʳ _) refl) (zeroˡ _)))) (+-identityˡ 0#)))
      (trans (+-identityʳ _) (trans (*-identityˡ _)
        (trans (solve 3 (λ o x y → (((o :+ o) :+ (:- o)) :* (x :+ y)) :+ ((:- o) :* y)
                := o :* x) refl 1# x y) (*-identityˡ x))))))
    where
    x = proj₁ z zero
    y = proj₂ z zero
  base : Variance example-law 1 1 (after example-law 1 1 Pθ H₀ T U 1) c two
  base = variance-value (trans (sym (lin (pt two (- 1#)))) (dot-is (pt two (- 1#))))
    (Flat.variance-at 1 c (pt two (- 1#)) lin)

known : Known example-law 1 1 φ example-model 1 c 1#
known = (λ x y → ≤-by (square-nonneg (x zero - 1#)) (trans (+-cong (value x) refl)
    (solve 2 (λ o x → (((o :* x) :+ (o :* x)) :+ (:- (x :* x))) :+ ((x :+ (:- o)) :* (x :+ (:- o))) := o :* o)
      refl 1# (x zero) |> λ e → trans e (*-identityˡ 1#)))) ,
  (λ _ → 1#) , (λ ()) , trans (value (λ _ → 1#))
    (trans (solve 1 (λ o → ((o :* o) :+ (o :* o)) :+ (:- (o :* o)) := o :* o) refl 1#) (*-identityˡ 1#))
  where
  open import Function.Base using (_|>_)
  energy≈ : ∀ x → energy example-law (along example-law x T) ≈ (x zero * x zero)
  energy≈ x = trans (solve 2 (λ w x →
        let o = con (+ 1)
            t = λ a → w :* ((x :* a :+ con (+ 0)) :* (x :* a :+ con (+ 0)))
        in t o :+ (t o :+ (t (:- o) :+ (t (:- o) :+ con (+ 0))))
           := (w :* ((o :+ o) :+ (o :+ o))) :* (x :* x)) refl w¼ (x zero))
    (trans (*-cong ¼-four refl) (*-identityˡ _))
  value : ∀ x → ((total 1 (λ i → c i * x i) + total 1 (λ i → c i * x i)) -
      (form 1 Pθ x x + (fromℕ 1 * energy example-law (along example-law x T)))) ≈
    (((1# * x zero) + (1# * x zero)) + (- (x zero * x zero)))
  value x = +-cong (+-cong (+-identityʳ _) (+-identityʳ _))
    (-‿cong (trans (+-cong (θ-zero x x) (trans (*-cong fromℕ1 (energy≈ x)) (*-identityˡ _))) (+-identityˡ _)))

------------------------------------------------------------------------
-- The risk, and the two conclusions

share : Share 1 2 i₂
share = record
  { 0≤λ = 0≤i₂
  ; λ≤1 = ≤-by 0≤i₂ (trans (+-cong refl refl) (trans (sym (*-identityˡ _ |> λ e → +-cong e e))
      (trans (sym (distribʳ i₂ 1# 1#)) two-i₂)))
  ; λN = trans (*-cong refl fromℕ2) (trans (*-comm _ _) (trans two-i₂ (sym fromℕ1)))
  }
  where
  open import Function.Base using (_|>_)

w : A
w = (i₂ * (1# + (i₂ * i₂))) + (i₂ * i₂)

reused : Reused example-law 1 1 φ example-model i₂ 1 c (1# + i₂) vm 2 w
reused = Setting.risk-resp example-law 1 1 φ example-model 2 c (λ r → i₂ * Full.S (pt (1# + i₂) (- i₂)) r) value≈
  (Setting.reused-value example-law 1 1 φ example-model 1 2 i₂ share c (1# + i₂) vm)
  where
  x₀ y₀ : A
  x₀ = 1# + i₂
  y₀ = - i₂
  e≈ : (fromℕ 1 * energy example-law (Full.S (pt x₀ y₀))) ≈ (1# + (i₂ * i₂))
  e≈ = trans (*-cong fromℕ1 (inner-full x₀ y₀ x₀ y₀)) (trans (*-identityˡ _)
    (trans (+-cong (trans (*-cong full₁ full₁) (*-identityˡ 1#)) refl)
      (+-cong refl (solve 1 (λ i → (:- i) :* (:- i) := i :* i) refl i₂))))
  p≈ : Full.P (pt x₀ y₀) (pt x₀ y₀) ≈ (i₂ * i₂)
  p≈ = trans (θψ x₀ y₀ (λ _ → x₀) (λ _ → y₀)) (solve 1 (λ i → (:- i) :* (:- i) := i :* i) refl i₂)
  value≈ : ((i₂ * (fromℕ 1 * energy example-law (Full.S (pt x₀ y₀)))) + Full.P (pt x₀ y₀) (pt x₀ y₀)) ≈ w
  value≈ = +-cong (*-cong refl e≈) p≈

private
  -- 7/8 − 5/6 = 1/24, and 2 − 3/2 = ½
  mismatch : (w - (i₂ + i₃)) ≈ (((i₂ * i₂) * i₂) * i₃)
  mismatch = trans expand (trans (+-cong (+-cong cube square) (-‿cong eighth))
    (solve 2 (λ o x →
      let two′ = o :+ o
          three′ = two′ :+ o
      in (three′ :* x :+ (two′ :* three′) :* x) :+ (:- ((two′ :* two′ :* two′) :* x))
         := (o :* o :* o) :* x :+ ((two′ :* two′ :* two′ :+ (:- (two′ :* two′ :* two′))) :* x
            :+ (three′ :+ two′ :* three′ :+ (:- (two′ :* two′ :* two′)) :+ (:- (o :* o :* o))) :* x))
      refl 1# x |> λ e → trans e tidy))
    where
    open import Function.Base using (_|>_)
    x : A
    x = ((i₂ * i₂) * i₂) * i₃
    one³ : ((1# * 1#) * 1#) ≈ 1#
    one³ = trans (*-identityʳ _) (*-identityʳ _)
    -- 3 + 6 − 8 = 1
    nine : ((three + (two * three)) + (- ((two * two) * two))) ≈ 1#
    nine = trans (+-cong (+-cong refl (distribʳ three 1# 1#)) (-‿cong eight))
      (trans (+-cong (+-cong refl (+-cong (*-identityˡ _) (*-identityˡ _))) refl)
        (solve 1 (λ o → let t = o :+ o ; h = t :+ o in
           (h :+ (h :+ h)) :+ (:- ((t :+ t) :+ (t :+ t))) := o) refl 1#))
      where
      eight : ((two * two) * two) ≈ ((two + two) + (two + two))
      eight = trans (*-cong (trans (distribʳ two 1# 1#) (+-cong (*-identityˡ _) (*-identityˡ _))) refl)
        (trans (distribˡ (two + two) 1# 1#) (+-cong (*-identityʳ _) (*-identityʳ _)))
    tidy : ((((1# * 1#) * 1#) * x) + (((((two * two) * two) - ((two * two) * two)) * x)
      + ((((three + (two * three)) - ((two * two) * two)) - ((1# * 1#) * 1#)) * x))) ≈ x
    tidy = trans (+-cong (trans (*-cong one³ refl) (*-identityˡ x))
        (trans (+-cong (trans (*-cong (-‿inverseʳ _) refl) (zeroˡ x))
          (trans (*-cong (trans (+-cong nine (-‿cong one³)) (-‿inverseʳ 1#)) refl) (zeroˡ x))) (+-identityˡ 0#)))
      (+-identityʳ x)
    cube : ((i₂ * i₂) * i₂) ≈ (three * x)
    cube = trans (sym (*-identityʳ _)) (trans (*-cong refl (sym three-i₃))
      (solve 3 (λ c t j → c :* (t :* j) := t :* (c :* j)) refl ((i₂ * i₂) * i₂) three i₃))
    square : (i₂ * i₂) ≈ ((two * three) * x)
    square = trans (sym (*-identityʳ _)) (trans (*-cong refl (sym (trans (*-cong two-i₂ three-i₃) (*-identityˡ 1#))))
      (solve 5 (λ i j t h one → (i :* i) :* ((t :* i) :* (h :* j)) := (t :* h) :* (((i :* i) :* i) :* j))
        refl i₂ i₃ two three 1#))
    eighth : i₃ ≈ (((two * two) * two) * x)
    eighth = trans (sym (*-identityʳ _)) (trans (*-cong refl (sym (trans (*-cong (trans (*-cong two-i₂ two-i₂) (*-identityˡ 1#)) two-i₂) (*-identityˡ 1#))))
      (solve 3 (λ i j t → j :* (((t :* i) :* (t :* i)) :* (t :* i)) := ((t :* t) :* t) :* (((i :* i) :* i) :* j))
        refl i₂ i₃ two))
    -- w − vN = i₂³ + i₂² − i₃
    expand : (w - (i₂ + i₃)) ≈ ((((i₂ * i₂) * i₂) + (i₂ * i₂)) - i₃)
    expand = trans (+-cong (+-cong (trans (distribˡ i₂ 1# _) (+-cong (*-identityʳ i₂) (sym (*-assoc _ _ _)))) refl) refl)
      (solve 4 (λ i j c s → ((i :+ c) :+ s) :+ (:- (i :+ j)) := (c :+ s) :+ (:- j)) refl i₂ i₃
        ((i₂ * i₂) * i₂) (i₂ * i₂))

  loss : (two - (1# + i₂)) ≈ i₂
  loss = trans (solve 2 (λ o i → (o :+ o) :+ (:- (o :+ i)) := (o :+ (:- ((con (+ 1) :+ con (+ 1)) :* i))) :+ (((con (+ 1) :+ con (+ 1)) :* i) :+ (:- i)))
      refl 1# i₂)
    (trans (+-cong (trans (+-cong refl (-‿cong two-i₂)) (-‿inverseʳ 1#))
        (solve 1 (λ i → (con (+ 1) :+ con (+ 1)) :* i :+ (:- i) := i) refl i₂))
      (+-identityˡ i₂))

example-transfer : (1# + i₂) ≤ ((i₂ + i₃) + ((two * (((i₂ * i₂) * i₂) * i₃)) + (two * i₂)))
example-transfer = ≤-respʳ-≈ (+-cong refl (+-cong (*-cong refl mismatch) (*-cong refl loss)))
  (size-transfer example-law 1 1 φ example-model 1 2 i₂ share c (1# + i₂) two (i₂ + i₃) (1# + i₂) w
    vm um vN uN reused 1# 1# (<⇒≤ 0<1) (<⇒≤ 0<1) (*-identityˡ 1#))

example-quarter : (four * (((i₂ * i₂) * i₂) * i₃)) ≤ 1#
example-quarter = ≤-respˡ-≈ (*-cong refl mismatch) (≤-respʳ-≈ two-one
  (mismatch-quarter example-law 1 1 φ example-model (λ _ _ → refl) 1 2 i₂ share c (1# + i₂) (i₂ + i₃) w two 1#
    vm vN reused free known))
