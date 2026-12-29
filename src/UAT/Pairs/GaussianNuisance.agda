{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The linear-Gaussian model: the nuisance and the divergence, sections 1
-- and 2 of UAT.Pairs.GaussianStatements.  Finite algebra.
--
--   form-…              forms are bilinear
--   profile-invariant   the supremum is Invariant
--   square              the completed square in ψ
--   eliminate           so every Invariant functional gives the same
--                       function of θ, up to a constant
--   efficient           with no prior on ψ, one loading serves every size
--   divergence          the same square in θ gives ½ ⟨e, S e⟩
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.GaussianNuisance
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤-≤)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Vector; Matrix; Symmetric; Inverse; form; apply)
open import UAT.Pairs.Floor F L using (total-cong; total-+; total-*ˡ; -1*)
open import UAT.Pairs.ScalingSizes F L using (total-*ʳ; total-swap)
open import UAT.Pairs.ScalingCauchy F L using (half+half)
open import UAT.Pairs.GaussianStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  ½ : A
  ½ = 1/[1+ 1 ]

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- Ring steps

private
  add-sub : ∀ x c → ((x + c) + (- c)) ≈ x
  add-sub x c = trans (+-assoc x c (- c)) (trans (+-cong refl (-‿inverseʳ c)) (+-identityʳ x))

  sub-add : ∀ x c → ((x + (- c)) + c) ≈ x
  sub-add x c = trans (+-assoc x (- c) c) (trans (+-cong refl (-‿inverseˡ c)) (+-identityʳ x))

  minus : ∀ x y c → x ≈ (y + c) → (x + (- y)) ≈ c
  minus x y c p = trans (+-cong (trans p (+-comm y c)) refl) (add-sub c y)

  -- a remainder that carries the factor ½ + ½ − 1 vanishes
  halves : ∀ x y z → x ≈ (y + (((½ + ½) * z) + (- z))) → x ≈ y
  halves x y z p = trans p (trans (+-cong refl
    (trans (+-cong (trans (*-cong half+half refl) (*-identityˡ z)) refl) (-‿inverseʳ z))) (+-identityʳ y))

------------------------------------------------------------------------
-- Forms

private
  total-neg : ∀ n (f : Fin n → A) → total n (λ i → - f i) ≈ (- total n f)
  total-neg n f = trans (total-cong n (λ i → sym (-1* (f i)))) (trans (total-*ˡ n (- 1#) f) (-1* _))

  dot-congʳ : ∀ n x {y z : Vector n} → (∀ i → y i ≈ z i) → dot n x y ≈ dot n x z
  dot-congʳ n x p = total-cong n (λ i → *-cong refl (p i))

  dot-comm : ∀ n x y → dot n x y ≈ dot n y x
  dot-comm n x y = total-cong n (λ i → *-comm (x i) (y i))

  dot-+ˡ : ∀ n x y z → dot n (λ i → x i + y i) z ≈ (dot n x z + dot n y z)
  dot-+ˡ n x y z = trans (total-cong n (λ i → distribʳ (z i) (x i) (y i))) (total-+ n _ _)

  dot-+ʳ : ∀ n x y z → dot n x (λ i → y i + z i) ≈ (dot n x y + dot n x z)
  dot-+ʳ n x y z = trans (total-cong n (λ i → distribˡ (x i) (y i) (z i))) (total-+ n _ _)

  dot-negˡ : ∀ n x y → dot n (λ i → - x i) y ≈ (- dot n x y)
  dot-negˡ n x y = trans (total-cong n (λ i → solve 2 (λ u v → (:- u) :* v := :- (u :* v)) refl (x i) (y i)))
    (total-neg n _)

module _ (n : ℕ) (H : Matrix n) where

  form-apply : ∀ x y → form n H x y ≈ dot n x (apply n H y)
  form-apply x y = total-cong n (λ i → trans (total-cong n (λ j → *-assoc (x i) (H i j) (y j)))
    (total-*ˡ n (x i) _))

  form-cong : ∀ {x x′ y y′} → (∀ i → x i ≈ x′ i) → (∀ i → y i ≈ y′ i) → form n H x y ≈ form n H x′ y′
  form-cong p q = total-cong n (λ i → total-cong n (λ j → *-cong (*-cong (p i) refl) (q j)))

  form-+ˡ : ∀ x y z → form n H (λ i → x i + y i) z ≈ (form n H x z + form n H y z)
  form-+ˡ x y z = trans (form-apply _ z) (trans (dot-+ˡ n x y _)
    (sym (+-cong (form-apply x z) (form-apply y z))))

  form-negˡ : ∀ x y → form n H (λ i → - x i) y ≈ (- form n H x y)
  form-negˡ x y = trans (form-apply _ y) (trans (dot-negˡ n x _) (sym (-‿cong (form-apply x y))))

  module _ (s : Symmetric n H) where

    form-swap : ∀ x y → form n H x y ≈ form n H y x
    form-swap x y = trans (total-swap n n _) (total-cong n (λ i → total-cong n (λ j →
      trans (*-cong (*-cong refl (s j i)) refl)
        (solve 3 (λ u h v → (u :* h) :* v := (v :* h) :* u) refl (x j) (H i j) (y i)))))

    form-+ʳ : ∀ x y z → form n H x (λ i → y i + z i) ≈ (form n H x y + form n H x z)
    form-+ʳ x y z = trans (form-swap x _) (trans (form-+ˡ y z x) (+-cong (form-swap y x) (form-swap z x)))

    form-negʳ : ∀ x y → form n H x (λ i → - y i) ≈ (- form n H x y)
    form-negʳ x y = trans (form-swap x _) (trans (form-negˡ y x) (-‿cong (form-swap y x)))

------------------------------------------------------------------------
-- 1. The nuisance

profile-invariant : ProfileInvariant
profile-invariant n f g (_ , mf , f≤ , f-least) (g-resp , mg , g≤ , g-least) v c eq =
  ≤-antisym upper (≤-respʳ-≈ (sub-add mf c) (+-mono-≤-≤ lower ≤-refl))
  where
  upper : mf ≤ (mg + c)
  upper = f-least _ (λ ψ → ≤-respˡ-≈ (sym (eq ψ)) (+-mono-≤-≤ (g≤ _) ≤-refl))

  lower : mg ≤ (mf + (- c))
  lower = g-least _ bound
    where
    bound : ∀ ψ → g ψ ≤ (mf + (- c))
    bound ψ = ≤-respˡ-≈ (add-sub (g ψ) c) (+-mono-≤-≤ (≤-respˡ-≈ at (f≤ φ)) ≤-refl)
      where
      φ : Vector n
      φ j = ψ j + (- v j)

      at : f φ ≈ (g ψ + c)
      at = trans (eq φ) (+-cong (g-resp _ _ (λ j → sub-add (ψ j) (v j))) refl)

private
  -- the completed square, on the values of the forms
  square-ring : ∀ θs fA a b c d e f h →
    ((((θs + (- e)) + (- (h * (fA + (- f))))) + (h * d)) +
      (- (h * ((((a + (- b)) + c) + (((- b) + d) + (- e))) + ((c + (- e)) + f)))))
    ≈ (((θs + b) + (- (h * ((fA + a) + (c + c))))) + (((h + h) * (b + e)) + (- (b + e))))
  square-ring = solve 9 (λ θs fA a b c d e f h →
    (((θs :+ (:- e)) :+ (:- (h :* (fA :+ (:- f))))) :+ (h :* d)) :+
      (:- (h :* ((((a :+ (:- b)) :+ c) :+ (((:- b) :+ d) :+ (:- e))) :+ ((c :+ (:- e)) :+ f))))
    := (((θs :+ b) :+ (:- (h :* ((fA :+ a) :+ (c :+ c))))) :+ (((h :+ h) :* (b :+ e)) :+ (:- (b :+ e))))) refl

  moved : ∀ l l′ d q q′ → q′ ≈ q → ((l + d) + (- q)) ≈ (((l′ + d) + (- q′)) + (l + (- l′)))
  moved l l′ d q q′ p = sym (trans (+-cong (+-cong refl (-‿cong p)) refl)
    (trans (solve 5 (λ l l′ d m m′ → ((l′ :+ d) :+ m) :+ (l :+ m′) := ((l :+ d) :+ m) :+ (l′ :+ m′)) refl
        l l′ d (- q) (- l′))
      (trans (+-cong refl (-‿inverseʳ l′)) (+-identityʳ _))))

module _ (k n : ℕ) (Aθ : Matrix k) (B : Fin k → Fin n → A) (C : Matrix n)
  (symC : Symmetric n C) (K : Fin n → Fin k → A) (load : Loading k n Aθ B C K)
  (s : Vector k) (r r̂ : Vector n) (Cr̂ : ∀ j → apply n C r̂ j ≈ r j) where

  private
    w : Vector k → Vector n
    w θ j = total k (λ i → K j i * θ i)

    cross : Vector k → Vector n → A
    cross θ ψ = total k (λ i → θ i * total n (λ j → B i j * ψ j))

    value : Vector k → A
    value t = dot k t (score k n Aθ B C K s r) - (½ * form k (precision k n Aθ B C K) t t)

    Cw : ∀ θ j → apply n C (w θ) j ≈ total k (λ i → B i j * θ i)
    Cw θ j = trans (total-cong n (λ m → sym (total-*ˡ k (C j m) _)))
      (trans (total-swap n k _) (total-cong k (λ i →
        trans (total-cong n (λ m → sym (*-assoc (C j m) (K m i) (θ i))))
          (trans (total-*ʳ n (θ i) _) (*-cong (load j i) refl)))))

    cross-form : ∀ θ ψ → form n C ψ (w θ) ≈ cross θ ψ
    cross-form θ ψ = trans (form-apply n C ψ (w θ))
      (trans (total-cong n (λ j → trans (*-cong refl (Cw θ j)) (sym (total-*ˡ k (ψ j) _))))
        (trans (total-swap n k _) (total-cong k (λ i →
          trans (total-cong n (λ j → solve 3 (λ p b t → p :* (b :* t) := t :* (b :* p)) refl
              (ψ j) (B i j) (θ i)))
            (total-*ˡ n (θ i) _)))))

    data-form : ∀ ψ → dot n ψ r ≈ form n C ψ r̂
    data-form ψ = sym (trans (form-apply n C ψ r̂) (dot-congʳ n ψ Cr̂))

    score-form : ∀ θ → dot k θ (score k n Aθ B C K s r) ≈ (dot k θ s + (- form n C r̂ (w θ)))
    score-form θ = trans (dot-+ʳ k θ s _) (+-cong refl (trans
      (trans (dot-comm k θ _) (trans (dot-negˡ k _ θ) (-‿cong inner)))
      refl))
      where
      inner : dot k (λ i → total n (λ j → r j * K j i)) θ ≈ form n C r̂ (w θ)
      inner = trans (total-cong k (λ i → sym (total-*ʳ n (θ i) _)))
        (trans (total-swap k n _)
          (trans (total-cong n (λ j → trans (total-cong k (λ i → *-assoc (r j) (K j i) (θ i)))
              (total-*ˡ k (r j) _)))
            (trans (dot-comm n r (w θ)) (trans (data-form (w θ)) (form-swap n C symC (w θ) r̂)))))

    precision-form : ∀ θ → form k (precision k n Aθ B C K) θ θ ≈ (form k Aθ θ θ + (- form n C (w θ) (w θ)))
    precision-form θ = trans (form-apply k _ θ θ) (trans (dot-congʳ k θ row)
      (trans (dot-+ʳ k θ _ _) (+-cong (sym (form-apply k Aθ θ θ)) tail)))
      where
      BK : Vector k
      BK i = total n (λ j → B i j * w θ j)

      reassoc : ∀ i → total k (λ i′ → total n (λ j → B i j * K j i′) * θ i′) ≈ BK i
      reassoc i = trans (total-cong k (λ i′ → sym (total-*ʳ n (θ i′) _)))
        (trans (total-swap k n _) (total-cong n (λ j →
          trans (total-cong k (λ i′ → *-assoc (B i j) (K j i′) (θ i′))) (total-*ˡ k (B i j) _))))

      row : ∀ i → apply k (precision k n Aθ B C K) θ i ≈ (apply k Aθ θ i + (- BK i))
      row i = trans (total-cong k (λ i′ → solve 3 (λ x y t → (x :+ (:- y)) :* t := (x :* t) :+ (:- (y :* t))) refl
          (Aθ i i′) (total n (λ j → B i j * K j i′)) (θ i′)))
        (trans (total-+ k _ _) (+-cong refl (trans (total-neg k _) (-‿cong (reassoc i)))))

      tail : dot k θ (λ i → - BK i) ≈ (- form n C (w θ) (w θ))
      tail = trans (dot-comm k θ _) (trans (dot-negˡ k BK θ)
        (-‿cong (trans (dot-comm k BK θ) (sym (cross-form θ (w θ))))))

    best : Vector k → Vector n
    best θ j = r̂ j + (- w θ j)

    off : Vector k → Vector n → Vector n
    off θ ψ j = (ψ j + (- r̂ j)) + w θ j

    quad : Vector n → A
    quad z = ½ * form n C z z

    peak : A
    peak = ½ * form n C r̂ r̂

    expand : ∀ θ ψ → form n C (off θ ψ) (off θ ψ) ≈
      ((((form n C ψ ψ + (- form n C ψ r̂)) + form n C ψ (w θ)) +
       (((- form n C ψ r̂) + form n C r̂ r̂) + (- form n C r̂ (w θ)))) +
       ((form n C ψ (w θ) + (- form n C r̂ (w θ))) + form n C (w θ) (w θ)))
    expand θ ψ = trans (form-+ˡ n C _ (w θ) z) (+-cong (trans (form-+ˡ n C ψ _ z) (+-cong first second)) third)
      where
      z : Vector n
      z = off θ ψ

      split : ∀ x → form n C x z ≈ ((form n C x ψ + (- form n C x r̂)) + form n C x (w θ))
      split x = trans (form-+ʳ n C symC x _ (w θ)) (+-cong (trans (form-+ʳ n C symC x ψ _)
        (+-cong refl (form-negʳ n C symC x r̂))) refl)

      first : form n C ψ z ≈ ((form n C ψ ψ + (- form n C ψ r̂)) + form n C ψ (w θ))
      first = split ψ

      second : form n C (λ j → - r̂ j) z ≈ (((- form n C ψ r̂) + form n C r̂ r̂) + (- form n C r̂ (w θ)))
      second = trans (form-negˡ n C r̂ z) (trans (-‿cong (split r̂))
        (trans (solve 3 (λ x y t → :- ((x :+ (:- y)) :+ t) := ((:- x) :+ y) :+ (:- t)) refl
            (form n C r̂ ψ) (form n C r̂ r̂) (form n C r̂ (w θ)))
          (+-cong (+-cong (-‿cong (form-swap n C symC r̂ ψ)) refl) refl)))

      third : form n C (w θ) z ≈ ((form n C ψ (w θ) + (- form n C r̂ (w θ))) + form n C (w θ) (w θ))
      third = trans (split (w θ)) (+-cong (+-cong (form-swap n C symC (w θ) ψ)
        (-‿cong (form-swap n C symC (w θ) r̂))) refl)

    -- the completed square in ψ
    square : ∀ θ ψ → joint k n Aθ B C s r θ ψ ≈ ((value θ + peak) + (- quad (off θ ψ)))
    square θ ψ = sym (trans closed (trans (halves _ _ _ (square-ring (dot k θ s) (form k Aθ θ θ) (form n C ψ ψ)
        (form n C ψ r̂) (form n C ψ (w θ)) (form n C r̂ r̂) (form n C r̂ (w θ)) (form n C (w θ) (w θ)) ½)) back))
      where
      closed : ((value θ + peak) + (- quad (off θ ψ))) ≈ _
      closed = +-cong (+-cong (+-cong (score-form θ) (-‿cong (*-cong refl (precision-form θ)))) refl)
        (-‿cong (*-cong refl (expand θ ψ)))

      back : _ ≈ joint k n Aθ B C s r θ ψ
      back = +-cong (+-cong refl (sym (data-form ψ)))
        (-‿cong (*-cong refl (+-cong refl (+-cong (cross-form θ ψ) (cross-form θ ψ)))))

  joint-shift : ∀ θ θ′ ψ → joint k n Aθ B C s r θ ψ ≈
    (joint k n Aθ B C s r θ′ (λ j → ψ j + (best θ′ j + (- best θ j))) + (value θ + (- value θ′)))
  joint-shift θ θ′ ψ = trans (square θ ψ)
    (trans (moved (value θ) (value θ′) peak (quad (off θ ψ)) (quad (off θ′ ψ′))
        (*-cong refl (form-cong n C same same)))
      (+-cong (sym (square θ′ ψ′)) refl))
    where
    ψ′ : Vector n
    ψ′ j = ψ j + (best θ′ j + (- best θ j))

    same : ∀ j → off θ′ ψ′ j ≈ off θ ψ j
    same j = solve 4 (λ p u t t′ →
        ((p :+ ((u :+ (:- t′)) :+ (:- (u :+ (:- t))))) :+ (:- u)) :+ t′ := (p :+ (:- u)) :+ t)
      refl (ψ j) (r̂ j) (w θ j) (w θ′ j)

eliminate : ∀ k n Aθ B C {q} D M → Eliminate k n Aθ B C {q} D M
eliminate k n Aθ B C D M invariant symC K load s r r̂ Cr̂ θ θ′ d d′ =
  minus _ _ _ (invariant _ _ d d′ _ _ (joint-shift k n Aθ B C symC K load s r r̂ Cr̂ θ θ′))

efficient : Efficient
efficient k n Aθ Iθψ Pψ Iψ K flat load N j i = trans
  (total-cong n (λ m → trans (*-cong (trans (+-cong (flat j m) refl) (+-identityˡ _)) refl) (*-assoc _ _ _)))
  (trans (total-*ˡ n (fromℕ N) _) (*-cong refl (load j i)))

------------------------------------------------------------------------
-- 2. The divergence

private
  shift-ring : ∀ θb sb q e es h →
    (((θb + (- sb)) + (- (h * ((q + (- e)) + ((- e) + es))))) + ((h * es) + sb))
    ≈ (((θb + e) + (- (h * q))) + (((h + h) * e) + (- e)))
  shift-ring = solve 6 (λ θb sb q e es h →
    ((θb :+ (:- sb)) :+ (:- (h :* ((q :+ (:- e)) :+ ((:- e) :+ es))))) :+ ((h :* es) :+ sb)
    := (((θb :+ e) :+ (:- (h :* q))) :+ (((h :+ h) :* e) :+ (:- e)))) refl

divergence : ∀ {q} k D M → Divergence {q} k D M
divergence k D M invariant Λ S symΛ inv b e d d′ =
  trans (+-cong (minus _ _ _ moved-M) (-‿cong (sym cross)))
    (trans (add-sub _ _) (*-cong refl (sym (form-apply k S e e)))) 
  where
  post : Vector k → Vector k → A
  post b θ = dot k θ b - (½ * form k Λ θ θ)

  u t : Vector k
  u = apply k S e
  t = apply k S b

  Λu : ∀ x → form k Λ x u ≈ dot k x e
  Λu x = trans (form-apply k Λ x u) (dot-congʳ k x (inv e))

  cross : dot k u b ≈ dot k e t
  cross = trans (dot-congʳ k u (λ i → sym (inv b i)))
    (trans (sym (form-apply k Λ u t)) (trans (form-swap k Λ symΛ u t)
      (trans (Λu t) (dot-comm k t e))))

  shifted : ∀ θ → post (λ i → b i + e i) θ ≈
    (post b (λ j → θ j + (- u j)) + ((½ * dot k e u) + dot k u b))
  shifted θ = sym (trans (+-cong (+-cong first (-‿cong (*-cong refl second))) refl)
    (trans (halves _ _ _ (shift-ring (dot k θ b) (dot k u b) (form k Λ θ θ) (dot k θ e) (dot k e u) ½))
      (+-cong (sym (dot-+ʳ k θ b e)) refl)))
    where
    v : Vector k
    v j = θ j + (- u j)

    first : dot k v b ≈ (dot k θ b + (- dot k u b))
    first = trans (dot-+ˡ k θ _ b) (+-cong refl (dot-negˡ k u b))

    split : ∀ x → form k Λ x v ≈ (form k Λ x θ + (- dot k x e))
    split x = trans (form-+ʳ k Λ symΛ x θ _)
      (+-cong refl (trans (form-negʳ k Λ symΛ x u) (-‿cong (Λu x))))

    second : form k Λ v v ≈ ((form k Λ θ θ + (- dot k θ e)) + ((- dot k θ e) + dot k e u))
    second = trans (form-+ˡ k Λ θ _ v) (+-cong (split θ)
      (trans (form-negˡ k Λ u v) (trans (-‿cong (split u))
        (trans (solve 2 (λ x y → :- (x :+ (:- y)) := (:- x) :+ y) refl (form k Λ u θ) (dot k u e))
          (+-cong (-‿cong (trans (form-swap k Λ symΛ u θ) (Λu θ))) (dot-comm k u e))))))

  moved-M : M (post (λ i → b i + e i)) d′ ≈ (M (post b) d + ((½ * dot k e u) + dot k u b))
  moved-M = invariant _ _ d′ d (λ j → - u j) _ shifted
