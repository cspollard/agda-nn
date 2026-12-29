{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Field.Abs (UPSTREAM.md).
-- Same parameters as the target module.
--
-- Errors as distances, and the steps of an estimate as maps that do not
-- expand them.  A distance is a relation W d x y, "x is within d of y",
-- not a number: the distance between two functions is a supremum, which
-- need not exist over an abstract field.
--
--   IsDistance      reflexive, symmetric, transitive with d + e, monotone
--   NonExpansive    W d x y gives V d (f x) (f y); identities are, and
--                   composites (id-nonexpansive, ∘-nonexpansive)
--   composite       errors add under composition: for g non-expansive,
--                   f within ε of f′ and g within δ of g′, g ∘ f is
--                   within ε + δ of g′ ∘ f′
--   Near d f g      functions up to a constant: f is within d of g + s,
--                   for some constant s; near-distance: a distance;
--                   near-zero: within 0 if and only if equal up to a
--                   constant; near-+: errors add; near-reindex
--   IsTopical       a map M of functions, on a domain D, that is monotone
--                   and commutes with adding a constant (the name is from
--                   max-plus algebra)
--   topical-near    such an M does not expand Near
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Field.Distance
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Base using (_∘_; id)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣-cong; ∣+∣≤; ∣x-y∣≈∣y-x∣; ≈0⇒∣∣≤; ∣∣≤-intro; ∣∣≤-upper; ∣∣≤-lower)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ)
import Data.Real.Abstract.Solver.Ring

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  addʳ : ∀ {x y} c → x ≤ y → (x + c) ≤ (y + c)
  addʳ c h = ≤-respˡ-≈ (+-comm c _) (≤-respʳ-≈ (+-comm c _) (+-mono-≤ˡ c h))

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; :-_; _:=_)

------------------------------------------------------------------------
-- Distances and non-expansive maps

record IsDistance {x w} {X : Set x} (W : A → Rel X w) : Set (a ⊔ˡ ℓ₃ ⊔ˡ x ⊔ˡ w) where
  field
    within-refl  : ∀ {d x} → 0# ≤ d → W d x x
    within-sym   : ∀ {d x y} → W d x y → W d y x
    within-trans : ∀ {d e x y z} → W d x y → W e y z → W (d + e) x z
    within-mono  : ∀ {d e x y} → d ≤ e → W d x y → W e x y

NonExpansive : ∀ {x y w v} {X : Set x} {Y : Set y} (W : A → Rel X w) (V : A → Rel Y v) →
               (X → Y) → Set (a ⊔ˡ x ⊔ˡ w ⊔ˡ v)
NonExpansive W V f = ∀ {d x y} → W d x y → V d (f x) (f y)

id-nonexpansive : ∀ {x w} {X : Set x} (W : A → Rel X w) → NonExpansive W W id
id-nonexpansive W h = h

∘-nonexpansive : ∀ {x y z w v u} {X : Set x} {Y : Set y} {Z : Set z}
                 (W : A → Rel X w) (V : A → Rel Y v) (U : A → Rel Z u) {f : X → Y} {g : Y → Z} →
                 NonExpansive V U g → NonExpansive W V f → NonExpansive W U (g ∘ f)
∘-nonexpansive W V U g f h = g (f h)

composite : ∀ {x y z v u} {X : Set x} {Y : Set y} {Z : Set z} (V : A → Rel Y v) (U : A → Rel Z u) → IsDistance U →
            ∀ {ε δ} {f f′ : X → Y} {g g′ : Y → Z} → NonExpansive V U g →
            (∀ x → V ε (f x) (f′ x)) → (∀ y → U δ (g y) (g′ y)) → ∀ x → U (ε + δ) (g (f x)) (g′ (f′ x))
composite V U isU {f′ = f′} g≤ f≈ g≈ x = IsDistance.within-trans isU (g≤ (f≈ x)) (g≈ (f′ x))

------------------------------------------------------------------------
-- Functions up to a constant

Near : ∀ {i} {I : Set i} → A → Rel (I → A) (a ⊔ˡ ℓ₃ ⊔ˡ i)
Near d f g = Σ[ s ∈ A ] (∀ i → ∣ f i - (g i + s) ∣ ≤ d)

near-resp : ∀ {i} {I : Set i} {d d′} {f f′ g g′ : I → A} → d ≈ d′ → (∀ i → f i ≈ f′ i) → (∀ i → g i ≈ g′ i) →
  Near d f g → Near d′ f′ g′
near-resp d≈ f≈ g≈ (s , h) = s , λ i →
  ≤-respˡ-≈ (∣∣-cong (+-cong (f≈ i) (-‿cong (+-cong (g≈ i) refl)))) (≤-respʳ-≈ d≈ (h i))

-- with no constant
near-pointwise : ∀ {i} {I : Set i} {d} {f g : I → A} → (∀ i → ∣ f i - g i ∣ ≤ d) → Near d f g
near-pointwise h = 0# , λ i → ≤-respˡ-≈ (∣∣-cong (+-cong refl (-‿cong (sym (+-identityʳ _))))) (h i)

near-refl : ∀ {i} {I : Set i} {d} {f : I → A} → 0# ≤ d → Near d f f
near-refl 0≤d = near-pointwise (λ _ → ≈0⇒∣∣≤ (-‿inverseʳ _) 0≤d)

near-sym : ∀ {i} {I : Set i} {d} {f g : I → A} → Near d f g → Near d g f
near-sym {f = f} {g} (s , h) = (- s) , λ i → ≤-respˡ-≈ (trans (∣x-y∣≈∣y-x∣ _ _)
  (∣∣-cong (solve 3 (λ f g s → (g :+ s) :+ (:- f) := g :+ (:- (f :+ (:- s)))) refl (f i) (g i) s))) (h i)

near-trans : ∀ {i} {I : Set i} {d e} {f g h : I → A} → Near d f g → Near e g h → Near (d + e) f h
near-trans {f = f} {g} {h} (s , p) (u , q) = (u + s) , λ i → ≤-respˡ-≈
  (∣∣-cong (solve 5 (λ f g h s u → (f :+ (:- (g :+ s))) :+ (g :+ (:- (h :+ u))) := f :+ (:- (h :+ (u :+ s))))
    refl (f i) (g i) (h i) s u)) (∣+∣≤ (p i) (q i))

near-+ : ∀ {i} {I : Set i} {d e} {f g f′ g′ : I → A} → Near d f g → Near e f′ g′ → Near (d + e) (λ i → f i + f′ i) (λ i → g i + g′ i)
near-+ {f = f} {g} {f′} {g′} (s , p) (u , q) = (s + u) , λ i → ≤-respˡ-≈
  (∣∣-cong (solve 6 (λ f g f′ g′ s u →
    (f :+ (:- (g :+ s))) :+ (f′ :+ (:- (g′ :+ u))) := (f :+ f′) :+ (:- ((g :+ g′) :+ (s :+ u))))
    refl (f i) (g i) (f′ i) (g′ i) s u)) (∣+∣≤ (p i) (q i))

-- the same term added to both
near-add : ∀ {i} {I : Set i} {d} {f g : I → A} (h : I → A) → Near d f g → Near d (λ i → h i + f i) (λ i → h i + g i)
near-add {f = f} {g} h (s , p) = s , λ i → ≤-respˡ-≈
  (∣∣-cong (solve 4 (λ f g h s → f :+ (:- (g :+ s)) := (h :+ f) :+ (:- ((h :+ g) :+ s)))
    refl (f i) (g i) (h i) s)) (p i)

near-mono : ∀ {i} {I : Set i} {d e} {f g : I → A} → d ≤ e → Near d f g → Near e f g
near-mono d≤e (s , h) = s , λ i → ≤-trans (h i) d≤e

near-distance : ∀ {i} {I : Set i} → IsDistance (Near {I = I})
near-distance = record { within-refl = near-refl ; within-sym = near-sym ; within-trans = near-trans ; within-mono = near-mono }

near-zero : ∀ {i} {I : Set i} {f g : I → A} → (Near 0# f g → Σ[ s ∈ A ] (∀ i → f i ≈ (g i + s))) ×
          (Σ[ s ∈ A ] (∀ i → f i ≈ (g i + s)) → Near 0# f g)
near-zero {f = f} {g} = (λ { (s , h) → s , λ i → trans (sym (solve 2 (λ x y → (x :+ (:- y)) :+ y := x) refl (f i) (g i + s)))
    (trans (+-cong (≤-antisym (∣∣≤-lower (h i)) (≤-respˡ-≈ (solve 1 (λ x → :- (:- x) := x) refl 0#)
       (≤-respʳ-≈ (solve 1 (λ x → :- (:- x) := x) refl _) (neg (≤-respʳ-≈ (sym neg0) (∣∣≤-upper (h i))))))) refl) (+-identityˡ _)) })
  , λ { (s , h) → s , λ i → ≈0⇒∣∣≤ (trans (+-cong (h i) refl) (-‿inverseʳ _)) ≤-refl }
  where
  neg0 : (- 0#) ≈ 0#
  neg0 = trans (sym (+-identityˡ _)) (-‿inverseʳ 0#)
  neg : ∀ {x y} → x ≤ y → (- y) ≤ (- x)
  neg {x} {y} h = ≤-respˡ-≈ (solve 2 (λ x y → ((:- x) :+ (:- y)) :+ x := :- y) refl x y)
    (≤-respʳ-≈ (solve 2 (λ x y → ((:- x) :+ (:- y)) :+ y := :- x) refl x y) (+-mono-≤ˡ ((- x) + (- y)) h))

near-reindex : ∀ {i j} {I : Set i} {J : Set j} (t : J → I) → NonExpansive Near Near (λ (f : I → A) → f ∘ t)
near-reindex t (s , h) = s , λ j → h (t j)

------------------------------------------------------------------------
-- Monotone maps that commute with constants

record IsTopical {i j q} {I : Set i} {J : Set j} (D : (I → A) → Set q) (M : ∀ f → D f → J → A) :
                 Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ i ⊔ˡ j ⊔ˡ q) where
  field
    closed : ∀ {f} s → D f → D (λ i → f i + s)
    mono   : ∀ {f g} (Df : D f) (Dg : D g) → (∀ i → f i ≤ g i) → ∀ j → M f Df j ≤ M g Dg j
    shift  : ∀ {f} s (Df : D f) j → M (λ i → f i + s) (closed s Df) j ≈ (M f Df j + s)

topical-near : ∀ {i j q} {I : Set i} {J : Set j} (D : (I → A) → Set q) (M : ∀ f → D f → J → A) → IsTopical D M →
               ∀ {d f g} (Df : D f) (Dg : D g) → Near d f g → Near d (M f Df) (M g Dg)
topical-near D M T {d} {f} {g} Df Dg (s , h) = s , λ j → ∣∣≤-intro
    (≤-respˡ-≈ refl (≤-respʳ-≈ (solve 3 (λ m s d → (m :+ (s :+ d)) :+ (:- (m :+ s)) := d) refl (M g Dg j) s d)
      (addʳ (- (M g Dg j + s)) (≤-respʳ-≈ (shift (s + d) Dg j) (mono Df (closed (s + d) Dg) up j)))))
    (≤-respˡ-≈ (solve 4 (λ m n s d → (m :+ (s :+ (:- d))) :+ ((:- n) :+ d) := :- (n :+ (:- (m :+ s)))) refl (M g Dg j) (M f Df j) s d)
      (≤-respʳ-≈ (solve 2 (λ n d → n :+ ((:- n) :+ d) := d) refl (M f Df j) d)
        (addʳ ((- M f Df j) + d) (≤-respˡ-≈ (shift (s - d) Dg j) (mono (closed (s - d) Dg) Df down j)))))
  where
  open IsTopical T
  up : ∀ i → f i ≤ (g i + (s + d))
  up i = ≤-respˡ-≈ (solve 2 (λ x y → (x :+ (:- y)) :+ y := x) refl (f i) (g i + s))
    (≤-respʳ-≈ (solve 3 (λ g s d → d :+ (g :+ s) := g :+ (s :+ d)) refl (g i) s d) (addʳ (g i + s) (∣∣≤-lower (h i))))
  down : ∀ i → (g i + (s - d)) ≤ f i
  down i = ≤-respˡ-≈ (solve 4 (λ f g s d → (:- (f :+ (:- (g :+ s)))) :+ (f :+ (:- d)) := g :+ (s :+ (:- d))) refl (f i) (g i) s d)
    (≤-respʳ-≈ (solve 2 (λ f d → d :+ (f :+ (:- d)) := f) refl (f i) d) (addʳ (f i - d) (∣∣≤-upper (h i))))
