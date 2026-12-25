{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- For an activation that is only continuous: a network with right
-- invertible weight matrices can be given biases such that its image
-- contains a box.  Where σ has no slope to invert, it still maps small
-- intervals onto intervals, and that is all the layers need.
--
--   LocallyOnto σ η    a centre t, a value c and a radius ε = 1/[1+ e ] such
--                      that every y with ∣ y − c ∣ ≤ ε is ≈ σ s for some s
--                      with ∣ s − t ∣ ≤ η
--   continuous⇒onto    σ uniformly continuous on every interval and not
--                      constant has this for every η = 1/[1+ n ], over an
--                      Archimedean Cauchy-complete field with a total order
--                      (an argument: it is not constructive).  Two nearby
--                      grid points a, b have σ a # σ b, and σ takes every
--                      value between σ a and σ b between a and b
--                      (Upstream.Continuity.IntermediateValue)
--   onto-box           if σ respects ≈ and is LocallyOnto for every
--                      η = 1/[1+ n ], and every weight matrix of N has a right
--                      inverse, then some biases give N a box in its image,
--                      with a section whose values are within any r of any x
--
-- onto-box is stated for LocallyOnto, not for continuity, so that a
-- constructive proof of LocallyOnto (say, for a σ strictly monotone on an
-- interval) can be used as it is.
--
-- The box comes layer by layer: the bias puts every pre-activation of x at
-- t; the later layers give a box round (c , … , c) with a section within ε;
-- σ takes back each coordinate z to some s within η of t; and the right
-- inverse R of the weights takes s back to x + R (s − t).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.Onto
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; suc) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Function.Bundles using (module Equivalence)
open import Level as Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; small-modulus; IsCauchyComplete)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-resp-≈; ∣∣≤-lower; ∣∣≤-upper; ∣∣≤-intro; ∣x-y∣≈∣y-x∣; x≤∣x∣; 0≤∣x∣; 0≤⇒∣x∣≈x;
         #0⇒0<∣x∣; 0<∣x∣⇒#0)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+])
open import Data.Real.Abstract.Field.Properties F
  using (0<⇒-<0; +-mono-<ˡ; +-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; -‿anti-≤; *-mono-≤-nonneg; x<y⇔0<y-x)
open import Data.Real.Abstract.Inverse.Approx F L using (half; 0≤half; half+half)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-cong<; Σ-+; Σ-telescope; Σ-∣∣≤; 0<Σ⇒0<; δ; Σ-δ)

open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Act.Continuity F L using (LocallyUC)
open import UAT.Base F L using (Point; Close)
open import UAT.Net.Deep F L using (Affine; aff; aff-cong; Deep; out; hid; _≋[_]_)
open import UAT.Pairs.Bias F L using (SameWeights; out; hid; shifted; NonConstant)
open import UAT.Pairs.Layers F L using (WeightsInvertible)
open import UAT.Pairs.Newton F L using (BoxNear; strict⇒box)
open import UAT.Pairs.Strict F L using (strict-affine; product-apply)
open import Upstream.Continuity.Box F L using (gridᴮ; gridᴮ-start; gridᴮ-end; gridᴮ-∈; gridᴮ-fine)
open import Upstream.Continuity.IntermediateValue F L
  using (TotalOrder; uc-cong; uc-restrict; total-ivt; total-ivt⁻)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import Upstream.Series.Base F L using (Σ-weighted≤; rows-bounded; choose<)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Statements

record LocallyOnto (σ : Op₁ A) (η : A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    t c      : A
    e        : ℕ
    preimage : ∀ y → ∣ y - c ∣ ≤ 1/[1+ e ] → Σ[ s ∈ A ] ((∣ s - t ∣ ≤ η) × (σ s ≈ y))

------------------------------------------------------------------------
-- A continuous activation respects ≈

private
  below : ∀ {x} → (x - 1#) < x
  below {x} = <-respʳ-≈ (+-identityʳ x) (+-mono-<ˡ x (0<⇒-<0 0<1))

  above : ∀ {x} → x < (x + 1#)
  above {x} = <-respˡ-≈ (+-identityʳ x) (+-mono-<ˡ x 0<1)

locally-cong : IsArchimedean → ∀ {σ} → LocallyUC σ → ∀ {x y} → x ≈ y → σ x ≈ σ y
locally-cong arch uc {x} {y} x≈y = uc-cong arch (uc (<-trans (below {x}) above))
  (mk∈ (<⇒≤ below) (<⇒≤ above))
  (mk∈ (≤-respʳ-≈ x≈y (<⇒≤ below)) (≤-respˡ-≈ x≈y (<⇒≤ above)))
  x≈y

------------------------------------------------------------------------
-- From continuity to LocallyOnto

private
  -- Two points of [ lo , hi ] are at most hi − lo apart.
  apart≤ : ∀ {lo hi s t} → s ∈[ lo , hi ] → t ∈[ lo , hi ] → ∣ s - t ∣ ≤ ∣ hi - lo ∣
  apart≤ {lo} {hi} {s} {t} s∈ t∈ = ≤-trans
    (∣∣≤-intro (spread s∈ t∈) (≤-respˡ-≈ (solve 2 (λ s t → t :- s := :- (s :- t)) refl s t) (spread t∈ s∈)))
    (x≤∣x∣ (hi - lo))
    where
    spread : ∀ {x y} → x ∈[ lo , hi ] → y ∈[ lo , hi ] → (x - y) ≤ (hi - lo)
    spread x∈ y∈ = +-mono-≤-≤ (_∈[_,_].hi x∈) (-‿anti-≤ (_∈[_,_].lo y∈))

  -- A value within less than half of v − u of the midpoint lies between.
  centre-between : ∀ {u v y ε} → (ε + ε) ≤ (v - u) → ∣ y - ((u + v) * half) ∣ ≤ ε → (u ≤ y) × (y ≤ v)
  centre-between {u} {v} {y} {ε} wide near = low , high
    where
    m h : A
    m = (u + v) * half
    h = (v - u) * half

    ε≤h : ε ≤ h
    ε≤h = ≤-respˡ-≈ (trans (solve 2 (λ ε k → (ε :+ ε) :* k := ε :* (k :+ k)) refl ε half)
                           (trans (*-cong refl half+half) (*-identityʳ ε)))
                    (*-mono-≤-nonneg 0≤half wide)

    whole : ∀ w → (w * (half + half)) ≈ w
    whole w = trans (*-cong refl half+half) (*-identityʳ w)

    left : (m - h) ≈ u
    left = trans (solve 3 (λ u v k → (u :+ v) :* k :- (v :- u) :* k := u :* (k :+ k)) refl u v half) (whole u)

    right : (m + h) ≈ v
    right = trans (solve 3 (λ u v k → (u :+ v) :* k :+ (v :- u) :* k := v :* (k :+ k)) refl u v half) (whole v)

    low : u ≤ y
    low = ≤-respˡ-≈ (trans (solve 3 (λ y m h → (y :+ (:- (y :- m))) :- h := m :- h) refl y m h) left)
      (≤-respʳ-≈ (solve 2 (λ y h → (y :+ h) :- h := y) refl y h)
        (+-mono-≤ (- h) (+-mono-≤ˡ y (≤-trans (∣∣≤-upper near) ε≤h))))

    high : y ≤ v
    high = ≤-respˡ-≈ (solve 2 (λ y m → m :+ (y :- m) := y) refl y m)
      (≤-respʳ-≈ right (+-mono-≤ˡ m (≤-trans (∣∣≤-lower near) ε≤h)))

module _ (arch : IsArchimedean) (CC : IsCauchyComplete) (total : TotalOrder)
  {σ : Op₁ A} {l u : A} (uc : IsUniformlyContinuous l u σ) where

  -- σ takes every value between σ a and σ b between a and b.
  private
    attains : ∀ {a b y} → a ∈[ l , u ] → b ∈[ l , u ] → σ a ≤ y → y ≤ σ b →
              Σ[ s ∈ A ] ((∣ s - a ∣ ≤ ∣ b - a ∣) × (∣ s - b ∣ ≤ ∣ b - a ∣) × (σ s ≈ y))
    attains {a} {b} {y} a∈ b∈ σa≤y y≤σb = [ up , down ]′ (total a b)
      where
      up : a ≤ b → _
      up a≤b = proj₁ found , apart≤ (proj₁ (proj₂ found)) (mk∈ ≤-refl a≤b) ,
               apart≤ (proj₁ (proj₂ found)) (mk∈ a≤b ≤-refl) , proj₂ (proj₂ found)
        where found = total-ivt arch CC total (uc-restrict (_∈[_,_].lo a∈) (_∈[_,_].hi b∈) uc) a≤b σa≤y y≤σb

      down : b ≤ a → _
      down b≤a = proj₁ found , flip (apart≤ (proj₁ (proj₂ found)) (mk∈ b≤a ≤-refl)) ,
                 flip (apart≤ (proj₁ (proj₂ found)) (mk∈ ≤-refl b≤a)) , proj₂ (proj₂ found)
        where
        found = total-ivt⁻ arch CC total (uc-restrict (_∈[_,_].lo b∈) (_∈[_,_].hi a∈) uc) b≤a σa≤y y≤σb

        flip : ∀ {s} → ∣ s ∣ ≤ ∣ a - b ∣ → ∣ s ∣ ≤ ∣ b - a ∣
        flip = ≤-respʳ-≈ (∣x-y∣≈∣y-x∣ a b)

    -- Between two points with σ a < σ b, centred at t.
    onto-between : ∀ {a b t η} → a ∈[ l , u ] → b ∈[ l , u ] → σ a < σ b →
                   (∀ s → ∣ s - a ∣ ≤ ∣ b - a ∣ → ∣ s - b ∣ ≤ ∣ b - a ∣ → ∣ s - t ∣ ≤ η) → LocallyOnto σ η
    onto-between {a} {b} {t} a∈ b∈ σa<σb close = record
      { t = t
      ; c = (σ a + σ b) * half
      ; e = proj₁ small
      ; preimage = λ y near →
          let between = centre-between (<⇒≤ (proj₂ small)) near
              found   = attains a∈ b∈ (proj₁ between) (proj₂ between)
          in proj₁ found , close (proj₁ found) (proj₁ (proj₂ found)) (proj₁ (proj₂ (proj₂ found))) ,
             proj₂ (proj₂ (proj₂ found))
      }
      where small = small-modulus arch (Equivalence.to x<y⇔0<y-x σa<σb)

  -- Two points within η of each other on which σ differs.
  apart⇒onto : ∀ {a b η} → a ∈[ l , u ] → b ∈[ l , u ] → ∣ b - a ∣ ≤ η → σ a # σ b → LocallyOnto σ η
  apart⇒onto {a} {b} a∈ b∈ near apart =
    [ (λ σa<σb → onto-between a∈ b∈ σa<σb (λ s s-a _ → ≤-trans s-a near))
    , (λ σb<σa → onto-between b∈ a∈ σb<σa (λ s _ s-a → ≤-trans s-a (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ b a) near)))
    ]′ (Equivalence.to #⇔<⊎> apart)

continuous⇒onto : IsArchimedean → IsCauchyComplete → TotalOrder → ∀ {σ} → LocallyUC σ → NonConstant σ →
                  ∀ n → LocallyOnto σ 1/[1+ n ]
continuous⇒onto arch CC total {σ} uc (x , h , differ) n = found (0<Σ⇒0< step (suc K) positive)
  where
  y l u : A
  y = x + h
  l = (x ⊓ y) - 1#
  u = (x ⊔ y) + 1#

  x∈ : x ∈[ l , u ]
  x∈ = mk∈ (≤-trans (<⇒≤ below) (x⊓y≤x x y)) (≤-trans (x≤x⊔y x y) (<⇒≤ above))

  y∈ : y ∈[ l , u ]
  y∈ = mk∈ (≤-trans (<⇒≤ below) (x⊓y≤y x y)) (≤-trans (y≤x⊔y x y) (<⇒≤ above))

  l<u : l < u
  l<u = <-≤-trans (below {x ⊓ y}) (≤-trans (x⊓y≤x x y) (≤-trans (x≤x⊔y x y) (<⇒≤ above)))

  σ-uc = uc l<u

  fine = gridᴮ-fine arch 1 (λ _ → l) (λ _ → u) n

  K : ℕ
  K = proj₁ fine

  X Y : Point
  X _ = x
  Y _ = y

  point : ℕ → A
  point j = gridᴮ K X Y j 0

  point∈ : ∀ {j} → j ℕ.≤ suc K → point j ∈[ l , u ]
  point∈ j≤ = gridᴮ-∈ {d = 1} {λ _ → l} {λ _ → u} K j≤ (λ _ _ → x∈) (λ _ _ → y∈) 0 (ℕP.n<1+n 0)

  step : ℕ → A
  step j = ∣ σ (point (suc j)) - σ (point j) ∣

  total-step : ∣ σ y - σ x ∣ ≤ (Σ[< suc K ] step)
  total-step = ∣∣≤-resp-≈
    (trans (Σ-telescope (λ j → σ (point j)) (suc K))
      (+-cong (uc-cong arch σ-uc (point∈ ℕP.≤-refl) y∈ (gridᴮ-end K X Y 0))
              (-‿cong (uc-cong arch σ-uc (point∈ ℕ.z≤n) x∈ (gridᴮ-start K X Y 0)))))
    (Σ-∣∣≤ (λ j → σ (point (suc j)) - σ (point j)) (suc K))

  positive : 0# < (Σ[< suc K ] step)
  positive = <-≤-trans (#0⇒0<∣x∣ (Equivalence.to #⇔-#0 differ)) total-step

  found : Σ[ j ∈ ℕ ] (j <ℕ suc K × 0# < step j) → LocallyOnto σ 1/[1+ n ]
  found (j , j< , 0<) = apart⇒onto arch CC total σ-uc (point∈ j<) (point∈ (ℕP.<⇒≤ j<))
    (proj₂ fine X Y (λ _ _ → x∈) (λ _ _ → y∈) j 0 (ℕP.n<1+n 0))
    (Equivalence.from #⇔-#0 (0<∣x∣⇒#0 0<))

------------------------------------------------------------------------
-- The layers

private
  network-cong : ∀ {σ : Op₁ A} → (∀ {x y} → x ≈ y → σ x ≈ σ y) → ∀ {m D n} (N : Deep m D n) {x y} →
                 x ≋[ m ] y → ∀ j → ⟦ N ⟧ᵈ⟨ σ ⟩ x j ≈ ⟦ N ⟧ᵈ⟨ σ ⟩ y j
  network-cong σ-cong (out B)   x≈y j = aff-cong B x≈y j
  network-cong σ-cong (hid B N) x≈y j = network-cong σ-cong N (λ i _ → σ-cong (aff-cong B x≈y i)) j

  -- The bias that puts x at t, undone by the right inverse of the weights:
  -- the pre-activations of x + R (s − t) are s.
  pre-activations : ∀ {m k} (B : Affine m k) {R} → (∀ j l → j <ℕ k → l <ℕ k →
    (Σ[< m ] (λ i → Affine.W B j i * R i l)) ≈ δ j l) → ∀ t x (s : Point) j → j <ℕ k →
    aff (shifted t B x) (λ i → x i + (Σ[< k ] (λ l → R i l * (s l - t)))) j ≈ s j
  pre-activations {m} {k} B {R} inverse t x s j j<k =
    trans (+-cong (trans (Σ-cong m (λ i → distribˡ (W j i) (x i) (change i)))
                         (Σ-+ (λ i → W j i * x i) (λ i → W j i * change i) m)) refl)
    (trans (+-cong (+-cong refl back) refl)
           (solve 3 (λ X s t → (X :+ (s :- t)) :+ (t :- X) := s) refl (Σ[< m ] (λ i → W j i * x i)) (s j) t))
    where
    open Affine B

    change : Point
    change i = Σ[< k ] (λ l → R i l * (s l - t))

    back : (Σ[< m ] (λ i → W j i * change i)) ≈ (s j - t)
    back = trans (product-apply m k W R (λ l → s l - t) j)
      (trans (Σ-cong< k (λ l l<k → *-cong (inverse j l j<k l<k) refl)) (Σ-δ k j (λ l → s l - t) j<k))

module _ (arch : IsArchimedean) (CC : IsCauchyComplete)
  {σ : Op₁ A} (σ-cong : ∀ {x y} → x ≈ y → σ x ≈ σ y) (onto : ∀ n → LocallyOnto σ 1/[1+ n ]) where

  onto-box : ∀ {m D n} (N : Deep m D n) → WeightsInvertible N → ∀ x ρ →
             Σ[ N′ ∈ Deep m D n ] (SameWeights N N′ × BoxNear m n ⟦ N′ ⟧ᵈ⟨ σ ⟩ x 1/[1+ ρ ])
  onto-box (out B) (R , inverse) x ρ = out B , out , strict⇒box arch CC (strict-affine B x) (Level.lower inverse) ρ
  onto-box {m} {n = n} (hid {k} B N) (R , inverse , rest) x ρ =
    hid (shifted t B x) N″ , hid (proj₁ (proj₂ later)) , record
      { l       = BoxNear.l box
      ; u       = BoxNear.u box
      ; l<u     = BoxNear.l<u box
      ; section = section
      ; near    = near
      ; attains = attains
      }
    where
    rows = rows-bounded arch m k R

    C : ℕ
    C = proj₁ rows

    r : ℕ
    r = ρ ⊗ C

    open LocallyOnto (onto r)

    later = onto-box N rest (λ _ → c) e

    N″ = proj₁ later
    box = proj₂ (proj₂ later)

    pick : ∀ z → Close k 1/[1+ e ] (λ _ → c) z →
           Σ[ s ∈ Point ] (∀ i → i <ℕ k → (∣ s i - t ∣ ≤ 1/[1+ r ]) × (σ (s i) ≈ z i))
    pick z close = choose< k {λ i s → (∣ s - t ∣ ≤ 1/[1+ r ]) × (σ s ≈ z i)}
      (λ i i<k → preimage (z i) (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ c (z i)) (close i i<k)))

    units : Point → Point
    units y = proj₁ (pick (BoxNear.section box y) (BoxNear.near box y))

    units-spec : ∀ y i → i <ℕ k → (∣ units y i - t ∣ ≤ 1/[1+ r ]) × (σ (units y i) ≈ BoxNear.section box y i)
    units-spec y = proj₂ (pick (BoxNear.section box y) (BoxNear.near box y))

    section : Point → Point
    section y i = x i + (Σ[< k ] (λ l → R i l * (units y l - t)))

    near : ∀ y → Close m 1/[1+ ρ ] x (section y)
    near y i i<m = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (section y i) (x i))
      (∣∣≤-resp-≈ (solve 2 (λ x d → d := (x :+ d) :- x) refl (x i) (Σ[< k ] (λ l → R i l * (units y l - t))))
        (≤-trans (Σ-weighted≤ k (proj₂ rows i i<m) (0≤1/[1+] r) (λ l l<k → proj₁ (units-spec y l l<k)))
          (*1/[1+]-⊗≤ C ρ ≤-refl)))

    attains : ∀ y → _ → ∀ j → j <ℕ n → ⟦ hid (shifted t B x) N″ ⟧ᵈ⟨ σ ⟩ (section y) j ≈ y j
    attains y y∈ j j<n = trans
      (network-cong σ-cong N″
        (λ i i<k → trans (σ-cong (pre-activations B inverse t x (units y) i i<k)) (proj₂ (units-spec y i i<k))) j)
      (BoxNear.attains box y y∈ j j<n)
