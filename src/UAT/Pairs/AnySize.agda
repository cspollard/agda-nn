{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Training sets of every size M ≥ m + 1 suffice
-- (UAT.Pairs.AnySizeStatements).
--
--   one-more-stable      OneMoreStable
--   one-more-every-size  OneMoreEverySize
--
-- For Stats.Pairs.AnySize, which makes the coefficients measurable in a
-- parameter, also the two bounds with the coefficients named:
-- near-affine-at at the data, box-affine at the points (and copy-affine,
-- copy-slope for a copy of that problem), each as a record Closeness.
--
-- Route.  S z, the sum of f over the section at z, obeys Cauchy's
-- equation on the inner box up to m δ (UAT.Pairs.AnySizeExchange).
-- BoxStable applies to S with the points as data, sent into the box by
-- clamping their coordinates.  So S is within (2k − 1) m δ of an affine
-- function there.  Then each step x → x′ of a chain is one exchange of
-- x and x′ against two tuples.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.AnySize
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (_,_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-zero; fromℕ-+; fromℕ-mono-≤)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-lower; ∣∣≤-upper; ∣∣≤-resp-≈; ∣+∣≤; ∣-x∣≈∣x∣; 0≤⇒∣x∣≈x; ∣∣-cong; 0≤∣x∣)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (fromℕ-*)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; 0≤+0≤; _⁻¹[_]; ⁻¹-inverseˡ)
open import Data.Real.Abstract.Lattice.Properties L using (x≤y⇒x⊔y≈y; x≤y⇒x⊓y≈x; ⊔-lub)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-+)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Pairs.Connected F L using (Near)
open import UAT.Pairs.StableStatements F L
open import UAT.Pairs.StableBox F L using (box-stable; slope-inverse)
open import UAT.Pairs.StableChain F L using (centred; balance)
open import UAT.Pairs.StableDefect F L using (affine-defect)
open import UAT.Pairs.TuplesStable F L using (tuple-value)
open import UAT.Pairs.AnySizeStatements F L
open import UAT.Pairs.AnySizeExchange F L using (section-sum; exchange; 0≤δ; pair-defect)

open IsPseudoOrderedLattice L using (x≤x⊔y; x⊓y≤y; ⊔-cong)

-- The count per step, and over J steps.  Before the field's solver,
-- whose names would clash.
private
  module Count where
    open +-*-Solver

    step : ∀ d′ m → (4 ℕ.* d′ ℕ.+ 2) ℕ.* m ℕ.+ 1
      ≡ 1 ℕ.+ ((2 ℕ.* d′ ℕ.+ 1) ℕ.* m ℕ.+ (2 ℕ.* d′ ℕ.+ 1) ℕ.* m)
    step = solve 2
      (λ d m → (con 4 :* d :+ con 2) :* m :+ con 1
         := con 1 :+ ((con 2 :* d :+ con 1) :* m :+ (con 2 :* d :+ con 1) :* m))
      ≡.refl

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The data of the box argument are the points, sent into the box by
-- clamping their coordinates.  Public, as the coefficients of the affine
-- function are values of anySum at d + 1 points, and x₀: who makes them
-- measurable in a parameter needs that (Stats.Pairs.AnySize).

-- A bound on the residuals, as a record: comparing two such types
-- compares the arguments only, while Agda takes minutes to compare the
-- inequalities themselves at the signed reals of qbs.
record Closeness {e} {D : Set e} (d : ℕ) (tω : D → Point) (f : D → A) (a₀ : A) (w : Point) (ε : A)
       : Set (ℓ₃ ⊔ˡ e) where
  field at-datum : ∀ x → ∣ residual d tω f a₀ w x ∣ ≤ ε

anyClamp : (l u : Point) → Point → Point
anyClamp l u y i = l i ⊔ (y i ⊓ u i)

anyClamp∈ : ∀ {d} {l u : Point} → (∀ i → i <ℕ d → l i < u i) → ∀ y → _∈ᴮ[_,_] {d} (anyClamp l u y) l u
anyClamp∈ wide y i i<d = mk∈ (x≤x⊔y _ _) (⊔-lub (<⇒≤ (wide i i<d)) (x⊓y≤y _ _))

module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Point) (f : D → A) (m′ : ℕ)
         {l u l₀ u₀ : Point} (st : Steady d′ tω f m′ l u l₀ u₀) where

  open Steady st

  anyClamp-fix : ∀ y → _∈ᴮ[_,_] {suc d′} y l u → ∀ i → i <ℕ suc d′ → anyClamp l u y i ≈ y i
  anyClamp-fix y y∈ i i<d =
    trans (⊔-cong refl (x≤y⇒x⊓y≈x (_∈[_,_].hi (y∈ i i<d)))) (x≤y⇒x⊔y≈y (_∈[_,_].lo (y∈ i i<d)))

  -- The sum of f over the section at the clamped point.
  anySum : Point → A
  anySum y = tuple-value f (section (anyClamp l u y))

  anyFill : Filled d′ (anyClamp l u) anySum l u
  anyFill = record { section = λ y → y ; attains = anyClamp-fix }

  anySlope : Point
  anySlope = slope d′ (anyClamp l u) anySum l u wide anyFill

  anySlope-value : ∀ i → i <ℕ suc d′ → ∀ v → ((u i - l i) * v) ≈ 1# →
    anySlope i ≈ (v * (anySum (put l i (u i)) - anySum l))
  anySlope-value = slope-inverse d′ (anyClamp l u) anySum l u wide anyFill

module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Point) (f : D → A) (m′ : ℕ)
         {l u l₀ u₀ : Point} (st : Steady d′ tω f m′ l u l₀ u₀)
         (x₀ : D) (joined : JoinedTo d′ tω f m′ l u x₀)
         (arch : IsArchimedean) (M J : ℕ) (δ : A) (bnds : Bounds d′ tω f m′ st x₀ joined M J δ) where

  open Steady st
  open Bounds bnds

  private
    d m : ℕ
    d = suc d′
    m = suc m′

    Box : Point → Set ℓ₃
    Box z = _∈ᴮ[_,_] {d} z l u

    S : Point → A
    S z = tuple-value f (section z)

    clamp : Point → Point
    clamp = anyClamp l u

    clamp∈ : ∀ y → Box (clamp y)
    clamp∈ = anyClamp∈ wide

    -- S on the points of the box, as a function of data with embedder clamp.
    g : Point → A
    g = anySum d′ tω f m′ st

    fill-S : Filled d′ clamp g l u
    fill-S = anyFill d′ tω f m′ st

    η : A
    η = fromℕ m * δ

    defect-S : Defect d clamp g 2 η
    defect-S xs ys same = ∣∣≤-resp-≈ (+-cong (two xs) (-‿cong (two ys)))
      (pair-defect d′ tω f m′ st x₀ M δ large defect
        (clamp (xs 0)) (clamp (xs 1)) (clamp (ys 0)) (clamp (ys 1))
        (clamp∈ _) (clamp∈ _) (clamp∈ _) (clamp∈ _)
        (λ i i<d → trans (sym (+-cong (+-identityˡ _) refl)) (trans (same i i<d) (+-cong (+-identityˡ _) refl))))
      where
      two : ∀ (zs : ℕ → Point) → (g (zs 0) + g (zs 1)) ≈ (Σ[< 2 ] (λ n → g (zs n)))
      two zs = sym (+-cong (+-identityˡ _) refl)

    c : A
    c = intercept d′ clamp g l u wide fill-S

    w : Point
    w = slope d′ clamp g l u wide fill-S

    E : A
    E = boxBound d′ clamp g l u wide fill-S η

    affine-S : ∀ y → ∣ g y - (c + (Σ[< d ] (λ i → w i * clamp y i))) ∣ ≤ E
    affine-S y = box-stable d′ clamp g l u wide fill-S arch η defect-S bounded
      (λ z _ → bound (clamp z) (clamp∈ z)) y (clamp∈ y)

    δ≥0 : 0# ≤ δ
    δ≥0 = 0≤δ d′ tω f m′ st x₀ M δ large defect l (inside l (λ i i<d → mk∈ ≤-refl (<⇒≤ (wide i i<d))))

    Φ : D → A
    Φ x = Σ[< d ] (λ i → w i * tω x i)

    h : D → A
    h x = f x - Φ x

    K : A
    K = δ + (E + E)

    -- One step of a chain.
    small-step : ∀ x x′ → Near d tω (λ i → u i - l i) x x′ → ∣ h x - h x′ ∣ ≤ K
    small-step x x′ near =
      ∣∣≤-resp-≈ (sym split)
        (∣+∣≤ swapped (∣+∣≤ (affine-S c₁) (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ _)) (affine-S c₂))))
      where
      -- c₂ − c₁ = tω x′ − tω x.
      c₁ c₂ : Point
      c₁ i = ((l i + u i) + (tω x i - tω x′ i)) * 1/[1+ 1 ]
      c₂ i = ((l i + u i) + (tω x′ i - tω x i)) * 1/[1+ 1 ]

      flip : ∀ s t → (- (s - t)) ≈ (t - s)
      flip = solve 2 (λ s t → :- (s :- t) := t :- s) refl

      c₁∈ : Box c₁
      c₁∈ i i<d = centred (∣∣≤-lower (near i i<d)) (∣∣≤-upper (near i i<d))

      c₂∈ : Box c₂
      c₂∈ i i<d = centred (≤-respˡ-≈ (flip (tω x i) (tω x′ i)) (∣∣≤-upper (near i i<d)))
                          (≤-respˡ-≈ (sym (flip (tω x′ i) (tω x i))) (∣∣≤-lower (near i i<d)))

      equal : ∀ i → i <ℕ d → (clamp c₂ i + tω x i) ≈ (clamp c₁ i + tω x′ i)
      equal i i<d = trans (+-cong (anyClamp-fix d′ tω f m′ st c₂ c₂∈ i i<d) refl)
        (trans (+-comm _ _) (trans (balance (tω x i) (tω x′ i) (l i + u i))
        (trans (+-comm _ _) (+-cong (sym (anyClamp-fix d′ tω f m′ st c₁ c₁∈ i i<d)) refl))))

      W₁ W₂ : A
      W₁ = Σ[< d ] (λ i → w i * clamp c₁ i)
      W₂ = Σ[< d ] (λ i → w i * clamp c₂ i)

      sums : (W₂ + Φ x) ≈ (W₁ + Φ x′)
      sums = trans (sym (Σ-+ (λ i → w i * clamp c₂ i) (λ i → w i * tω x i) d))
        (trans (Σ-cong< d (λ i i<d → trans (sym (distribˡ _ _ _))
                  (trans (*-cong refl (equal i i<d)) (distribˡ _ _ _))))
               (Σ-+ (λ i → w i * clamp c₁ i) (λ i → w i * tω x′ i) d))

      swapped : ∣ (g c₂ + f x) - (g c₁ + f x′) ∣ ≤ δ
      swapped = exchange d′ tω f m′ st x₀ M δ large defect (clamp c₂) (clamp c₁) x x′
        (inside _ (clamp∈ c₂)) (inside _ (clamp∈ c₁)) equal

      split : (h x - h x′) ≈ (((g c₂ + f x) - (g c₁ + f x′)) +
                              ((g c₁ - (c + W₁)) + (- (g c₂ - (c + W₂)))))
      split = trans (sym (+-identityʳ _))
              (trans (+-cong refl (sym zero-sum))
              (solve 9 (λ fx fx′ p p′ s₁ s₂ c w₁ w₂ →
                          ((fx :- p) :- (fx′ :- p′)) :+ ((w₂ :+ p) :- (w₁ :+ p′)) :=
                          ((s₂ :+ fx) :- (s₁ :+ fx′)) :+ ((s₁ :- (c :+ w₁)) :+ (:- (s₂ :- (c :+ w₂)))))
                     refl (f x) (f x′) (Φ x) (Φ x′) (g c₁) (g c₂) c W₁ W₂))
        where
        zero-sum : ((W₂ + Φ x) - (W₁ + Φ x′)) ≈ 0#
        zero-sum = trans (+-cong sums refl) (-‿inverseʳ _)

    0≤K : 0# ≤ K
    0≤K = 0≤+0≤ δ≥0 (0≤+0≤ 0≤E 0≤E)
      where
      0≤E : 0# ≤ E
      0≤E = ≤-trans (0≤∣x∣ _) (affine-S l)

    along : ∀ {x x′} (chain : Star (Near d tω (λ i → u i - l i)) x x′) →
            ∣ h x - h x′ ∣ ≤ (fromℕ (steps chain) * K)
    along {x} ε = ≤-respˡ-≈ (sym (trans (∣∣-cong (-‿inverseʳ _)) (0≤⇒∣x∣≈x ≤-refl)))
      (≤-respʳ-≈ (sym (trans (*-cong fromℕ-zero refl) (zeroˡ _))) ≤-refl)
    along {x} {x′} (_◅_ {j = y} near chain) =
      ≤-respʳ-≈ (sym (trans (distribʳ _ _ _) (+-cong (*-identityˡ K) refl)))
        (∣∣≤-resp-≈ (solve 3 (λ p q r → (p :- q) :+ (q :- r) := p :- r) refl (h x) (h y) (h x′))
          (∣+∣≤ (small-step x y near) (along chain)))

    k : ℕ
    k = (4 ℕ.* d′ ℕ.+ 2) ℕ.* m ℕ.+ 1

    K-count : K ≈ (fromℕ k * δ)
    K-count = sym (trans (*-cong expand refl)
      (trans (solve 2 (λ n h → (con (+ 1) :+ (n :+ n)) :* h := h :+ (n :* h :+ n :* h)) refl (fromℕ n) δ)
             (+-cong refl (+-cong E-value E-value))))
      where
      n : ℕ
      n = (2 ℕ.* d′ ℕ.+ 1) ℕ.* m

      reflexive≈ : ∀ {s t} → s ≡ t → s ≈ t
      reflexive≈ ≡.refl = refl

      expand : fromℕ k ≈ (1# + (fromℕ n + fromℕ n))
      expand = trans (reflexive≈ (≡.cong fromℕ (Count.step d′ m))) (+-cong refl (fromℕ-+ n n))

      E-value : (fromℕ n * δ) ≈ E
      E-value = trans (*-cong (fromℕ-* (2 ℕ.* d′ ℕ.+ 1) m) refl) (*-assoc _ _ _)

    total : (fromℕ J * K) ≈ oneMoreEps d′ m′ J δ
    total = trans (*-cong refl K-count)
      (trans (sym (*-assoc _ _ _)) (*-cong (sym (fromℕ-* J k)) refl))

    a₀ : A
    a₀ = f x₀ - Φ x₀

    near-affine : ∀ x → ∣ residual d tω f a₀ w x ∣ ≤ oneMoreEps d′ m′ J δ
    near-affine x = ∣∣≤-resp-≈
      (solve 4 (λ p s q t → (p :- s) :- (q :- t) := p :- ((q :- t) :+ s)) refl (f x) (Φ x) (f x₀) (Φ x₀))
      (≤-trans (along (joined x))
        (≤-respʳ-≈ total (*-mono-≤-nonneg 0≤K (fromℕ-mono-≤ (short x)))))

  -- The two bounds with their coefficients named.
  box-affine : Closeness (suc d′) (anyClamp l u) (anySum d′ tω f m′ st)
    (anySum d′ tω f m′ st l - (Σ[< suc d′ ] (λ i → anySlope d′ tω f m′ st i * l i)))
    (anySlope d′ tω f m′ st) (fromℕ (2 ℕ.* d′ ℕ.+ 1) * (fromℕ (suc m′) * δ))
  box-affine = record { at-datum = affine-S }

  near-affine-at : Closeness (suc d′) tω f
    (f x₀ - (Σ[< suc d′ ] (λ i → anySlope d′ tω f m′ st i * tω x₀ i)))
    (anySlope d′ tω f m′ st) (oneMoreEps d′ m′ J δ)
  near-affine-at = record { at-datum = near-affine }

  nearly-affine : NearlyAffine d tω f (oneMoreEps d′ m′ J δ)
  nearly-affine = a₀ , w , near-affine

module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Point) (f : D → A) (m′ : ℕ)
         {l u l₀ u₀ : Point} (st : Steady d′ tω f m′ l u l₀ u₀)
         (x₀ : D) (joined : JoinedTo d′ tω f m′ l u x₀) where

  one-more-stable : OneMoreStable d′ tω f m′ st x₀ joined
  one-more-stable arch M J δ bnds = nearly-affine d′ tω f m′ st x₀ joined arch M J δ bnds

  one-more-every-size : OneMoreEverySize d′ tω f m′ st x₀ joined
  one-more-every-size arch M J δ bnds =
    affine-defect (suc d′) tω f (oneMoreEps d′ m′ J δ) (one-more-stable arch M J δ bnds)

------------------------------------------------------------------------
-- The bound on the points for any copy t′, r′ of the embedding anyClamp
-- and the sum anySum, with the intercept and slope of
-- UAT.Pairs.StableStatements: the form in which a problem whose data are
-- the points asks for it (Stats.Pairs.AnySize).

module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Point) (f : D → A) (m′ : ℕ)
         {l u l₀ u₀ : Point} (st : Steady d′ tω f m′ l u l₀ u₀)
         (x₀ : D) (joined : JoinedTo d′ tω f m′ l u x₀)
         (arch : IsArchimedean) (M J : ℕ) (δ : A) (bnds : Bounds d′ tω f m′ st x₀ joined M J δ)
         (t′ : Point → Point) (r′ : Point → A)
         (l<u : ∀ i → i <ℕ suc d′ → l i < u i) (fill : Filled d′ t′ r′ l u)
         (id : ∀ y → Filled.section fill y ≡ y)
         (embeds : ∀ y i → i <ℕ suc d′ → t′ y i ≈ anyClamp l u y i)
         (sums : ∀ y → r′ y ≈ anySum d′ tω f m′ st y) where

  private
    at-section : ∀ y → r′ (Filled.section fill y) ≈ anySum d′ tω f m′ st y
    at-section y = ≡.subst (λ z → r′ z ≈ anySum d′ tω f m′ st y) (≡.sym (id y)) (sums y)

  copy-slope : ∀ i → i <ℕ suc d′ → slope d′ t′ r′ l u l<u fill i ≈ anySlope d′ tω f m′ st i
  copy-slope i i<d =
    trans (slope-inverse d′ t′ r′ l u l<u fill i i<d v inverse)
      (trans (*-cong refl (+-cong (at-section (put l i (u i))) (-‿cong (at-section l))))
        (sym (anySlope-value d′ tω f m′ st i i<d v inverse)))
    where
    apart = width#0 d′ t′ r′ l u l<u fill i i<d
    v : A
    v = (u i - l i) ⁻¹[ apart ]
    inverse : ((u i - l i) * v) ≈ 1#
    inverse = trans (*-comm _ _) (⁻¹-inverseˡ apart)

  copy-affine : Closeness (suc d′) t′ r′ (intercept d′ t′ r′ l u l<u fill) (slope d′ t′ r′ l u l<u fill)
                  (fromℕ (2 ℕ.* d′ ℕ.+ 1) * (fromℕ (suc m′) * δ))
  copy-affine = record
    { at-datum = λ y → ∣∣≤-resp-≈
        (sym (+-cong (sums y) (-‿cong (+-cong
          (+-cong (at-section l) (-‿cong (Σ-cong< (suc d′) (λ i i<d → *-cong (copy-slope i i<d) refl))))
          (Σ-cong< (suc d′) (λ i i<d → *-cong (copy-slope i i<d) (embeds y i i<d)))))))
        (Closeness.at-datum (box-affine d′ tω f m′ st x₀ joined arch M J δ bnds) y)
    }
