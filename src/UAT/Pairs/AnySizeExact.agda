{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A defect of 0 at one size M ≥ m + 1 is a defect of 0 at every size
-- (UAT.Pairs.AnySizeStatements).
--
--   one-more-exact  OneMoreExact
--
-- Route.  With δ = 0 the tuple sums S obey Cauchy's equation on the inner
-- box exactly (UAT.Pairs.AnySizeExchange).  By halving, 2ᵏ values of S
-- sum to 2ᵏ times S at the mean; fewer points are padded with the lower
-- corner.  Each f x is f x₀ plus differences of S along its chain.  No
-- bound on S is needed, and the Archimedean property is not used.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.AnySizeExact
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Properties using (length-++; length-map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; map⁺)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; z≤n; s≤s) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Function.Bundles using (module Equivalence)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ-syntax)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-zero; fromℕ-+)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-lower; ∣∣≤-upper; ∣∣≤⇔; ∣∣≤-resp-≈; 0≤⇒∣x∣≈x; ∣∣-cong)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; +-mono-≤-≤)
open import Data.Real.Abstract.Lattice.Properties L using (x≤y⇒x⊔y≈y; x≤y⇒x⊓y≈x; ⊔-lub)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-split; Σ-const)

open import UAT.Base F L using (Point; _∈ᴮ[_,_])
open import UAT.Pairs.Connected F L using (Near)
open import UAT.Pairs.StableStatements F L using (Defect)
open import UAT.Pairs.StableChain F L using (centred; balance; ½; 2½; halve)
open import UAT.Pairs.TuplesStable F L using (tuple-value; sum; nth; sum-++; sum-nth)
open import UAT.Pairs.AnySizeStatements F L
open import UAT.Pairs.AnySizeExchange F L using (exchange; pair-defect)

open IsPseudoOrderedLattice L using (x≤x⊔y; x⊓y≤y; ⊔-cong)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  -- 2ᵏ.
  pow : ℕ → ℕ
  pow zero    = 1
  pow (suc k) = pow k ℕ.+ pow k

  pow-pos : ∀ k → Σ[ p ∈ ℕ ] (pow k ≡ suc p)
  pow-pos zero    = 0 , ≡.refl
  pow-pos (suc k) = let p , eq = pow-pos k in p ℕ.+ suc p , ≡.cong₂ ℕ._+_ eq eq

  ≤-pow : ∀ n → n ≤ℕ pow n
  ≤-pow zero    = z≤n
  ≤-pow (suc n) = ℕP.+-mono-≤ (let p , eq = pow-pos n in ≡.subst (1 ≤ℕ_) (≡.sym eq) (s≤s z≤n)) (≤-pow n)

  cancel-pow : ∀ k s t → (fromℕ (pow k) * s) ≈ (fromℕ (pow k) * t) → s ≈ t
  cancel-pow k s t eq = trans (sym (undo s)) (trans (*-cong refl scaled) (undo t))
    where
    p : ℕ
    p = proj₁ (pow-pos k)

    scaled : (fromℕ (suc p) * s) ≈ (fromℕ (suc p) * t)
    scaled = ≡.subst (λ n → (fromℕ n * s) ≈ (fromℕ n * t)) (proj₂ (pow-pos k)) eq

    undo : ∀ v → (1/[1+ p ] * (fromℕ (suc p) * v)) ≈ v
    undo v = trans (sym (*-assoc _ _ _))
      (trans (*-cong (trans (*-comm _ _) (1/[1+]-inverse p)) refl) (*-identityˡ v))

  halves : ∀ s t → (s + s) ≈ (t + t) → s ≈ t
  halves s t eq = cancel-pow 1 s t (trans (two s) (trans eq (sym (two t))))
    where
    two : ∀ v → (fromℕ 2 * v) ≈ (v + v)
    two v = trans (*-cong (+-cong refl (trans (+-cong refl fromℕ-zero) (+-identityʳ 1#))) refl)
      (solve 1 (λ v → (con (+ 1) :+ con (+ 1)) :* v := v :+ v) refl v)

  close⇒≈ : ∀ {s t c} → c ≈ 0# → ∣ s - t ∣ ≤ c → s ≈ t
  close⇒≈ {s} {t} c≈0 h =
    trans (solve 2 (λ s t → s := (s :- t) :+ t) refl s t) (trans (+-cong zero-difference refl) (+-identityˡ t))
    where
    h₀ : ∣ s - t ∣ ≤ 0#
    h₀ = ≤-respʳ-≈ c≈0 h

    zero-difference : (s - t) ≈ 0#
    zero-difference = ≤-antisym (∣∣≤-lower h₀)
      (≤-respˡ-≈ (solve 0 (:- con (+ 0) := con (+ 0)) refl) (proj₁ (Equivalence.to ∣∣≤⇔ h₀)))

  sum-map : ∀ {e e′} {B : Set e} {C : Set e′} (g : C → A) (h : B → C) zs →
            sum g (map h zs) ≈ sum (λ z → g (h z)) zs
  sum-map g h []       = refl
  sum-map g h (z ∷ zs) = +-cong refl (sum-map g h zs)

  -- A sequence of n points, followed by one point for ever.
  glue : ℕ → (ℕ → Point) → Point → ℕ → Point
  glue zero    zs z j       = z
  glue (suc n) zs z zero    = zs 0
  glue (suc n) zs z (suc j) = glue n (λ i → zs (suc i)) z j

  glue-below : ∀ n zs z j → j <ℕ n → glue n zs z j ≡ zs j
  glue-below (suc n) zs z zero    _         = ≡.refl
  glue-below (suc n) zs z (suc j) (s≤s j<n) = glue-below n (λ i → zs (suc i)) z j j<n

  glue-above : ∀ n zs z j → glue n zs z (n ℕ.+ j) ≡ z
  glue-above zero    zs z j = ≡.refl
  glue-above (suc n) zs z j = glue-above n (λ i → zs (suc i)) z j

  glue-all : ∀ {p} (P : Point → Set p) n zs z → (∀ j → P (zs j)) → P z → ∀ j → P (glue n zs z j)
  glue-all P zero    zs z ps pz j       = pz
  glue-all P (suc n) zs z ps pz zero    = ps 0
  glue-all P (suc n) zs z ps pz (suc j) = glue-all P n (λ i → zs (suc i)) z (λ i → ps (suc i)) pz j

  nth-all : ∀ {p} {P : Point → Set p} z zs → P z → All P zs → ∀ j → P (nth z zs j)
  nth-all z []       pz []       j       = pz
  nth-all z (y ∷ zs) pz (p ∷ ps) zero    = p
  nth-all z (y ∷ zs) pz (p ∷ ps) (suc j) = nth-all z zs pz ps j

  -- The sum over the first pow k terms, with the rest of the sum.
  Σ-glue : ∀ (g : Point → A) n zs z r →
           (Σ[< n ℕ.+ r ] (λ j → g (glue n zs z j))) ≈ ((Σ[< n ] (λ j → g (zs j))) + (fromℕ r * g z))
  Σ-glue g n zs z r = trans (Σ-split (λ j → g (glue n zs z j)) n r)
    (+-cong (Σ-cong< n (λ j j<n → reflexive≈ (≡.cong g (glue-below n zs z j j<n))))
            (trans (Σ-cong< r (λ j _ → reflexive≈ (≡.cong g (glue-above n zs z j)))) (Σ-const r (g z))))
    where
    reflexive≈ : ∀ {s t} → s ≡ t → s ≈ t
    reflexive≈ ≡.refl = refl

module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Point) (f : D → A) (m′ : ℕ)
         {l u l₀ u₀ : Point} (st : Steady d′ tω f m′ l u l₀ u₀)
         (x₀ : D) (joined : JoinedTo d′ tω f m′ l u x₀)
         (M : ℕ) (large : suc (suc m′) ≤ℕ M) (defect : Defect (suc d′) tω f M 0#) where

  open Steady st

  private
    d m : ℕ
    d = suc d′
    m = suc m′

    Box : Point → Set ℓ₃
    Box z = _∈ᴮ[_,_] {d} z l u

    S : Point → A
    S z = tuple-value f (section z)

    l∈ : Box l
    l∈ i i<d = mk∈ ≤-refl (<⇒≤ (wide i i<d))

    pair-exact : ∀ z₁ z₂ z₁′ z₂′ → Box z₁ → Box z₂ → Box z₁′ → Box z₂′ →
                 (∀ i → i <ℕ d → (z₁ i + z₂ i) ≈ (z₁′ i + z₂′ i)) → (S z₁ + S z₂) ≈ (S z₁′ + S z₂′)
    pair-exact z₁ z₂ z₁′ z₂′ p q r s same =
      close⇒≈ (zeroʳ _) (pair-defect d′ tω f m′ st x₀ M 0# large defect z₁ z₂ z₁′ z₂′ p q r s same)

    -- The mean of 2ᵏ points, by halving.
    mean : ℕ → (ℕ → Point) → Point
    mean zero    zs   = zs 0
    mean (suc k) zs i = (mean k zs i + mean k (λ j → zs (pow k ℕ.+ j)) i) * ½

    mean∈ : ∀ k zs → (∀ j → Box (zs j)) → Box (mean k zs)
    mean∈ zero    zs zs∈     = zs∈ 0
    mean∈ (suc k) zs zs∈ i i<d = mk∈
      (≤-respˡ-≈ (halve _) (*-mono-≤-nonneg (0≤1/[1+] 1) (+-mono-≤-≤ (_∈[_,_].lo a∈) (_∈[_,_].lo b∈))))
      (≤-respʳ-≈ (halve _) (*-mono-≤-nonneg (0≤1/[1+] 1) (+-mono-≤-≤ (_∈[_,_].hi a∈) (_∈[_,_].hi b∈))))
      where
      a∈ = mean∈ k zs zs∈ i i<d
      b∈ = mean∈ k (λ j → zs (pow k ℕ.+ j)) (λ j → zs∈ _) i i<d

    unit : ∀ v → (fromℕ 1 * v) ≈ (0# + v)
    unit v = trans (*-cong (trans (+-cong refl fromℕ-zero) (+-identityʳ 1#)) refl)
                   (trans (*-identityˡ v) (sym (+-identityˡ v)))

    mean-sum : ∀ k zs i → (fromℕ (pow k) * mean k zs i) ≈ (Σ[< pow k ] (λ j → zs j i))
    mean-sum zero    zs i = unit _
    mean-sum (suc k) zs i =
      trans (*-cong (fromℕ-+ (pow k) (pow k)) refl)
      (trans (solve 4 (λ n a b h → (n :+ n) :* ((a :+ b) :* h) := (n :* a :+ n :* b) :* (h :+ h)) refl
                    (fromℕ (pow k)) (mean k zs i) (mean k (λ j → zs (pow k ℕ.+ j)) i) ½)
      (trans (*-cong refl 2½)
      (trans (*-identityʳ _)
      (trans (+-cong (mean-sum k zs i) (mean-sum k (λ j → zs (pow k ℕ.+ j)) i))
             (sym (Σ-split (λ j → zs j i) (pow k) (pow k)))))))

    -- Cauchy's halving: 2ᵏ values of S sum to 2ᵏ times S at the mean.
    dyadic : ∀ k zs → (∀ j → Box (zs j)) → (Σ[< pow k ] (λ j → S (zs j))) ≈ (fromℕ (pow k) * S (mean k zs))
    dyadic zero    zs zs∈ = sym (unit _)
    dyadic (suc k) zs zs∈ =
      trans (Σ-split (λ j → S (zs j)) (pow k) (pow k))
      (trans (+-cong (dyadic k zs zs∈) (dyadic k zs′ (λ j → zs∈ _)))
      (trans (sym (distribˡ _ _ _))
      (trans (*-cong refl (pair-exact (mean k zs) (mean k zs′) μ μ (mean∈ k zs zs∈) (mean∈ k zs′ (λ j → zs∈ _))
                            μ∈ μ∈ (λ i _ → sym (double i))))
      (trans (distribˡ _ _ _)
      (trans (sym (distribʳ _ _ _)) (*-cong (sym (fromℕ-+ (pow k) (pow k))) refl))))))
      where
      zs′ : ℕ → Point
      zs′ j = zs (pow k ℕ.+ j)

      μ : Point
      μ = mean (suc k) zs

      μ∈ : Box μ
      μ∈ = mean∈ (suc k) zs zs∈

      double : ∀ i → (μ i + μ i) ≈ (mean k zs i + mean k zs′ i)
      double i = trans (solve 2 (λ s h → s :* h :+ s :* h := s :* (h :+ h)) refl (mean k zs i + mean k zs′ i) ½)
                       (trans (*-cong refl 2½) (*-identityʳ _))

    -- Equal sums of n points give equal sums of S.  Both are filled up
    -- to 2ⁿ points with the lower corner.
    jensen : ∀ n (zs ws : ℕ → Point) → (∀ j → Box (zs j)) → (∀ j → Box (ws j)) →
             (∀ i → i <ℕ d → (Σ[< n ] (λ j → zs j i)) ≈ (Σ[< n ] (λ j → ws j i))) →
             (Σ[< n ] (λ j → S (zs j))) ≈ (Σ[< n ] (λ j → S (ws j)))
    jensen n zs ws zs∈ ws∈ same =
      trans (solve 2 (λ s c → s := (s :+ c) :- c) refl _ (fromℕ r * S l))
      (trans (+-cong filled refl) (sym (solve 2 (λ s c → s := (s :+ c) :- c) refl _ (fromℕ r * S l))))
      where
      r : ℕ
      r = pow n ∸ n

      size : n ℕ.+ r ≡ pow n
      size = ℕP.m+[n∸m]≡n (≤-pow n)

      total : ∀ (g : Point → A) vs → (Σ[< pow n ] (λ j → g (glue n vs l j))) ≈
              ((Σ[< n ] (λ j → g (vs j))) + (fromℕ r * g l))
      total g vs = ≡.subst (λ k → (Σ[< k ] (λ j → g (glue n vs l j))) ≈ ((Σ[< n ] (λ j → g (vs j))) + (fromℕ r * g l)))
                           size (Σ-glue g n vs l r)

      Z W : ℕ → Point
      Z = glue n zs l
      W = glue n ws l

      Z∈ : ∀ j → Box (Z j)
      Z∈ = glue-all Box n zs l zs∈ l∈

      W∈ : ∀ j → Box (W j)
      W∈ = glue-all Box n ws l ws∈ l∈

      means : ∀ i → i <ℕ d → mean n Z i ≈ mean n W i
      means i i<d = cancel-pow n _ _
        (trans (mean-sum n Z i)
        (trans (total (λ z → z i) zs)
        (trans (+-cong (same i i<d) refl)
        (trans (sym (total (λ z → z i) ws)) (sym (mean-sum n W i))))))

      at-means : S (mean n Z) ≈ S (mean n W)
      at-means = halves _ _ (pair-exact (mean n Z) (mean n Z) (mean n W) (mean n W)
        (mean∈ n Z Z∈) (mean∈ n Z Z∈) (mean∈ n W W∈) (mean∈ n W W∈)
        (λ i i<d → +-cong (means i i<d) (means i i<d)))

      filled : ((Σ[< n ] (λ j → S (zs j))) + (fromℕ r * S l)) ≈ ((Σ[< n ] (λ j → S (ws j))) + (fromℕ r * S l))
      filled = trans (sym (total S zs))
        (trans (dyadic n Z Z∈)
        (trans (*-cong refl at-means)
        (trans (sym (dyadic n W W∈)) (total S ws))))

    jensen-list : ∀ zs ws → All Box zs → All Box ws → length zs ≡ length ws →
                  (∀ i → i <ℕ d → sum (λ z → z i) zs ≈ sum (λ z → z i) ws) → sum S zs ≈ sum S ws
    jensen-list zs ws zs∈ ws∈ len same =
      trans (sym (sum-nth S l zs n ≡.refl))
      (trans (jensen n (nth l zs) (nth l ws) (nth-all l zs l∈ zs∈) (nth-all l ws l∈ ws∈)
               (λ i i<d → trans (sum-nth (λ z → z i) l zs n ≡.refl)
                          (trans (same i i<d) (sym (sum-nth (λ z → z i) l ws n (≡.sym len))))))
             (sum-nth S l ws n (≡.sym len)))
      where
      n : ℕ
      n = length zs

    Moves : Set a
    Moves = List (Point × Point)

    BothIn : Point × Point → Set ℓ₃
    BothIn p = Box (proj₁ p) × Box (proj₂ p)

    -- The sums of g over the first and the second points.
    ⁺Σ ⁻Σ : (Point → A) → Moves → A
    ⁺Σ g = sum (λ p → g (proj₁ p))
    ⁻Σ g = sum (λ p → g (proj₂ p))

    -- s is c, moved along ps: in the values of S and in the embeddings.
    record Along (s c : A) (t c′ : ℕ → A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
      field
        ps    : Moves
        ps∈   : All BothIn ps
        value : (s + ⁻Σ S ps) ≈ (c + ⁺Σ S ps)
        pools : ∀ i → i <ℕ d → (t i + ⁻Σ (λ z → z i) ps) ≈ (c′ i + ⁺Σ (λ z → z i) ps)

    Rep : D → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃)
    Rep x = Along (f x) (f x₀) (tω x) (tω x₀)

    clamp : Point → Point
    clamp y i = l i ⊔ (y i ⊓ u i)

    clamp∈ : ∀ y → Box (clamp y)
    clamp∈ y i i<d = mk∈ (x≤x⊔y _ _) (⊔-lub (<⇒≤ (wide i i<d)) (x⊓y≤y _ _))

    clamp-fix : ∀ y → Box y → ∀ i → i <ℕ d → clamp y i ≈ y i
    clamp-fix y y∈ i i<d =
      trans (⊔-cong refl (x≤y⇒x⊓y≈x (_∈[_,_].hi (y∈ i i<d)))) (x≤y⇒x⊔y≈y (_∈[_,_].lo (y∈ i i<d)))

    one-step : ∀ x y → Near d tω (λ i → u i - l i) x y → Rep y → Rep x
    one-step x y near rep = record
      { ps    = (a₁ , a₂) ∷ ps
      ; ps∈   = (clamp∈ c₁ , clamp∈ c₂) ∷ ps∈
      ; value = moved-on (f x) (f y) (f x₀) (S a₁) (S a₂) (⁺Σ S ps) (⁻Σ S ps)
                  (trans (+-comm _ _) (trans swapped (+-comm _ _))) value
      ; pools = λ i i<d → moved-on (tω x i) (tω y i) (tω x₀ i) (a₁ i) (a₂ i) _ _
                  (trans (+-comm _ _) (trans (equal i i<d) (+-comm _ _))) (pools i i<d)
      }
      where
      open Along rep

      -- c₂ − c₁ = tω y − tω x.
      c₁ c₂ a₁ a₂ : Point
      c₁ i = ((l i + u i) + (tω x i - tω y i)) * ½
      c₂ i = ((l i + u i) + (tω y i - tω x i)) * ½
      a₁ = clamp c₁
      a₂ = clamp c₂

      flip : ∀ s t → (- (s - t)) ≈ (t - s)
      flip = solve 2 (λ s t → :- (s :- t) := t :- s) refl

      c₁∈ : Box c₁
      c₁∈ i i<d = centred (∣∣≤-lower (near i i<d)) (∣∣≤-upper (near i i<d))

      c₂∈ : Box c₂
      c₂∈ i i<d = centred (≤-respˡ-≈ (flip (tω x i) (tω y i)) (∣∣≤-upper (near i i<d)))
                          (≤-respˡ-≈ (sym (flip (tω y i) (tω x i))) (∣∣≤-lower (near i i<d)))

      equal : ∀ i → i <ℕ d → (a₂ i + tω x i) ≈ (a₁ i + tω y i)
      equal i i<d = trans (+-cong (clamp-fix c₂ c₂∈ i i<d) refl)
        (trans (+-comm _ _) (trans (balance (tω x i) (tω y i) (l i + u i))
        (trans (+-comm _ _) (+-cong (sym (clamp-fix c₁ c₁∈ i i<d)) refl))))

      swapped : (S a₂ + f x) ≈ (S a₁ + f y)
      swapped = close⇒≈ refl (exchange d′ tω f m′ st x₀ M 0# large defect a₂ a₁ x y
        (inside _ (clamp∈ c₂)) (inside _ (clamp∈ c₁)) equal)

      moved-on : ∀ s t c p q P Q → (s + q) ≈ (t + p) → (t + Q) ≈ (c + P) → (s + (q + Q)) ≈ (c + (p + P))
      moved-on s t c p q P Q first rest =
        trans (sym (+-assoc _ _ _))
        (trans (+-cong first refl)
        (trans (solve 3 (λ t p Q → (t :+ p) :+ Q := (t :+ Q) :+ p) refl t p Q)
        (trans (+-cong rest refl)
               (solve 3 (λ c P p → (c :+ P) :+ p := c :+ (p :+ P)) refl c P p))))

    along : ∀ {x} → Star (Near d tω (λ i → u i - l i)) x x₀ → Rep x
    along ε = record { ps = [] ; ps∈ = [] ; value = refl ; pools = λ _ _ → refl }
    along {x} (_◅_ {j = y} near chain) = one-step x y near (along chain)

    many : ∀ (xs : ℕ → D) N → Along (Σ[< N ] (λ n → f (xs n))) (Σ[< N ] (λ _ → f x₀))
                                    (λ i → Σ[< N ] (λ n → tω (xs n) i)) (λ i → Σ[< N ] (λ _ → tω x₀ i))
    many xs zero    = record { ps = [] ; ps∈ = [] ; value = refl ; pools = λ _ _ → refl }
    many xs (suc N) = record
      { ps    = P.ps ++ Q.ps
      ; ps∈   = ++⁺ P.ps∈ Q.ps∈
      ; value = added _ _ (sum-++ (λ p → S (proj₂ p)) P.ps Q.ps) (sum-++ (λ p → S (proj₁ p)) P.ps Q.ps)
                  P.value Q.value
      ; pools = λ i i<d → added _ _ (sum-++ (λ p → proj₂ p i) P.ps Q.ps) (sum-++ (λ p → proj₁ p i) P.ps Q.ps)
                  (P.pools i i<d) (Q.pools i i<d)
      }
      where
      module P = Along (many xs N)
      module Q = Along (along (joined (xs N)))

      added : ∀ {s s′ c c′ p q p′ q′} Q₊ P₊ → Q₊ ≈ (q + q′) → P₊ ≈ (p + p′) →
              (s + q) ≈ (c + p) → (s′ + q′) ≈ (c′ + p′) → ((s + s′) + Q₊) ≈ ((c + c′) + P₊)
      added {s} {s′} {c} {c′} {p} {q} {p′} {q′} _ _ eq ep e₁ e₂ =
        trans (+-cong refl eq)
        (trans (solve 4 (λ s t q r → (s :+ t) :+ (q :+ r) := (s :+ q) :+ (t :+ r)) refl s s′ q q′)
        (trans (+-cong e₁ e₂)
        (trans (solve 4 (λ c d p r → (c :+ p) :+ (d :+ r) := (c :+ d) :+ (p :+ r)) refl c c′ p p′)
               (+-cong refl (sym ep)))))

  one-more-exact-at : ∀ N → Defect d tω f N 0#
  one-more-exact-at N xs ys same =
    ≤-respˡ-≈ (sym (trans (∣∣-cong (trans (+-cong values refl) (-‿inverseʳ _))) (0≤⇒∣x∣≈x ≤-refl))) ≤-refl
    where
    module X = Along (many xs N)
    module Y = Along (many ys N)

    zs ws : List Point
    zs = map proj₁ X.ps ++ map proj₂ Y.ps
    ws = map proj₁ Y.ps ++ map proj₂ X.ps

    split : ∀ (g : Point → A) (ps qs : Moves) → sum g (map proj₁ ps ++ map proj₂ qs) ≈ (⁺Σ g ps + ⁻Σ g qs)
    split g ps qs = trans (sum-++ g (map proj₁ ps) (map proj₂ qs))
                          (+-cong (sum-map g proj₁ ps) (sum-map g proj₂ qs))

    size : ∀ (ps qs : Moves) → length (map proj₁ ps ++ map proj₂ qs) ≡ length ps ℕ.+ length qs
    size ps qs = ≡.trans (length-++ (map proj₁ ps)) (≡.cong₂ ℕ._+_ (length-map proj₁ ps) (length-map proj₂ qs))

    -- From s + q = c + p and t + q′ = c + p′, s = t exactly when
    -- p + q′ = p′ + q.
    crossed : ∀ {s t c p q p′ q′} → (s + q) ≈ (c + p) → (t + q′) ≈ (c + p′) → s ≈ t → (p + q′) ≈ (p′ + q)
    crossed {s} {t} {c} {p} {q} {p′} {q′} e₁ e₂ s≈t =
      trans (solve 3 (λ p r c → p :+ r := ((c :+ p) :+ r) :- c) refl p q′ c)
      (trans (+-cong (trans (+-cong (sym e₁) refl)
                     (trans (solve 3 (λ s q r → (s :+ q) :+ r := (s :+ r) :+ q) refl s q q′)
                            (+-cong (trans (+-cong s≈t refl) e₂) refl))) refl)
             (solve 3 (λ c r q → ((c :+ r) :+ q) :- c := r :+ q) refl c p′ q))

    uncrossed : ∀ {s t c p q p′ q′} → (s + q) ≈ (c + p) → (t + q′) ≈ (c + p′) → (p + q′) ≈ (p′ + q) → s ≈ t
    uncrossed {s} {t} {c} {p} {q} {p′} {q′} e₁ e₂ cross =
      trans (solve 3 (λ s q r → s := ((s :+ q) :+ r) :- (q :+ r)) refl s q q′)
      (trans (+-cong (trans (+-cong e₁ refl)
                     (trans (+-assoc _ _ _) (+-cong refl cross))) refl)
      (trans (solve 4 (λ c p q r → (c :+ (p :+ q)) :- (q :+ r) := (c :+ p) :- r) refl c p′ q q′)
      (trans (+-cong (sym e₂) refl) (solve 2 (λ t r → (t :+ r) :- r := t) refl t q′))))

    sums : sum S zs ≈ sum S ws
    sums = jensen-list zs ws
      (++⁺ (map⁺ (All.map proj₁ X.ps∈)) (map⁺ (All.map proj₂ Y.ps∈)))
      (++⁺ (map⁺ (All.map proj₁ Y.ps∈)) (map⁺ (All.map proj₂ X.ps∈)))
      (≡.trans (size X.ps Y.ps) (≡.trans (ℕP.+-comm (length X.ps) (length Y.ps)) (≡.sym (size Y.ps X.ps))))
      (λ i i<d → trans (split (λ z → z i) X.ps Y.ps)
        (trans (crossed (X.pools i i<d) (Y.pools i i<d) (same i i<d)) (sym (split (λ z → z i) Y.ps X.ps))))

    values : (Σ[< N ] (λ n → f (xs n))) ≈ (Σ[< N ] (λ n → f (ys n)))
    values = uncrossed X.value Y.value (trans (sym (split S X.ps Y.ps)) (trans sums (split S Y.ps X.ps)))

module _ {e} {D : Set e} (d′ : ℕ) (tω : D → Point) (f : D → A) (m′ : ℕ)
         {l u l₀ u₀ : Point} (st : Steady d′ tω f m′ l u l₀ u₀)
         (x₀ : D) (joined : JoinedTo d′ tω f m′ l u x₀) where

  one-more-exact : OneMoreExact d′ tω f m′ st x₀ joined
  one-more-exact _ M large defect N = one-more-exact-at d′ tω f m′ st x₀ joined M large defect N
