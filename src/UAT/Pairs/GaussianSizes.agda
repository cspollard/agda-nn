{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The linear-Gaussian model at every size: the proofs of SizeMean,
-- Growth, Reuse and ReuseFair of UAT.Pairs.GaussianStatements.
--
--   size-mean    induction on n, for the data added to any vector a
--   growth       n S ≤ J ≤ (π + n) S as forms (GaussianForms.compare)
--   reuse        (π + N) S′ ≤ (π + M) S, and M² N ≤ N² M for the spread
--   reuse-fair   the spread alone
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.GaussianSizes
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Nat.Properties using (m≤m+n)
open import Data.Product.Base using (_×_; _,_)
open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; subst) renaming (refl to ≡-refl; sym to ≡-sym)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F
  using (fromℕ; fromℕ-zero; 0≤fromℕ; 0<fromℕ-suc; fromℕ-+; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤-≤; *-mono-≤-nonneg; 0≤+0<; 0≤+0≤)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L
  using (Vector; Matrix; Symmetric; Nonnegative; Inverse; form; apply)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (module Means)
open import UAT.Pairs.Floor F L using (0≤*; -1*; total-cong)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ)
open import UAT.Pairs.ScalingCauchy F L using (0≤½)
open import UAT.Pairs.GaussianForms F L
open import UAT.Pairs.GaussianStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  ½ : A
  ½ = 1/[1+ 1 ]

  sq : A → A
  sq x = x * x

  variable
    w w₂ : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- Ring steps

private
  suc-* : ∀ n x → ((1# + n) * x) ≈ (x + (n * x))
  suc-* n x = trans (distribʳ x 1# n) (+-cong (*-identityˡ x) refl)

  suc-sq : ∀ n x → (sq (1# + n) * x) ≈ ((x + (n * x)) + (n * (x + (n * x))))
  suc-sq n x = trans (*-assoc _ _ _) (trans (suc-* n _) (+-cong (suc-* n x) (*-cong refl (suc-* n x))))

  zero-G : ∀ N s t u v → N ≈ 0# → (s + ((N * t) + (((N * N) * u) + (N * v)))) ≈ s
  zero-G N s t u v h = trans (+-cong refl (trans (+-cong (z t) (trans (+-cong
    (trans (*-cong (z N) refl) (zeroˡ u)) (z v)) (+-identityˡ 0#))) (+-identityˡ 0#))) (+-identityʳ s)
    where
    z : ∀ x → (N * x) ≈ 0#
    z x = trans (*-cong h refl) (zeroˡ x)

  open-quad : ∀ s t u v → ((s + t) + (u + v)) ≈ (s + ((t + u) + v))
  open-quad = solve 4 (λ s t u v → (s :+ t) :+ (u :+ v) := s :+ ((t :+ u) :+ v)) refl

  step-id : ∀ n s p q r v →
    ((s + ((p + q) + (r + v))) + ((n * ((p + r) + (q + r))) + (((n * n) * r) + (n * v)))) ≈
    (s + (((p + q) + (n * (p + q))) +
      (((r + (n * r)) + (n * (r + (n * r)))) + (v + (n * v)))))
  step-id = solve 6 (λ n s p q r v →
    (s :+ ((p :+ q) :+ (r :+ v))) :+ ((n :* ((p :+ r) :+ (q :+ r))) :+ (((n :* n) :* r) :+ (n :* v))) :=
    s :+ (((p :+ q) :+ (n :* (p :+ q))) :+
      (((r :+ (n :* r)) :+ (n :* (r :+ (n :* r)))) :+ (v :+ (n :* v))))) refl

------------------------------------------------------------------------
-- SizeMean

module _ {X : Set w} {𝒯 : Set w₂} (truth : Expectation 𝒯) (datum : 𝒯 → Expectation X) (k : ℕ) where

  private
    module 𝐓 = Expectation truth
    module 𝐌 = Means truth

  -- the integrands at one truth: quadratic in one datum
  module At (e : X → Vector k) (U : Usable truth datum k e) (τ : 𝒯) (S : Matrix k) where

    open Expectation (datum τ)
    open Means (datum τ)
    open Usable U

    β : Vector k
    β = bias truth datum k e τ

    okˡ : ∀ c → Ok (λ x → form k S c (e x))
    okˡ c = ok-total k (λ i → ok-total k (λ j → ok-* (c i * S i j) (ok₁ τ j)))

    private
      moveʳ : ∀ x s y → ((x * s) * y) ≈ ((s * y) * x)
      moveʳ = solve 3 (λ x s y → (x :* s) :* y := (s :* y) :* x) refl
      moveᵉ : ∀ x s y → ((x * s) * y) ≈ (s * (x * y))
      moveᵉ = solve 3 (λ x s y → (x :* s) :* y := s :* (x :* y)) refl

      okʳ-term : ∀ (c : Vector k) i j → Ok (λ x → (e x i * S i j) * c j)
      okʳ-term c i j = ok-cong (λ x → sym (moveʳ _ _ _)) (ok-* (S i j * c j) (ok₁ τ i))

      okee-term : ∀ i j → Ok (λ x → (e x i * S i j) * e x j)
      okee-term i j = ok-cong (λ x → sym (moveᵉ _ _ _)) (ok-* (S i j) (ok₂ τ i j))

    okʳ : ∀ c → Ok (λ x → form k S (e x) c)
    okʳ c = ok-total k (λ i → ok-total k (okʳ-term c i))

    okee : Ok (λ x → form k S (e x) (e x))
    okee = ok-total k (λ i → ok-total k (okee-term i))

    private
      expand : ∀ c x → form k S (λ i → c i + e x i) (λ i → c i + e x i) ≈
        ((form k S c c + form k S c (e x)) + (form k S (e x) c + form k S (e x) (e x)))
      expand c x = trans (form-+ˡ k S c (e x) (λ i → c i + e x i))
        (+-cong (form-+ʳ k S c c (e x)) (form-+ʳ k S (e x) c (e x)))

      ok-expanded : ∀ c → Ok (λ x → (form k S c c + form k S c (e x)) +
        (form k S (e x) c + form k S (e x) (e x)))
      ok-expanded c = ok-+ (ok-+ (ok-const _) (okˡ c)) (ok-+ (okʳ c) okee)

    okq : ∀ c → Ok (λ x → form k S (λ i → c i + e x i) (λ i → c i + e x i))
    okq c = ok-cong (λ x → sym (expand c x)) (ok-expanded c)

    meanˡ : ∀ c → mean (λ x → form k S c (e x)) ≈ form k S c β
    meanˡ c = trans (mean-total k (λ i → ok-total k (λ j → ok-* (c i * S i j) (ok₁ τ j))))
      (total-cong k (λ i → trans (mean-total k (λ j → ok-* (c i * S i j) (ok₁ τ j)))
        (total-cong k (λ j → mean-* (c i * S i j) (ok₁ τ j)))))

    meanʳ : ∀ c → mean (λ x → form k S (e x) c) ≈ form k S β c
    meanʳ c = trans (mean-total k (λ i → ok-total k (okʳ-term c i)))
      (total-cong k (λ i → trans (mean-total k (okʳ-term c i)) (total-cong k (λ j → term i j))))
      where
      term : ∀ i j → mean (λ x → (e x i * S i j) * c j) ≈ ((β i * S i j) * c j)
      term i j = trans (mean-cong (okʳ-term c i j) (λ x → moveʳ _ _ _))
        (trans (mean-* (S i j * c j) (ok₁ τ i)) (sym (moveʳ _ _ _)))

    mee : A
    mee = mean (λ x → form k S (e x) (e x))

    mee≈ : mee ≈ total k (λ i → total k (λ j → S i j * mean (λ x → e x i * e x j)))
    mee≈ = trans (mean-total k (λ i → ok-total k (okee-term i)))
      (total-cong k (λ i → trans (mean-total k (okee-term i)) (total-cong k (λ j →
        trans (mean-cong (okee-term i j) (λ x → moveᵉ _ _ _)) (mean-* (S i j) (ok₂ τ i j))))))

    meanq : ∀ c → mean (λ x → form k S (λ i → c i + e x i) (λ i → c i + e x i)) ≈
      ((form k S c c + form k S c β) + (form k S β c + mee))
    meanq c = trans (mean-cong (okq c) (expand c))
      (mean-sum (ok-+ (ok-const _) (okˡ c)) (ok-+ (okʳ c) okee)
        (mean-sum (ok-const _) (okˡ c) (mean-const _) (meanˡ c))
        (mean-sum (okʳ c) okee (meanʳ c) refl))

    v : A
    v = spread truth datum k S e τ

    private
      -β : Vector k
      -β i = - β i

      centre : ∀ x i → (e x i - β i) ≈ (-β i + e x i)
      centre x i = +-comm _ _

      cancels : ∀ i → (-β i + β i) ≈ 0#
      cancels i = -‿inverseˡ (β i)

      v≈mean : v ≈ ((form k S -β -β + form k S -β β) + (form k S β -β + mee))
      v≈mean = trans (mean-cong (ok-cong (λ x → sym (form-cong k S (centre x) (centre x))) (okq -β))
        (λ x → form-cong k S (centre x) (centre x))) (meanq -β)

    okc : Ok (λ x → form k S (λ i → e x i - β i) (λ i → e x i - β i))
    okc = ok-cong (λ x → sym (form-cong k S (centre x) (centre x))) (okq -β)

    second : (v + form k S β β) ≈ mee
    second = trans (+-cong v≈mean refl) (trans (regroup _ _ _ _ _)
      (trans (+-cong (+-cong first refl) other) (trans (+-cong (+-identityˡ _) refl) (+-identityʳ _))))
      where
      regroup : ∀ s t u m r → (((s + t) + (u + m)) + r) ≈ (((s + t) + m) + (u + r))
      regroup = solve 5 (λ s t u m r → ((s :+ t) :+ (u :+ m)) :+ r := ((s :+ t) :+ m) :+ (u :+ r)) refl
      first : (form k S -β -β + form k S -β β) ≈ 0#
      first = trans (sym (form-+ʳ k S -β -β β)) (form-zeroʳ k S -β cancels)
      other : (form k S β -β + form k S β β) ≈ 0#
      other = trans (sym (form-+ʳ k S β -β β)) (form-zeroʳ k S β cancels)

    G : ℕ → Vector k → A
    G n c = form k S c c + ((fromℕ n * (form k S c β + form k S β c)) +
      (((fromℕ n * fromℕ n) * form k S β β) + (fromℕ n * v)))

    -- cons is the extended lambda of average, found by unification
    next : ∀ n c (f : (Fin (suc n) → X) → A) →
      (∀ xs → f xs ≈ form k S (λ i → c i + total (suc n) (λ m → e (xs m) i))
                             (λ i → c i + total (suc n) (λ m → e (xs m) i))) →
      (∀ c′ (g : (Fin n → X) → A) →
        (∀ xs → g xs ≈ form k S (λ i → c′ i + total n (λ m → e (xs m) i))
                               (λ i → c′ i + total n (λ m → e (xs m) i))) →
        average (datum τ) n g ≈ G n c′) →
      (cons : X → (Fin n → X) → Fin (suc n) → X) →
      (∀ x xs i → total (suc n) (λ m → e (cons x xs m) i) ≈ (e x i + total n (λ m → e (xs m) i))) →
      mean (λ x → average (datum τ) n (λ xs → f (cons x xs))) ≈ G (suc n) c
    next n c f h IH cons hc = means
      where
      c′ : X → Vector k
      c′ x i = c i + e x i
      N : A
      N = fromℕ n
      l₁ l₂ H : X → A
      l₁ x = form k S c β + form k S (e x) β
      l₂ x = form k S β c + form k S β (e x)
      rest : A
      rest = ((N * N) * form k S β β) + (N * v)
      H x = form k S (c′ x) (c′ x) + ((N * (l₁ x + l₂ x)) + rest)
      each : ∀ x → average (datum τ) n (λ xs → f (cons x xs)) ≈ G n (c′ x)
      each x = IH (c′ x) _ (λ xs → trans (h _)
        (form-cong k S (λ i → trans (+-cong refl (hc x xs i)) (sym (+-assoc _ _ _)))
          (λ i → trans (+-cong refl (hc x xs i)) (sym (+-assoc _ _ _)))))
      G≈H : ∀ x → G n (c′ x) ≈ H x
      G≈H x = +-cong refl (+-cong (*-cong refl (+-cong (form-+ˡ k S c (e x) β) (form-+ʳ k S β c (e x))))
        refl)
      okl₁ : Ok l₁
      okl₁ = ok-+ (ok-const _) (okʳ β)
      okl₂ : Ok l₂
      okl₂ = ok-+ (ok-const _) (okˡ β)
      okl : Ok (λ x → N * (l₁ x + l₂ x))
      okl = ok-* N (ok-+ okl₁ okl₂)
      okH : Ok H
      okH = ok-+ (okq c) (ok-+ okl (ok-const rest))
      okavg : Ok (λ x → average (datum τ) n (λ xs → f (cons x xs)))
      okavg = ok-cong (λ x → sym (trans (each x) (G≈H x))) okH
      meanH : mean H ≈ (((form k S c c + form k S c β) + (form k S β c + mee)) +
        ((N * ((form k S c β + form k S β β) + (form k S β c + form k S β β))) + rest))
      meanH = mean-sum (okq c) (ok-+ okl (ok-const rest)) (meanq c)
        (mean-sum okl (ok-const rest)
          (mean-scaled N (ok-+ okl₁ okl₂) (mean-sum okl₁ okl₂
            (mean-sum (ok-const _) (okʳ β) (mean-const _) (meanʳ β))
            (mean-sum (ok-const _) (okˡ β) (mean-const _) (meanˡ β))))
          (mean-const rest))
      finish : (((form k S c c + form k S c β) + (form k S β c + mee)) +
          ((N * ((form k S c β + form k S β β) + (form k S β c + form k S β β))) + rest)) ≈
        G (suc n) c
      finish = trans (+-cong (trans (open-quad _ _ _ _) (+-cong refl (+-cong refl
          (sym (trans (+-comm _ _) second))))) refl)
        (trans (step-id N _ _ _ _ v) (sym (+-cong refl
          (+-cong (suc-* N _) (+-cong (suc-sq N _) (suc-* N v))))))
      means : mean (λ x → average (datum τ) n (λ xs → f (cons x xs))) ≈ G (suc n) c
      means = trans (mean-cong okavg (λ x → trans (each x) (G≈H x))) (trans meanH finish)

    drawn : ∀ n c (f : (Fin n → X) → A) →
      (∀ xs → f xs ≈ form k S (λ i → c i + total n (λ m → e (xs m) i))
                             (λ i → c i + total n (λ m → e (xs m) i))) →
      average (datum τ) n f ≈ G n c
    drawn zero c f h = trans (h _) (trans (form-cong k S (λ i → +-identityʳ _) (λ i → +-identityʳ _))
      (sym (zero-G _ _ _ _ _ fromℕ-zero)))
    drawn (suc n) c f h = next n c f h (drawn n) _ (λ x xs i → refl)

  -- over truths
  module Over (e : X → Vector k) (U : Usable truth datum k e) (S : Matrix k) where

    open Usable U

    b v : 𝒯 → A
    b τ = form k S (bias truth datum k e τ) (bias truth datum k e τ)
    v τ = spread truth datum k S e τ

    private
      term : ∀ x s y → ((x * s) * y) ≈ (s * (x * y))
      term = solve 3 (λ x s y → (x :* s) :* y := s :* (x :* y)) refl

      okb-term : ∀ i j → 𝐓.Ok (λ τ → (bias truth datum k e τ i * S i j) * bias truth datum k e τ j)
      okb-term i j = 𝐓.ok-cong (λ τ → sym (term _ _ _)) (𝐓.ok-* (S i j) (okb i j))

      m : 𝒯 → A
      m τ = total k (λ i → total k (λ j → S i j * Expectation.mean (datum τ) (λ x → e x i * e x j)))

      okm-term : ∀ i → 𝐓.Ok (λ τ → total k (λ j → S i j *
        Expectation.mean (datum τ) (λ x → e x i * e x j)))
      okm-term i = 𝐌.ok-total k (λ j → 𝐓.ok-* (S i j) (okv i j))

      okm : 𝐓.Ok m
      okm = 𝐌.ok-total k okm-term

    okβ : 𝐓.Ok b
    okβ = 𝐌.ok-total k (λ i → 𝐌.ok-total k (okb-term i))

    okV : 𝐓.Ok v
    okV = 𝐓.ok-cong (λ τ → sym (value τ)) (𝐓.ok-+ okm (𝐌.ok-neg okβ))
      where
      back : ∀ x y → x ≈ ((x + y) + (- y))
      back = solve 2 (λ x y → x := (x :+ y) :+ (:- y)) refl
      value : ∀ τ → v τ ≈ (m τ + (- b τ))
      value τ = trans (back (v τ) (b τ)) (+-cong (trans (At.second e U τ S) (At.mee≈ e U τ S)) refl)

    T : ℕ → 𝒯 → A
    T n τ = (sq (fromℕ n) * b τ) + (fromℕ n * v τ)

    okT : ∀ n → 𝐓.Ok (T n)
    okT n = 𝐓.ok-+ (𝐓.ok-* _ okβ) (𝐓.ok-* _ okV)

    value : ∀ n → loss truth datum k n S e ≈ (½ * 𝐓.mean (T n))
    value n = *-cong refl (sym (𝐌.mean-cong (okT n) (λ τ → sym (each τ))))
      where
      each : ∀ τ → average (datum τ) n (λ xs → form k S (λ i → total n (λ m → e (xs m) i))
        (λ i → total n (λ m → e (xs m) i))) ≈ T n τ
      each τ = trans (At.drawn e U τ S n (λ _ → 0#) _ (λ xs →
          form-cong k S (λ i → sym (+-identityˡ _)) (λ i → sym (+-identityˡ _))))
        (trans (+-cong (form-zeroˡ k S _ (λ _ → refl)) (+-cong (trans (*-cong refl (trans (+-cong
            (form-zeroˡ k S _ (λ _ → refl)) (form-zeroʳ k S _ (λ _ → refl))) (+-identityˡ 0#)))
          (zeroʳ _)) refl))
          (trans (+-identityˡ _) (+-identityˡ _)))

  size-mean : SizeMean truth datum k
  size-mean n S e U = Over.value e U S n

  ----------------------------------------------------------------------
  -- Growth, Reuse, ReuseFair

  module _ (P I : Matrix k) (π : A) where

    private
      Λ : ℕ → Matrix k
      Λ n i j = P i j + (fromℕ n * I i j)

    module Sized (inf : Informed truth datum k P I π) where

      open Informed inf

      symΛ : ∀ n → Symmetric k (Λ n)
      symΛ n i j = +-cong (symP i j) (*-cong refl (symI i j))

      formΛ : ∀ n x → form k (Λ n) x x ≈ (form k P x x + (fromℕ n * form k I x x))
      formΛ n x = form-sum k P (fromℕ n) I x x

      posΛ : ∀ n → Nonnegative k (Λ n)
      posΛ n x = ≤-respʳ-≈ (sym (formΛ n x)) (0≤+0≤ (posP x) (0≤* (0≤fromℕ n) (posI x)))

      module _ (e : X → Vector k) (U : Usable truth datum k e) where

        v≥0 : ∀ n S → Inverse k (Λ n) S → ∀ τ → 0# ≤ spread truth datum k S e τ
        v≥0 n S inv τ = Means.mean-nonneg (datum τ) (At.okc e U τ S)
          (λ x → inverse-≥0 k (Λ n) S (posΛ n) inv _)

        spread-mono : ∀ t u S R → (∀ d → (t * form k S d d) ≤ (u * form k R d d)) → ∀ τ →
          (t * spread truth datum k S e τ) ≤ (u * spread truth datum k R e τ)
        spread-mono t u S R h τ = ≤-respˡ-≈ (Expectation.mean-* (datum τ) t (At.okc e U τ S))
          (≤-respʳ-≈ (Expectation.mean-* (datum τ) u (At.okc e U τ R))
            (Expectation.mean-mono (datum τ) (Expectation.ok-* (datum τ) t (At.okc e U τ S))
              (Expectation.ok-* (datum τ) u (At.okc e U τ R)) (λ x → h _)))

        loss≥0 : ∀ n S → Inverse k (Λ n) S → 0# ≤ loss truth datum k n S e
        loss≥0 n S inv = ≤-respʳ-≈ (sym (Over.value e U S n)) (0≤* 0≤½
          (𝐌.mean-nonneg (Over.okT e U S n) (λ τ → 0≤+0≤
            (0≤* (0≤* (0≤fromℕ n) (0≤fromℕ n)) (inverse-≥0 k (Λ n) S (posΛ n) inv _))
            (0≤* (0≤fromℕ n) (v≥0 n S inv τ)))))

    private
      halves : ∀ c₁ c₂ {f g : 𝒯 → A} {x y} → 𝐓.Ok f → 𝐓.Ok g →
        x ≈ (½ * 𝐓.mean f) → y ≈ (½ * 𝐓.mean g) →
        (∀ τ → (c₁ * f τ) ≤ (c₂ * g τ)) → (c₁ * x) ≤ (c₂ * y)
      halves c₁ c₂ okf okg ex ey h = ≤-respˡ-≈ (sym (trans (*-cong refl ex) (swap _ ½ _)))
        (≤-respʳ-≈ (sym (trans (*-cong refl ey) (swap _ ½ _))) (*-monoˡ 0≤½
          (≤-respˡ-≈ (𝐓.mean-* c₁ okf) (≤-respʳ-≈ (𝐓.mean-* c₂ okg)
            (𝐓.mean-mono (𝐓.ok-* c₁ okf) (𝐓.ok-* c₂ okg) h)))))
        where
        swap : ∀ c h m → (c * (h * m)) ≈ (h * (c * m))
        swap = solve 3 (λ c h m → c :* (h :* m) := h :* (c :* m)) refl

    growth : Growth truth datum k P I π
    growth inf n S J inv invJ e U = upper , lower n S inv
      where
      open Informed inf
      open Sized inf
      module V = Over e U

      weak₁ : ∀ n x → (fromℕ n * form k I x x) ≤ (1# * form k (Λ n) x x)
      weak₁ n x = ≤-respʳ-≈ (sym (trans (*-identityˡ _) (trans (formΛ n x) (+-comm _ _))))
        (≤-respˡ-≈ (+-identityʳ _) (+-mono-≤-≤ ≤-refl (posP x)))

      below : ∀ d → (fromℕ n * form k S d d) ≤ (1# * form k J d d)
      below = compare k (Λ n) S I J symI posI inv invJ (fromℕ n) 1# (0≤fromℕ n) 0<1 (weak₁ n)

      limit≈ : limit truth datum k n J e ≈ (½ * 𝐓.mean (λ τ → (fromℕ n * V.b J τ) + V.v J τ))
      limit≈ = refl

      okl : 𝐓.Ok (λ τ → (fromℕ n * V.b J τ) + V.v J τ)
      okl = 𝐓.ok-+ (𝐓.ok-* _ (V.okβ J)) (V.okV J)

      upper : loss truth datum k n S e ≤ limit truth datum k n J e
      upper = ≤-respˡ-≈ (*-identityˡ _) (≤-respʳ-≈ (*-identityˡ _)
        (halves 1# 1# (V.okT S n) okl (V.value S n) limit≈ (λ τ → *-monoˡ (<⇒≤ 0<1)
          (+-mono-≤-≤
            (≤-respˡ-≈ (sym (*-assoc _ _ _)) (*-monoˡ (0≤fromℕ n)
              (≤-respʳ-≈ (*-identityˡ _) (below _))))
            (≤-respʳ-≈ (*-identityˡ _) (spread-mono e U (fromℕ n) 1# S J below τ))))))

      lower : ∀ n S → Inverse k (Λ n) S →
        (fromℕ n * limit truth datum k n J e) ≤ ((fromℕ n + π) * loss truth datum k n S e)
      lower zero S inv = ≤-respˡ-≈ (sym (trans (*-cong fromℕ-zero refl) (zeroˡ _)))
        (0≤* (0≤+0≤ (0≤fromℕ 0) 0≤π) (loss≥0 e U 0 S inv))
      lower (suc m) S inv = ≤-respʳ-≈ (*-cong (+-comm _ _) refl)
        (halves N (π + N) okl′ (V.okT S (suc m)) refl (V.value S (suc m)) pointwise)
        where
        N : A
        N = fromℕ (suc m)

        okl′ : 𝐓.Ok (λ τ → (N * V.b J τ) + V.v J τ)
        okl′ = 𝐓.ok-+ (𝐓.ok-* _ (V.okβ J)) (V.okV J)

        weak₂ : ∀ x → (1# * form k (Λ (suc m)) x x) ≤ ((π + N) * form k I x x)
        weak₂ x = ≤-respˡ-≈ (sym (trans (*-identityˡ _) (formΛ (suc m) x)))
          (≤-respʳ-≈ (sym (distribʳ _ _ _)) (+-mono-≤-≤ (weak x) ≤-refl))

        above : ∀ d → (1# * form k J d d) ≤ ((π + N) * form k S d d)
        above = compare k I J (Λ (suc m)) S (symΛ (suc m)) (posΛ (suc m)) invJ inv 1# (π + N)
          (<⇒≤ 0<1) (0≤+0< 0≤π (0<fromℕ-suc m)) weak₂

        ring₁ : ∀ n q b v → (n * ((n * (q * b)) + (q * v))) ≈ (q * (((n * n) * b) + (n * v)))
        ring₁ = solve 4 (λ n q b v → n :* ((n :* (q :* b)) :+ (q :* v)) :=
          q :* (((n :* n) :* b) :+ (n :* v))) refl

        pointwise : ∀ τ → (N * ((N * V.b J τ) + V.v J τ)) ≤
          ((π + N) * ((sq N * V.b S τ) + (N * V.v S τ)))
        pointwise τ = ≤-respʳ-≈ (ring₁ N (π + N) _ _) (*-monoˡ (0≤fromℕ (suc m))
          (+-mono-≤-≤ (*-monoˡ (0≤fromℕ (suc m)) (≤-respˡ-≈ (*-identityˡ _) (above _)))
            (≤-respˡ-≈ (*-identityˡ _) (spread-mono e U 1# (π + N) J S above τ))))

    -- the comparison of the posterior covariances at two sizes
    private
      module Two (inf : Informed truth datum k P I π) (M more : ℕ) where

        open Informed inf
        open Sized inf

        N : ℕ
        N = M +ℕ more

        m n : A
        m = fromℕ M
        n = fromℕ N

        0≤m : 0# ≤ m
        0≤m = 0≤fromℕ M
        0≤n : 0# ≤ n
        0≤n = 0≤fromℕ N
        m≤n : m ≤ n
        m≤n = fromℕ-mono-≤ (m≤m+n M more)

        private
          ring₂ : ∀ π m c p i → ((π + m) * (p + ((m + c) * i))) ≈
            (((π + (m + c)) * (p + (m * i))) + (c * ((π * i) + (- p))))
          ring₂ = solve 5 (λ π m c p i → (π :+ m) :* (p :+ ((m :+ c) :* i)) :=
            ((π :+ (m :+ c)) :* (p :+ (m :* i))) :+ (c :* ((π :* i) :+ (:- p)))) refl

        forms : ∀ x → ((π + n) * form k (Λ M) x x) ≤ ((π + m) * form k (Λ N) x x)
        forms x = ≤-respˡ-≈ (sym (*-cong (+-cong refl split) (formΛ M x)))
          (≤-respʳ-≈ (sym (trans (*-cong refl (trans (formΛ N x) (+-cong refl (*-cong split refl))))
              (ring₂ π m c _ _)))
            (≤-respˡ-≈ (+-identityʳ _) (+-mono-≤-≤ ≤-refl (0≤* (0≤fromℕ more) gap))))
          where
          c : A
          c = fromℕ more
          split : n ≈ (m + c)
          split = fromℕ-+ M more
          gap : 0# ≤ ((π * form k I x x) + (- form k P x x))
          gap = ≤-respˡ-≈ (-‿inverseʳ _) (+-mono-≤ (- form k P x x) (weak x))

        covariances : ∀ m′ → M ≡ suc m′ → ∀ S S′ → Inverse k (Λ M) S → Inverse k (Λ N) S′ →
          ∀ d → ((π + n) * form k S′ d d) ≤ ((π + m) * form k S d d)
        covariances m′ eq S S′ inv inv′ = compare k (Λ N) S′ (Λ M) S (symΛ M) (posΛ M) inv′ inv
          (π + n) (π + m) (0≤+0≤ 0≤π 0≤n)
          (0≤+0< 0≤π (subst (λ j → 0# < fromℕ j) (≡-sym eq) (0<fromℕ-suc m′))) forms

    reuse : Reuse truth datum k P I π
    reuse inf zero more S S′ inv inv′ e U = ≤-respˡ-≈ (sym zero-side)
      (0≤* (0≤* (0≤* (0≤fromℕ more) (0≤fromℕ more)) (0≤+0≤ 0≤π (0≤fromℕ 0))) (loss≥0 e U 0 S inv))
      where
      open Informed inf
      open Sized inf
      zero-side : ((sq (fromℕ 0) * (π + fromℕ more)) * loss truth datum k more S′ e) ≈ 0#
      zero-side = trans (*-cong (trans (*-cong (trans (*-cong fromℕ-zero refl) (zeroˡ _)) refl)
        (zeroˡ _)) refl) (zeroˡ _)
    reuse inf (suc m′) more S S′ inv inv′ e U =
      halves (sq m * (π + n)) (sq n * (π + m)) (V.okT S′ N) (V.okT S M) (V.value S′ N) (V.value S M)
        pointwise
      where
      open Informed inf
      open Sized inf
      module V = Over e U
      open Two inf (suc m′) more

      M : ℕ
      M = suc m′

      cov : ∀ d → ((π + n) * form k S′ d d) ≤ ((π + m) * form k S d d)
      cov = covariances m′ ≡-refl S S′ inv inv′

      left : ∀ m n q b v → ((((m * m) * q) * (((n * n) * b) + (n * v)))) ≈
        ((((m * m) * (n * n)) * (q * b)) + (((m * m) * n) * (q * v)))
      left = solve 5 (λ m n q b v → ((m :* m) :* q) :* (((n :* n) :* b) :+ (n :* v)) :=
        (((m :* m) :* (n :* n)) :* (q :* b)) :+ (((m :* m) :* n) :* (q :* v))) refl

      right : ∀ m n q b v → ((((n * n) * q) * (((m * m) * b) + (m * v)))) ≈
        ((((m * m) * (n * n)) * (q * b)) + (((n * n) * m) * (q * v)))
      right = solve 5 (λ m n q b v → ((n :* n) :* q) :* (((m :* m) :* b) :+ (m :* v)) :=
        (((m :* m) :* (n :* n)) :* (q :* b)) :+ (((n :* n) :* m) :* (q :* v))) refl

      sizes : ((m * m) * n) ≤ ((n * n) * m)
      sizes = ≤-respˡ-≈ (ring₃ m n) (≤-respʳ-≈ (ring₄ m n) (*-monoˡ (0≤* 0≤m 0≤n) m≤n))
        where
        ring₃ : ∀ m n → ((m * n) * m) ≈ ((m * m) * n)
        ring₃ = solve 2 (λ m n → (m :* n) :* m := (m :* m) :* n) refl
        ring₄ : ∀ m n → ((m * n) * n) ≈ ((n * n) * m)
        ring₄ = solve 2 (λ m n → (m :* n) :* n := (n :* n) :* m) refl

      pointwise : ∀ τ → ((sq m * (π + n)) * V.T S′ N τ) ≤ ((sq n * (π + m)) * V.T S M τ)
      pointwise τ = ≤-respˡ-≈ (sym (left _ _ _ _ _)) (≤-respʳ-≈ (sym (right _ _ _ _ _))
        (+-mono-≤-≤ (*-monoˡ (0≤* (0≤* 0≤m 0≤m) (0≤* 0≤n 0≤n)) (cov _))
          (≤-trans (*-monoˡ (0≤* (0≤* 0≤m 0≤m) 0≤n) (spread-mono e U (π + n) (π + m) S′ S cov τ))
            (*-mono-≤-nonneg (0≤* (0≤+0≤ 0≤π 0≤m) (v≥0 e U M S inv τ)) sizes))))

    reuse-fair : ReuseFair truth datum k P I π
    reuse-fair inf zero more S S′ inv inv′ e U fair = ≤-respˡ-≈ (sym zero-side)
      (0≤* (0≤* (0≤fromℕ more) (0≤+0≤ 0≤π (0≤fromℕ 0))) (loss≥0 e U 0 S inv))
      where
      open Informed inf
      open Sized inf
      zero-side : ((fromℕ 0 * (π + fromℕ more)) * loss truth datum k more S′ e) ≈ 0#
      zero-side = trans (*-cong (trans (*-cong fromℕ-zero refl) (zeroˡ _)) refl) (zeroˡ _)
    reuse-fair inf (suc m′) more S S′ inv inv′ e U fair =
      halves (m * (π + n)) (n * (π + m)) (V.okT S′ N) (V.okT S (suc m′)) (V.value S′ N)
        (V.value S (suc m′)) pointwise
      where
      open Informed inf
      open Sized inf
      module V = Over e U
      open Two inf (suc m′) more

      cov : ∀ d → ((π + n) * form k S′ d d) ≤ ((π + m) * form k S d d)
      cov = covariances m′ ≡-refl S S′ inv inv′

      unbiased : ∀ j R τ → ((sq j * V.b R τ) + (j * V.v R τ)) ≈ (j * V.v R τ)
      unbiased j R τ = trans (+-cong (trans (*-cong refl (form-zeroˡ k R _ (fair τ))) (zeroʳ _)) refl)
        (+-identityˡ _)

      ring₅ : ∀ m n q v → ((m * q) * (n * v)) ≈ ((m * n) * (q * v))
      ring₅ = solve 4 (λ m n q v → (m :* q) :* (n :* v) := (m :* n) :* (q :* v)) refl

      ring₆ : ∀ m n q v → ((n * q) * (m * v)) ≈ ((m * n) * (q * v))
      ring₆ = solve 4 (λ m n q v → (n :* q) :* (m :* v) := (m :* n) :* (q :* v)) refl

      pointwise : ∀ τ → ((m * (π + n)) * V.T S′ N τ) ≤ ((n * (π + m)) * V.T S (suc m′) τ)
      pointwise τ = ≤-respˡ-≈ (sym (trans (*-cong refl (unbiased n S′ τ)) (ring₅ _ _ _ _)))
        (≤-respʳ-≈ (sym (trans (*-cong refl (unbiased m S τ)) (ring₆ _ _ _ _)))
          (*-monoˡ (0≤* 0≤m 0≤n) (spread-mono e U (π + n) (π + m) S′ S cov τ)))
