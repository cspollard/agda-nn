{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The linear-Gaussian model at every size N and M: the statements
-- (UAT.md, "The linear-Gaussian model").  All are proved:
--
--   UAT.Pairs.GaussianNuisance  ProfileInvariant, Eliminate, Efficient, Divergence
--   UAT.Pairs.GaussianSizes     SizeMean, Growth, Reuse, ReuseFair
--   UAT.Pairs.GaussianRuns      ModelErrors, Retrained
--
-- The log-likelihood of a datum x is ⟨θ, T x⟩ + ⟨ψ, U x⟩ less half a form
-- in (θ, ψ), up to a function of x.  This is what a smooth model becomes
-- near the truth at large N; that limit is NOT proved here.
--
-- 1. The nuisance.
--   Invariant    a functional M on functions of a vector that commutes with
--                adding a constant and does not see a translation: the
--                supremum (ProfileInvariant), and the logarithm of the
--                integral of the exponential (in stats/, not stated here)
--   Eliminate    every such M turns the log-likelihood in (θ, ψ) into the same
--                function of θ, up to a constant: score s − Kᵀr, precision
--                A − B K, with C K = Bᵀ.  So the profile and the marginal
--                likelihood agree, exactly and at every N
--   Efficient    if ψ has no prior, K is the same at every N.  With a prior
--                (a constrained nuisance) it is not, and then a head trained
--                at M has another target than one at N
--
-- 2. The divergence of a head whose log-density is off by ⟨θ, e⟩.
--   Divergence   it is ½ ⟨e, S e⟩ exactly, S the posterior covariance.  For the
--                marginal, M (b + e) − M b − ⟨e, S b⟩ is the KL divergence; for
--                the profile, how far the head's log-likelihood at the true
--                best fit is below its maximum
--
-- 3. Its mean over a truth τ and n data.  e x is the error on one datum;
--    b τ and spread are its mean and covariance at the truth τ.  Neither
--    the law of τ nor that of the data need be the model's.
--   SizeMean     loss n = ½ E (n² ⟨b, S b⟩ + n tr (S V))
--   Growth       with J the inverse of I and P ≤ π I, and
--                limit n = ½ E (n ⟨b, J b⟩ + tr (J V)):
--                n/(n + π) limit ≤ loss ≤ limit.  The large-N law, with its rate
--   Reuse        loss N ≤ (N/M)² (π + M)/(π + N) loss M, for M ≤ N
--   ReuseFair    with b = 0: loss N ≤ (N/M) (π + M)/(π + N) loss M, and the factor
--                is at most 1 + π/M
--
-- 4. Over runs.  A run gives an embedder, so a set of heads.
--   ModelErrors  Errors of UAT.Pairs.ScalingStatements holds, with rest = 0
--                and the factor of Reuse for c
--   Retrained    a new head at N: E loss ≤ c E fair + E headN, with the factor of
--                ReuseFair for c, and fair the loss at size M of an unbiased
--                head for the embedder.  It does not grow with N
--
-- T and U are sufficient here.  A likelihood with no sufficient statistic of
-- fixed size is a later step (UAT.md, "No sufficient statistic").
--
-- NOT covered: heads whose log-density is off by more than a linear
-- function of θ, such as those with a wrong posterior width.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.GaussianStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (Σ-syntax; _×_; proj₁; proj₂)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_; suc to sucˡ)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L
  using (Vector; Matrix; Symmetric; Nonnegative; Inverse; form; apply)
open import UAT.Pairs.ScalingStatements F L using (Expectation; Errors)

private
  ½ : A
  ½ = 1/[1+ 1 ]

  sq : A → A
  sq x = x * x

  variable
    w w₂ w₃ w₄ : Level

dot : ∀ k → Vector k → Vector k → A
dot k x y = total k (λ i → x i * y i)

------------------------------------------------------------------------
-- 1. The nuisance

module _ {q} (n : ℕ) (D : (Vector n → A) → Set q) (M : ∀ f → D f → A) where

  Invariant : Set _
  Invariant = ∀ f g (Df : D f) (Dg : D g) (v : Vector n) c →
    (∀ ψ → f ψ ≈ (g (λ j → ψ j + v j) + c)) → M f Df ≈ (M g Dg + c)

-- f respects _≈_ and has a supremum
HasTop : ∀ n → (Vector n → A) → Set _
HasTop n f = (∀ ψ ψ′ → (∀ j → ψ j ≈ ψ′ j) → f ψ ≈ f ψ′) ×
  (Σ[ m ∈ A ] ((∀ ψ → f ψ ≤ m) × (∀ b → (∀ ψ → f ψ ≤ b) → m ≤ b)))

ProfileInvariant : Set _
ProfileInvariant = ∀ n → Invariant n (HasTop n) (λ _ h → proj₁ (proj₂ h))

module _ (k n : ℕ) (Aθ : Matrix k) (B : Fin k → Fin n → A) (C : Matrix n) where

  -- the log-likelihood from data with scores s for θ and r for ψ
  joint : Vector k → Vector n → Vector k → Vector n → A
  joint s r θ ψ = (dot k θ s + dot n ψ r) -
    (½ * ((form k Aθ θ θ + form n C ψ ψ) +
      (total k (λ i → θ i * total n (λ j → B i j * ψ j)) +
       total k (λ i → θ i * total n (λ j → B i j * ψ j)))))

  Loading : (Fin n → Fin k → A) → Set _
  Loading K = ∀ j i → total n (λ m → C j m * K m i) ≈ B i j

  score : (Fin n → Fin k → A) → Vector k → Vector n → Vector k
  score K s r i = s i - total n (λ j → r j * K j i)

  precision : (Fin n → Fin k → A) → Matrix k
  precision K i i′ = Aθ i i′ - total n (λ j → B i j * K j i′)

  Eliminate : ∀ {q} (D : (Vector n → A) → Set q) (M : ∀ f → D f → A) → Set _
  Eliminate D M = Invariant n D M → Symmetric n C → ∀ K → Loading K →
    ∀ s r r̂ → (∀ j → apply n C r̂ j ≈ r j) →
    ∀ θ θ′ (d : D (joint s r θ)) (d′ : D (joint s r θ′)) →
    let ℓ = λ t → dot k t (score K s r) - (½ * form k (precision K) t t) in
    (M _ d - M _ d′) ≈ (ℓ θ - ℓ θ′)

-- With information Iψ for ψ, Iθψ across, and a prior precision Pψ of 0, one K
-- serves every size.
Efficient : Set _
Efficient = ∀ k n (Aθ : Matrix k) (Iθψ : Fin k → Fin n → A) (Pψ Iψ : Matrix n) K →
  (∀ i j → Pψ i j ≈ 0#) → Loading k n Aθ Iθψ Iψ K → ∀ N →
  Loading k n Aθ (λ i j → fromℕ N * Iθψ i j) (λ i j → Pψ i j + (fromℕ N * Iψ i j)) K

------------------------------------------------------------------------
-- 2. The divergence.  Λ is the posterior precision, S its inverse.

Divergence : ∀ {q} (k : ℕ) (D : (Vector k → A) → Set q) (M : ∀ f → D f → A) → Set _
Divergence k D M = Invariant k D M → ∀ Λ S → Symmetric k Λ → Inverse k Λ S →
  let post = λ b θ → dot k θ b - (½ * form k Λ θ θ) in
  ∀ b e (d : D (post b)) (d′ : D (post (λ i → b i + e i))) →
  ((M _ d′ - M _ d) - dot k e (apply k S b)) ≈ (½ * form k S e e)

------------------------------------------------------------------------
-- 3. Means over n independent data

-- n points drawn one after the other
average : ∀ {X : Set w} → Expectation X → ∀ n → ((Fin n → X) → A) → A
average E zero    f = f (λ ())
average E (suc n) f = Expectation.mean E (λ x → average E n (λ xs → f (λ { zero → x ; (suc i) → xs i })))

module _ {X : Set w} {𝒯 : Set w₂} (truth : Expectation 𝒯) (datum : 𝒯 → Expectation X) (k : ℕ) where

  private
    module 𝐓 = Expectation truth
    module 𝐃 τ = Expectation (datum τ)

  Error : Set _
  Error = X → Vector k

  bias : Error → 𝒯 → Vector k
  bias e τ i = 𝐃.mean τ (λ x → e x i)

  spread : Matrix k → Error → 𝒯 → A
  spread S e τ = 𝐃.mean τ (λ x → form k S (λ i → e x i - bias e τ i) (λ i → e x i - bias e τ i))

  record Usable (e : Error) : Set (a ⊔ˡ w ⊔ˡ w₂) where
    field
      ok₁   : ∀ τ i → 𝐃.Ok τ (λ x → e x i)
      ok₂   : ∀ τ i j → 𝐃.Ok τ (λ x → e x i * e x j)
      okb   : ∀ i j → 𝐓.Ok (λ τ → bias e τ i * bias e τ j)
      okv   : ∀ i j → 𝐓.Ok (λ τ → 𝐃.mean τ (λ x → e x i * e x j))

  Fair : Error → Set _
  Fair e = ∀ τ i → bias e τ i ≈ 0#

  -- the mean divergence at size n, S the posterior covariance at that size
  loss : ℕ → Matrix k → Error → A
  loss n S e = ½ * 𝐓.mean (λ τ → average (datum τ) n (λ xs →
    form k S (λ i → total n (λ m → e (xs m) i)) (λ i → total n (λ m → e (xs m) i))))

  limit : ℕ → Matrix k → Error → A
  limit n J e = ½ * 𝐓.mean (λ τ → (fromℕ n * form k J (bias e τ) (bias e τ)) + spread J e τ)

  SizeMean : Set _
  SizeMean = ∀ n S e → Usable e → loss n S e ≈
    (½ * 𝐓.mean (λ τ → (sq (fromℕ n) * form k S (bias e τ) (bias e τ)) + (fromℕ n * spread S e τ)))

  module _ (P I : Matrix k) (π : A) where

    record Informed : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
      field
        symP : Symmetric k P
        symI : Symmetric k I
        posP : Nonnegative k P
        posI : Nonnegative k I
        0≤π  : 0# ≤ π
        weak : ∀ x → form k P x x ≤ (π * form k I x x)

    Covariance : ℕ → Matrix k → Set _
    Covariance n = Inverse k (λ i j → P i j + (fromℕ n * I i j))

    Growth Reuse ReuseFair : Set _
    Growth = Informed → ∀ n S J → Covariance n S → Inverse k I J → ∀ e → Usable e →
      (loss n S e ≤ limit n J e) × ((fromℕ n * limit n J e) ≤ ((fromℕ n + π) * loss n S e))
    Reuse = Informed → ∀ M more S S′ → let N = M +ℕ more in
      Covariance M S → Covariance N S′ → ∀ e → Usable e →
      ((sq (fromℕ M) * (π + fromℕ N)) * loss N S′ e) ≤ ((sq (fromℕ N) * (π + fromℕ M)) * loss M S e)
    ReuseFair = Informed → ∀ M more S S′ → let N = M +ℕ more in
      Covariance M S → Covariance N S′ → ∀ e → Usable e → Fair e →
      ((fromℕ M * (π + fromℕ N)) * loss N S′ e) ≤ ((fromℕ N * (π + fromℕ M)) * loss M S e)

------------------------------------------------------------------------
-- 4. Over runs.  In run r the heads for its embedder are ℋ, with errors
-- err r h; headM r is the one trained at size M, headN r that trained at N.

    module _ {Ω : Set w₃} (E : Expectation Ω) {ℋ : Set w₄} (err : Ω → ℋ → Error) where

      open Expectation E

      Square : (Ω → A) → Set _
      Square f = Ok f × Ok (λ r → sq (f r))

      -- f r is the least loss over the heads of run r
      Best : ℕ → Matrix k → (Ω → A) → Set _
      Best n S f = ∀ r → (∀ h → f r ≤ loss n S (err r h)) × (Σ[ h ∈ ℋ ] (f r ≈ loss n S (err r h)))

      ModelErrors : Set _
      ModelErrors = Informed → (∀ r h → Usable (err r h)) → ∀ M′ more → let M = suc M′; N = M +ℕ more in
        ∀ S S′ → Covariance M S → Covariance N S′ → ∀ c →
        ((sq (fromℕ M) * (π + fromℕ N)) * c) ≈ (sq (fromℕ N) * (π + fromℕ M)) →
        ∀ (headM headN : Ω → ℋ) floorM floorN → Best M S floorM → Best N S′ floorN →
        let lossM = λ r → loss M S (err r (headM r)); lossN = λ r → loss N S′ (err r (headN r)) in
        Square floorM → Square lossN → Square (λ r → lossM r - floorM r) → Square (λ r → lossN r - floorN r) →
        Errors E c lossN floorM (λ r → lossM r - floorM r) (λ r → lossN r - floorN r) (λ _ → 0#)

      Retrained : Set _
      Retrained = Informed → (∀ r h → Usable (err r h)) → ∀ M′ more → let M = suc M′; N = M +ℕ more in
        ∀ S S′ → Covariance M S → Covariance N S′ → ∀ c →
        ((fromℕ M * (π + fromℕ N)) * c) ≈ (fromℕ N * (π + fromℕ M)) →
        ∀ (fair headN : Ω → ℋ) floorN → (∀ r → Fair (err r (fair r))) → Best N S′ floorN →
        let fairM = λ r → loss M S (err r (fair r)); lossN = λ r → loss N S′ (err r (headN r)) in
        Ok fairM → Ok lossN → Ok (λ r → lossN r - floorN r) →
        mean lossN ≤ ((c * mean fairM) + mean (λ r → lossN r - floorN r))
