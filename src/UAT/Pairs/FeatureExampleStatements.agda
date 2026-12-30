{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A finite model that meets every hypothesis of the quality theorem at once
-- (UAT.Pairs.FeatureStatements, Quality): so the theorem is not empty.  Statements only;
-- the proofs are in UAT.Pairs.FeatureExample.
--
--   θ , ψ     a sign each, fair and independent; ψ is hidden: no law below mentions it
--   a datum   (its sign , strong or weak), strong with probability ½.  The sign is that of
--             θ with probability 5/8 or 7/8, by ψ, if it is strong, and ½ if weak
--   sizes     M = 1 and N = 2, so B = 2 and t = ½.  The two data share ψ
--   embedder  the sign only, so it loses something: the pool is the sum of the signs
--   heads     the probability of θ = + is ½ + c · pool, with
--               at M   c = 1/8 (Q₀, the best on this embedder) and 1/6 (Q, the trained one)
--               at N   c = 1/8 (R, exhibited) and 1/12 (H, the trained one)
--   features  T = U = θ, one feature; est x = (sign x)/3, the mean of Q
--
-- Every error but gap is positive: floor = 1/15, e_φ = 1/128, mismatch = 457/10752 ≤ (5/24)²,
-- S = 1/16, e_N = 27/2048, and λ = 64/9.
--
-- NOT claimed: that the bound is good here.  It is 0.86, above the loss of a head that ignores
-- the data (0.12); the true loss is 0.064.  Each class of heads has two members only.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.FeatureExampleStatements
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to sucˡ)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.FeatureStatements F L

-- n / (1 + d); abstract, so that nothing unfolds the inverses
abstract
  _/1+_ : ℕ → ℕ → A
  n /1+ d = fromℕ n * 1/[1+ d ]

  value : ∀ n d → (n /1+ d) ≈ (fromℕ n * 1/[1+ d ])
  value n d = refl

------------------------------------------------------------------------
-- The model

Sign Datum Data : Set
Sign  = Fin 2
Datum = Sign × Fin 2
Data  = Datum × Datum

± : Sign → A
± zero    = 1#
± (suc _) = - 1#

-- how sure a datum is of θ: P (sign = that of θ) = ½ + push ψ strength
push : Sign → Fin 2 → A
push zero    zero    = 3 /1+ 7
push (suc _) zero    = 1 /1+ 7
push _       (suc _) = 0#

-- the probability of a datum given (θ , ψ)
given : Sign → Sign → Datum → A
given θ ψ (s , r) = ½ * (½ + ((± θ * ± s) * push ψ r))

block : Fin 2 → Data → Datum
block zero    = proj₁
block (suc _) = proj₂

-- sums over all values
signs : (Fin 2 → A) → A
signs = total 2

each : (Datum → A) → A
each g = signs (λ s → signs (λ r → g (s , r)))

-- θ and the data, with ψ summed out
truth₁ : Sign × Datum → A
truth₁ (θ , x) = signs (λ ψ → (½ * ½) * given θ ψ x)

truthᴮ : Sign × Data → A
truthᴮ (θ , (x , y)) = signs (λ ψ → (½ * ½) * (given θ ψ x * given θ ψ y))

-- a head: the law of the data, and θ given the pool
head₁ : A → Sign × Datum → A
head₁ c (θ , x) = signs (λ θ′ → truth₁ (θ′ , x)) * (½ + (c * (± θ * ± (proj₁ x))))

headᴮ : A → Sign × Data → A
headᴮ c (θ , y) = signs (λ θ′ → truthᴮ (θ′ , y)) * (½ + (c * (± θ * (± (proj₁ (proj₁ y)) + ± (proj₁ (proj₂ y))))))

-- E is the expectation of the law with these weights; every function has a mean
IsLaw₁ : (Sign × Datum → A) → Expectation (Sign × Datum) → Set _
IsLaw₁ w E = (∀ f → Expectation.Ok E f) ×
  (∀ f → Expectation.mean E f ≈ signs (λ θ → each (λ x → w (θ , x) * f (θ , x))))

IsLawᴮ : (Sign × Data → A) → Expectation (Sign × Data) → Set _
IsLawᴮ w E = (∀ f → Expectation.Ok E f) ×
  (∀ f → Expectation.mean E f ≈ signs (λ θ → each (λ x → each (λ y → w (θ , (x , y)) * f (θ , (x , y))))))

------------------------------------------------------------------------
-- The errors

floor eφ eN S λ′ p q : A
floor = 1 /1+ 14
eφ    = 1 /1+ 127
eN    = 27 /1+ 2047
S     = 1 /1+ 15
λ′    = 64 /1+ 8
p     = 5 /1+ 23
q     = 25 /1+ 23

T : Fin 1 → Sign → A
T _ = ±

-- the mean of θ under Q, and its average over the two blocks
est : Fin 1 → Datum → A
est _ (s , _) = (1 /1+ 2) * ± s

s : Fin 1 → Data → A
s _ (x , y) = ½ * (est zero x + (est zero y + 0#))

------------------------------------------------------------------------
-- Every hypothesis of Quality, and what it gives

record Example (exp : Op₁ A) : Set (sucˡ a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    P₁ Q₀ Q : Expectation (Sign × Datum)
    Pᴮ R H  : Expectation (Sign × Data)
    is-P₁ : IsLaw₁ truth₁ P₁
    is-Q₀ : IsLaw₁ (head₁ (1 /1+ 7)) Q₀
    is-Q  : IsLaw₁ (head₁ (1 /1+ 5)) Q
    is-Pᴮ : IsLawᴮ truthᴮ Pᴮ
    is-R  : IsLawᴮ (headᴮ (1 /1+ 7)) R
    is-H  : IsLawᴮ (headᴮ (1 /1+ 11)) H

  Embedded : Expectation (Sign × Datum) → Set _
  Embedded U = (U ≡ Q₀) ⊎ (U ≡ Q)

  Pooled : Expectation (Sign × Data) → Set _
  Pooled U = (U ≡ R) ⊎ (U ≡ H)

  field
    copies    : Copies P₁ Pᴮ block
    products₁ : Products P₁
    productsᴮ : Products Pᴮ
    at-floor  : Within exp P₁ Q₀ floor
    trained   : Excess exp P₁ Embedded Q eφ
    trainedᴮ  : Excess exp Pᴮ Pooled H eN
    setting   : Setting P₁ Pᴮ block {1} ½ exp Q R S λ′
    features  : (∀ i θ → Setting.T setting i θ ≈ T i θ) × (∀ i θ → Setting.U setting i θ ≈ T i θ)
    estimates : (∀ i x → Setting.est setting i x ≈ est i x) × (∀ i y → Setting.s setting i y ≈ s i y)
    mismatch≤ : Setting.mismatch setting ≤ sq p
    error≤    : (λ′ * ((floor + eφ) + (floor + eφ))) ≤ sq q
    gap≤      : Setting.gap setting ≤ sq 0#
    -- the theorem, applied: the loss of H is at most 1/16 + ½ (5/4)² + 27/2048
    quality   : Within exp Pᴮ H ((S + (½ * sq ((p + q) + 0#))) + eN)

Exists : Set _
Exists = ∀ exp → Exp exp → Example exp

------------------------------------------------------------------------
-- The two tools, for any laws

module _ (exp : Op₁ A) {Ω : Set} where

  -- If exp l is at least the density of U by V, V is worse than U by at most E_P l.
  -- With U = P this bounds the loss of V, as Within P P 0# (Jensen's inequality)
  Change : Set _
  Change = Exp exp → ∀ (P U V : Expectation Ω) (l : Ω → A) → (∀ f → Expectation.Ok P f) → (∀ f → Expectation.Ok U f) →
    (∀ (f : Ω → A) → Expectation.mean U (λ z → exp (f z - l z)) ≤ Expectation.mean V (λ z → exp (f z))) →
    ∀ k → Within exp P U k → Within exp P V (k + Expectation.mean P l)

  Jensen : Set _
  Jensen = Exp exp → ∀ (P : Expectation Ω) → (∀ f → Expectation.Ok P f) → Within exp P P 0#

  -- A bounded function with mean 0 has tails no wider than those of a normal law of variance
  -- 4 c²: the constant of Hoeffding's lemma is 1, but this needs exp x ≥ 1 + x only
  Tails : Set _
  Tails = Exp exp → ∀ (V : Expectation Ω) → (∀ f → Expectation.Ok V f) → ∀ (Z : Ω → A) c → 0# ≤ c →
    (∀ z → Z z ≤ c) → (∀ z → (- c) ≤ Z z) → Expectation.mean V Z ≈ 0# →
    ∀ d → Expectation.mean V (λ z → exp ((d * Z z) - ((½ * (fromℕ 4 * sq c)) * sq d))) ≤ 1#
