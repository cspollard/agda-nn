{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The likelihood ratios of UAT.Pairs.RatioStatements are qbs's
-- posteriors, for an exponential family: with
--   s θ x = ⟨tstar x , η θ⟩ − A θ
-- two data sets of the same size have the same log-likelihood ratios if
-- and only if they have the same posterior under every prior, and
-- already under the priors δ_θ₀ + δ_θ₁.  So sufficiency there
-- (Sufficient, SufficientListsAt) and here (Stats.Pairs.Theorem,
-- SufficientAt) agree.
--
--   ratios⇒posterior   equal ratios give equal posteriors, every prior
--   posterior⇒ratios   equal posteriors under two-point priors give
--                      equal ratios
--   lists⇒sufficient, sufficient⇒lists   for sufficiency on lists
--   sufficient⇒here, here⇒sufficient     for sufficiency on sequences
--
-- Route.  Both sides are the contrasts of qbs's PosteriorContrast, as
-- the log-partition cancels between data sets of one size.  Excluded
-- middle (lem₁) comes from qbs.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Ratios (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.List.Base using (List; tabulate; lookup; length)
open import Data.List.Properties using (length-tabulate; tabulate-lookup)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁))
  using (Sg; _≃_; _+S_; _*S_; -S_; 0S; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_; _·_; _+V_; Σ-0; Σ-+; Σ-cong)
open ExpFamAlg signedRing using (sumV)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open ExpWeight lem₁ using (atSg)
open SFinite (lemOf lem₁) using (module C; XW)
open PosteriorContrast lem₁
  using (SamePosterior; SameContrast; ηAt; pairPrior; contrast⇒posterior; posterior⇒contrast)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (refl; sym; trans; +-cong; -‿cong; *-cong; +-identityˡ; zeroˡ; distribʳ; isCommutativeRing)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)

open import UAT.Base F L using (Point)
open import UAT.Exchange.Base using (pool)
open import UAT.Exchange.Box F L using () renaming (Points to Sums)
open import UAT.Pairs.RatioStatements F L
open import UAT.Pairs.Ratio F L using (to-lists; from-lists)

open import Stats.Pairs.Coordinates lem₁ using (ext; ≡⇒≃; ext-toℕ; all-fin)
open import Stats.Pairs.Theorem lem₁ using (SufficientAt)

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  -- Sums over a tabulated list.
  dot-zero : ∀ {k} (e : Vec k) → 0S ≃ (sumV {0} (λ ()) · e)
  dot-zero {k} e = sym (trans (Σ-cong k (λ j → zeroˡ (e j))) (Σ-0 k))

  dot-add : ∀ {k} (u v e : Vec k) → ((u +V v) · e) ≃ ((u · e) +S (v · e))
  dot-add {k} u v e = trans (Σ-cong k (λ j → distribʳ (e j) (u j) (v j))) (Σ-+ k (λ j → u j *S e j) (λ j → v j *S e j))

  constant : ∀ {e e′} {D : Set e} {E : Set e′} (c : Sg) {N} (xs : Fin N → D) (ys : Fin N → E) →
    sumᴸ (λ _ → c) (tabulate xs) ≃ sumᴸ (λ _ → c) (tabulate ys)
  constant c {zero}  xs ys = refl
  constant c {suc N} xs ys = +-cong (refl {c}) (constant c (λ i → xs (suc i)) (λ i → ys (suc i)))

  pool-tabulate : ∀ {e} {D : Set e} {m N} (t : D → Vec m) (xs : Fin N → D) (j : Fin m) →
    pool (Sums m) (λ x → ext (t x)) (tabulate xs) (toℕ j) ≃ sumV (λ i → t (xs i)) j
  pool-tabulate {N = zero}  t xs j = refl
  pool-tabulate {N = suc N} t xs j =
    +-cong (≡⇒≃ (ext-toℕ (t (xs zero)) j)) (pool-tabulate t (λ i → xs (suc i)) j)

module _
    {Θ : QBS S} {k : ℕ}
    (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat)
    {e} {D : Set e} (tstar : D → Vec k) where

  private
    Parameter : Set₁
    Parameter = Setoid.Carrier (QBS.Carrier Θ)

  -- The log-likelihood of the family.
  loglik : Parameter → D → Sg
  loglik θ x = (tstar x · ηAt {Θ} η A-stat finη finA θ) +S (-S atSg A-stat finA θ)

  private
    H : Parameter → Vec k
    H = ηAt {Θ} η A-stat finη finA

    K : Parameter → Sg
    K = atSg A-stat finA

    split : ∀ θ {N} (xs : Fin N → D) →
      sumᴸ (loglik θ) (tabulate xs) ≃
      ((sumV (λ i → tstar (xs i)) · H θ) +S (-S sumᴸ (λ _ → K θ) (tabulate xs)))
    split θ {zero} xs =
      trans (solve 0 (con (+ 0) := con (+ 0) :+ (:- con (+ 0))) refl)
            (+-cong (dot-zero (H θ)) (refl { -S 0S}))
    split θ {suc N} xs =
      trans (+-cong (refl {loglik θ (xs zero)}) (split θ (λ i → xs (suc i))))
      (trans (solve 4 (λ a c b d → (a :+ (:- c)) :+ (b :+ (:- d)) := (a :+ b) :+ (:- (c :+ d))) refl
               (tstar (xs zero) · H θ) (K θ) (sumV (λ i → tstar (xs (suc i))) · H θ)
               (sumᴸ (λ _ → K θ) (tabulate (λ i → xs (suc i)))))
             (+-cong (sym (dot-add (tstar (xs zero)) (sumV (λ i → tstar (xs (suc i)))) (H θ)))
                     (refl { -S (sumᴸ (λ _ → K θ) (tabulate xs))})))

  module _ {N} (xs ys : Fin N → D) where

    private
      t t′ : Fin N → Vec k
      t i = tstar (xs i)
      t′ i = tstar (ys i)

      X Y : Parameter → Sg
      X θ = sumV t · H θ
      Y θ = sumV t′ · H θ

      C : Parameter → Sg
      C θ = sumᴸ (λ _ → K θ) (tabulate xs)

      ratio-x : ∀ θ₀ θ₁ → (sumᴸ (loglik θ₀) (tabulate xs) +S (-S sumᴸ (loglik θ₁) (tabulate xs)))
                          ≃ ((X θ₀ +S (-S C θ₀)) +S (-S (X θ₁ +S (-S C θ₁))))
      ratio-x θ₀ θ₁ = +-cong (split θ₀ xs) (-‿cong (split θ₁ xs))

      ratio-y : ∀ θ₀ θ₁ → (sumᴸ (loglik θ₀) (tabulate ys) +S (-S sumᴸ (loglik θ₁) (tabulate ys)))
                          ≃ ((Y θ₀ +S (-S C θ₀)) +S (-S (Y θ₁ +S (-S C θ₁))))
      ratio-y θ₀ θ₁ = +-cong
        (trans (split θ₀ ys) (+-cong (refl {Y θ₀}) (-‿cong (constant (K θ₀) ys xs))))
        (-‿cong (trans (split θ₁ ys) (+-cong (refl {Y θ₁}) (-‿cong (constant (K θ₁) ys xs)))))

    contrast⇒ratios : SameContrast {Θ} η A-stat finη finA t t′ → SameRatiosᴸ loglik (tabulate xs) (tabulate ys)
    contrast⇒ratios h θ₀ θ₁ =
      trans (ratio-x θ₀ θ₁)
      (trans (solve 6 (λ x₀ x₁ y₀ y₁ c₀ c₁ →
                (x₀ :- c₀) :- (x₁ :- c₁)
                := ((y₀ :- c₀) :- (y₁ :- c₁)) :+ ((x₀ :+ y₁) :- (y₀ :+ x₁)))
                refl (X θ₀) (X θ₁) (Y θ₀) (Y θ₁) (C θ₀) (C θ₁))
      (trans (+-cong (refl {(Y θ₀ +S (-S C θ₀)) +S (-S (Y θ₁ +S (-S C θ₁)))})
                     (trans (+-cong (h θ₀ θ₁) (refl { -S (Y θ₀ +S X θ₁)}))
                            (solve 1 (λ z → z :- z := con (+ 0)) refl (Y θ₀ +S X θ₁))))
      (trans (solve 1 (λ z → z :+ con (+ 0) := z) refl
                ((Y θ₀ +S (-S C θ₀)) +S (-S (Y θ₁ +S (-S C θ₁)))))
             (sym (ratio-y θ₀ θ₁)))))

    ratios⇒contrast : SameRatiosᴸ loglik (tabulate xs) (tabulate ys) → SameContrast {Θ} η A-stat finη finA t t′
    ratios⇒contrast h θ₀ θ₁ =
      trans (solve 6 (λ x₀ x₁ y₀ y₁ c₀ c₁ →
                x₀ :+ y₁ := ((x₀ :- c₀) :- (x₁ :- c₁)) :+ ((y₁ :+ x₁) :+ (c₀ :- c₁)))
                refl (X θ₀) (X θ₁) (Y θ₀) (Y θ₁) (C θ₀) (C θ₁))
      (trans (+-cong (trans (sym (ratio-x θ₀ θ₁)) (trans (h θ₀ θ₁) (ratio-y θ₀ θ₁)))
                     (refl {(Y θ₁ +S X θ₁) +S (C θ₀ +S (-S C θ₁))}))
             (solve 5 (λ x₁ y₀ y₁ c₀ c₁ →
                ((y₀ :- c₀) :- (y₁ :- c₁)) :+ ((y₁ :+ x₁) :+ (c₀ :- c₁)) := y₀ :+ x₁)
                refl (X θ₁) (Y θ₀) (Y θ₁) (C θ₀) (C θ₁)))

    ratios⇒posterior : SameRatiosᴸ loglik (tabulate xs) (tabulate ys) →
      ∀ μ → SamePosterior {Θ} η A-stat finη finA μ t t′
    ratios⇒posterior h = contrast⇒posterior {Θ} η A-stat finη finA t t′ (ratios⇒contrast h)

    posterior⇒ratios : (∀ θ₀ θ₁ → SamePosterior {Θ} η A-stat finη finA (pairPrior {Θ} θ₀ θ₁) t t′) →
      SameRatiosᴸ loglik (tabulate xs) (tabulate ys)
    posterior⇒ratios h = contrast⇒ratios (posterior⇒contrast {Θ} η A-stat finη finA t t′ h)

  --------------------------------------------------------------------
  -- Sufficiency here and there

  module _ {m : ℕ} (tω : D → Vec m) where

    private
      tωᴾ : D → Point
      tωᴾ x = ext (tω x)

      to-pools : ∀ {N} (xs ys : Fin N → D) → sumV (λ i → tω (xs i)) ≈V sumV (λ i → tω (ys i)) →
        ∀ i → i <ℕ m → pool (Sums m) tωᴾ (tabulate xs) i ≃ pool (Sums m) tωᴾ (tabulate ys) i
      to-pools xs ys equal = all-fin _ (λ j →
        trans (pool-tabulate tω xs j) (trans (equal j) (sym (pool-tabulate tω ys j))))

      from-pools : ∀ {N} (xs ys : Fin N → D) →
        (∀ i → i <ℕ m → pool (Sums m) tωᴾ (tabulate xs) i ≃ pool (Sums m) tωᴾ (tabulate ys) i) →
        sumV (λ i → tω (xs i)) ≈V sumV (λ i → tω (ys i))
      from-pools xs ys equal j =
        trans (sym (pool-tabulate tω xs j)) (trans (equal (toℕ j) (toℕ<n j)) (pool-tabulate tω ys j))

    lists⇒sufficient : ∀ N → SufficientListsAt loglik m tωᴾ N → SufficientAt {Θ} η A-stat finη finA tstar tω N
    lists⇒sufficient N suff xs ys equal =
      ratios⇒posterior xs ys (suff (tabulate xs) (tabulate ys) (length-tabulate xs) (length-tabulate ys)
        (to-pools xs ys equal))

    sufficient⇒lists : ∀ N → SufficientAt {Θ} η A-stat finη finA tstar tω N → SufficientListsAt loglik m tωᴾ N
    sufficient⇒lists .(length xs) suff xs ys ≡.refl ly equal = both (lookup xs) (tabulate-lookup xs) ys ly equal
      where
      both : (f : Fin (length xs) → D) → tabulate f ≡ xs → ∀ zs → length zs ≡ length xs →
        (∀ i → i <ℕ m → pool (Sums m) tωᴾ xs i ≃ pool (Sums m) tωᴾ zs i) → SameRatiosᴸ loglik xs zs
      both f fe zs lz eq =
        ≡.subst₂ (SameRatiosᴸ loglik) fe ge (posterior⇒ratios f g (λ θ₀ θ₁ →
          suff f g (from-pools f g (≡.subst₂ Pools (≡.sym fe) (≡.sym ge) eq)) (pairPrior {Θ} θ₀ θ₁)))
        where
        Pools : List D → List D → Set (lsuc 0ℓ)
        Pools as bs = ∀ i → i <ℕ m → pool (Sums m) tωᴾ as i ≃ pool (Sums m) tωᴾ bs i

        family : ∀ n → length zs ≡ n → Σ-syntax (Fin n → D) (λ g → tabulate g ≡ zs)
        family .(length zs) ≡.refl = lookup zs , tabulate-lookup zs

        g : Fin (length xs) → D
        g = proj₁ (family (length xs) lz)

        ge : tabulate g ≡ zs
        ge = proj₂ (family (length xs) lz)

    sufficient⇒here : ∀ N → Sufficient loglik m tωᴾ N → SufficientAt {Θ} η A-stat finη finA tstar tω N
    sufficient⇒here N suff = lists⇒sufficient N (to-lists loglik m tωᴾ N suff)

    here⇒sufficient : ∀ N → SufficientAt {Θ} η A-stat finη finA tstar tω N → Sufficient loglik m tωᴾ N
    here⇒sufficient N suff = from-lists loglik m tωᴾ N (sufficient⇒lists N suff)
